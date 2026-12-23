/-
Admissible forms: sums, the skew-adjoint automorphism and reductions by invariant subspaces.
-/
import Canon.Lemmas.AlgebraicConcordance.Metabolic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Projection

/-!
# Admissible forms

A bilinear form `B` is admissible when its skew part `J` and its symmetric part `S` are both
nondegenerate.  Then `S x y = J (s x) y` for a unique automorphism `s`, skew adjoint for both
parts, and the metabolisers of `B` are `s`-invariant.  An `s`-invariant subspace on which `B`
vanishes reduces `B` to a smaller admissible form of the same Witt class, and one meeting its
orthogonal in `0` splits off.

## Main definitions

* `AlgConc.IsAdmissible B`: both parts are nondegenerate.
* `AlgConc.piForm B`: the orthogonal sum of a finite family.

## Main results

* `AlgConc.exists_skewAdjoint`: the automorphism `s`.
* `AlgConc.exists_witt_reduction`: reduction by an isotropic invariant subspace.
* `AlgConc.exists_splitting`: splitting off a nondegenerate invariant subspace.

This file contains lemmas and auxiliary definitions only.
-/

open Module

namespace AlgConc

variable {k : Type*} [Field k]
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The skew and the symmetric part of the form are nondegenerate. -/
structure IsAdmissible (B : LinearMap.BilinForm k V) : Prop where
  skew : IsSkewUnimodular B
  symm : ∀ x, (∀ y, B x y + B y x = 0) → x = 0

/-- The negative of an admissible form is admissible. -/
theorem IsAdmissible.neg {B : LinearMap.BilinForm k V} (hB : IsAdmissible B) : IsAdmissible (-B) :=
  ⟨hB.skew.neg, fun x h => hB.symm x fun y => by
    have := h y
    simp only [LinearMap.neg_apply] at this
    rw [← neg_add, neg_eq_zero] at this
    exact this⟩

/-- The sum of admissible forms is admissible. -/
theorem IsAdmissible.prod {B : LinearMap.BilinForm k V} {C : LinearMap.BilinForm k W}
    (hB : IsAdmissible B) (hC : IsAdmissible C) : IsAdmissible (prodForm B C) := by
  refine ⟨hB.skew.prod hC.skew, ?_⟩
  rintro ⟨x, z⟩ h
  refine Prod.ext (hB.symm x fun y => ?_) (hC.symm z fun y => ?_)
  · simpa using h (y, 0)
  · simpa using h (0, y)

/-- Admissibility is carried along by isometries. -/
theorem IsAdmissible.of_equiv {B : LinearMap.BilinForm k V} {C : LinearMap.BilinForm k W}
    (e : V ≃ₗ[k] W) (he : ∀ x y, C (e x) (e y) = B x y) (hB : IsAdmissible B) :
    IsAdmissible C := by
  refine ⟨fun x h => ?_, fun x h => ?_⟩
  · have := hB.skew (e.symm x) fun y => by rw [← he, ← he, e.apply_symm_apply]; exact h _
    simpa using this
  · have := hB.symm (e.symm x) fun y => by rw [← he, ← he, e.apply_symm_apply]; exact h _
    simpa using this

section Pi

variable {ι : Type*} [Fintype ι] {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]

/-- The orthogonal sum of a finite family of forms. -/
def piForm (B : ∀ i, LinearMap.BilinForm k (U i)) : LinearMap.BilinForm k (∀ i, U i) :=
  ∑ i, (B i).comp (LinearMap.proj i) (LinearMap.proj i)

/-- The value of the orthogonal sum. -/
@[simp] theorem piForm_apply (B : ∀ i, LinearMap.BilinForm k (U i)) (x y : ∀ i, U i) :
    piForm B x y = ∑ i, B i (x i) (y i) := by
  simp [piForm]

/-- A sum of admissible forms is admissible. -/
theorem IsAdmissible.pi {B : ∀ i, LinearMap.BilinForm k (U i)} (hB : ∀ i, IsAdmissible (B i)) :
    IsAdmissible (piForm B) := by
  classical
  have key : ∀ x i (y : U i), piForm B x (Pi.single i y) = B i (x i) y ∧
      piForm B (Pi.single i y) x = B i y (x i) := fun x i y => by
    constructor <;>
    · rw [piForm_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp
  refine ⟨fun x h => funext fun i => (hB i).skew _ fun y => ?_,
    fun x h => funext fun i => (hB i).symm _ fun y => ?_⟩
  all_goals
    have := h (Pi.single i y)
    rwa [(key x i y).1, (key x i y).2] at this

/-- A sum of metabolic forms is metabolic. -/
theorem HasMetaboliser.pi [∀ i, FiniteDimensional k (U i)]
    {B : ∀ i, LinearMap.BilinForm k (U i)} (hB : ∀ i, HasMetaboliser (B i)) :
    HasMetaboliser (piForm B) := by
  choose L hL hd using hB
  refine ⟨Submodule.pi Set.univ L, fun x hx y hy => ?_, ?_⟩
  · rw [piForm_apply]
    exact Finset.sum_eq_zero fun i _ => hL i _ (hx i trivial) _ (hy i trivial)
  · let e : Submodule.pi Set.univ L ≃ₗ[k] ∀ i, L i :=
      { toFun := fun x i => ⟨x.1 i, x.2 i trivial⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun x => ⟨fun i => x i, fun i _ => (x i).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [e.finrank_eq, finrank_pi_fintype, finrank_pi_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hd i

/-- Witt equivalent summands give Witt equivalent sums. -/
theorem Witt.pi {U' : ι → Type*} [∀ i, AddCommGroup (U' i)] [∀ i, Module k (U' i)]
    [∀ i, FiniteDimensional k (U i)] [∀ i, FiniteDimensional k (U' i)]
    {B : ∀ i, LinearMap.BilinForm k (U i)} {C : ∀ i, LinearMap.BilinForm k (U' i)}
    (h : ∀ i, Witt (B i) (C i)) : Witt (piForm B) (piForm C) := by
  let e : (∀ i, U i × U' i) ≃ₗ[k] (∀ i, U i) × ∀ i, U' i :=
    { toFun := fun x => (fun i => (x i).1, fun i => (x i).2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x i => (x.1 i, x.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine (HasMetaboliser.pi h).of_equiv e fun x y => ?_
  simp [e, Finset.sum_add_distrib, Finset.sum_neg_distrib]

end Pi

section Witt

variable [FiniteDimensional k V] [FiniteDimensional k W]

omit [FiniteDimensional k V] [FiniteDimensional k W] in
/-- The metabolisers of the negative form. -/
theorem HasMetaboliser.neg {B : LinearMap.BilinForm k V} (h : HasMetaboliser B) :
    HasMetaboliser (-B) := by
  obtain ⟨L, hL, hd⟩ := h
  exact ⟨L, fun x hx y hy => by simp [hL x hx y hy], hd⟩

omit [FiniteDimensional k W] in
/-- Isometric forms are Witt equivalent. -/
theorem Witt.of_equiv {B : LinearMap.BilinForm k V} {C : LinearMap.BilinForm k W}
    (e : V ≃ₗ[k] W) (he : ∀ x y, C (e x) (e y) = B x y) : Witt B C := by
  refine HasMetaboliser.of_equiv ((LinearEquiv.refl k V).prodCongr e) (fun x y => ?_)
    (Witt.refl B)
  simp [he]

/-- A form Witt equivalent to a metabolic one is metabolic. -/
theorem HasMetaboliser.of_witt {B : LinearMap.BilinForm k V} {C : LinearMap.BilinForm k W}
    (hB : IsSkewUnimodular B) (hC : IsSkewUnimodular C) (h : Witt B C) (h' : HasMetaboliser C) :
    HasMetaboliser B := by
  refine h'.neg.cancel hC.neg hB ?_
  refine HasMetaboliser.of_equiv (LinearEquiv.prodComm k V W) (fun x y => ?_) h
  simp [add_comm]

/-- Witt equivalence respects sums. -/
theorem Witt.prod {V' W' : Type*} [AddCommGroup V'] [Module k V'] [AddCommGroup W']
    [Module k W'] [FiniteDimensional k V'] [FiniteDimensional k W']
    {B : LinearMap.BilinForm k V} {C : LinearMap.BilinForm k W}
    {B' : LinearMap.BilinForm k V'} {C' : LinearMap.BilinForm k W'}
    (h : Witt B B') (h' : Witt C C') : Witt (prodForm B C) (prodForm B' C') := by
  refine (HasMetaboliser.prod h h').of_equiv (LinearEquiv.prodProdProdComm k V V' W W')
    fun x y => ?_
  simp only [LinearEquiv.prodProdProdComm_apply, prodForm_apply, LinearMap.neg_apply]
  ring

end Witt

variable [FiniteDimensional k V] {B : LinearMap.BilinForm k V}

/-- The symmetric part is the skew part composed with an automorphism, skew adjoint for both. -/
theorem exists_skewAdjoint (hB : IsAdmissible B) : ∃ s : V ≃ₗ[k] V,
    (∀ x y, B (s x) y - B y (s x) = B x y + B y x) ∧
    ∀ x y, B x (s y) - B (s y) x = -(B x y + B y x) := by
  let D := LinearMap.BilinForm.toDual (B - B.flip) hB.skew.nondegenerate
  let f : V →ₗ[k] V := D.symm.toLinearMap.comp (B + B.flip)
  have hf : ∀ x y, B (f x) y - B y (f x) = B x y + B y x := fun x y => by
    have := LinearMap.BilinForm.apply_toDual_symm_apply (hB := hB.skew.nondegenerate)
      ((B + B.flip) x) y
    simpa [f, D] using this
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    refine hB.symm x fun y => ?_
    rw [← hf, hx]
    simp
  refine ⟨LinearEquiv.ofInjectiveEndo f hinj, hf, fun x y => ?_⟩
  have := hf y x
  change B x (f y) - B (f y) x = _
  rw [← neg_sub, this, add_comm]

/-- The orthogonal of a subspace for the skew part. -/
def perp (B : LinearMap.BilinForm k V) (U : Submodule k V) : Submodule k V :=
  (B - B.flip).orthogonal U

omit [FiniteDimensional k V] in
/-- Membership in the orthogonal for the skew part. -/
theorem mem_perp {U : Submodule k V} {x : V} : x ∈ perp B U ↔ ∀ u ∈ U, B u x = B x u := by
  simp [perp, LinearMap.BilinForm.mem_orthogonal_iff, sub_eq_zero]

/-- The dimension of the orthogonal for the skew part. -/
theorem finrank_perp (hB : IsSkewUnimodular B) (U : Submodule k V) :
    finrank k (perp B U) + finrank k U = finrank k V := by
  have := LinearMap.BilinForm.finrank_orthogonal hB.nondegenerate U
  have := Submodule.finrank_le U
  rw [perp]
  omega

/-- The orthogonal of the orthogonal is the subspace. -/
theorem perp_perp (hB : IsSkewUnimodular B) (U : Submodule k V) : perp B (perp B U) = U := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq (fun u hu => mem_perp.2 fun x hx => ?_) ?_
  · exact (mem_perp.1 hx u hu).symm
  · have := finrank_perp hB U
    have := finrank_perp hB (perp B U)
    omega

section Invariant

variable {s : V ≃ₗ[k] V} (hs : ∀ x y, B (s x) y - B y (s x) = B x y + B y x)
  {U : Submodule k V} (hU : ∀ u ∈ U, s u ∈ U)

include hU in
/-- An automorphism maps a finite-dimensional invariant subspace onto itself. -/
theorem exists_of_mem_invariant {v : V} (hv : v ∈ U) : ∃ u ∈ U, s u = v := by
  obtain ⟨⟨u, hu⟩, h⟩ := (LinearMap.injective_iff_surjective
    (f := (s : V →ₗ[k] V).restrict hU)).1
      (fun a b h => Subtype.ext (s.injective (congrArg Subtype.val h))) ⟨v, hv⟩
  exact ⟨u, hu, congrArg Subtype.val h⟩

omit [FiniteDimensional k V] in
include hs hU in
/-- The symmetric part of the form pairs an invariant subspace to `0` with its orthogonal. -/
theorem symm_eq_zero {u x : V} (hu : u ∈ U) (hx : x ∈ perp B U) : B u x + B x u = 0 := by
  rw [← hs, mem_perp.1 hx _ (hU u hu), sub_self]

variable [NeZero (2 : k)]

omit [FiniteDimensional k V] in
include hs hU in
/-- The form pairs an invariant subspace to `0` with its orthogonal. -/
theorem eq_zero_of_mem_perp {u x : V} (hu : u ∈ U) (hx : x ∈ perp B U) :
    B u x = 0 ∧ B x u = 0 := by
  have h1 := mem_perp.1 hx u hu
  have h2 := symm_eq_zero hs hU hu hx
  rw [← h1, ← two_mul] at h2
  have := (mul_eq_zero.1 h2).resolve_left two_ne_zero
  exact ⟨this, h1 ▸ this⟩

omit [FiniteDimensional k V] in
include hs hU in
/-- The orthogonal of an invariant subspace is invariant. -/
theorem map_mem_perp {x : V} (hx : x ∈ perp B U) : s x ∈ perp B U :=
  mem_perp.2 fun u hu => by
    have := hs x u
    obtain ⟨h1, h2⟩ := eq_zero_of_mem_perp hs hU hu hx
    rw [h1, h2, add_zero, sub_eq_zero] at this
    exact this.symm

include hs hU in
/-- **Reduction.**  An invariant subspace with vanishing form reduces the form to an admissible
form on a smaller space of the same Witt class. -/
theorem exists_witt_reduction (hB : IsAdmissible B) (hU0 : ∀ u ∈ U, ∀ v ∈ U, B u v = 0) :
    ∃ X : Submodule k V, finrank k X + 2 * finrank k U = finrank k V ∧
      IsAdmissible (B.restrict X) ∧ Witt B (B.restrict X) := by
  have hle : U ≤ perp B U := fun u hu => mem_perp.2 fun v hv => by
    rw [hU0 v hv u hu, hU0 u hu v hv]
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
  set X := perp B U ⊓ C with hX
  have hdisj : U ⊓ X = ⊥ := by
    rw [eq_bot_iff, ← hC.inf_eq_bot]
    exact inf_le_inf_left U inf_le_right
  have hsup : U ⊔ X = perp B U := by
    rw [hX, inf_comm, ← sup_inf_assoc_of_le C hle, hC.sup_eq_top, top_inf_eq]
  have hdim : finrank k X + 2 * finrank k U = finrank k V := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq U X
    rw [hsup, hdisj, finrank_bot] at h1
    have h2 := finrank_perp hB.skew U
    omega
  -- splitting an element of the orthogonal
  have hsplit : ∀ z ∈ perp B U, ∀ x ∈ X,
      (∃ y ∈ X, B x z = B x y ∧ B z x = B y x) := by
    intro z hz x hx
    rw [← hsup] at hz
    obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 hz
    obtain ⟨h1, h2⟩ := eq_zero_of_mem_perp hs hU hu hx.1
    exact ⟨y, hy, by simp [h2], by simp [h1]⟩
  have hmemU : ∀ x ∈ X, x ∈ U → x = 0 := fun x hx hxU =>
    (Submodule.mem_bot k).1 (hdisj ▸ Submodule.mem_inf.2 ⟨hxU, hx⟩)
  refine ⟨X, hdim, ⟨fun x h => ?_, fun x h => ?_⟩, ?_⟩
  · refine Subtype.ext (hmemU x.1 x.2 ?_)
    rw [← perp_perp hB.skew U]
    refine mem_perp.2 fun z hz => ?_
    obtain ⟨y, hy, h1, h2⟩ := hsplit z hz x x.2
    rw [h1, h2]
    exact (h ⟨y, hy⟩).symm
  · have hsx : s x ∈ U := by
      rw [← perp_perp hB.skew U]
      refine mem_perp.2 fun z hz => ?_
      obtain ⟨y, hy, h1, h2⟩ := hsplit z hz x x.2
      have := hs x z
      rw [h1, h2, show B (x : V) y + B y x = 0 from h ⟨y, hy⟩, sub_eq_zero] at this
      exact this.symm
    obtain ⟨u, hu, h'⟩ := exists_of_mem_invariant hU hsx
    exact Subtype.ext (hmemU x.1 x.2 (s.injective h' ▸ hu))
  · let T : X × U →ₗ[k] V × X :=
      (X.subtype.coprod U.subtype).prod (LinearMap.fst k X U)
    refine ⟨LinearMap.range T, ?_, ?_⟩
    · rintro _ ⟨⟨x, u⟩, rfl⟩ _ ⟨⟨y, v⟩, rfl⟩
      obtain ⟨h1, -⟩ := eq_zero_of_mem_perp hs hU u.2 y.2.1
      obtain ⟨-, h2⟩ := eq_zero_of_mem_perp hs hU v.2 x.2.1
      simp [T, h1, h2, hU0 _ u.2 _ v.2]
    · rw [LinearMap.finrank_range_of_inj, Module.finrank_prod, Module.finrank_prod]
      · omega
      · intro a b h
        have h1 : a.1 = b.1 := congrArg Prod.snd h
        have h2 : (a.1 : V) + a.2 = b.1 + b.2 := congrArg Prod.fst h
        rw [h1, add_right_inj] at h2
        exact Prod.ext h1 (Subtype.ext h2)

include hs hU in
/-- **Splitting.**  An invariant subspace meeting its orthogonal in `0` splits off. -/
theorem exists_splitting (hB : IsAdmissible B) (hdisj : U ⊓ perp B U = ⊥) :
    IsAdmissible (B.restrict U) ∧ IsAdmissible (B.restrict (perp B U)) ∧
      finrank k (perp B U) + finrank k U = finrank k V ∧
      Witt B (prodForm (B.restrict U) (B.restrict (perp B U))) := by
  have hdim := finrank_perp hB.skew U
  have hc : IsCompl U (perp B U) := by
    refine IsCompl.of_eq hdisj (Submodule.eq_top_of_finrank_eq ?_)
    have := Submodule.finrank_sup_add_finrank_inf_eq U (perp B U)
    rw [hdisj, finrank_bot] at this
    omega
  let e := Submodule.prodEquivOfIsCompl U (perp B U) hc
  have he : ∀ x y, B (e x) (e y) = prodForm (B.restrict U) (B.restrict (perp B U)) x y := by
    intro x y
    obtain ⟨h1, -⟩ := eq_zero_of_mem_perp hs hU x.1.2 y.2.2
    obtain ⟨-, h2⟩ := eq_zero_of_mem_perp hs hU y.1.2 x.2.2
    simp [e, h1, h2]
  have hp : IsAdmissible (prodForm (B.restrict U) (B.restrict (perp B U))) :=
    hB.of_equiv e.symm fun x y => by rw [← he, e.apply_symm_apply, e.apply_symm_apply]
  refine ⟨⟨fun x h => ?_, fun x h => ?_⟩, ⟨fun x h => ?_, fun x h => ?_⟩, hdim,
    Witt.symm (Witt.of_equiv e he)⟩
  · exact congrArg Prod.fst (hp.skew (x, 0) fun y => by simpa using h y.1)
  · exact congrArg Prod.fst (hp.symm (x, 0) fun y => by simpa using h y.1)
  · exact congrArg Prod.snd (hp.skew (0, x) fun y => by simpa using h y.2)
  · exact congrArg Prod.snd (hp.symm (0, x) fun y => by simpa using h y.2)

end Invariant

end AlgConc
