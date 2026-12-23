/-
Tests of outer tensor products and direct sums of representations.
-/
import Canon.Hopf.Irreducible
import Canon.Hopf.OuterTensorRep
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.Unicity.DimBound
import Canon.Morita.ExternalTensor
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Tactic.NormNum

/-!
# Tests of outer tensor products and direct sums of representations

The standard constructions are examples, any two examples are isomorphic, and representations of
`ℚ[X]` by scalars give examples and non-examples.

* Direct sums: the internal decompositions `U = V + W`, `V ∩ W = 0` into invariant subspaces are
  exactly the direct sums; Maschke's theorem gives such sums for finite groups; the unipotent
  plane of the cyclic group of order `p` over `ZMod p` is no direct sum of two lines; dimensions
  and characters add.
* Outer tensor products: for groups they are the usual products of representations of `G × H`;
  dimensions and characters multiply; over an algebraically closed field the product of two
  irreducible representations is irreducible.
-/

namespace Hopf.OuterTensorRepSanity

open scoped TensorProduct DirectSum
open Polynomial

variable {R A B V W M M' : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B]
  [Algebra R B] [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] [AddCommMonoid M]
  [Module R M] [AddCommMonoid M'] [Module R M']

/-- The action `a ⊗ b ↦ ρ a ⊗ σ b` on `V ⊗ W` is an outer tensor product. -/
theorem outer_extTensorRep (ρ : A →ₐ[R] Module.End R V) (σ : B →ₐ[R] Module.End R W) :
    IsOuterTensorProduct ρ σ (extTensorRep ρ σ) :=
  ⟨.refl R _, fun _ _ => rfl⟩

/-- The left action on an external tensor product of bimodules is an outer tensor product. -/
theorem outer_extTensor {k A B A' B' X X' : Type} [CommRing k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] [Ring A'] [Algebra k A'] [Ring B'] [Algebra k B'] [AddCommGroup X]
    [Module k X] [AddCommGroup X'] [Module k X'] (s : Morita.Bimodule k A B X)
    (s' : Morita.Bimodule k A' B' X') :
    IsOuterTensorProduct s.lsmul s'.lsmul (s.extTensor s').lsmul :=
  ⟨.refl k _, fun _ _ => rfl⟩

/-- Any two outer tensor products of the same representations are isomorphic. -/
theorem outer_unique {ρ : A →ₐ[R] Module.End R V} {σ : B →ₐ[R] Module.End R W}
    {π : A ⊗[R] B →ₐ[R] Module.End R M} {π' : A ⊗[R] B →ₐ[R] Module.End R M'}
    (h : IsOuterTensorProduct ρ σ π) (h' : IsOuterTensorProduct ρ σ π') :
    ∃ φ : M ≃ₗ[R] M', IsRepHom π π' φ.toLinearMap := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨e.symm.trans e', fun t => ?_⟩
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  | add x y hx hy => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  | tmul a b =>
    refine LinearMap.ext fun m => ?_
    obtain ⟨v, rfl⟩ := e.surjective m
    have h1 : π (a ⊗ₜ b) (e v) = e (TensorProduct.map (ρ a) (σ b) v) :=
      (LinearMap.congr_fun (he a b) v).symm
    have h2 : π' (a ⊗ₜ b) (e' v) = e' (TensorProduct.map (ρ a) (σ b) v) :=
      (LinearMap.congr_fun (he' a b) v).symm
    simp [h1, h2]

variable {ι : Type*} {U : ι → Type*} [∀ i, AddCommMonoid (U i)] [∀ i, Module R (U i)]

/-- The componentwise action on `⨁ i, U i` is a direct sum, for any family. -/
theorem directSum_lmap (ρ : ∀ i, A →ₐ[R] Module.End R (U i))
    (π : A →ₐ[R] Module.End R (⨁ i, U i)) (h : ∀ a, π a = DirectSum.lmap fun i => ρ i a) :
    IsDirectSumRep π ρ :=
  ⟨.refl R _, fun a x i => by simp [h a]⟩

/-- Any two direct sums of the same family are isomorphic. -/
theorem directSum_unique {π : A →ₐ[R] Module.End R M} {π' : A →ₐ[R] Module.End R M'}
    {ρ : ∀ i, A →ₐ[R] Module.End R (U i)} (h : IsDirectSumRep π ρ) (h' : IsDirectSumRep π' ρ) :
    ∃ φ : M ≃ₗ[R] M', IsRepHom π π' φ.toLinearMap := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨e.trans e'.symm, fun a => LinearMap.ext fun x => e'.injective (DFinsupp.ext fun i => ?_)⟩
  simp [he, he']

/-- With two summands it is the direct sum of two representations. -/
theorem directSum_prodRep (ρ : Bool → (A →ₐ[R] Module.End R V)) :
    IsDirectSumRep (prodRep (ρ false) (ρ true)) ρ := by
  let f : (V × V) ≃ₗ[R] (Bool → V) :=
    { toFun := fun x b => cond b x.2 x.1
      invFun := fun g => (g false, g true)
      map_add' := fun _ _ => funext fun b => by cases b <;> rfl
      map_smul' := fun _ _ => funext fun b => by cases b <;> rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => funext fun b => by cases b <;> rfl }
  let e : (V × V) ≃ₗ[R] ⨁ _ : Bool, V :=
    f.trans (DirectSum.linearEquivFunOnFintype R Bool _).symm
  refine ⟨e, fun a x i => ?_⟩
  cases i <;> rfl

/-- In an outer tensor product of `X ↦ 2` and `X ↦ 3`, `1 ⊗ X` is multiplication by `3`. -/
theorem outer_right_factor :
    ∀ π : ℚ[X] ⊗[ℚ] ℚ[X] →ₐ[ℚ] Module.End ℚ ℚ,
      IsOuterTensorProduct ((Algebra.lsmul ℚ ℚ ℚ).comp (aeval (2 : ℚ)))
        ((Algebra.lsmul ℚ ℚ ℚ).comp (aeval (3 : ℚ))) π → π (1 ⊗ₜ X) 1 = 3 := by
  rintro π ⟨e, he⟩
  obtain ⟨v, hv⟩ := e.surjective 1
  have h1 := LinearMap.congr_fun (he 1 X) v
  have h2 : TensorProduct.map (((Algebra.lsmul ℚ ℚ ℚ).comp (aeval (2 : ℚ))) 1)
      (((Algebra.lsmul ℚ ℚ ℚ).comp (aeval (3 : ℚ))) X) = (3 : ℚ) • LinearMap.id :=
    TensorProduct.ext' fun x y => by simp [← TensorProduct.tmul_smul]
  rw [h2] at h1
  simpa [hv] using h1.symm

/-- Non-example: the outer tensor product of two representations on lines is not on a plane. -/
theorem outer_not_plane :
    ∀ π : ℚ[X] ⊗[ℚ] ℚ[X] →ₐ[ℚ] Module.End ℚ (ℚ × ℚ),
      ¬ IsOuterTensorProduct ((Algebra.lsmul ℚ ℚ ℚ).comp (aeval (2 : ℚ)))
        ((Algebra.lsmul ℚ ℚ ℚ).comp (aeval (3 : ℚ))) π := fun _ ⟨e, _⟩ => by
  simpa using e.finrank_eq

/-- Non-example: the scalar `2` on a plane is not the sum of the scalars `2` and `3`. -/
theorem directSum_not_scalar :
    ¬ IsDirectSumRep ((Algebra.lsmul ℚ ℚ (ℚ × ℚ)).comp (aeval (2 : ℚ)))
      fun i : Fin 2 => (Algebra.lsmul ℚ ℚ ℚ).comp (aeval ((i.val : ℚ) + 2)) := by
  rintro ⟨e, he⟩
  obtain ⟨x, hx⟩ := e.surjective (DirectSum.lof ℚ (Fin 2) (fun _ => ℚ) 1 1)
  have h := he X x 1
  simp [hx, DirectSum.lof_apply, DirectSum.smul_apply] at h

/-- Non-example: a line is not the sum of two lines. -/
theorem directSum_not_line :
    ¬ IsDirectSumRep ((Algebra.lsmul ℚ ℚ ℚ).comp (aeval (2 : ℚ)))
      fun _ : Fin 2 => (Algebra.lsmul ℚ ℚ ℚ).comp (aeval (2 : ℚ)) := fun ⟨e, _⟩ => by
  simpa using e.finrank_eq


/-! ## Direct sums and internal decompositions -/

section Internal

variable {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddCommMonoid M]
  [Module R M] {ι : Type*} [DecidableEq ι] {U : ι → Type*} [∀ i, AddCommMonoid (U i)]
  [∀ i, Module R (U i)]

/-- The external notion is the internal one: a representation is the direct sum of the `ρ i`
exactly when there are injective intertwiners from them whose images decompose the space. -/
theorem directSum_iff_isInternal {π : A →ₐ[R] Module.End R M}
    {ρ : ∀ i, A →ₐ[R] Module.End R (U i)} :
    IsDirectSumRep π ρ ↔ ∃ f : ∀ i, U i →ₗ[R] M, (∀ i, IsRepHom (ρ i) π (f i)) ∧
      (∀ i, Function.Injective (f i)) ∧
      DirectSum.IsInternal fun i => LinearMap.range (f i) := by
  have key : ∀ f : ∀ i, U i →ₗ[R] M,
      DirectSum.toModule R ι M f =
        DirectSum.coeLinearMap (fun i => LinearMap.range (f i)) ∘ₗ
          DirectSum.lmap (fun i => (f i).rangeRestrict) := fun f => by
    refine DirectSum.linearMap_ext R fun i => LinearMap.ext fun x => ?_
    simp
  constructor
  · rintro ⟨e, he⟩
    have hf : ∀ i, Function.Injective (e.symm.toLinearMap ∘ₗ DirectSum.lof R ι U i) := fun i =>
      e.symm.injective.comp (DirectSum.of_injective (β := U) i)
    refine ⟨fun i => e.symm.toLinearMap ∘ₗ DirectSum.lof R ι U i,
      fun i a => LinearMap.ext fun u => e.injective (DFinsupp.ext fun j => ?_), hf, ?_⟩
    · rcases eq_or_ne i j with rfl | hne
      · simp [he, DirectSum.lof_eq_of]
      · simp [he, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hne.symm]
    · have hD : DirectSum.toModule R ι M (fun i => e.symm.toLinearMap ∘ₗ DirectSum.lof R ι U i) =
          e.symm.toLinearMap := DirectSum.linearMap_ext R fun i => LinearMap.ext fun x => by simp
      have hb := e.symm.bijective
      rw [← LinearEquiv.coe_coe, ← hD, key, LinearMap.coe_comp] at hb
      refine (Function.Bijective.of_comp_iff _ ?_).1 hb
      exact ⟨(DirectSum.lmap_injective _).2 fun i x y h => hf i (congrArg Subtype.val h),
        (DirectSum.lmap_surjective _).2 fun i => LinearMap.surjective_rangeRestrict _⟩
  · rintro ⟨f, hhom, hinj, hint⟩
    have hb : Function.Bijective (DirectSum.toModule R ι M f) := by
      rw [key, LinearMap.coe_comp]
      exact (Function.Bijective.comp hint
        ⟨(DirectSum.lmap_injective _).2 fun i x y h => hinj i (congrArg Subtype.val h),
          (DirectSum.lmap_surjective _).2 fun i => LinearMap.surjective_rangeRestrict _⟩)
    let D := LinearEquiv.ofBijective _ hb
    refine ⟨D.symm, fun a x i => ?_⟩
    obtain ⟨y, rfl⟩ := D.surjective x
    have h : DirectSum.toModule R ι M f ∘ₗ DirectSum.lmap (fun i => ρ i a) =
        π a ∘ₗ DirectSum.toModule R ι M f := DirectSum.linearMap_ext R fun j =>
      LinearMap.ext fun u => by simpa using LinearMap.congr_fun (hhom j a) u
    have h' : π a (D y) = D (DirectSum.lmap (fun i => ρ i a) y) := (LinearMap.congr_fun h y).symm
    simp [h']

omit [DecidableEq ι] in
/-- The direct sum of an empty family is the zero representation. -/
theorem directSum_empty [IsEmpty ι] {π : A →ₐ[R] Module.End R M}
    {ρ : ∀ i, A →ₐ[R] Module.End R (U i)} :
    IsDirectSumRep π ρ ↔ Subsingleton M := by
  constructor
  · rintro ⟨e, -⟩
    exact ⟨fun x y => e.injective (DFinsupp.ext fun i => isEmptyElim i)⟩
  · intro _
    exact ⟨{ (0 : M →ₗ[R] ⨁ i, U i) with
      invFun := 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => DFinsupp.ext fun i => isEmptyElim i }, fun _ _ i => isEmptyElim i⟩

end Internal

section TwoSummands

variable {R A M V : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [AddCommGroup V] [Module R V]

/-- With two summands: `U = V + W` and `V ∩ W = 0` for invariant subspaces isomorphic to the
given representations. -/
theorem directSum_iff_sup_inf (π : A →ₐ[R] Module.End R M) (ρ : Bool → A →ₐ[R] Module.End R V) :
    IsDirectSumRep π ρ ↔ ∃ f g : V →ₗ[R] M, IsRepHom (ρ false) π f ∧ IsRepHom (ρ true) π g ∧
      Function.Injective f ∧ Function.Injective g ∧
      LinearMap.range f ⊔ LinearMap.range g = ⊤ ∧ LinearMap.range f ⊓ LinearMap.range g = ⊥ := by
  rw [directSum_iff_isInternal]
  have huniv : (Set.univ : Set Bool) = {false, true} := by ext b; cases b <;> simp
  constructor
  · rintro ⟨f, hhom, hinj, hint⟩
    rw [DirectSum.isInternal_submodule_iff_isCompl _ Bool.false_ne_true huniv] at hint
    exact ⟨f false, f true, hhom _, hhom _, hinj _, hinj _, hint.sup_eq_top, hint.inf_eq_bot⟩
  · rintro ⟨f, g, hf, hg, hfi, hgi, hsup, hinf⟩
    refine ⟨fun b => cond b g f, fun b => by cases b <;> assumption,
      fun b => by cases b <;> assumption, ?_⟩
    rw [DirectSum.isInternal_submodule_iff_isCompl _ Bool.false_ne_true huniv]
    exact .of_eq hinf hsup

/-- The representation on an invariant submodule. -/
def restrictRep (π : A →ₐ[R] Module.End R M) (P : Submodule R M)
    (hP : ∀ a, ∀ w ∈ P, π a w ∈ P) : A →ₐ[R] Module.End R P :=
  AlgHom.ofLinearMap
    { toFun := fun a => (π a).restrict (hP a)
      map_add' := fun a b => LinearMap.ext fun w => Subtype.ext (by simp)
      map_smul' := fun c a => LinearMap.ext fun w => Subtype.ext (by simp) }
    (LinearMap.ext fun w => Subtype.ext (by simp))
    (fun a b => LinearMap.ext fun w => Subtype.ext (by simp))

/-- Invariant subspaces that decompose the space make it the direct sum of their
representations. -/
theorem directSum_restrict {ι : Type*} [DecidableEq ι] (π : A →ₐ[R] Module.End R M)
    (P : ι → Submodule R M) (hP : ∀ i a, ∀ w ∈ P i, π a w ∈ P i) (h : DirectSum.IsInternal P) :
    IsDirectSumRep π fun i => restrictRep π (P i) (hP i) :=
  directSum_iff_isInternal.2 ⟨fun i => (P i).subtype, fun _ _ => LinearMap.ext fun _ => rfl,
    fun i => (P i).subtype_injective, by simpa only [Submodule.range_subtype] using h⟩

end TwoSummands

section Groups

/-- **Maschke**: for a finite group of invertible order an invariant subspace has an invariant
complement, and the representation is the direct sum of the two. -/
theorem directSum_maschke {k G M : Type*} [Field k] [Group G] [Finite G]
    [NeZero (Nat.card G : k)] [AddCommGroup M] [Module k M]
    (π : MonoidAlgebra k G →ₐ[k] Module.End k M) (W : Submodule k M)
    (hW : ∀ a, ∀ w ∈ W, π a w ∈ W) :
    ∃ P : Bool → Submodule k M, P true = W ∧ ∃ hP : ∀ b a, ∀ w ∈ P b, π a w ∈ P b,
      IsDirectSumRep π fun b => restrictRep π (P b) (hP b) := by
  let _ : Module (MonoidAlgebra k G) M := Module.compHom M π.toRingHom
  let W' : Submodule (MonoidAlgebra k G) M := { W.toAddSubmonoid with smul_mem' := hW }
  obtain ⟨q, hq⟩ := MonoidAlgebra.Submodule.exists_isCompl W'
  let q' : Submodule k M :=
    { q.toAddSubmonoid with
      smul_mem' := fun c x hx => by
        have h : π (c • 1) x ∈ q := q.smul_mem (c • (1 : MonoidAlgebra k G)) hx
        simpa using h }
  refine ⟨fun b => cond b W q', rfl, fun b => ?_, directSum_restrict π _ _ ?_⟩
  · cases b
    · exact fun a w hw => q.smul_mem a hw
    · exact hW
  · rw [DirectSum.isInternal_submodule_iff_isCompl _ Bool.false_ne_true
      (by ext b; cases b <;> simp)]
    refine .of_eq (eq_bot_iff.2 fun x hx => ?_) (eq_top_iff.2 fun x _ => ?_)
    · exact (Submodule.mem_bot (MonoidAlgebra k G)).1 (hq.disjoint.le_bot ⟨hx.2, hx.1⟩)
    · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hq.sup_eq_top ▸ Submodule.mem_top
        (R := MonoidAlgebra k G) (x := x))
      exact Submodule.mem_sup.2 ⟨b, hb, a, ha, add_comm b a⟩

/-- Webb's reflection: the non-trivial element of the group of order `2` is `diag (1, -1)`. -/
noncomputable def reflectionPlane :
    MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₐ[ℚ] Module.End ℚ (ℚ × ℚ) :=
  MonoidAlgebra.lift _ _ _
    { toFun := fun g => LinearMap.prodMap LinearMap.id
        ((-1 : ℚ) ^ (Multiplicative.toAdd g).val • LinearMap.id)
      map_one' := LinearMap.ext fun x => by simp
      map_mul' := fun g h => LinearMap.ext fun x => by
        apply Prod.ext
        · simp [Module.End.mul_apply]
        · simp only [Module.End.mul_apply, LinearMap.prodMap_apply, LinearMap.smul_apply,
            LinearMap.id_apply, toAdd_mul, smul_smul, ← pow_add, ZMod.val_add]
          rw [← neg_one_pow_eq_pow_mod_two] }

/-- Example: the reflection plane is the direct sum of the trivial line and the sign line. -/
theorem directSum_reflection :
    IsDirectSumRep reflectionPlane fun b : Bool =>
      (MonoidAlgebra.lift ℚ (Module.End ℚ ℚ) (Multiplicative (ZMod 2))
        { toFun := fun g => (cond b (-1 : ℚ) 1) ^ (Multiplicative.toAdd g).val • LinearMap.id
          map_one' := LinearMap.ext fun x => by simp
          map_mul' := fun g h => LinearMap.ext fun x => by
            cases b
            · simp
            · simp only [cond_true, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply,
                toAdd_mul, smul_smul, ← pow_add, ZMod.val_add]
              rw [← neg_one_pow_eq_pow_mod_two] }) := by
  refine (directSum_iff_sup_inf _ _).2 ⟨LinearMap.inl ℚ ℚ ℚ, LinearMap.inr ℚ ℚ ℚ, fun a => ?_,
    fun a => ?_, LinearMap.inl_injective, LinearMap.inr_injective, LinearMap.sup_range_inl_inr,
    disjoint_iff.1 LinearMap.disjoint_inl_inr⟩
  all_goals
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]
    | single g c => exact LinearMap.ext fun x => by simp [reflectionPlane]

variable (p : ℕ) [Fact p.Prime]

/-- Webb's unipotent plane: the generator of the cyclic group of order `p` sends `(x, y)` to
`(x, x + y)` over `ZMod p`. -/
noncomputable def unipotentPlane :
    MonoidAlgebra (ZMod p) (Multiplicative (ZMod p)) →ₐ[ZMod p]
      Module.End (ZMod p) (ZMod p × ZMod p) :=
  MonoidAlgebra.lift _ _ _
    { toFun := fun r => (LinearMap.fst _ _ _).prod
        (Multiplicative.toAdd r • LinearMap.fst _ _ _ + LinearMap.snd _ _ _)
      map_one' := LinearMap.ext fun x => by simp
      map_mul' := fun r s => LinearMap.ext fun x => by
        apply Prod.ext <;> simp [Module.End.mul_apply, add_mul, add_assoc] }

/-- The second axis of the unipotent plane is a trivial subrepresentation. -/
theorem unipotentPlane_line (g : Multiplicative (ZMod p)) (y : ZMod p) :
    unipotentPlane p (MonoidAlgebra.of _ _ g) (0, y) = (0, y) := by
  simp [unipotentPlane]

/-- Non-example: the unipotent plane is not the direct sum of any two lines, so its trivial
subrepresentation is no direct summand. -/
theorem directSum_not_unipotent
    (ρ : Bool → MonoidAlgebra (ZMod p) (Multiplicative (ZMod p)) →ₐ[ZMod p]
      Module.End (ZMod p) (ZMod p)) :
    ¬ IsDirectSumRep (unipotentPlane p) ρ := by
  rw [directSum_iff_sup_inf]
  rintro ⟨f, g, hf, hg, -, -, hsup, -⟩
  have key : ∀ (b : Bool) (h : ZMod p →ₗ[ZMod p] ZMod p × ZMod p),
      IsRepHom (ρ b) (unipotentPlane p) h →
        LinearMap.range h ≤ LinearMap.ker (LinearMap.fst (ZMod p) (ZMod p) (ZMod p)) := by
    rintro b h hh - ⟨x, rfl⟩
    set γ := MonoidAlgebra.of (ZMod p) _ (Multiplicative.ofAdd (1 : ZMod p)) with hγ
    have h1 := LinearMap.congr_fun (hh γ) 1
    have hc : ρ b γ 1 = ρ b γ 1 • (1 : ZMod p) := by simp
    simp only [LinearMap.comp_apply] at h1
    rw [hc, map_smul] at h1
    generalize ρ b γ 1 = c at h1
    have h2 := congrArg Prod.fst h1
    have h3 := congrArg Prod.snd h1
    simp [unipotentPlane, hγ] at h2 h3
    have h0 : (h 1).1 = 0 := by
      rcases eq_or_ne (h 1).1 0 with h0 | h0
      · exact h0
      · have hc1 := mul_right_cancel₀ h0 (h2.trans (one_mul _).symm)
        rw [hc1, one_mul] at h3
        exact left_eq_add.1 (h3.trans (add_comm _ _))
    have hx : h x = x • h 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    simp [hx, h0]
  have htop := (hsup.ge.trans (sup_le (key false f hf) (key true g hg)))
    (Submodule.mem_top (x := ((1 : ZMod p), (0 : ZMod p))))
  simp at htop

end Groups

section Values

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {ι : Type*} [Fintype ι]
  {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
  [∀ i, FiniteDimensional k (U i)] {M : Type*} [AddCommGroup M] [Module k M]

/-- Dimensions add over a direct sum. -/
theorem directSum_finrank {π : A →ₐ[k] Module.End k M} {ρ : ∀ i, A →ₐ[k] Module.End k (U i)}
    (h : IsDirectSumRep π ρ) : Module.finrank k M = ∑ i, Module.finrank k (U i) := by
  obtain ⟨e, -⟩ := h
  rw [e.finrank_eq, Module.finrank_directSum]

/-- Characters add over a direct sum. -/
theorem directSum_trace [DecidableEq ι] {π : A →ₐ[k] Module.End k M}
    {ρ : ∀ i, A →ₐ[k] Module.End k (U i)} (h : IsDirectSumRep π ρ) (a : A) :
    LinearMap.trace k M (π a) = ∑ i, LinearMap.trace k (U i) (ρ i a) := by
  obtain ⟨f, hhom, hinj, hint⟩ := directSum_iff_isInternal.1 h
  have hm : ∀ i, Set.MapsTo (π a) (LinearMap.range (f i)) (LinearMap.range (f i)) := by
    rintro i - ⟨u, rfl⟩
    exact ⟨ρ i a u, LinearMap.congr_fun (hhom i a) u⟩
  rw [LinearMap.trace_eq_sum_trace_restrict hint hm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← LinearMap.trace_conj' (ρ i a) (LinearEquiv.ofInjective (f i) (hinj i))]
  congr 1
  refine LinearMap.ext fun x => ?_
  obtain ⟨u, rfl⟩ := (LinearEquiv.ofInjective (f i) (hinj i)).surjective x
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact Subtype.ext (LinearMap.congr_fun (hhom i a) u).symm

end Values

/-! ## Outer tensor products -/

section GroupProduct

variable {k G H V W M : Type*} [CommRing k] [Monoid G] [Monoid H] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup M] [Module k M]

/-- `k[G] ⊗ k[H] ≅ k[G × H]` as algebras. -/
noncomputable def groupProdEquiv :
    MonoidAlgebra k G ⊗[k] MonoidAlgebra k H ≃ₐ[k] MonoidAlgebra k (G × H) :=
  AlgEquiv.ofLinearEquiv (MonoidAlgebra.tensorEquiv k)
    (by simp [MonoidAlgebra.one_def, Algebra.TensorProduct.one_def]; rfl)
    fun x y => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp [add_mul, ha, hb]
      | tmul a b =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add c d hc hd => simp [mul_add, hc, hd]
        | tmul c d =>
          induction a using MonoidAlgebra.induction_linear with
          | zero => simp
          | add a₁ a₂ h₁ h₂ =>
            rw [TensorProduct.add_tmul, add_mul, map_add, h₁, h₂, map_add, add_mul]
          | single g r =>
            induction b using MonoidAlgebra.induction_linear with
            | zero => simp
            | add b₁ b₂ h₁ h₂ =>
              rw [TensorProduct.tmul_add, add_mul, map_add, h₁, h₂, map_add, add_mul]
            | single h s =>
              induction c using MonoidAlgebra.induction_linear with
              | zero => simp
              | add c₁ c₂ h₁ h₂ =>
                rw [TensorProduct.add_tmul, mul_add, map_add, h₁, h₂, map_add, mul_add]
              | single g' r' =>
                induction d using MonoidAlgebra.induction_linear with
                | zero => simp
                | add d₁ d₂ h₁ h₂ =>
                  rw [TensorProduct.tmul_add, mul_add, map_add, h₁, h₂, map_add, mul_add]
                | single h' s' => simp [mul_mul_mul_comm]

/-- For groups: `k[G] ⊗ k[H] ≅ k[G × H]`, and a representation of `G × H` is the outer product
of `r` and `s` exactly when it is, up to isomorphism, `(g, h) ↦ r g ⊗ s h` on `V ⊗ W`. -/
theorem outer_group_iff (r : Representation k G V) (s : Representation k H W)
    (t : Representation k (G × H) M) :
    IsOuterTensorProduct r.asAlgebraHom s.asAlgebraHom
        (t.asAlgebraHom.comp groupProdEquiv.toAlgHom) ↔
      ∃ e : V ⊗[k] W ≃ₗ[k] M, ∀ g h v w, t (g, h) (e (v ⊗ₜ w)) = e (r g v ⊗ₜ s h w) := by
  refine exists_congr fun e => ⟨fun he g h v w => ?_, fun he a b => ?_⟩
  · have := LinearMap.congr_fun (he (.single g 1) (.single h 1)) (v ⊗ₜ w)
    simpa [groupProdEquiv] using this.symm
  · induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a₁ a₂ h₁ h₂ =>
      simp only [map_add, TensorProduct.map_add_left, TensorProduct.add_tmul, LinearMap.comp_add,
        LinearMap.add_comp, h₁, h₂]
    | single g c =>
      induction b using MonoidAlgebra.induction_linear with
      | zero => simp
      | add b₁ b₂ h₁ h₂ =>
        simp only [map_add, TensorProduct.map_add_right, TensorProduct.tmul_add,
          LinearMap.comp_add, LinearMap.add_comp, h₁, h₂]
      | single h d =>
        refine TensorProduct.ext' fun v w => ?_
        simp [groupProdEquiv, he, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul,
          mul_comm c d]
        rw [← TensorProduct.smul_tmul', map_smul]

end GroupProduct

section OuterValues

variable {k A B V W M : Type*} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup M] [Module k M]
  [FiniteDimensional k V] [FiniteDimensional k W]
  {ρ : A →ₐ[k] Module.End k V} {σ : B →ₐ[k] Module.End k W}
  {π : A ⊗[k] B →ₐ[k] Module.End k M}

omit [FiniteDimensional k V] [FiniteDimensional k W] in
/-- Dimensions multiply in an outer product. -/
theorem outer_finrank (h : IsOuterTensorProduct ρ σ π) :
    Module.finrank k M = Module.finrank k V * Module.finrank k W := by
  obtain ⟨e, -⟩ := h
  rw [← e.finrank_eq, Module.finrank_tensorProduct]

/-- Characters multiply in an outer product. -/
theorem outer_trace (h : IsOuterTensorProduct ρ σ π) (a : A) (b : B) :
    LinearMap.trace k M (π (a ⊗ₜ b)) =
      LinearMap.trace k V (ρ a) * LinearMap.trace k W (σ b) := by
  obtain ⟨e, he⟩ := h
  have hc : π (a ⊗ₜ b) = e.conj (TensorProduct.map (ρ a) (σ b)) := by
    rw [LinearEquiv.conj_apply, he a b, LinearMap.comp_assoc, LinearEquiv.comp_symm,
      LinearMap.comp_id]
  rw [hc, LinearMap.trace_conj', LinearMap.trace_tensorProduct']

/-- An irreducible finite-dimensional representation over an algebraically closed field is onto
all endomorphisms. -/
theorem surjective_of_irreducible [IsAlgClosed k] (h : IsIrreducibleRep ρ) :
    Function.Surjective ρ := by
  let _ : Module A V := Module.compHom V ρ.toRingHom
  have : IsScalarTower k A V := ⟨fun c a v => by
    show ρ (c • a) v = c • ρ a v
    simp⟩
  have := h.1
  have : IsSimpleModule A V := by
    rw [isSimpleModule_iff]
    exact ⟨fun W => (h.2 (W.restrictScalars k) fun a w hw => W.smul_mem a hw).imp
      (fun h => (Submodule.restrictScalars_eq_bot_iff k A V).1 h)
      (fun h => (Submodule.restrictScalars_eq_top_iff k A V).1 h)⟩
  intro g
  obtain ⟨a, ha⟩ := Unicity.exists_smul_eq_of_isSimpleModule (R := A) k g
  exact ⟨a, LinearMap.ext fun v => (ha v).symm⟩

/-- Over an algebraically closed field an outer product of irreducible representations is
irreducible. -/
theorem outer_irreducible [IsAlgClosed k] (hρ : IsIrreducibleRep ρ) (hσ : IsIrreducibleRep σ)
    (h : IsOuterTensorProduct ρ σ π) : IsIrreducibleRep π := by
  obtain ⟨e, he⟩ := h
  have := hρ.1
  have := hσ.1
  have hsurj : ∀ f : Module.End k (V ⊗[k] W),
      ∃ t, e.toLinearMap ∘ₗ f = π t ∘ₗ e.toLinearMap := by
    intro f
    obtain ⟨z, rfl⟩ := (homTensorHomEquiv k V W V W).surjective f
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨s, hs⟩ := hx
      obtain ⟨t, ht⟩ := hy
      exact ⟨s + t, by rw [map_add, LinearMap.comp_add, hs, ht, map_add, LinearMap.add_comp]⟩
    | tmul f g =>
      obtain ⟨a, rfl⟩ := surjective_of_irreducible hρ f
      obtain ⟨b, rfl⟩ := surjective_of_irreducible hσ g
      exact ⟨a ⊗ₜ b, by simpa [homTensorHomEquiv_apply] using he a b⟩
  have : Nontrivial (V ⊗[k] W) := Module.nontrivial_of_finrank_pos (R := k) (by
    rw [Module.finrank_tensorProduct]
    exact Nat.mul_pos Module.finrank_pos Module.finrank_pos)
  refine ⟨e.injective.nontrivial, fun P hP => or_iff_not_imp_left.2 fun hne => ?_⟩
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine Submodule.eq_top_iff'.2 fun x => ?_
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hm0
  obtain ⟨t, ht⟩ := hsurj (e.symm.conj (φ.smulRight x))
  have h' := LinearMap.congr_fun ht (e.symm m)
  simp [LinearEquiv.conj_apply, hφ] at h'
  exact h' ▸ hP t m hm

end OuterValues

end Hopf.OuterTensorRepSanity
