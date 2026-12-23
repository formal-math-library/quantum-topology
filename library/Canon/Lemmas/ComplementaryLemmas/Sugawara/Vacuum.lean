import Canon.Lemmas.ComplementaryLemmas.Sugawara.Smooth
import Canon.Lemmas.Lie.HighestWeightCharacter.InducedModule

/-!
# The vacuum vector is not zero

The affine algebra of any level is the direct sum of the loops with a pole and no constant term and
of `𝔤[[t]] ⊕ k · 1`.  So the representation induced from the character `1 ↦ 1` of the second summand
is not zero, and neither is the vacuum vector.

## Main definitions

* `ComplementaryLemmas.Sugawara.liftEnveloping`: a representation of the affine algebra on which `1` acts
  by the identity, as a representation of the enveloping algebra.

## Main results

* `ComplementaryLemmas.Sugawara.vacuum_ne_zero`: the vacuum vector is not zero.
-/

universe u v w

open scoped TensorProduct
open LieAlgebra FormalAffineKacMoody LieModule.Cohomology

noncomputable section

namespace ComplementaryLemmas.Sugawara

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {κ : LinearMap.BilinForm k g} {hκ : κ.lieInvariant g} {hκs : κ.IsSymm}

section Lift

variable {A : Type w} [Ring A] [Algebra k A] (ρ : FormalAffineKacMoody k g κ hκ hκs →ₗ⁅k⁆ A)
  (hρ : ρ (one k g κ hκ hκs) = 1)

/-- A map of the affine algebra to an associative algebra that takes the central element to the
unit, as a map of the enveloping algebra. -/
def liftEnveloping : Enveloping k g κ hκ hκs →ₐ[k] A :=
  RingQuot.liftAlgHom k ⟨UniversalEnvelopingAlgebra.lift k ρ, by
    rintro _ _ ⟨rfl, rfl⟩
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, hρ, map_one]⟩

@[simp]
theorem liftEnveloping_ofLie (x : FormalAffineKacMoody k g κ hκ hκs) :
    liftEnveloping ρ hρ (ofLie k g κ hκ hκs x) = ρ x :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (UniversalEnvelopingAlgebra.lift_ι_apply k ρ x)

end Lift

/-- The cocycle in terms of the series. -/
theorem cocycleMap_tmul (f h : LaurentSeries k) (x y : g) :
    TrivialLieModule.equiv k _ k (cocycleMap k g κ hκ hκs (f ⊗ₜ[k] x) (h ⊗ₜ[k] y)) =
      κ x y * (LaurentSeries.eulerDerivation k f * h).coeff 0 := by
  simp only [cocycleMap, kacMoodyCocycle, LinearMap.compr₂_apply,
    LinearMap.BilinForm.tensorDistrib_tmul, LaurentSeries.residuePairing,
    LaurentSeries.constantPairing, LinearMap.comp_apply, Derivation.coeFn_coe,
    LinearMap.mul_apply', HahnSeries.coeff.linearMap_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, smul_eq_mul]
  rfl

variable (k g) in
/-- The terms of a loop of negative index. -/
def polarPart : formalLoopAlgebra k g →ₗ[k] formalLoopAlgebra k g :=
  (HahnSeries.truncLTLinearMap k (0 : ℤ)).rTensor g

omit [CharZero k] in
theorem polarPart_tmul (f : LaurentSeries k) (x : g) :
    polarPart k g (f ⊗ₜ[k] x) = HahnSeries.truncLT 0 f ⊗ₜ[k] x :=
  rfl

omit [CharZero k] in
/-- The loops without terms of negative index are those in `𝔤[[t]]`. -/
theorem polarPart_eq_zero_iff {u : formalLoopAlgebra k g} :
    polarPart k g u = 0 ↔ u ∈ FormalLoopAlgebra.congruence k g 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ congruence_induction (p := fun u ↦ polarPart k g u = 0) (map_zero _)
    (fun u v hu hv ↦ by rw [map_add, hu, hv, add_zero]) (fun f x hf ↦ ?_) h⟩
  · suffices h' : u - polarPart k g u ∈ FormalLoopAlgebra.congruence k g 0 by
      rwa [h, sub_zero] at h'
    clear h
    induction u using TensorProduct.induction_on with
    | zero => rw [map_zero, sub_zero]; exact zero_mem _
    | add u v hu hv => rw [map_add, add_sub_add_comm]; exact add_mem hu hv
    | tmul f x =>
      rw [polarPart_tmul, ← TensorProduct.sub_tmul]
      exact tmul_mem_congruence _ _ fun m hm ↦ by
        rw [HahnSeries.coeff_sub, HahnSeries.coeff_truncLT, if_pos (by simpa using hm), sub_self]
  · rw [polarPart_tmul, show HahnSeries.truncLT 0 f = 0 from HahnSeries.ext (funext fun m ↦ ?_),
      TensorProduct.zero_tmul]
    rw [HahnSeries.coeff_truncLT]
    split_ifs with hm
    · exact hf m (by simpa using hm)
    · rfl

omit [CharZero k] in
/-- Taking the terms of negative index twice is taking them once. -/
theorem polarPart_polarPart (u : formalLoopAlgebra k g) :
    polarPart k g (polarPart k g u) = polarPart k g u := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul f x =>
    rw [polarPart_tmul, polarPart_tmul]
    refine congrArg (· ⊗ₜ[k] x) (HahnSeries.ext (funext fun m ↦ ?_))
    rw [HahnSeries.coeff_truncLT, HahnSeries.coeff_truncLT]
    split_ifs <;> rfl

variable (κ hκ hκs) in
/-- The loops whose terms all have negative index are closed under the bracket, and the cocycle
vanishes on them. -/
theorem polarPart_lie (u v : formalLoopAlgebra k g) :
    polarPart k g ⁅polarPart k g u, polarPart k g v⁆ = ⁅polarPart k g u, polarPart k g v⁆ ∧
      cocycleMap k g κ hκ hκs (polarPart k g u) (polarPart k g v) = 0 := by
  have hneg {f h : LaurentSeries k} (hf : ∀ m, 0 ≤ m → f.coeff m = 0)
      (hh : ∀ m, 0 ≤ m → h.coeff m = 0) {m : ℤ} (hm : 0 ≤ m) : (f * h).coeff m = 0 := by
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp' := (Finset.mem_antidiagonal.1 hp).2.2
    rcases le_or_gt 0 p.1 with h1 | h1
    · rw [hf _ h1, zero_mul]
    · rw [hh _ (by omega), mul_zero]
  have htr (f : LaurentSeries k) (m : ℤ) (hm : 0 ≤ m) : (HahnSeries.truncLT 0 f).coeff m = 0 := by
    rw [HahnSeries.coeff_truncLT, if_neg (not_lt.2 hm)]
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero, loop_zero_lie, LinearMap.zero_apply, and_self]
  | add u u' hu hu' =>
    simp only [map_add, loop_add_lie, LinearMap.add_apply, hu.1, hu'.1, hu.2, hu'.2, add_zero,
      and_self]
  | tmul f x =>
    induction v using TensorProduct.induction_on with
    | zero => simp only [map_zero, loop_lie_zero, and_self]
    | add v v' hv hv' => simp only [map_add, loop_lie_add, hv.1, hv'.1, hv.2, hv'.2, add_zero,
        and_self]
    | tmul h y =>
      rw [polarPart_tmul, polarPart_tmul]
      refine ⟨?_, (TrivialLieModule.equiv k (formalLoopAlgebra k g) k).injective ?_⟩
      · rw [ExtendScalars.bracket_tmul, polarPart_tmul]
        refine congrArg (· ⊗ₜ[k] ⁅x, y⁆) (HahnSeries.ext (funext fun m ↦ ?_))
        rw [HahnSeries.coeff_truncLT, ite_eq_left_iff]
        exact fun hm ↦ (hneg (htr f) (htr h) (not_lt.1 hm)).symm
      · rw [cocycleMap_tmul, hneg (fun m hm ↦ ?_) (htr h) le_rfl, mul_zero, map_zero]
        exact (congrArg _ (htr f m hm)).trans (mul_zero (m : k))

variable (κ hκ hκs) in
/-- `𝔤[[t]]` is closed under the bracket, and the cocycle vanishes on it. -/
theorem lie_mem_congruence_zero {u v : formalLoopAlgebra k g}
    (hu : u ∈ FormalLoopAlgebra.congruence k g 0) (hv : v ∈ FormalLoopAlgebra.congruence k g 0) :
    ⁅u, v⁆ ∈ FormalLoopAlgebra.congruence k g 0 ∧ cocycleMap k g κ hκ hκs u v = 0 := by
  refine congruence_induction (p := fun u ↦ ⁅u, v⁆ ∈ FormalLoopAlgebra.congruence k g 0 ∧
    cocycleMap k g κ hκ hκs u v = 0) ?_ (fun u u' h h' ↦ ?_) (fun f x hf ↦ ?_) hu
  · rw [loop_zero_lie, map_zero, LinearMap.zero_apply]
    exact ⟨zero_mem _, rfl⟩
  · rw [loop_add_lie, map_add, LinearMap.add_apply, h.2, h'.2, add_zero]
    exact ⟨add_mem h.1 h'.1, rfl⟩
  refine congruence_induction (p := fun v ↦ ⁅f ⊗ₜ[k] x, v⁆ ∈ FormalLoopAlgebra.congruence k g 0 ∧
    cocycleMap k g κ hκ hκs (f ⊗ₜ[k] x) v = 0) ?_ (fun v v' h h' ↦ ?_) (fun h y hh ↦ ?_) hv
  · rw [loop_lie_zero, map_zero]
    exact ⟨zero_mem _, rfl⟩
  · rw [loop_lie_add, map_add, h.2, h'.2, add_zero]
    exact ⟨add_mem h.1 h'.1, rfl⟩
  refine ⟨?_, (TrivialLieModule.equiv k (formalLoopAlgebra k g) k).injective ?_⟩
  · rw [ExtendScalars.bracket_tmul]
    exact tmul_mem_congruence _ _ fun m hm ↦ coeff_mul_eq_zero hf hh (by simpa using hm)
  · have hE : (LaurentSeries.eulerDerivation k f * h).coeff 0 = 0 := by
      rw [HahnSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp' := (Finset.mem_antidiagonal.1 hp).2.2
      change (p.1 : k) * f.coeff p.1 * h.coeff p.2 = 0
      rcases lt_trichotomy p.1 0 with h1 | h1 | h1
      · rw [hf _ (by simpa using h1), mul_zero, zero_mul]
      · rw [h1, Int.cast_zero, zero_mul, zero_mul]
      · rw [hh _ (by simp; omega), mul_zero]
    rw [cocycleMap_tmul, hE, mul_zero, map_zero]

/-- The bracket of the affine algebra. -/
theorem lie_ofProd (p q : formalLoopAlgebra k g × TrivialLieModule k (formalLoopAlgebra k g) k) :
    ⁅ofProd (kacMoodyCocycle k g κ hκ hκs) p, ofProd (kacMoodyCocycle k g κ hκ hκs) q⁆ =
      ofProd _ (⁅p.1, q.1⁆, cocycleMap k g κ hκ hκs p.1 q.1) := by
  rw [bracket_ofTwoCocycle]
  simp only [Equiv.symm_apply_apply, trivial_lie_zero, add_zero, sub_zero]

omit [CharZero k] in
/-- The vectors fixed by a central element of a Lie algebra form a representation. -/
theorem exists_fixed_representation {L V : Type*} [LieRing L] [LieAlgebra k L] [AddCommGroup V]
    [Module k V] (ρ : L →ₗ⁅k⁆ Module.End k V) (z : center k L) {v : V} (hv : ρ z v = v) :
    ∃ (W : Submodule k V) (σ : L →ₗ⁅k⁆ Module.End k W), v ∈ W ∧ σ z = 1 ∧
      ∀ x w, (σ x w : V) = ρ x w := by
  have hW (x : L) (w) (hw : w ∈ LinearMap.eqLocus (ρ z) 1) : ρ x w ∈ LinearMap.eqLocus (ρ z) 1 := by
    have h := LinearMap.congr_fun (ρ.map_lie z x) w
    rw [← lie_skew, z.2 x, neg_zero, map_zero] at h
    exact (sub_eq_zero.1 h.symm).trans (congrArg (ρ x) hw)
  exact ⟨LinearMap.eqLocus (ρ z) 1,
    { toFun := fun x ↦ (ρ x).restrict (hW x)
      map_add' := fun x y ↦ LinearMap.ext fun w ↦
        Subtype.ext (LinearMap.congr_fun (map_add ρ x y) w)
      map_smul' := fun c x ↦ LinearMap.ext fun w ↦
        Subtype.ext (LinearMap.congr_fun (map_smul ρ c x) w)
      map_lie' := fun {x y} ↦ LinearMap.ext fun w ↦
        Subtype.ext (LinearMap.congr_fun (ρ.map_lie x y) w) },
    hv, LinearMap.ext fun w ↦ Subtype.ext w.2, fun _ _ ↦ rfl⟩

variable (κ hκ hκs) in
/-- There is a representation of the enveloping algebra with a vector that is not zero and is killed
by `𝔤[[t]]`. -/
theorem exists_vacuum_representation : ∃ (W : Type (max u v)) (_ : AddCommGroup W) (_ : Module k W)
    (ρ : Enveloping k g κ hκ hκs →ₐ[k] Module.End k W) (w : W), w ≠ 0 ∧
      ∀ u ∈ FormalLoopAlgebra.congruence k g 0, ρ (loop k g κ hκ hκs u) w = 0 := by
  let L := FormalAffineKacMoody k g κ hκ hκs
  let e := ofProd (kacMoodyCocycle k g κ hκ hκs)
  let pr : L →ₗ[k] L :=
    { toFun := fun x ↦ e (polarPart k g (e.symm x).1, 0)
      map_add' := fun x y ↦ by
        rw [of_symm_add, Prod.fst_add, map_add, ← of_add, Prod.mk_add_mk, add_zero]
      map_smul' := fun c x ↦ by
        rw [of_symm_smul, Prod.smul_fst, map_smul, RingHom.id_apply, ← of_smul, Prod.smul_mk,
          smul_zero] }
  have hpr (x : L) : pr x = e (polarPart k g (e.symm x).1, 0) := rfl
  have hlie (p q) : ⁅e p, e q⁆ = e (⁅p.1, q.1⁆, cocycleMap k g κ hκ hκs p.1 q.1) := lie_ofProd p q
  let n : LieSubalgebra k L :=
    { LinearMap.range pr with
      lie_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        obtain ⟨h₁, h₂⟩ := polarPart_lie κ hκ hκs (e.symm x).1 (e.symm y).1
        refine ⟨⁅pr x, pr y⁆, ?_⟩
        rw [hpr x, hpr y, hlie, h₂, hpr, Equiv.symm_apply_apply, h₁] }
  have hc : IsCompl n.toSubmodule (LinearMap.ker pr) := by
    refine LinearMap.IsIdempotentElem.isCompl (f := pr) (LinearMap.ext fun x ↦ ?_)
    change pr (pr x) = pr x
    rw [hpr (pr x), hpr x, Equiv.symm_apply_apply, polarPart_polarPart]
  have hker (x : L) : x ∈ LinearMap.ker pr ↔ (e.symm x).1 ∈ FormalLoopAlgebra.congruence k g 0 := by
    rw [LinearMap.mem_ker, ← polarPart_eq_zero_iff, hpr]
    exact ⟨fun h ↦ congrArg Prod.fst (e.injective h), fun h ↦ by rw [h]; rfl⟩
  let χ : L →ₗ[k] k :=
    { toFun := fun x ↦ TrivialLieModule.equiv k _ k (e.symm x).2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hb (x) (hx : x ∈ LinearMap.ker pr) (y) (hy : y ∈ LinearMap.ker pr) :
      ⁅x, y⁆ ∈ LinearMap.ker pr ∧ χ ⁅x, y⁆ = 0 := by
    obtain ⟨h₁, h₂⟩ := lie_mem_congruence_zero κ hκ hκs ((hker x).1 hx) ((hker y).1 hy)
    have h : ⁅x, y⁆ = e (⁅(e.symm x).1, (e.symm y).1⁆, 0) := by
      rw [← h₂, ← hlie, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [h, hker]
    exact ⟨h₁, rfl⟩
  obtain ⟨ρ, hρ⟩ := UniversalEnvelopingAlgebra.exists_lieHom_induced n (LinearMap.ker pr) hc
    (fun x hx y hy ↦ (hb x hx y hy).1) χ fun x hx y hy ↦ (hb x hx y hy).2
  have hz : (one k g κ hκ hκs : L) ∈ LinearMap.ker pr := (hker _).2 (zero_mem _)
  obtain ⟨W, σ, hW, hσ, h⟩ := exists_fixed_representation ρ (one k g κ hκ hκs) (v := 1)
    ((hρ _ hz).trans (one_smul k _))
  refine ⟨W, inferInstance, inferInstance, liftEnveloping σ hσ, ⟨1, hW⟩, fun h0 ↦ ?_, fun u hu ↦ ?_⟩
  · have h1 : (1 : UniversalEnvelopingAlgebra k n) = 0 := congrArg Subtype.val h0
    have h2 := congrArg (UniversalEnvelopingAlgebra.lift k (0 : n →ₗ⁅k⁆ k)) h1
    rw [map_one, map_zero] at h2
    exact one_ne_zero h2
  · refine (LinearMap.congr_fun (liftEnveloping_ofLie σ hσ (e (u, 0))) _).trans (Subtype.ext ?_)
    exact (h _ _).trans ((hρ _ ((hker (e (u, 0))).2 hu)).trans (zero_smul k _))

variable (κ hκ hκs) in
/-- **The vacuum vector is not zero**, at every level. -/
theorem vacuum_ne_zero : vacuum k g κ hκ hκs ≠ 0 := by
  obtain ⟨W, _, _, ρ, w, hw, h⟩ := exists_vacuum_representation κ hκ hκs
  intro h0
  let J : Submodule (Enveloping k g κ hκ hκs) (Enveloping k g κ hκ hκs) :=
    { carrier := {a | ρ a w = 0}
      add_mem' := fun {a b} ha hb ↦ by
        change ρ (a + b) w = 0
        rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
      zero_mem' := by
        change ρ 0 w = 0
        rw [map_zero, LinearMap.zero_apply]
      smul_mem' := fun a b hb ↦ by
        change ρ (a * b) w = 0
        rw [map_mul, Module.End.mul_apply, hb, map_zero] }
  have hJ : Submodule.span _ (loop k g κ hκ hκs ''
      (FormalLoopAlgebra.congruence k g 0 : Set (formalLoopAlgebra k g))) ≤ J := by
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    exact h u hu
  have h1 : ρ 1 w = 0 := hJ ((Submodule.Quotient.mk_eq_zero _).1 h0)
  rw [map_one] at h1
  exact hw h1

end ComplementaryLemmas.Sugawara
