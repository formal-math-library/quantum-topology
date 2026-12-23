/-
Completely positive maps between standard forms.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.Transfer
import Canon.FieldTheoryResults.ConformalNets.ConeMap

/-!
# Completely positive maps between standard forms

A map between the spaces of two standard forms is a cone map when it is completely positive from
one cone to the other. Once the two spaces are identified with the natural cones of cyclic
separating vectors it is enough to test this on the two vectors.

## Main results

* `FieldTheoryResults.ConformalNets.isConeMap_iff`: cone maps seen on cyclic separating vectors.
-/

open Set VonNeumannAlgebra TomitaTakesaki
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace FieldTheoryResults.ConformalNets

variable {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  {M : VonNeumannAlgebra H₁} {N : VonNeumannAlgebra H₂}

/-- A generator of a natural cone inside `a J a J`. -/
theorem apply_conj_generator {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] {R : VonNeumannAlgebra L} {Ω : L} (h : IsCyclicSeparating R Ω)
    {a y z : L →L[ℂ] L} (ha : a ∈ R) (hz : z ∈ R) :
    y (h.subspace.J (z (a (h.subspace.J (a Ω))))) = (y * a) (h.subspace.J ((z * a) Ω)) := by
  have e : ∀ b, b ∈ R → h.subspace.J (b (h.subspace.J (a Ω))) =
      a (h.subspace.J (b Ω)) := fun b hb => by
    have hconj : h.subspace.conjOp b (a Ω) = a (h.subspace.conjOp b Ω) :=
      h.conjOp_comm hb ha Ω
    rw [StandardSubspace.conjOp_apply, h.conjOp_apply_self] at hconj
    exact hconj
  exact congrArg y (e (z * a) (mul_mem hz ha))

variable {X₁ X₂ : Type} [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup X₂] [InnerProductSpace ℂ X₂] [CompleteSpace X₂]
  {R₁ : VonNeumannAlgebra X₁} {R₂ : VonNeumannAlgebra X₂} {t₁ : X₁} {t₂ : X₂}

/-- Complete positivity at the two vectors gives it on the two natural cones. -/
theorem IsPositiveMap.nonneg {h₁ : IsCyclicSeparating R₁ t₁} {h₂ : IsCyclicSeparating R₂ t₂}
    {f : X₁ →L[ℂ] X₂} (hf : IsPositiveMap h₁ h₂ f) {P : Type} [Fintype P]
    {y : P → X₁ →L[ℂ] X₁} {z : P → X₂ →L[ℂ] X₂} (hy : ∀ p, y p ∈ R₁) (hz : ∀ p, z p ∈ R₂)
    {v : X₁} (hv : v ∈ h₁.naturalCone) {w : X₂} (hw : w ∈ h₂.naturalCone) :
    0 ≤ ∑ p, ∑ q, ⟪z p (h₂.subspace.J (z q w)), f (y p (h₁.subspace.J (y q v)))⟫_ℂ := by
  let g : X₁ → X₂ → ℂ := fun v w =>
    ∑ p, ∑ q, ⟪z p (h₂.subspace.J (z q w)), f (y p (h₁.subspace.J (y q v)))⟫_ℂ
  have hadd₁ : ∀ a b w, g (a + b) w = g a w + g b w := fun a b w => by
    simp only [g, map_add, inner_add_right, Finset.sum_add_distrib]
  have hadd₂ : ∀ v a b, g v (a + b) = g v a + g v b := fun v a b => by
    simp only [g, map_add, inner_add_left, Finset.sum_add_distrib]
  have hsmul₁ : ∀ (s : ℝ) a w, g (s • a) w = (s : ℂ) * g a w := fun s a w => by
    simp only [g, ← Complex.coe_smul s, map_smul, StandardSubspace.J_smul, RCLike.star_def,
      Complex.conj_ofReal, inner_smul_right, Finset.mul_sum]
  have hsmul₂ : ∀ v (s : ℝ) a, g v (s • a) = (s : ℂ) * g v a := fun v s a => by
    simp only [g, ← Complex.coe_smul s, map_smul, StandardSubspace.J_smul, RCLike.star_def,
      Complex.conj_ofReal, inner_smul_left, Finset.mul_sum]
  have hgen : ∀ a ∈ R₁, ∀ b ∈ R₂,
      0 ≤ g (a (h₁.subspace.J (a t₁))) (b (h₂.subspace.J (b t₂))) := fun a ha b hb => by
    have h := hf (fun p => y p * a) (fun p => z p * b) (fun p => mul_mem (hy p) ha)
      (fun p => mul_mem (hz p) hb)
    refine h.trans_eq (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_)
    rw [apply_conj_generator h₁ ha (hy q), apply_conj_generator h₂ hb (hz q)]
  have hstep : ∀ a ∈ R₁, 0 ≤ g (a (h₁.subspace.J (a t₁))) w := fun a ha => by
    have hc : Convex ℝ {w | 0 ≤ g (a (h₁.subspace.J (a t₁))) w} := fun x hx x' hx' s s' hs hs' _ => by
      simp only [Set.mem_ofPred_eq] at hx hx' ⊢
      rw [hadd₂, hsmul₂, hsmul₂]
      exact add_nonneg (mul_nonneg (Complex.zero_le_real.2 hs) hx)
        (mul_nonneg (Complex.zero_le_real.2 hs') hx')
    refine (isClosed_Ici.preimage (by simp only [g]; fun_prop :
      Continuous fun w => g (a (h₁.subspace.J (a t₁))) w)).closure_subset_iff.2
        (convexHull_min ?_ hc) hw
    rintro _ ⟨b, hb, rfl⟩
    exact hgen a ha b hb
  have hc : Convex ℝ {v | 0 ≤ g v w} := fun x hx x' hx' s s' hs hs' _ => by
    simp only [Set.mem_ofPred_eq] at hx hx' ⊢
    rw [hadd₁, hsmul₁, hsmul₁]
    exact add_nonneg (mul_nonneg (Complex.zero_le_real.2 hs) hx)
      (mul_nonneg (Complex.zero_le_real.2 hs') hx')
  refine (isClosed_Ici.preimage (by simp only [g]; fun_prop :
    Continuous fun v => g v w)).closure_subset_iff.2 (convexHull_min ?_ hc) hv
  rintro _ ⟨a, ha, rfl⟩
  exact hstep a ha

/-- **Cone maps seen on cyclic separating vectors.** -/
theorem isConeMap_iff {S : StandardForm M} {T : StandardForm N} (U₁ : S.space ≃ₗᵢ[ℂ] X₁)
    (U₂ : T.space ≃ₗᵢ[ℂ] X₂) (h₁ : IsCyclicSeparating R₁ t₁) (h₂ : IsCyclicSeparating R₂ t₂)
    (hR₁ : ∀ x, ∃ a ∈ R₁, ∀ v, U₁ (S.rep x v) = a (U₁ v))
    (hR₁' : ∀ a ∈ R₁, ∃ x, ∀ v, U₁ (S.rep x v) = a (U₁ v))
    (hR₂ : ∀ x, ∃ a ∈ R₂, ∀ v, U₂ (T.rep x v) = a (U₂ v))
    (hR₂' : ∀ a ∈ R₂, ∃ x, ∀ v, U₂ (T.rep x v) = a (U₂ v))
    (hJ₁ : ∀ v, h₁.subspace.J (U₁ v) = U₁ (S.J v)) (hJ₂ : ∀ v, h₂.subspace.J (U₂ v) = U₂ (T.J v))
    (hC₁ : ∀ v, v ∈ S.cone ↔ U₁ v ∈ h₁.naturalCone)
    (hC₂ : ∀ v, v ∈ T.cone ↔ U₂ v ∈ h₂.naturalCone) (f : S.space →L[ℂ] T.space) :
    IsConeMap S T f ↔ IsPositiveMap h₁ h₂ ((U₂.toContinuousLinearEquiv : T.space →L[ℂ] X₂) ∘L f ∘L
      (U₁.symm.toContinuousLinearEquiv : X₁ →L[ℂ] S.space)) := by
  constructor
  · intro h P _ y z hy hz
    choose y' hy' using fun p => hR₁' (y p) (hy p)
    choose z' hz' using fun p => hR₂' (z p) (hz p)
    have ht := h y' z' (U₁.symm t₁) ((hC₁ _).2 (by
      rw [U₁.apply_symm_apply]; exact h₁.self_mem_naturalCone)) (U₂.symm t₂) ((hC₂ _).2 (by
      rw [U₂.apply_symm_apply]; exact h₂.self_mem_naturalCone))
    refine ht.trans_eq (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_)
    have e₁ : y p (h₁.subspace.J (y q t₁)) =
        U₁ (S.rep (y' p) (S.J (S.rep (y' q) (U₁.symm t₁)))) := by
      rw [hy', ← hJ₁, hy', U₁.apply_symm_apply]
    have e₂ : z p (h₂.subspace.J (z q t₂)) =
        U₂ (T.rep (z' p) (T.J (T.rep (z' q) (U₂.symm t₂)))) := by
      rw [hz', ← hJ₂, hz', U₂.apply_symm_apply]
    rw [e₁, e₂]
    show _ = ⟪U₂ _, U₂ (f (U₁.symm (U₁ _)))⟫_ℂ
    rw [U₂.inner_map_map, U₁.symm_apply_apply]
  · intro h P _ y z v hv w hw
    choose y' hy'm hy' using fun p => hR₁ (y p)
    choose z' hz'm hz' using fun p => hR₂ (z p)
    refine (h.nonneg hy'm hz'm ((hC₁ v).1 hv) ((hC₂ w).1 hw)).trans_eq
      (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_)
    rw [← hz', hJ₂, ← hz', ← hy', hJ₁, ← hy']
    show ⟪U₂ _, U₂ (f (U₁.symm (U₁ _)))⟫_ℂ = _
    rw [U₂.inner_map_map, U₁.symm_apply_apply]

end FieldTheoryResults.ConformalNets
