/-
The equivariant homogeneity theorem for matrix chains.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.Homogeneity.Limit
import Canon.Lemmas.Analysis.CStarAlgebra.Homogeneity.Step

/-!
# Equivariant homogeneity

Two irreducible covariant representations with the same cocycle of an equivariant matrix chain
differ by an automorphism that is asymptotically inner through fixed unitaries: it carries a vector
state of the one to a vector state of the other.

The two sides are moved in turn, each move commuting with a member of the chain near which the
earlier moves of that side lie, so that the two limits are automorphisms.

## Main results

* `CStarAlgebra.IsEquivariantMatrixChain.exists_asymptoticallyInner_homogeneous`.
-/

open scoped InnerProductSpace
open Filter Topology

namespace CStarAlgebra

variable {B : Type*} [CStarAlgebra B] {G : Type*} [Group G]
  {β : G → B ≃⋆ₐ[ℂ] B} {C : ℕ → StarSubalgebra ℂ B} {c : G → G → ℂ}
  {K₀ : Type*} [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
  {K₁ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  {ρ₀ : B →⋆ₐ[ℂ] (K₀ →L[ℂ] K₀)} {u₀ : G → unitary (K₀ →L[ℂ] K₀)}
  {ρ₁ : B →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)} {u₁ : G → unitary (K₁ →L[ℂ] K₁)}

/-- Moving an orbit family by a fixed element gives an orbit family. -/
theorem IsOrbitFamily.map (h : IsCovariantPair β c ρ₀ u₀) {v : G → K₀}
    (hv : IsOrbitFamily c u₀ v) {x : B} (hx : ∀ g, β g x = x) :
    IsOrbitFamily c u₀ fun i => ρ₀ x (v i) := by
  intro g k
  change (u₀ g : K₀ →L[ℂ] K₀) (ρ₀ x (v k)) = _
  rw [h.apply_rep_of_fixed g (hx g), hv, map_smul]

variable (β C ρ₀ ρ₁) in
/-- A stage of the intertwining: a level, the two products, agreement at the level and nearness of
the first product to the level. -/
def IsStage (v₀ : G → K₀) (v₁ : G → K₁) (k : ℕ) (s : ℕ × B × B) : Prop :=
  (∀ g, β g s.2.1 = s.2.1) ∧ (∀ g, β g s.2.2 = s.2.2) ∧
    (AgreesOn (C s.1) ρ₀ (fun i => ρ₀ s.2.1 (v₀ i)) ρ₁ fun i => ρ₁ s.2.2 (v₁ i)) ∧
      ∃ x ∈ C s.1, ‖s.2.1 - x‖ ≤ (1 / 2 : ℝ) ^ k

namespace IsEquivariantMatrixChain

omit [Group G] in
/-- The exponential of `I` times a fixed element is fixed. -/
theorem apply_exp_of_fixed {x : B} (hx : ∀ g, β g x = x) (g : G) :
    β g (NormedSpace.exp (Complex.I • x)) = NormedSpace.exp (Complex.I • x) := by
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  have hc : Continuous (β g) := AddMonoidHomClass.continuous_of_bound (β g) 1 fun a => by
    simpa using NonUnitalStarAlgHom.norm_apply_le (β g : B →⋆ₐ[ℂ] B) a
  rw [NormedSpace.map_exp (β g) hc, map_smul, hx]

/-- From one stage to the next: each side moves once. -/
theorem exists_next_stage [Finite G] (hC : IsEquivariantMatrixChain β C)
    (h₀ : IsCovariantPair β c ρ₀ u₀) (h₁ : IsCovariantPair β c ρ₁ u₁)
    (hirr₀ : ρ₀.IsIrreducibleRep) (hirr₁ : ρ₁.IsIrreducibleRep)
    (hinj₀ : Function.Injective ρ₀) (hinj₁ : Function.Injective ρ₁)
    {v₀ : G → K₀} {v₁ : G → K₁} (hv₀ : IsOrbitFamily c u₀ v₀) (hv₁ : IsOrbitFamily c u₁ v₁)
    {k : ℕ} {s : ℕ × B × B} (hs : IsStage β C ρ₀ ρ₁ v₀ v₁ k s) :
    ∃ (y₀ y₁ : B) (b : ℕ) (s' : ℕ × B × B),
      s.1 ≤ b ∧ b + 1 ≤ s'.1 ∧ IsSelfAdjoint y₀ ∧ IsSelfAdjoint y₁ ∧
      (∀ x ∈ C s.1, Commute x y₀) ∧ (∀ x ∈ C b, Commute x y₁) ∧
      (∀ g, β g y₀ = y₀) ∧ (∀ g, β g y₁ = y₁) ∧
      s'.2.1 = NormedSpace.exp (Complex.I • y₀) * s.2.1 ∧
      s'.2.2 = NormedSpace.exp (Complex.I • y₁) * s.2.2 ∧
      (∃ x ∈ C b, ‖s.2.2 - x‖ ≤ (1 / 2 : ℝ) ^ k) ∧
      (AgreesOn (C b) ρ₀ (fun i => ρ₀ s'.2.1 (v₀ i)) ρ₁ fun i => ρ₁ s.2.2 (v₁ i)) ∧
      IsStage β C ρ₀ ρ₁ v₀ v₁ (k + 1) s' := by
  obtain ⟨a, W₀, W₁⟩ := s
  obtain ⟨hW₀, hW₁, hag, -⟩ := hs
  obtain ⟨b, hab, x, hx, hWx⟩ := hC.exists_norm_sub_lt W₁ a (show (0 : ℝ) < (1 / 2) ^ k by positivity)
  obtain ⟨y₀, hy₀, hy₀C, hy₀β, hag₀⟩ := hC.exists_exp_agreesOn h₀ h₁ hirr₀ hinj₀
    (hv₀.map h₀ hW₀) (hv₁.map h₁ hW₁) hab hag
  set W₀' := NormedSpace.exp (Complex.I • y₀) * W₀ with hW₀'
  have hW₀'β : ∀ g, β g W₀' = W₀' := fun g => by
    rw [hW₀', map_mul, hW₀, apply_exp_of_fixed hy₀β g]
  have hag₀' : AgreesOn (C b) ρ₀ (fun i => ρ₀ W₀' (v₀ i)) ρ₁ fun i => ρ₁ W₁ (v₁ i) := by
    intro z hz i j
    have h := hag₀ z hz i j
    simpa only [hW₀', map_mul, mul_apply_eq_comp] using h
  obtain ⟨a', ha', x', hx', hWx'⟩ := hC.exists_norm_sub_lt W₀' (b + 1)
    (show (0 : ℝ) < (1 / 2) ^ (k + 1) by positivity)
  obtain ⟨y₁, hy₁, hy₁C, hy₁β, hag₁⟩ := hC.exists_exp_agreesOn h₁ h₀ hirr₁ hinj₁
    (hv₁.map h₁ hW₁) (hv₀.map h₀ hW₀'β) ((Nat.le_succ b).trans ha') hag₀'.symm
  refine ⟨y₀, y₁, b, ⟨a', W₀', NormedSpace.exp (Complex.I • y₁) * W₁⟩, hab, ha', hy₀, hy₁, hy₀C,
    hy₁C, hy₀β, hy₁β, rfl, rfl, ⟨x, hx, hWx.le⟩, hag₀', hW₀'β, fun g => ?_, ?_, x', hx', hWx'.le⟩
  · rw [map_mul, hW₁, apply_exp_of_fixed hy₁β g]
  · intro z hz i j
    have h := hag₁.symm z hz i j
    simpa only [map_mul, mul_apply_eq_comp] using h

/-- **Equivariant homogeneity.** Two irreducible covariant representations with the same cocycle
have vector states related by an automorphism that is the limit of conjugations along a path of
fixed unitaries starting at one. -/
theorem exists_asymptoticallyInner_homogeneous [Finite G] (hC : IsEquivariantMatrixChain β C)
    (h₀ : IsCovariantPair β c ρ₀ u₀) (h₁ : IsCovariantPair β c ρ₁ u₁)
    (hirr₀ : ρ₀.IsIrreducibleRep) (hirr₁ : ρ₁.IsIrreducibleRep)
    (hinj₀ : Function.Injective ρ₀) (hinj₁ : Function.Injective ρ₁) :
    ∃ (Ξ : B ≃⋆ₐ[ℂ] B) (w : ℝ → B), Continuous w ∧ w 0 = 1 ∧ (∀ t, w t ∈ unitary B) ∧
      (∀ t g, β g (w t) = w t) ∧
      (∀ x, Tendsto (fun t => w t * x * star (w t)) atTop (𝓝 (Ξ x))) ∧
      ∃ (ξ₀ : K₀) (ξ₁ : K₁), ξ₁ ≠ 0 ∧ ∀ x, ⟪ξ₀, ρ₀ (Ξ x) ξ₀⟫_ℂ = ⟪ξ₁, ρ₁ x ξ₁⟫_ℂ := by
  classical
  have := hirr₁.1
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : K₁)
  -- the starting families
  let v₁ : G → K₁ := fun g => (u₁ g : K₁ →L[ℂ] K₁) ξ
  have hv₁ : IsOrbitFamily c u₁ v₁ := fun g k => h₁.apply_apply g k ξ
  have := hC.finiteDimensional_orbitSpan (ρ := ρ₁) 0 v₁
  obtain ⟨J, hJi, hJb, hJu, -⟩ := hC.exists_equivariant_isometry h₀ h₁ hinj₀ 0
    (orbitSpan (C 0) ρ₁ v₁) (fun x hx s hs => rep_mem_orbitSpan _ hx hs)
    (fun g s hs => hC.unitary_mem_orbitSpan h₁ hv₁ 0 g hs) ⊥
  let v₀ : G → K₀ := fun g => J ⟨v₁ g, mem_orbitSpan _ _ g⟩
  have hv₀ : IsOrbitFamily c u₀ v₀ := by
    intro g k
    simp only [v₀]
    rw [← hJu, ← map_smul]
    congr 1
    exact Subtype.ext (hv₁ g k)
  have hstart : IsStage β C ρ₀ ρ₁ v₀ v₁ 0 (0, 1, 1) := by
    refine ⟨fun g => map_one _, fun g => map_one _, fun x hx i j => ?_, 1, one_mem _, by simp⟩
    simp only [map_one, one_apply_eq_self, v₀]
    rw [← hJb x hx, hJi]
  -- the sequence of stages
  choose y₀ y₁ b next hab hnext hy₀ hy₁ hy₀C hy₁C hy₀β hy₁β hW₀ hW₁ happrox hagree hstage using
    fun (p : {p : ℕ × ℕ × B × B // IsStage β C ρ₀ ρ₁ v₀ v₁ p.1 p.2}) =>
      hC.exists_next_stage h₀ h₁ hirr₀ hirr₁ hinj₀ hinj₁ hv₀ hv₁ p.2
  let step : {p : ℕ × ℕ × B × B // IsStage β C ρ₀ ρ₁ v₀ v₁ p.1 p.2} →
      {p : ℕ × ℕ × B × B // IsStage β C ρ₀ ρ₁ v₀ v₁ p.1 p.2} :=
    fun p => ⟨(p.1.1 + 1, next p), hstage p⟩
  let s : ℕ → {p : ℕ × ℕ × B × B // IsStage β C ρ₀ ρ₁ v₀ v₁ p.1 p.2} :=
    fun k => step^[k] ⟨(0, 0, 1, 1), hstart⟩
  have hs : ∀ k, s (k + 1) = step (s k) := fun k => Function.iterate_succ_apply' step k _
  have hidx : ∀ k, (s k).1.1 = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [hs]; exact congrArg (· + 1) ih
  have hlevel : ∀ k, k ≤ (s k).1.2.1 := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [hs]
      exact (Nat.succ_le_succ (ih.trans (hab (s k)))).trans (hnext (s k))
  have hblevel : ∀ k, k ≤ b (s k) := fun k => (hlevel k).trans (hab (s k))
  have hP₀ : ∀ k, expProduct (fun j => y₀ (s j)) k = (s k).1.2.2.1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [expProduct, ih, hs]; exact (hW₀ (s k)).symm
  have hP₁ : ∀ k, expProduct (fun j => y₁ (s j)) k = (s k).1.2.2.2 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [expProduct, ih, hs]; exact (hW₁ (s k)).symm
  obtain ⟨α₀, w₀, hw₀c, hw₀0, hw₀u, hw₀β, hα₀, -, hα₀eq⟩ :=
    hC.exists_limit_automorphism (fun k => (s k).1.2.1) hlevel (fun k => hy₀ (s k))
      (fun k => hy₀C (s k)) (fun k => hy₀β (s k)) fun k => by
        obtain ⟨x, hx, hle⟩ := (s k).2.2.2.2
        rw [hidx] at hle
        exact ⟨x, hx, by rw [hP₀]; exact hle⟩
  obtain ⟨α₁, w₁, hw₁c, hw₁0, hw₁u, hw₁β, hα₁, hα₁', hα₁eq⟩ :=
    hC.exists_limit_automorphism (fun k => b (s k)) hblevel (fun k => hy₁ (s k))
      (fun k => hy₁C (s k)) (fun k => hy₁β (s k)) fun k => by
        obtain ⟨x, hx, hle⟩ := happrox (s k)
        rw [hidx] at hle
        exact ⟨x, hx, by rw [hP₁]; exact hle⟩
  refine ⟨α₁.symm.trans α₀, fun t => star (w₀ t) * w₁ t, hw₀c.star.mul hw₁c, by simp [hw₀0, hw₁0],
    fun t => mul_mem (Unitary.star_mem (hw₀u t)) (hw₁u t), fun t g => ?_, fun x => ?_,
    v₀ 1, v₁ 1, ?_, fun x => ?_⟩
  · rw [map_mul, map_star, hw₀β, hw₁β]
  · change Tendsto _ atTop (𝓝 (α₀ (α₁.symm x)))
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun t => norm_nonneg _) (fun t => ?_)
      (by simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 (hα₁' x)).add
        (tendsto_iff_norm_sub_tendsto_zero.1 (hα₀ (α₁.symm x))))))
    rw [star_mul, star_star]
    have e : star (w₀ t) * w₁ t * x * (star (w₁ t) * w₀ t) - α₀ (α₁.symm x) =
        star (w₀ t) * (w₁ t * x * star (w₁ t) - α₁.symm x) * star (star (w₀ t)) +
          (star (w₀ t) * α₁.symm x * w₀ t - α₀ (α₁.symm x)) := by
      rw [star_star]
      noncomm_ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_unitary_conj (Unitary.star_mem (hw₀u t))]
  · intro h0
    have h := congrArg (⇑(star (u₁ 1 : K₁ →L[ℂ] K₁))) h0
    simp only [v₁, IsCovariantPair.star_apply_apply, map_zero] at h
    exact hξ h
  · change ⟪v₀ 1, ρ₀ (α₀ (α₁.symm x)) (v₀ 1)⟫_ℂ = _
    suffices H : ∀ z, ⟪v₀ 1, ρ₀ (α₀ z) (v₀ 1)⟫_ℂ = ⟪v₁ 1, ρ₁ (α₁ z) (v₁ 1)⟫_ℂ by
      rw [H, α₁.apply_symm_apply]
    intro z
    have hcont : ∀ (α : B ≃⋆ₐ[ℂ] B), Continuous α := fun α =>
      AddMonoidHomClass.continuous_of_bound α 1 fun a => by
        simpa using NonUnitalStarAlgHom.norm_apply_le (α : B →⋆ₐ[ℂ] B) a
    have hc₀ : Continuous ρ₀ := AddMonoidHomClass.continuous_of_bound ρ₀ 1 fun a => by
      simpa using NonUnitalStarAlgHom.norm_apply_le ρ₀ a
    have hc₁ : Continuous ρ₁ := AddMonoidHomClass.continuous_of_bound ρ₁ 1 fun a => by
      simpa using NonUnitalStarAlgHom.norm_apply_le ρ₁ a
    refine hC.dense.induction (P := fun z => ⟪v₀ 1, ρ₀ (α₀ z) (v₀ 1)⟫_ℂ =
      ⟪v₁ 1, ρ₁ (α₁ z) (v₁ 1)⟫_ℂ) ?_ (isClosed_eq
        (continuous_const.inner ((ContinuousLinearMap.apply ℂ K₀ (v₀ 1)).continuous.comp
          (hc₀.comp (hcont α₀))))
        (continuous_const.inner ((ContinuousLinearMap.apply ℂ K₁ (v₁ 1)).continuous.comp
          (hc₁.comp (hcont α₁))))) z
    intro z hz
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hz
    rw [hα₀eq j z hj j le_rfl, hα₁eq j z hj j le_rfl, hP₀, hP₁]
    have hag := (s j).2.2.2.1 z (hC.mono (hlevel j) hj) 1 1
    simpa only [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right] using hag

end IsEquivariantMatrixChain

end CStarAlgebra
