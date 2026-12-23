/-
The complex of residual fields of two glued pieces.
-/
import Canon.Lemmas.FieldTheory.BVBFV.SeamForm
import Canon.Lemmas.FieldTheory.BVBFV.SymplecticComplex
import Canon.FieldTheory.BVBFV.GaussianPushforward

/-!
# The differential of the quadratic form of the seam

On the residual fields `V₁ × V₂` of two glued pieces the form `σ ∫_Σ b₂ a₁` sees the components
`a₁` and `b₂` alone, and its differential has values with these components zero.  By exactness of
the gluing the cycles are, up to boundaries, the image of any compatible identification of `V_M`.

## Main results

* `BVBFV.isOddSymplectic_pairForm`: the product of odd symplectic spaces.
* `BVBFV.BoundaryGluing.exists_unique_seamDifferential`, `seamDifferential_comp_self`.
* `BVBFV.BoundaryGluing.seam_complex`: a compatible identification lifts the cohomology, with
  acyclic orthogonal.
* `BVBFV.BoundaryGluing.exists_seamLagrangian`: Lagrangians with nondegenerate form exist.
-/

open scoped Manifold ContDiff
open Manifold Module Set Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ}

section residual

variable {P : PolarisedManifold n}
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}

theorem compA_eq_zero {g : ℤ} (p : ℕ) {v : ResidualFields P g} (hv : v.1 = 0) :
    compA P g p v = 0 := by
  by_cases h : (p : ℤ) = 1 - g
  · rw [compA_apply h]
    exact congrFun hv _
  · rw [compA, dif_neg h, LinearMap.zero_apply]

theorem compB_eq_zero {g : ℤ} (q : ℕ) {v : ResidualFields P g} (hv : v.2 = 0) :
    compB P g q v = 0 := by
  by_cases h : (q : ℤ) = (n : ℤ) - 1 - g
  · rw [compB_apply h]
    exact congrFun hv _
  · rw [compB, dif_neg h, LinearMap.zero_apply]

/-- Two residual fields of one kind pair to zero. -/
theorem IsResidualPairing.apply_eq_zero (hb : IsResidualPairing P b) {g h : ℤ}
    {v : ResidualFields P g} {w : ResidualFields P h}
    (hvw : v.1 = 0 ∧ w.1 = 0 ∨ v.2 = 0 ∧ w.2 = 0) : b g h v w = 0 := by
  rw [hb.eq_residualPairing, residualPairing_apply, orderedPairing_apply, orderedPairing_apply,
    Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero] <;> intro p _
  · rcases hvw with ⟨hv, -⟩ | ⟨-, hw⟩
    · simp [compA_eq_zero _ hv]
    · simp [compB_eq_zero _ hw]
  · rcases hvw with ⟨-, hw⟩ | ⟨hv, -⟩
    · simp [compA_eq_zero _ hw]
    · simp [compB_eq_zero _ hv]

/-- The `a`-component is zero when the field is orthogonal to the classes `b`. -/
theorem IsResidualPairing.fst_eq_zero (hb : IsResidualPairing P b) {g : ℤ}
    {v : ResidualFields P g}
    (hv : ∀ (q : ℕ) y, b g ((n : ℤ) - 1 - q) v (residualB P q y) = 0) : v.1 = 0 := by
  funext k
  obtain ⟨p, hp⟩ := k
  rw [← compA_apply hp]
  by_cases hpn : p ≤ n + 1
  · refine eq_zero_of_classPairing_left P (q := n + 1 - p) (by omega) _ fun y => ?_
    have h := hv (n + 1 - p) y
    rw [hb.eq_residualPairing, residualPairing_residualB P v (Nat.sub_le _ _),
      show n + 1 - (n + 1 - p) = p by omega] at h
    simpa using h
  · exact P.cohomologyA_eq_zero (by omega) _

/-- The `b`-component is zero when the field is orthogonal to the classes `a`. -/
theorem IsResidualPairing.snd_eq_zero (hb : IsResidualPairing P b) {g : ℤ}
    {v : ResidualFields P g}
    (hv : ∀ (p : ℕ) x, b g (1 - p) v (residualA P p x) = 0) : v.2 = 0 := by
  funext k
  obtain ⟨q, hq⟩ := k
  rw [← compB_apply hq]
  by_cases hqn : q ≤ n + 1
  · obtain ⟨p, hp, rfl⟩ : ∃ p, p ≤ n + 1 ∧ q = n + 1 - p := ⟨n + 1 - q, by omega, by omega⟩
    refine eq_zero_of_classPairing_right P (p := p) (by omega) _ fun x => ?_
    have h := hv p x
    rw [hb.eq_residualPairing, residualPairing_residualA P v hp] at h
    simpa using h
  · exact P.cohomologyB_eq_zero (by omega) _

end residual

variable {P₁ P₂ P : PolarisedManifold n}
  {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}

theorem pairForm_apply {g h : ℤ} (v : PairResidual P₁ P₂ g) (w : PairResidual P₁ P₂ h) :
    pairForm b₁ b₂ g h v w = b₁ g h v.1 w.1 + b₂ g h v.2 w.2 :=
  rfl

/-- The product of two odd symplectic spaces of residual fields is odd symplectic. -/
theorem isOddSymplectic_pairForm (h₁ : IsOddSymplectic b₁) (h₂ : IsOddSymplectic b₂) :
    IsOddSymplectic (pairForm b₁ b₂) := by
  obtain ⟨f₁, s₁, z₁, c₁, n₁⟩ := h₁
  obtain ⟨f₂, s₂, z₂, c₂, n₂⟩ := h₂
  refine ⟨fun g => have := f₁ g; have := f₂ g; inferInstance,
    (s₁.union s₂).subset fun g hg => ?_, fun g h hgh => ?_, fun g h v w => ?_,
    fun g v hv => Prod.ext (n₁ g v.1 fun h w => ?_) (n₂ g v.2 fun h w => ?_)⟩
  · by_contra hne
    simp only [mem_union, mem_ofPred_eq, not_or, not_nontrivial_iff_subsingleton] at hne
    have := hne.1
    have := hne.2
    exact not_subsingleton_iff_nontrivial.2 hg inferInstance
  · refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
    simp [pairForm_apply, z₁ g h hgh, z₂ g h hgh]
  · simp [pairForm_apply, c₁ g h v.1 w.1, c₂ g h v.2 w.2]
  · simpa [pairForm_apply] using hv h (w, 0)
  · simpa [pairForm_apply] using hv h (0, w)

/-- Vectors without `a₁` and `b₂` pair to zero. -/
theorem pairForm_eq_zero (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂)
    {g h : ℤ} {v : PairResidual P₁ P₂ g} {w : PairResidual P₁ P₂ h}
    (hv : seamPart P₁ P₂ g v = 0) (hw : seamPart P₁ P₂ h w = 0) :
    pairForm b₁ b₂ g h v w = 0 := by
  rw [pairForm_apply,
    hb₁.apply_eq_zero (Or.inl ⟨congrArg Prod.fst hv, congrArg Prod.fst hw⟩),
    hb₂.apply_eq_zero (Or.inr ⟨congrArg Prod.snd hv, congrArg Prod.snd hw⟩), add_zero]

/-- A vector orthogonal to those without `a₁` and `b₂` is without them. -/
theorem seamPart_eq_zero_of_orthogonal (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) {g : ℤ} {v : PairResidual P₁ P₂ g}
    (hv : ∀ h w, seamPart P₁ P₂ h w = 0 → pairForm b₁ b₂ g h v w = 0) :
    seamPart P₁ P₂ g v = 0 := by
  refine Prod.ext (hb₁.fst_eq_zero fun q y => ?_) (hb₂.snd_eq_zero fun p x => ?_)
  · have h := hv _ ((residualB P₁ q y, 0) : PairResidual P₁ P₂ _) (Prod.ext rfl rfl)
    rwa [pairForm_apply, map_zero, add_zero] at h
  · have h := hv _ ((0, residualA P₂ p x) : PairResidual P₁ P₂ _) (Prod.ext rfl rfl)
    rwa [pairForm_apply, map_zero, zero_add] at h

namespace BoundaryGluing

variable (G : BoundaryGluing P₁ P₂ P)

variable (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂)

include hb₁ hb₂ in
/-- **The differential of the seam exists and is unique.** -/
theorem exists_unique_seamDifferential (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂) :
    ∃! D, IsFormDifferential (pairForm b₁ b₂) (seamForm G G₁ G₂) D := by
  refine (existsUnique_congr fun D => ?_).2 ((isOddSymplectic_pairForm hb₁.isOddSymplectic
    hb₂.isOddSymplectic).exists_unique_differential G.seamBilin
      fun g h => G.seamBilin_eq_zero_of_add_ne)
  simp only [IsFormDifferential, seamForm_eq]

variable {D : ∀ g k, PairResidual P₁ P₂ g →ₗ[ℝ] PairResidual P₁ P₂ k}
  (hD : ∀ g k, k ≠ g - 1 → D g k = 0)
  (hDQ : ∀ g h v w, pairForm b₁ b₂ (g - 1) h (D g (g - 1) v) w = G.seamBilin g h v w)

include hb₁ hb₂ hDQ in
/-- The values of the differential are without `a₁` and `b₂`. -/
theorem seamPart_differential (g : ℤ) (v : PairResidual P₁ P₂ g) :
    seamPart P₁ P₂ (g - 1) (D g (g - 1) v) = 0 :=
  seamPart_eq_zero_of_orthogonal hb₁ hb₂ fun h w hw =>
    (hDQ g h v w).trans (G.seamBilin_eq_zero_of_seamPart (Or.inr hw))

include hb₁ hb₂ hD hDQ in
/-- **The differential squares to zero.** -/
theorem seamDifferential_sq (g k l : ℤ) (v : PairResidual P₁ P₂ g) :
    D k l (D g k v) = 0 := by
  by_cases hk : k = g - 1
  swap
  · rw [hD g k hk, LinearMap.zero_apply, map_zero]
  by_cases hl : l = k - 1
  swap
  · rw [hD k l hl, LinearMap.zero_apply]
  subst hk hl
  refine (isOddSymplectic_pairForm hb₁.isOddSymplectic hb₂.isOddSymplectic).eq_zero_of_forall
    fun h w => ?_
  rw [hDQ]
  exact G.seamBilin_eq_zero_of_seamPart
    (Or.inl (G.seamPart_differential hb₁ hb₂ hDQ g v))

include hDQ in
/-- The pairing with the differential is graded symmetric. -/
theorem differential_symm (g h : ℤ) (v : PairResidual P₁ P₂ g) (w : PairResidual P₁ P₂ h)
    (h0 : pairForm b₁ b₂ (g - 1) h (D g (g - 1) v) w = 0) :
    pairForm b₁ b₂ (h - 1) g (D h (h - 1) w) v = 0 := by
  rw [hDQ] at h0 ⊢
  rw [seamBilin_symm, h0, mul_zero]

variable {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
  (hb : IsResidualPairing P b) (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)
  {resA : ∀ p, P.closedA p →ₗ[ℝ] P₁.closedA p}
  {rA : ∀ p, P.cohomologyA p →ₗ[ℝ] P₁.cohomologyA p}
  (hresA : ∀ p α, (resA p α).1.1 =
    pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1)
  (hrA : ∀ p α, rA p (P.classA p α) = P₁.classA p (resA p α))
  {resB : ∀ q, P.closedB q →ₗ[ℝ] P₂.closedB q}
  {rB : ∀ q, P.cohomologyB q →ₗ[ℝ] P₂.cohomologyB q}
  (hresB : ∀ q β, (resB q β).1.1 =
    pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1)
  (hrB : ∀ q β, rB q (P.classB q β) = P₂.classB q (resB q β))

include hΦ hresA hrA in
/-- The `a₁` of a compatible identification is restriction to the first piece. -/
theorem compA_identification (g : ℤ) (p : ℕ) (x : ResidualFields P g) :
    compA P₁ g p (Φ g x).1 = rA p (compA P g p x) := by
  have key := residual_ext P (X := fun _ => P₁.cohomologyA p)
    (f := fun g => (compA P₁ g p).comp ((LinearMap.fst ℝ _ _).comp (Φ g)))
    (f' := fun g => (rA p).comp (compA P g p)) (fun p' x => ?_) fun q y => ?_
  · exact LinearMap.congr_fun (congrFun key g) x
  · show compA P₁ (1 - p') p (Φ _ (residualA P p' x)).1 = rA p (compA P (1 - p') p _)
    by_cases hp : p = p'
    · subst hp
      obtain ⟨α, rfl⟩ := classA_surjective P _ x
      rw [compA_residualA_self, hrA, compA_apply (by ring)]
      exact (hΦ.2.2.2.1 p α (resA p α) (hresA p α)).1
    · rw [compA_residualA_of_ne P hp, map_zero, compA, dif_neg (by omega), LinearMap.zero_apply]
  · show compA P₁ _ p (Φ _ (residualB P q y)).1 = rA p (compA P _ p (residualB P q y))
    rw [compA_residualB, map_zero, compA_eq_zero _ (hΦ.2.2.1 _ _ rfl).1]

include hΦ hresB hrB in
/-- The `b₂` of a compatible identification is restriction to the second piece. -/
theorem compB_identification (g : ℤ) (q : ℕ) (x : ResidualFields P g) :
    compB P₂ g q (Φ g x).2 = rB q (compB P g q x) := by
  have key := residual_ext P (X := fun _ => P₂.cohomologyB q)
    (f := fun g => (compB P₂ g q).comp ((LinearMap.snd ℝ _ _).comp (Φ g)))
    (f' := fun g => (rB q).comp (compB P g q)) (fun p y => ?_) fun q' y => ?_
  · exact LinearMap.congr_fun (congrFun key g) x
  · show compB P₂ _ q (Φ _ (residualA P p y)).2 = rB q (compB P _ q (residualA P p y))
    rw [compB_residualA, map_zero, compB_eq_zero _ (hΦ.2.1 _ _ rfl).2]
  · show compB P₂ _ q (Φ _ (residualB P q' y)).2 = rB q (compB P _ q _)
    by_cases hq : q = q'
    · subst hq
      obtain ⟨β, rfl⟩ := classB_surjective P _ y
      rw [compB_residualB_self, hrB, compB_apply (by ring)]
      exact (hΦ.2.2.2.2 q β (resB q β) (hresB q β)).1
    · rw [compB_residualB_of_ne P hq, map_zero, compB, dif_neg (by omega), LinearMap.zero_apply]

include hresA hrA in
/-- A class of `H(M, ∂₂M)` orthogonal to the classes dying on the first piece dies on the second. -/
theorem eq_zero_of_orthogonal_kerA {p q : ℕ} (hpq : q + p = n + 1)
    (hresB : ∀ β, (resB q β).1.1 =
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1)
    (hrB : ∀ β, rB q (P.classB q β) = P₂.classB q (resB q β)) (y : P.cohomologyB q)
    (hy : ∀ x, rA p x = 0 → classPairing P p q y x = 0) : rB q y = 0 := by
  obtain ⟨β, rfl⟩ := classB_surjective P _ y
  refine eq_zero_of_classPairing_right P₂ hpq _ fun x => ?_
  obtain ⟨γ, rfl⟩ := classA_surjective P₂ _ x
  obtain ⟨θ, hθ, hpair⟩ := G.exists_extension₂ hpq γ
  have h0 : rA p (P.classA p θ) = 0 :=
    (hrA p θ).trans ((Submodule.Quotient.mk_eq_zero _ (x := resA p θ)).2 (by
      show (resA p θ).1.1 ∈ relativeExactForms (𝓡∂ (n + 1)) P₁.M (𝓡 n) P₁.incl P₁.aPart p
      rw [hresA]; exact hθ))
  rw [hrB, classPairing_apply, hresB, ← hpair β, ← classPairing_apply P]
  exact hy _ h0

include hresA hrA hresB hrB in
/-- A class of `H(M, ∂₁M)` orthogonal to the classes dying on the second piece dies on the
first. -/
theorem eq_zero_of_orthogonal_kerB {p q : ℕ} (hpq : q + p = n + 1) (x : P.cohomologyA p)
    (hx : ∀ y, rB q y = 0 → classPairing P p q y x = 0) : rA p x = 0 := by
  refine LinearMap.mem_ker.1 ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ x).1
    fun φ hφ => ?_)
  obtain ⟨y, rfl⟩ := surjective_classPairing P hpq φ
  exact hx y (G.eq_zero_of_orthogonal_kerA hresA hrA hpq (hresB q) (hrB q) y fun x' hx' =>
    (Submodule.mem_dualAnnihilator _).1 hφ x' (LinearMap.mem_ker.2 hx'))

include hb₁ hb₂ hDQ hΦ in
/-- The differential kills the image of a compatible identification. -/
theorem differential_identification (g : ℤ) (x : ResidualFields P g) :
    D g (g - 1) (Φ g x) = 0 := by
  choose resA rA hresA hrA using G.exists_restrictionA
  choose resB rB hresB hrB using G.exists_restrictionB
  refine (isOddSymplectic_pairForm hb₁.isOddSymplectic hb₂.isOddSymplectic).eq_zero_of_forall
    fun h w => ?_
  rw [hDQ, seamBilin_apply, G.seamLinear_eq_zero fun p q _ _ hpq => ?_,
    G.seamLinear_eq_zero fun p q _ _ hpq => ?_, mul_zero, add_zero]
  · rw [G.compA_identification hΦ hresA hrA]
    obtain ⟨α, hα⟩ := classA_surjective P p (compA P g p x)
    obtain ⟨β, hβ⟩ := classB_surjective P₂ q (compB P₂ h q w.2)
    rw [← hα, ← hβ, hrA, classSeamPairing_apply, hresA, G.pullback_seam₁]
    exact G.seam_eq_zero_of_restriction₁ hpq β α
  · rw [G.compB_identification hΦ hresB hrB]
    obtain ⟨α, hα⟩ := classA_surjective P₁ p (compA P₁ h p w.1)
    obtain ⟨β, hβ⟩ := classB_surjective P q (compB P g q x)
    rw [← hα, ← hβ, hrB, classSeamPairing_apply, hresB, G.pullback_seam₂]
    exact G.seam_eq_zero_of_restriction₂ hpq β α

include hDQ hresA hrA in
/-- The `a₁` of a cycle is a restriction. -/
theorem compA_mem_range_of_cycle {g : ℤ} {p : ℕ} (hp : (p : ℤ) = 1 - g)
    (w : PairResidual P₁ P₂ g) (hw : D g (g - 1) w = 0) :
    compA P₁ g p w.1 ∈ LinearMap.range (rA p) := by
  by_cases hpn : p ≤ n + 1
  swap
  · exact ⟨0, (map_zero _).trans (P₁.cohomologyA_eq_zero (by omega) _).symm⟩
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ => ?_
  obtain ⟨y, rfl⟩ := surjective_classPairing P₁ (q := n + 1 - p) (by omega) φ
  obtain ⟨η, rfl⟩ := classB_surjective P₁ _ y
  obtain ⟨α₁, hα₁⟩ := classA_surjective P₁ p (compA P₁ g p w.1)
  rw [← hα₁, classPairing_apply]
  refine G.orthogonal_of_seam₁ η α₁ (by omega) (fun α => ?_) fun l hl β₂ => ?_
  · rw [← hresA, ← classPairing_apply P₁, ← hrA]
    exact (Submodule.mem_dualAnnihilator _).1 hφ _ (LinearMap.mem_range_self _ _)
  · have h0 := hDQ g ((n : ℤ) - 1 - l) w
      ((0, residualB P₂ l (P₂.classB l β₂)) : PairResidual P₁ P₂ _)
    rw [hw, map_zero, LinearMap.zero_apply, seamBilin_apply,
      G.seamLinear_eq_zero fun p' q _ _ _ => by rw [map_zero, map_zero], zero_add,
      G.seamLinear_apply (q := l) (p := p) (by ring) hp, ← compA_apply hp, ← hα₁,
      ← compB_apply (v := residualB P₂ l (P₂.classB l β₂)), compB_residualB_self,
      classSeamPairing_apply] at h0
    refine (mul_eq_zero.1 ((mul_eq_zero.1 h0.symm).resolve_left ?_)).resolve_left ?_
    · exact fun h => one_ne_zero ((koszulSign_mul_self (R := ℝ) g _).symm.trans
        (by rw [h, mul_zero]))
    · simp [seamSign]

include hDQ hresB hrB in
/-- The `b₂` of a cycle is a restriction. -/
theorem compB_mem_range_of_cycle {g : ℤ} {q : ℕ} (hq : (q : ℤ) = (n : ℤ) - 1 - g)
    (w : PairResidual P₁ P₂ g) (hw : D g (g - 1) w = 0) :
    compB P₂ g q w.2 ∈ LinearMap.range (rB q) := by
  by_cases hqn : q ≤ n + 1
  swap
  · exact ⟨0, (map_zero _).trans (P₂.cohomologyB_eq_zero (by omega) _).symm⟩
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ => ?_
  obtain ⟨x, rfl⟩ := surjective_classPairing_flip P₂ (p := n + 1 - q) (by omega) φ
  obtain ⟨γ, rfl⟩ := classA_surjective P₂ _ x
  obtain ⟨β₂, hβ₂⟩ := classB_surjective P₂ q (compB P₂ g q w.2)
  rw [LinearMap.flip_apply, ← hβ₂, classPairing_apply]
  refine G.orthogonal_of_seam₂ β₂ γ (by omega) (fun β => ?_) fun l hl α₁ => ?_
  · rw [← hresB, ← classPairing_apply P₂, ← hrB]
    exact (Submodule.mem_dualAnnihilator _).1 hφ _ (LinearMap.mem_range_self _ _)
  · have h0 := hDQ g (1 - l) w ((residualA P₁ l (P₁.classA l α₁), 0) : PairResidual P₁ P₂ _)
    rw [hw, map_zero, LinearMap.zero_apply, seamBilin_apply,
      G.seamLinear_apply (q := q) (p := l) hq (by ring), ← compB_apply hq, ← hβ₂,
      ← compA_apply (v := residualA P₁ l (P₁.classA l α₁)), compA_residualA_self,
      classSeamPairing_apply,
      G.seamLinear_eq_zero (v := (residualA P₁ l (P₁.classA l α₁), 0))
        fun p q' _ _ _ => by rw [map_zero, map_zero, LinearMap.zero_apply],
      mul_zero, add_zero] at h0
    refine (mul_eq_zero.1 h0.symm).resolve_left ?_
    simp [seamSign]

include hDQ hΦ in
/-- The seam components of a cycle are those of a vector of the image of the identification. -/
theorem exists_seamPart_eq {g : ℤ} (w : PairResidual P₁ P₂ g) (hw : D g (g - 1) w = 0) :
    ∃ x : ResidualFields P g, seamPart P₁ P₂ g (w - Φ g x) = 0 := by
  choose resA rA hresA hrA using G.exists_restrictionA
  choose resB rB hresB hrB using G.exists_restrictionB
  choose xA hxA using fun k : {k : ℕ // (k : ℤ) = 1 - g} =>
    G.compA_mem_range_of_cycle hDQ hresA hrA k.2 w hw
  choose xB hxB using fun k : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - g} =>
    G.compB_mem_range_of_cycle hDQ hresB hrB k.2 w hw
  obtain ⟨x, hx₁, hx₂⟩ : ∃ x : ResidualFields P g, x.1 = xA ∧ x.2 = xB :=
    ⟨(xA, xB), rfl, rfl⟩
  refine ⟨x, ?_⟩
  rw [map_sub, sub_eq_zero]
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · refine (compA_apply k.2 w.1).symm.trans ((hxA k).symm.trans ?_)
    refine Eq.trans ?_ (compA_apply k.2 _)
    exact ((G.compA_identification hΦ hresA hrA g k.1 _).trans
      (congrArg (rA k.1) ((compA_apply k.2 x).trans (congrFun hx₁ k)))).symm
  · refine (compB_apply k.2 w.2).symm.trans ((hxB k).symm.trans ?_)
    refine Eq.trans ?_ (compB_apply k.2 _)
    exact ((G.compB_identification hΦ hresB hrB g k.1 _).trans
      (congrArg (rB k.1) ((compB_apply k.2 x).trans (congrFun hx₂ k)))).symm

include hb₁ hb₂ hb hDQ hΦ in
/-- A cycle orthogonal to the image of a compatible identification is without `a₁` and `b₂`. -/
theorem seamPart_eq_zero_of_cycle {g : ℤ} (w : PairResidual P₁ P₂ g) (hw : D g (g - 1) w = 0)
    (horth : ∀ h y, pairForm b₁ b₂ g h w (Φ h y) = 0) : seamPart P₁ P₂ g w = 0 := by
  choose resA rA hresA hrA using G.exists_restrictionA
  choose resB rB hresB hrB using G.exists_restrictionB
  obtain ⟨x, hx⟩ := G.exists_seamPart_eq hDQ hΦ w hw
  have hzero : ∀ h z, seamPart P₁ P₂ h (Φ h z) = 0 → residualPairing P g h x z = 0 := by
    intro h z hz
    rw [← hb.eq_residualPairing, ← hΦ.1]
    have e := pairForm_eq_zero hb₁ hb₂ hx hz
    rw [map_sub, LinearMap.sub_apply, horth, zero_sub, neg_eq_zero] at e
    exact e
  have hx' : seamPart P₁ P₂ g (Φ g x) = 0 := by
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · refine (compA_apply k.2 _).symm.trans ?_
      rw [G.compA_identification hΦ hresA hrA]
      by_cases hk : k.1 ≤ n + 1
      swap
      · rw [P.cohomologyA_eq_zero (by omega) (compA P g k.1 x), map_zero]
        rfl
      refine G.eq_zero_of_orthogonal_kerB hresA hrA hresB hrB
        (q := n + 1 - k.1) (by omega) _ fun y hy => ?_
      have e := hzero _ (residualB P (n + 1 - k.1) y) (Prod.ext
        (hΦ.2.2.1 _ _ rfl).1 (funext fun j => by
          refine (compB_apply j.2 _).symm.trans ?_
          rw [G.compB_identification hΦ hresB hrB]
          by_cases hj : j.1 = n + 1 - k.1
          · obtain ⟨j, hj'⟩ := j
            dsimp only at hj ⊢
            subst hj
            rw [compB_residualB_self, hy]
            rfl
          · rw [compB_residualB_of_ne P hj, map_zero]
            rfl))
      rw [residualPairing_residualB P x (Nat.sub_le _ _),
        show n + 1 - (n + 1 - k.1) = k.1 by omega] at e
      simpa using e
    · refine (compB_apply k.2 _).symm.trans ?_
      rw [G.compB_identification hΦ hresB hrB]
      by_cases hk : k.1 ≤ n + 1
      swap
      · rw [P.cohomologyB_eq_zero (by omega) (compB P g k.1 x), map_zero]
        rfl
      obtain ⟨p, hp, hkp⟩ : ∃ p, p ≤ n + 1 ∧ k.1 = n + 1 - p :=
        ⟨n + 1 - k.1, by omega, by omega⟩
      refine G.eq_zero_of_orthogonal_kerA hresA hrA (p := p) (by omega) (hresB _) (hrB _) _
        fun y hy => ?_
      have e := hzero _ (residualA P p y) (Prod.ext (funext fun j => by
          refine (compA_apply j.2 _).symm.trans ?_
          rw [G.compA_identification hΦ hresA hrA]
          by_cases hj : j.1 = p
          · obtain ⟨j, hj'⟩ := j
            dsimp only at hj ⊢
            subst hj
            rw [compA_residualA_self, hy]
            rfl
          · rw [compA_residualA_of_ne P hj, map_zero]
            rfl) (hΦ.2.1 _ _ rfl).2)
      rw [residualPairing_residualA P x hp, ← hkp] at e
      simpa using e
  rw [map_sub, hx', sub_zero] at hx
  exact hx

include hb₁ hb₂ hb hDQ hΦ in
/-- The cycles are the image of a compatible identification and the boundaries. -/
theorem ker_differential_le (g : ℤ) :
    LinearMap.ker (D g (g - 1)) ≤ LinearMap.range (Φ g) ⊔ LinearMap.range (D (g + 1) g) := by
  intro v hv
  have hS := isOddSymplectic_pairForm hb₁.isOddSymplectic hb₂.isOddSymplectic
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ v).1 fun φ hφ => ?_
  rw [Submodule.dualAnnihilator_sup_eq] at hφ
  obtain ⟨hφ₁, hφ₂⟩ := Submodule.mem_inf.1 hφ
  obtain ⟨w, hw⟩ := hS.exists_pairing_eq (g := g) (h := -1 - g) (by ring) φ
  have hwD : D (-1 - g) (-1 - g - 1) w = 0 := by
    refine hS.eq_zero_of_forall fun h u => ?_
    by_cases hh : h = g + 1
    · subst hh
      refine differential_symm G hDQ (g + 1) (-1 - g) u w ?_
      have e : ∀ k, k = g → pairForm b₁ b₂ k (-1 - g) (D (g + 1) k u) w = 0 := by
        rintro k rfl
        rw [hw]
        exact (Submodule.mem_dualAnnihilator _).1 hφ₂ _ (LinearMap.mem_range_self _ _)
      exact e _ (by ring)
    · rw [hS.2.2.1 _ _ (by omega)]
      rfl
  have hworth : ∀ h y, pairForm b₁ b₂ (-1 - g) h w (Φ h y) = 0 := by
    intro h y
    by_cases hh : h = g
    · subst hh
      rw [hS.2.2.2.1, hw]
      exact (Submodule.mem_dualAnnihilator _).1 hφ₁ _ (LinearMap.mem_range_self _ _)
    · rw [hS.2.2.1 _ _ (by omega)]
      rfl
  have hw0 := G.seamPart_eq_zero_of_cycle hb₁ hb₂ hDQ hb hΦ w hwD hworth
  obtain ⟨x, hx⟩ := G.exists_seamPart_eq hDQ hΦ v hv
  have e := pairForm_eq_zero hb₁ hb₂ hx hw0
  rw [map_sub, LinearMap.sub_apply, hw, hS.2.2.2.1, hworth, sub_zero] at e
  exact e

end BoundaryGluing

theorem mem_orthogonal {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
    {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {W : ∀ g, Submodule ℝ (V g)} {g : ℤ} {v : V g} :
    v ∈ orthogonal b W g ↔ ∀ h, ∀ w ∈ W h, b g h v w = 0 := by
  simp [orthogonal, Submodule.mem_iInf]

namespace BoundaryGluing

variable (G : BoundaryGluing P₁ P₂ P) (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂)
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
  (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b)
  {D : ∀ g k, PairResidual P₁ P₂ g →ₗ[ℝ] PairResidual P₁ P₂ k}
  (hD : IsFormDifferential (pairForm b₁ b₂) (seamForm G G₁ G₂) D)

include hD in
theorem differential_apply (g h : ℤ) (v : PairResidual P₁ P₂ g) (w : PairResidual P₁ P₂ h) :
    pairForm b₁ b₂ (g - 1) h (D g (g - 1) v) w = G.seamBilin g h v w :=
  (hD.2 g h v w).trans (G.seamForm_eq G₁ G₂ g h v w)

include hb₁ hb₂ hD in
/-- The differential of the seam squares to zero. -/
theorem seamDifferential_comp_self (g k l : ℤ) : (D k l).comp (D g k) = 0 :=
  LinearMap.ext fun v =>
    G.seamDifferential_sq hb₁ hb₂ hD.1 (G.differential_apply G₁ G₂ hD) g k l v

variable {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}
  (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)

include hb₁ hb₂ hb hD hΦ in
/-- **A compatible identification lifts the cohomology**, and the orthogonal of its image is an
acyclic complex. -/
theorem seam_complex (g : ℤ) :
    let V'' := orthogonal (pairForm b₁ b₂) fun g => LinearMap.range (Φ g)
    Function.Injective (Φ g) ∧
      LinearMap.ker (D g (g - 1)) = LinearMap.range (Φ g) ⊔ LinearMap.range (D (g + 1) g) ∧
      Disjoint (LinearMap.range (Φ g)) (LinearMap.range (D (g + 1) g)) ∧
      IsCompl (LinearMap.range (Φ g)) (V'' g) ∧
      V'' g ⊓ LinearMap.ker (D g (g - 1)) = (V'' (g + 1)).map (D (g + 1) g) := by
  intro V''
  have hQ := G.differential_apply G₁ G₂ hD
  have hS := isOddSymplectic_pairForm hb₁.isOddSymplectic hb₂.isOddSymplectic
  have hS₀ := hb.isOddSymplectic
  have hsym := G.differential_symm hQ
  have hsq := G.seamDifferential_sq hb₁ hb₂ hD.1 hQ
  have hΦD := G.differential_identification hb₁ hb₂ hQ hΦ
  have hker := G.ker_differential_le hb₁ hb₂ hQ hb hΦ
  have hW : ∀ g v, v ∈ V'' g ↔ ∀ h y, pairForm b₁ b₂ g h v (Φ h y) = 0 := fun g v =>
    mem_orthogonal.trans ⟨fun H h y => H h _ ⟨y, rfl⟩, fun H h _ ⟨y, hy⟩ => hy ▸ H h y⟩
  have hsub : LinearMap.range (D (g + 1) g) ≤ V'' g :=
    IsOddSymplectic.range_le_orthogonal hsym hΦD hW g
  have hcompl := IsOddSymplectic.isCompl_orthogonal_range hS hS₀ hΦ.1 hW g
  refine ⟨IsOddSymplectic.injective_of_preserves hS₀ hΦ.1 g,
    le_antisymm (hker g) (sup_le ?_ ?_), hcompl.disjoint.mono_right hsub, hcompl, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hΦD g x
  · rintro _ ⟨y, rfl⟩
    exact hsq _ _ _ y
  · rw [IsOddSymplectic.orthogonal_inf_ker hS₀ hsym hsq hΦ.1 hΦD hW hker g,
      IsOddSymplectic.map_orthogonal_eq_range hS hS₀ hΦ.1 hΦD hW g]

include hb₁ hb₂ hb hD hΦ in
/-- **Lagrangians of the orthogonal with nondegenerate form exist.** -/
theorem exists_seamLagrangian :
    let V'' := orthogonal (pairForm b₁ b₂) fun g => LinearMap.range (Φ g)
    ∃ L, IsLagrangianIn (pairForm b₁ b₂) L V'' ∧
      ∀ g, ∀ v ∈ L g, (∀ h, ∀ w ∈ L h, seamForm G G₁ G₂ g h v w = 0) → v = 0 := by
  intro V''
  have hQ := G.differential_apply G₁ G₂ hD
  have hS₀ := hb.isOddSymplectic
  have hW : ∀ g v, v ∈ V'' g ↔ ∀ h y, pairForm b₁ b₂ g h v (Φ h y) = 0 := fun g v =>
    mem_orthogonal.trans ⟨fun H h y => H h _ ⟨y, rfl⟩, fun H h _ ⟨y, hy⟩ => hy ▸ H h y⟩
  obtain ⟨L, hLW, hL, hnd⟩ :=
    (isOddSymplectic_pairForm hb₁.isOddSymplectic hb₂.isOddSymplectic).exists_lagrangian hS₀
      (G.differential_symm hQ) (G.seamDifferential_sq hb₁ hb₂ hD.1 hQ) hΦ.1
      (G.differential_identification hb₁ hb₂ hQ hΦ) hW
      (G.ker_differential_le hb₁ hb₂ hQ hb hΦ)
  refine ⟨L, fun g => ⟨hLW g, le_antisymm (fun v hv => (hL g v hv.2).1 (mem_orthogonal.1 hv.1))
    fun v hv => ⟨mem_orthogonal.2 ((hL g v (hLW g hv)).2 hv), hLW g hv⟩⟩,
    fun g v hv h0 => hnd g v hv fun h w hw => (hD.2 g h v w).trans (h0 h w hw)⟩

end BoundaryGluing

end BVBFV
