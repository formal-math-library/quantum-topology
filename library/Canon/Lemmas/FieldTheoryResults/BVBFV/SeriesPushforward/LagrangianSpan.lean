/-
Lagrangian frames of graded Lagrangian subspaces.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.CriticalSection

/-!
# Frames of graded Lagrangian subspaces

A vector has an orthogonal projection to the image of a symplectic embedding.  Homogeneous vectors
that span a Lagrangian subspace of the orthogonal of the image contain a basis of it, and this basis
has homogeneous dual vectors in the orthogonal: the subspace has a Lagrangian frame.

## Main definitions and results

* `FieldTheoryResults.BVBFV.projectionCoordinate`: the coordinates of the projection.
* `FieldTheoryResults.BVBFV.exists_isLagrangianFrame`: the frame.

This file contains lemmas and an auxiliary definition only.
-/

open Module QuantisationTheory.BVBFV
open scoped Classical

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n : ℕ} {ι ρ ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ'] {deg : ρ → ℕ}
  {deg' : ρ' → ℕ} {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ}

omit [Fintype ι] [Fintype ρ] in
/-- Coordinates are paired only if their degrees have the sum `-1`. -/
theorem coordinateDegree_add_eq {y z : Bool × ι × ρ} (h : pairingMatrix n deg y z ≠ 0) :
    coordinateDegree deg y + coordinateDegree deg z = -1 := by
  obtain rfl : z = (!y.1, y.2) := by_contra fun hz => h (if_neg hz)
  obtain ⟨k, i, t⟩ := y
  cases k <;> simp [coordinateDegree]

/-- The coordinates of the orthogonal projection of a vector to the image of an embedding. -/
def projectionCoordinate (n : ℕ) (deg : ρ → ℕ) (deg' : ρ' → ℕ)
    (M : Bool × ι × ρ' → Bool × ι × ρ → ℝ) : (Bool × ι × ρ → ℝ) →ₗ[ℝ] Bool × ι × ρ' → ℝ :=
  LinearMap.pi fun x => ∑ z, pairingMatrix n deg' z x • (pairingForm deg n).flip (M z)

theorem projectionCoordinate_apply (v : Bool × ι × ρ → ℝ) (x : Bool × ι × ρ') :
    projectionCoordinate n deg deg' M v x =
      ∑ z, pairingMatrix n deg' z x * coordinatePairing n deg v (M z) := by
  simp [projectionCoordinate, pairingForm_apply]

/-- The coordinates pair as the vector does with the image. -/
theorem sum_projectionCoordinate_mul (v : Bool × ι × ρ → ℝ) (z : Bool × ι × ρ') :
    ∑ x, projectionCoordinate n deg deg' M v x * pairingMatrix n deg' x z =
      coordinatePairing n deg v (M z) := by
  have h := congrFun (congrFun (Matrix.mul_assoc (Matrix.of fun (_ : Unit) z =>
    coordinatePairing n deg v (M z)) (pairingMatrix (ι := ι) n deg') (pairingMatrix n deg')) ()) z
  rw [pairingMatrix_mul_self n deg', Matrix.mul_one] at h
  refine Eq.trans (Finset.sum_congr rfl fun x _ => congrArg (· * _) ?_) h
  rw [projectionCoordinate_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- A homogeneous vector has homogeneous coordinates. -/
theorem projectionCoordinate_eq_zero (hM : IsSymplecticEmbedding n deg deg' M)
    {v : Bool × ι × ρ → ℝ} {d : ℤ} (hv : ∀ y, coordinateDegree deg y ≠ d → v y = 0)
    (x : Bool × ι × ρ') (hx : coordinateDegree deg' x ≠ d) :
    projectionCoordinate n deg deg' M v x = 0 := by
  rw [projectionCoordinate_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases h : pairingMatrix n deg' z x = 0
  · rw [h, zero_mul]
  · have := coordinateDegree_add_eq h
    rw [coordinatePairing_eq_zero n deg (by omega) hv (hM.1 z), mul_zero]

/-- The difference of a vector and its projection is orthogonal to the image. -/
theorem coordinatePairing_sub_image (hM : IsSymplecticEmbedding n deg deg' M)
    (v : Bool × ι × ρ → ℝ) (z : Bool × ι × ρ') :
    coordinatePairing n deg (v - ∑ x, projectionCoordinate n deg deg' M v x • M x) (M z) = 0 := by
  have hMM : ∀ x, pairingForm deg n (M x) (M z) = pairingMatrix n deg' x z := fun x =>
    coordinatePairing_rows hM x z
  show pairingForm deg n _ _ = 0
  rw [LinearMap.map_sub₂, sub_eq_zero, pairingForm_apply,
    ← sum_projectionCoordinate_mul (deg' := deg')]
  simp [hMM]

/-- A vector of the image is the combination of the rows with its coordinates. -/
theorem projectionCoordinate_sum (hM : IsSymplecticEmbedding n deg deg' M) (w : Bool × ι × ρ' → ℝ) :
    projectionCoordinate n deg deg' M (∑ x, w x • M x) = w := by
  funext x
  have hMM : ∀ x z, pairingForm deg n (M x) (M z) = pairingMatrix n deg' x z :=
    coordinatePairing_rows hM
  have h := congrFun
    (Matrix.vecMul_vecMul w (pairingMatrix (ι := ι) n deg') (pairingMatrix n deg')) x
  rw [pairingMatrix_mul_self n deg', Matrix.vecMul_one] at h
  refine Eq.trans ?_ h
  rw [projectionCoordinate_apply]
  refine Finset.sum_congr rfl fun z _ => (mul_comm _ _).trans (congrArg (· * _) ?_)
  show pairingForm deg n _ _ = _
  simp [hMM, Matrix.vecMul, dotProduct]

/-- Every linear function is the pairing with a vector. -/
theorem exists_coordinatePairing_eq (φ : (Bool × ι × ρ → ℝ) →ₗ[ℝ] ℝ) :
    ∃ g, ∀ v, coordinatePairing n deg v g = φ v := by
  have hB : (pairingForm (ι := ι) deg n).Nondegenerate :=
    ⟨fun v hv => eq_zero_of_coordinatePairing_eq_zero (n := n) deg hv,
      fun v hv => eq_zero_of_coordinatePairing_eq_zero (n := n) deg fun w =>
        (coordinatePairing_symm deg v w).trans (hv w)⟩
  exact ⟨((pairingForm deg n).toDual hB).symm φ, fun v => (coordinatePairing_symm deg _ _).trans
    (LinearMap.BilinForm.apply_toDual_symm_apply (hB := hB) φ v)⟩

/-- Independent homogeneous vectors have homogeneous dual vectors for the pairing. -/
theorem exists_homogeneous_dual {m : ℕ} {de : Fin m → ℤ} {e : Fin m → Bool × ι × ρ → ℝ}
    (he : ∀ r y, coordinateDegree deg y ≠ de r → e r y = 0) (hli : LinearIndependent ℝ e) :
    ∃ g : Fin m → Bool × ι × ρ → ℝ,
      (∀ s y, coordinateDegree deg y ≠ -1 - de s → g s y = 0) ∧
        ∀ r s, coordinatePairing n deg (e r) (g s) = if r = s then 1 else 0 := by
  obtain ⟨φ, hφ⟩ := (Fintype.linearCombination ℝ e).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 hli))
  have hφe : ∀ r s, φ (e r) s = if r = s then 1 else 0 := fun r s => by
    have h := congrFun (LinearMap.congr_fun hφ (Pi.single r 1)) s
    rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul] at h
    rw [h, LinearMap.id_apply, Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  choose g hg using fun s =>
    exists_coordinatePairing_eq (n := n) (deg := deg) (LinearMap.proj s ∘ₗ φ)
  refine ⟨fun s y => if coordinateDegree deg y = -1 - de s then g s y else 0,
    fun s y hy => if_neg hy, fun r s => ?_⟩
  by_cases hrs : de r = de s
  · rw [← hφe]
    refine Eq.trans ?_ (hg s (e r))
    rw [← pairingMatrix_apply_pairing, ← pairingMatrix_apply_pairing]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    by_cases hy : coordinateDegree deg y = de r
    · by_cases hQ : pairingMatrix n deg y z = 0
      · simp [hQ]
      · have hz : coordinateDegree deg z = -1 - de s := by
          have := coordinateDegree_add_eq hQ
          omega
        simp [hz]
    · simp [he r y hy]
  · rw [if_neg fun h => hrs (congrArg de h)]
    exact coordinatePairing_eq_zero n deg (by omega) (he r) fun y hy => if_neg hy

/-- **Homogeneous vectors that span a Lagrangian subspace of the orthogonal contain a basis of it
that belongs to a frame.** -/
theorem exists_isLagrangianFrame (hM : IsSymplecticEmbedding n deg deg' M) {k : ℕ} {du : Fin k → ℤ}
    {u : Fin k → Bool × ι × ρ → ℝ} (hdeg : ∀ r y, coordinateDegree deg y ≠ du r → u r y = 0)
    (horth : ∀ r x, coordinatePairing n deg (u r) (M x) = 0)
    (hiso : ∀ r s, coordinatePairing n deg (u r) (u s) = 0)
    (hmax : ∀ v, (∀ x, coordinatePairing n deg v (M x) = 0) →
      (∀ r, coordinatePairing n deg v (u r) = 0) → v ∈ Submodule.span ℝ (Set.range u)) :
    ∃ (m : ℕ) (c : Fin m → Fin k) (f : Fin m → Bool × ι × ρ → ℝ),
      IsLagrangianFrame n deg M (Submodule.span ℝ (Set.range u)) (du ∘ c) (u ∘ c) f := by
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℝ u
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  set c : Fin (Fintype.card κ) → Fin k := a ∘ (Fintype.equivFin κ).symm with hc
  have hrange : Set.range (u ∘ c) = Set.range (u ∘ a) := by
    rw [hc, ← Function.comp_assoc]
    exact (Fintype.equivFin κ).symm.surjective.range_comp _
  have hsp' : Submodule.span ℝ (Set.range (u ∘ c)) = Submodule.span ℝ (Set.range u) := by
    rw [hrange, hsp]
  obtain ⟨g, hg, hgd⟩ := exists_homogeneous_dual (n := n) (deg := deg) (de := du ∘ c) (e := u ∘ c)
    (fun r => hdeg (c r)) (hli.comp _ (Fintype.equivFin κ).symm.injective)
  set f : Fin (Fintype.card κ) → Bool × ι × ρ → ℝ := fun s =>
    g s - ∑ x, projectionCoordinate n deg deg' M (g s) x • M x with hf
  have horth' : ∀ r v, (∀ x, coordinatePairing n deg v (M x) = 0) →
    coordinatePairing n deg v (f r) = coordinatePairing n deg v (g r) := fun r v hv => by
    have hv' : ∀ x, pairingForm deg n v (M x) = 0 := hv
    show pairingForm deg n v _ = pairingForm deg n v _
    simp [hf, hv']
  have hdual : ∀ r s, coordinatePairing n deg (u (c r)) (f s) = if r = s then 1 else 0 :=
    fun r s => (horth' s _ (horth (c r))).trans (hgd r s)
  have hfM : ∀ s x, coordinatePairing n deg (f s) (M x) = 0 := fun s x =>
    coordinatePairing_sub_image hM (g s) x
  refine ⟨_, c, f, hsp', fun r y => ⟨hdeg (c r) y, fun hy => ?_⟩,
    fun r x => ⟨horth (c r) x, hfM r x⟩, fun r s => ⟨hiso _ _, hdual r s⟩, ?_⟩
  · simp only [hf, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hg r y hy, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : coordinateDegree deg' x = -1 - (du ∘ c) r
    · rw [hM.1 x y (hx ▸ hy), mul_zero]
    · rw [projectionCoordinate_eq_zero hM (hg r) x hx, zero_mul]
  · refine eq_top_iff.2 fun w _ => ?_
    set w₁ := w - ∑ x, projectionCoordinate n deg deg' M w x • M x with hw₁
    set w₂ := w₁ - ∑ s, coordinatePairing n deg (u (c s)) w₁ • f s with hw₂
    have hmem : w₂ ∈ Submodule.span ℝ (Set.range (u ∘ c)) := by
      have hker : Submodule.span ℝ (Set.range u) ≤ LinearMap.ker (pairingForm deg n w₂) := by
        rw [← hsp', Submodule.span_le]
        rintro _ ⟨r, rfl⟩
        have hd : ∀ s, pairingForm deg n (f s) (u (c r)) = if r = s then 1 else 0 := fun s =>
          (coordinatePairing_symm deg _ _).trans (hdual r s)
        refine LinearMap.mem_ker.2 ?_
        rw [hw₂, LinearMap.map_sub₂, sub_eq_zero]
        refine (coordinatePairing_symm deg _ _).trans ?_
        simp [hd]
      rw [hsp']
      refine hmax w₂ (fun x => ?_) fun r =>
        LinearMap.mem_ker.1 (hker (Submodule.subset_span ⟨r, rfl⟩))
      have hf0 : ∀ s, pairingForm deg n (f s) (M x) = 0 := fun s => hfM s x
      have h1 : pairingForm deg n w₁ (M x) = 0 := coordinatePairing_sub_image hM w x
      show pairingForm deg n _ _ = 0
      simp [hw₂, h1, hf0]
    have hw : w = (∑ x, projectionCoordinate n deg deg' M w x • M x + w₂) +
        ∑ s, coordinatePairing n deg (u (c s)) w₁ • f s := by
      rw [hw₂, hw₁]; abel
    rw [hw]
    refine add_mem (add_mem (Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ?_) ?_)
      (Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_)
    · exact Submodule.subset_span (Or.inl (Or.inl ⟨x, rfl⟩))
    · exact Submodule.span_mono (fun _ h => Or.inl (Or.inr h)) hmem
    · exact Submodule.subset_span (Or.inr ⟨s, rfl⟩)

end FieldTheoryResults.BVBFV
