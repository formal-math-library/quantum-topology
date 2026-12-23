/-
Labels of a path of perturbations that is changed on a set of maps.
-/
import Canon.Lemmas.BareCurves.Exact.Basic
import Canon.Lemmas.BareCurves.Exact.BranchLimits
import Canon.Lemmas.BareCurves.Labels.Family

/-!
# Copies of labels

A path of perturbations is changed on an open set of maps only.  Elsewhere each branch may be
repeated, and keeps its labels.  Together with the labels of the new part these are labels again.

## Main definition

* `BareCurves.Labels.copies`: the labels of repeated branches.

## Main result

* `BareCurves.Family.exists_isLabelledBy_append`: old and new labels together.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- An order of branches that are repeated. -/
def copiesPerm {N N' m : ℕ} (e : Fin N' ≃ Fin N × Fin m) (π : Equiv.Perm (Fin N)) :
    Equiv.Perm (Fin N') :=
  e.symm.permCongr (π.prodCongr (.refl _))

@[simp]
theorem apply_copiesPerm {N N' m : ℕ} (e : Fin N' ≃ Fin N × Fin m) (π : Equiv.Perm (Fin N))
    (k : Fin N') : e (copiesPerm e π k) = (π (e k).1, (e k).2) := by
  simp [copiesPerm, Equiv.permCongr_apply, Prod.map]

/-- The distance of multiples. -/
theorem norm_smul_sub_smul_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {b b' : ℝ}
    (hb : b ∈ Icc (0 : ℝ) 1) (x x' : F) : ‖b' • x' - b • x‖ ≤ |b' - b| * ‖x'‖ + ‖x' - x‖ := by
  rw [show b' • x' - b • x = (b' - b) • x' + b • (x' - x) by rw [sub_smul, smul_sub]; abel]
  refine (norm_add_le _ _).trans (add_le_add (norm_smul _ _).le ?_)
  rw [norm_smul, Real.norm_of_nonneg hb.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hb.2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **The labels of repeated branches.** -/
def Labels.copies {T : Type} [TopologicalSpace T] {σ : T → SymplecticForm 𝓘(ℝ, E) X}
    {J : T → EndoField E X} {L : Set X} {N N' m : ℕ} {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (D : Labels σ J L N F) (e : Fin N' ≃ Fin N × Fin m) :
    Labels σ J L N' F where
  label t u k := D.label t u (e k).1
  contMDiff t u k := D.contMDiff t u _
  continuity t u P O hO hP ε hε := by
    filter_upwards [D.continuity t u P O hO hP ε hε] with q ⟨π, hπ⟩
    exact ⟨copiesPerm e π, fun k p hp => by simpa using hπ (e k).1 p hp⟩

variable {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : ℝ → EndoField E X} {L : Set X}
  [FiniteDimensional ℝ E]

/-- **Old and new labels.**  Where `f` is small, the family `Γ'` has the branches of `Γ`, each of
them repeated, and where `ρ` is positive, it is given by new labels.  Multiples of the old labels
and of the new ones that vanish elsewhere are labels of `Γ'`. -/
theorem Family.exists_isLabelledBy_append (hJ : ∀ t, IsAlmostComplexStructure (J t))
    (hσ : ∀ t, (σ t).IsTamed (J t)) (hJ₀ : ∀ t, IsAlmostComplexStructure (J₀ t))
    (hJ₀' : ∀ t, ∀ K, IsCompact K → ∀ ε > 0, ∀ᶠ s in 𝓝 t, ∀ x ∈ K,
      IsWithin (σ t) (J t) ε x (J₀ s x) (J₀ t x)) {Γ Γ' : Family σ J J₀ L} {m : ℕ}
    (e : Fin Γ'.number ≃ Fin Γ.number × Fin m) {N : ℕ} {D : Labels σ J L Γ.number (Fin N → ℝ)}
    (hD : Γ.IsLabelledBy D) {B : ℝ} (hB : ∀ t u k p, ‖D.label t u k p‖ ≤ B)
    {f : ℝ → BareMap L → ℝ} (hf : IsMapContinuous σ J L f)
    (hΓ : ∀ t u, f t u < 1 / 4 → ∀ k, Γ'.branch t u k = Γ.branch t u (e k).1) {O : Set X}
    {ρ : ℝ → BareMap L → ℝ} (hρ : IsMapContinuous σ J L ρ) {N' : ℕ} {R' : Fin N' → EndoField E X}
    {W' : Fin N' → Set X} {D' : Labels σ J L Γ'.number (Fin N' → ℝ)}
    (hg : Γ'.IsGivenBy O ρ R' W' D') (hfρ : ∀ t u, 0 < ρ t u → 1 / 4 ≤ f t u)
    {b b' : ℝ → BareMap L → ℝ} (hb : IsMapContinuous σ J L b) (hb' : IsMapContinuous σ J L b')
    (hb1 : ∀ t u, b t u ∈ Icc (0 : ℝ) 1 ∧ b' t u ∈ Icc (0 : ℝ) 1)
    (hb0 : ∀ t u, 1 / 8 ≤ f t u → b t u = 0) {c : ℝ} (hc : 0 < c)
    (hb0' : ∀ t u, ρ t u ≤ c → b' t u = 0) :
    ∃ D₁ : Labels σ J L Γ'.number (Fin (N + N') → ℝ), Γ'.IsLabelledBy D₁ ∧ ∀ t u k p,
      D₁.label t u k p =
        Fin.append (b t u • D.label t u (e k).1 p) (b' t u • D'.label t u k p) := by
  obtain ⟨r, hr, hr'⟩ := hg.exists_isUnit
  have hB' (t u k p) : ‖D'.label t u k p‖ ≤ r⁻¹ := (hr' t u k p _ (by simpa using hr.le)).1
  let g (t : ℝ) (u : BareMap L) (k : Fin Γ'.number) (p : u.carrier) : Fin (N + N') → ℝ :=
    Fin.append (b t u • D.label t u (e k).1 p) (b' t u • D'.label t u k p)
  have hnorm {t t' : ℝ} {u u' : BareMap L} {k k'} {p : u.carrier} {p' : u'.carrier} {ε : ℝ}
      (hε : 0 ≤ ε)
      (h1 : ‖b t' u' • D.label t' u' (e k').1 p' - b t u • D.label t u (e k).1 p‖ ≤ ε)
      (h2 : ‖b' t' u' • D'.label t' u' k' p' - b' t u • D'.label t u k p‖ ≤ ε) :
      ‖g t' u' k' p' - g t u k p‖ ≤ ε := by
    refine (pi_norm_le_iff_of_nonneg hε).2 fun j => ?_
    induction j using Fin.addCases with
    | left j =>
      simp only [g, Pi.sub_apply, Fin.append_left]
      exact (norm_le_pi_norm _ j).trans h1
    | right j =>
      simp only [g, Pi.sub_apply, Fin.append_right]
      exact (norm_le_pi_norm _ j).trans h2
  have hb0ρ {t u} (h : ρ t u ≤ 0) : b' t u = 0 := hb0' t u (h.trans hc.le)
  have key (t : ℝ) (u : BareMap L) (P : Finset u.carrier) (O : Set u.carrier) (hO : IsOpen O)
      (hP : ↑P ⊆ O) (K : Set X) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P, ∃ π : Equiv.Perm (Fin Γ'.number), ∀ k, ∀ p ∉ O,
        ‖g q.1 q.2.1 (π k) (q.2.2 p) - g t u k p‖ ≤ ε ∧ ∀ x ∈ K,
          IsWithin (σ t) (J t) ε x (Γ'.branch q.1 q.2.1 (π k) (q.2.2 p) x)
            (Γ'.branch t u k p x) := by
    by_cases h1 : f t u < 1 / 4
    · have h2 {t u} (h : f t u < 1 / 4) : b' t u = 0 :=
        hb0ρ (not_lt.1 fun h3 => (hfρ t u h3).not_gt h)
      filter_upwards [hD t u P O hO hP K hK (ε / 2) (half_pos hε),
        (hf t u P).eventually (gt_mem_nhds h1), (hb t u P).eventually (Metric.ball_mem_nhds _
          (show 0 < ε / (2 * (|B| + 1)) by positivity))] with q ⟨π, hπ⟩ h3 h4
      refine ⟨copiesPerm e π, fun k p hp => ⟨hnorm hε.le ?_ (by simp [h2 h1, h2 h3, hε.le]), ?_⟩⟩
      · rw [apply_copiesPerm]
        refine (norm_smul_sub_smul_le (hb1 t u).1 _ _).trans ?_
        have h5 : |b q.1 q.2.1 - b t u| * ‖D.label q.1 q.2.1 (π (e k).1) (q.2.2 p)‖ ≤
            ε / (2 * (|B| + 1)) * (|B| + 1) := mul_le_mul (le_of_lt h4)
          ((hB _ _ _ _).trans (by linarith [le_abs_self B])) (norm_nonneg _) (by positivity)
        have h6 : ε / (2 * (|B| + 1)) * (|B| + 1) = ε / 2 := by field_simp
        linarith [(hπ (e k).1 p hp).1]
      · rw [hΓ _ _ h3, hΓ _ _ h1, apply_copiesPerm]
        exact fun x hx => isWithin_mono (hσ t) (half_pos hε).le (half_le_self hε.le)
          ((hπ (e k).1 p hp).2 x hx)
    have h2 : ∀ᶠ q : ℝ × Σ v : BareMap L, u.carrier → v.carrier in
        𝓝 t ×ˢ nearly (σ t) (J t) u P, b q.1 q.2.1 = 0 := by
      filter_upwards [(hf t u P).eventually (lt_mem_nhds
        (show 1 / 8 < f t u by linarith [not_lt.1 h1]))] with q hq using hb0 _ _ hq.le
    have h3 : b t u = 0 := hb0 t u (by linarith [not_lt.1 h1])
    by_cases h4 : 0 < ρ t u
    · obtain ⟨η, hη, h5⟩ := D'.exists_forall_isWithin_movedField hg.isWindowed.isTemplate (hσ t)
        (hJ t) (hJ₀ t) hK (hJ₀' t K hK)
        (fun t u k p x => (hr' t u k p _ (by simpa using hr.le)).2 x) u hO hε
      filter_upwards [D'.continuity t u P O hO hP (min η (ε / 2)) (lt_min hη (half_pos hε)), h2,
        tendsto_fst.eventually h5, (hρ t u P).eventually (lt_mem_nhds h4),
        (hb' t u P).eventually (Metric.ball_mem_nhds _
          (show 0 < ε / (2 * (r⁻¹ + 1)) by positivity))] with q ⟨π, hπ⟩ h6 h7 h8 h9
      refine ⟨π, fun k p hp => ⟨hnorm hε.le (by simp [h6, h3, hε.le]) ?_, fun x hx => ?_⟩⟩
      · refine (norm_smul_sub_smul_le (hb1 t u).2 _ _).trans ?_
        have h10 : |b' q.1 q.2.1 - b' t u| * ‖D'.label q.1 q.2.1 (π k) (q.2.2 p)‖ ≤
            ε / (2 * (r⁻¹ + 1)) * (r⁻¹ + 1) := mul_le_mul (le_of_lt h9)
          ((hB' _ _ _ _).trans (by linarith)) (norm_nonneg _) (by positivity)
        have h11 : ε / (2 * (r⁻¹ + 1)) * (r⁻¹ + 1) = ε / 2 := by field_simp
        linarith [(hπ k p hp).trans (min_le_right _ _)]
      · rw [hg.branch_eq _ _ h8, hg.branch_eq _ _ h4]
        exact h7 _ _ _ k p hp ((hπ k p hp).trans (min_le_left _ _)) x hx
    · filter_upwards [Γ'.continuity t u P O hO hP K hK ε hε, h2, (hρ t u P).eventually
        (gt_mem_nhds ((not_lt.1 h4).trans_lt hc))] with q ⟨π, hπ⟩ h5 h6
      exact ⟨π, fun k p hp => ⟨hnorm hε.le (by simp [h5, h3, hε.le])
        (by simp [hb0' _ _ h6.le, hb0ρ (not_lt.1 h4), hε.le]), hπ k p hp⟩⟩
  refine ⟨⟨g, fun t u k => contMDiff_pi_space.2 fun j => ?_, fun t u P O hO hP ε hε =>
    (key t u P O hO hP ∅ isCompact_empty ε hε).mono fun q ⟨π, hπ⟩ =>
      ⟨π, fun k p hp => (hπ k p hp).1⟩⟩, key, fun _ _ _ _ => rfl⟩
  induction j using Fin.addCases with
  | left j =>
    simp only [g, Fin.append_left]
    exact contMDiff_const.mul (contMDiff_pi_space.1 (D.contMDiff t u _) j)
  | right j =>
    simp only [g, Fin.append_right]
    exact contMDiff_const.mul (contMDiff_pi_space.1 (D'.contMDiff t u k) j)

end BareCurves
