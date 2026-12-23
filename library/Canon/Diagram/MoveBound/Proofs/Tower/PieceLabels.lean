/-
The labels on the lifted simplices of a coned complex.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.ConedLift

/-!
# The labels on a coned lift

If at every cusp some element of least distance moves the base point by at most `R`, the same
holds up to a factor for every label on a lifted simplex of a coned complex off its cone vertices.

## Main results

* `LowDimensionalTopology.Tower.IsConedLift.dist_le_of_mem_labels`: labels on lifted simplices are near.
-/

open Hyperbolic Hyperbolic.UpperHalfSpace Manifold3.Straighten Set AbstractSimplicialComplex
open scoped MatrixGroups

noncomputable section

namespace LowDimensionalTopology.Tower

universe u

variable {X : Type u} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {C : CuspSystem S k} {q₀ : UpperHalfSpace} {R : ℝ} {n : ℕ}
  {K : AbstractSimplicialComplex (Fin n)} {A : Finset (Fin n)} {a : Fin k → Fin n}
  {j : (Fin n → ℝ) → X} {σ : Finset (Fin n) → (Fin n → ℝ) → UpperHalfSpace}
  {z : Finset (Fin n) → Fin n → Fin 4 → ℝ}

namespace IsConedLift

/-- A least element at each cusp gives one near the base point at each cone vertex. -/
theorem exists_near_label (hl : IsConedLift C q₀ R K A a j σ z)
    (hg : ∀ c, ∃ g ∈ labels (distanceForm S.Γ q₀) (cuspVector (C.g c)), dist (g.1 q₀) q₀ ≤ R)
    {s : Finset (Fin n)} (hs : s ∈ K.faces) {v : Fin n} (hv : v ∈ s) (hvA : v ∈ A) :
    ∃ g₀ ∈ labels (distanceForm S.Γ q₀) (z s v), dist (g₀.1 q₀) q₀ ≤ 2 * R := by
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 (hl.cone_eq ▸ hvA)
  obtain ⟨δ, hδ, hδR⟩ := hl.cusp s hs c hv
  obtain ⟨g, hgl, hgR⟩ := hg c
  refine ⟨δ * g, ?_, ?_⟩
  · rw [hδ, show lorentzRep δ.1 = lorentzRep.comp S.Γ.subtype δ from rfl,
      (isLabelSpace_lorentz S q₀).labels_map]
    exact Set.smul_mem_smul_set hgl
  · have h1 : dist ((δ * g : S.Γ).1 q₀) (δ.1 q₀) = dist (g.1 q₀) q₀ := δ.1.dist_eq _ _
    linarith [dist_triangle ((δ * g : S.Γ).1 q₀) (δ.1 q₀) q₀]

/-- **Labels on lifted simplices are near the base point.** -/
theorem dist_le_of_mem_labels (hl : IsConedLift C q₀ R K A a j σ z)
    (hg : ∀ c, ∃ g ∈ labels (distanceForm S.Γ q₀) (cuspVector (C.g c)), dist (g.1 q₀) q₀ ≤ R)
    {s : Finset (Fin n)} (hs : s ∈ K.faces) {x : Fin n → ℝ} (hx : x ∈ closedFace s)
    (hxA : ∀ v ∈ A, x v ≠ 1) {γ : S.Γ}
    (hγ : γ ∈ labels (distanceForm S.Γ q₀) (∑ i, x i • z s i)) :
    dist (γ.1 q₀) q₀ ≤ 4 * R := by
  classical
  obtain ⟨hx0, hx1, hxs⟩ : (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∀ i ∉ s, x i = 0 :=
    ⟨hx.1.1, hx.1.2, hx.2⟩
  -- some vertex off the cone vertices has a weight
  obtain ⟨i₀, hi₀, hi₀A, hpos⟩ : ∃ i ∈ s, i ∉ A ∧ 0 < x i := by
    by_contra hno
    push Not at hno
    have hsub : ∀ i, x i ≠ 0 → i ∈ s ∩ A := fun i hi => by
      have his : i ∈ s := by_contra fun h => hi (hxs i h)
      exact Finset.mem_inter.2 ⟨his, by_contra fun h => hi (le_antisymm (hno i his h) (hx0 i))⟩
    obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hx1 ▸ one_ne_zero (α := ℝ))
    refine hxA v (Finset.mem_inter.1 (hsub v hv)).2 ?_
    rw [← hx1, Finset.sum_eq_single v (fun i _ hne => ?_) (fun h => absurd (Finset.mem_univ v) h)]
    by_contra hi
    exact hne (Finset.card_le_one.1 (hl.card_inter_le s hs) i (hsub i hi) v (hsub v hv))
  obtain ⟨ε₀, -, hε₀⟩ := hl.vertex s hs i₀ hi₀ hi₀A
  have hR : 0 ≤ R := dist_nonneg.trans hε₀
  -- an element least at the cone vertex
  obtain ⟨g₀, hg₀, hg₀R⟩ : ∃ g₀ : S.Γ,
      (∀ v ∈ s, v ∈ A → g₀ ∈ labels (distanceForm S.Γ q₀) (z s v)) ∧
        dist (g₀.1 q₀) q₀ ≤ 2 * R := by
    by_cases hv : (s ∩ A).Nonempty
    · obtain ⟨v, hv⟩ := hv
      obtain ⟨g₀, h1, h2⟩ := hl.exists_near_label hg hs (Finset.mem_inter.1 hv).1
        (Finset.mem_inter.1 hv).2
      refine ⟨g₀, fun w hw hwA => ?_, h2⟩
      rwa [Finset.card_le_one.1 (hl.card_inter_le s hs) w (Finset.mem_inter.2 ⟨hw, hwA⟩) v hv]
    · refine ⟨1, fun v hvs hvA => absurd ⟨v, Finset.mem_inter.2 ⟨hvs, hvA⟩⟩ hv, ?_⟩
      show dist q₀ q₀ ≤ _
      rw [dist_self]
      positivity
  set z' : Fin n → Fin 4 → ℝ := fun i => if i ∈ s then z s i else 0
  have hsum : ∑ i, x i • z s i = ∑ i, x i • z' i := Finset.sum_congr rfl fun i _ => by
    by_cases hi : i ∈ s
    · simp [z', hi]
    · simp [hxs i hi]
  set P := s.filter (· ∉ A)
  have hP : ∀ i ∉ P, g₀ ∈ labels (distanceForm S.Γ q₀) (z' i) := fun i hi => by
    by_cases his : i ∈ s
    · simpa [z', his] using hg₀ i his (by simpa [P, his] using hi)
    · exact fun d => by simp [z', his]
  have hmem : ∀ i ∈ P, z' i = z s i ∧ ∃ ε : S.Γ, z s i = toHyperboloid (ε.1 q₀) ∧
      dist (ε.1 q₀) q₀ ≤ R := fun i hi => by
    rw [Finset.mem_filter] at hi
    exact ⟨if_pos hi.1, hl.vertex s hs i hi.1 hi.2⟩
  have hfin : ∀ i ∈ P, ∀ c, {d | distanceForm S.Γ q₀ d (z' i) ≤ c}.Finite := fun i hi c => by
    obtain ⟨hz, ε, hε, -⟩ := hmem i hi
    rw [hz, hε]
    exact (isLabelSpace_lorentz S q₀).finite_le _ (toHyperboloid_mem_futureCone _) c
  rw [hsum] at hγ
  have hnear := (nonempty_labels_sum hP hfin hx0
    ⟨i₀, Finset.mem_filter.2 ⟨hi₀, hi₀A⟩, hpos⟩).2 hγ
  simp only [nearElements, mem_insert_iff, mem_iUnion, mem_ofPred_eq] at hnear
  rcases hnear with rfl | ⟨i, hi, hle⟩
  · linarith
  obtain ⟨hz, ε, hε, hεR⟩ := hmem i hi
  rw [hz, hε, distanceForm_toHyperboloid, distanceForm_toHyperboloid, Real.cosh_le_cosh,
    abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at hle
  linarith [dist_triangle (γ.1 q₀) (ε.1 q₀) q₀, dist_triangle (g₀.1 q₀) q₀ (ε.1 q₀),
    dist_comm q₀ (ε.1 q₀)]

end IsConedLift

end LowDimensionalTopology.Tower

end
