import Canon.BordismPresentation.StringNet.Operators
import Canon.Lemmas.BordismPresentation.StringNet.Moves.Refine

/-!
# Decompositions with given 2-cells

When two neighbouring 2-cells of a decomposition meet in one edge alone, as in a triangulation, the
decomposition is determined by its 2-cells up to the speed of the paths.

## Main results

* `BordismPresentation.StringNets.extends_id_of_cell_subset`
-/

namespace BordismPresentation.StringNets

open Set Function BordismPresentation.StringNet
open scoped Manifold

universe s t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base base₁ : {b : F → D // ∀ f, M.face (b f) = f}}

/-- Two paths that start at one point, the second inside the first, differ in their speed alone. -/
theorem exists_param_of_mapsTo {X : Type*} [TopologicalSpace X] [T2Space X] {γ γ₁ : ℝ → X}
    (hc : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1)) (hc₁ : ContinuousOn γ₁ (Icc 0 1))
    (hi₁ : InjOn γ₁ (Icc 0 1)) (h : MapsTo γ₁ (Icc 0 1) (γ '' Icc 0 1)) (h0 : γ₁ 0 = γ 0) :
    ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ StrictMonoOn φ (Icc 0 1) ∧ ContinuousOn φ (Icc 0 1) ∧
      MapsTo φ (Icc 0 1) (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ (φ t) = γ₁ t := by
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set φ : ℝ → ℝ := fun t => invFunOn γ (Icc 0 1) (γ₁ t)
  have hφI : MapsTo φ (Icc 0 1) (Icc 0 1) := fun t ht => invFunOn_mem (h ht)
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, γ (φ t) = γ₁ t := fun t ht => invFunOn_eq (h ht)
  have hφc : ContinuousOn φ (Icc 0 1) := by
    have he := (continuousOn_iff_continuous_domRestrict.1 hc).isClosedEmbedding hi.injective
    have hr : Continuous fun t : Icc (0 : ℝ) 1 => (⟨φ t, hφI t.2⟩ : Icc (0 : ℝ) 1) :=
      he.continuous_iff.2
        ((continuousOn_iff_continuous_domRestrict.1 hc₁).congr fun t => (hφ t t.2).symm)
    exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp hr)
  have h0 : φ 0 = 0 := hi (hφI hI0) hI0 ((hφ 0 hI0).trans h0)
  refine ⟨φ, h0, hφc.strictMonoOn_of_injOn_Icc zero_le_one (h0.le.trans (hφI hI1).1)
    fun t ht u hu e => ?_, hφc, hφI, hφ⟩
  exact hi₁ ht hu (by rw [← hφ t ht, ← hφ u hu, e])

/-- A path lies in the closed 2-cell on its left. -/
theorem arc_mem_cell (Δ : CellDecomposition σ M base) (d : D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Δ.arc d t ∈ Δ.cell (M.face d) '' unitSquare := by
  obtain ⟨j, hj⟩ := exists_side (base := base) d
  refine ⟨_, (rim_mem (side_time_mem j ht)).1, ?_⟩
  rw [Δ.cell_rim _ j t ht, hj]

/-- A path between different vertices does not meet itself. -/
theorem arc_injOn_Icc (Δ : CellDecomposition σ M base) {d : D}
    (hd : M.vert d ≠ M.vert (M.flip d)) : InjOn (Δ.arc d) (Icc 0 1) := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∨ t = 1 ∨ t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with h | h
    · exact .inl h.symm
    · exact .inr ((eq_or_lt_of_le ht.2).imp id fun h' => ⟨h, h'⟩)
  have h0 : Δ.arc d 0 = Δ.point (M.vert d) := Δ.arc_zero d
  have h1 : Δ.arc d 1 = Δ.point (M.vert (M.flip d)) := arc_one Δ d
  intro t ht u hu e
  rcases hmem t ht with rfl | rfl | ht' <;> rcases hmem u hu with rfl | rfl | hu'
  · rfl
  · exact absurd (Δ.point_injective (h0.symm.trans (e.trans h1))) hd
  · exact absurd ⟨_, h0.symm.trans e⟩ (Δ.arc_notMem d u hu')
  · exact absurd (Δ.point_injective (h0.symm.trans (e.symm.trans h1))) hd
  · rfl
  · exact absurd ⟨_, h1.symm.trans e⟩ (Δ.arc_notMem d u hu')
  · exact absurd ⟨_, h0.symm.trans e.symm⟩ (Δ.arc_notMem d t ht')
  · exact absurd ⟨_, h1.symm.trans e.symm⟩ (Δ.arc_notMem d t ht')
  · exact Δ.arc_injOn d ht' hu' e

/-- **The 2-cells of a triangulation determine its edges**: if the 2-cells of `Δ₁` lie in those of
`Δ`, and two neighbouring 2-cells of `Δ` meet in one edge alone, the paths of the two decompositions
differ in their speed alone. -/
theorem extends_id_of_cell_subset [T2Space S] {Δ : CellDecomposition σ M base}
    {Δ₁ : CellDecomposition σ M base₁}
    (hcell : ∀ f, Δ₁.cell f '' unitSquare ⊆ Δ.cell f '' unitSquare)
    (hedge : ∀ x, Δ.cell (M.face x) '' unitSquare ∩ Δ.cell (M.face (M.flip x)) '' unitSquare ⊆
      Δ.arc x '' Icc 0 1)
    (hv : ∀ x, M.vert x ≠ M.vert (M.flip x))
    (hrot : ∀ x, M.vert (M.flip x) ≠ M.vert (M.flip (M.rot x))) : Extends Δ Δ₁ id := by
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have harc : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, Δ₁.arc x t ∈ Δ.arc x '' Icc 0 1 := fun x t ht => by
    refine hedge x ⟨hcell _ (arc_mem_cell Δ₁ x ht), hcell _ ?_⟩
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h := arc_mem_cell Δ₁ (M.flip x) ht'
    rwa [Δ₁.arc_flip x _ ht', sub_sub_cancel] at h
  -- the vertices are the same
  have hpt : ∀ v, Δ₁.point v = Δ.point v := fun v => by
    obtain ⟨x, rfl⟩ := M.vert_surjective v
    obtain ⟨t, ht, e⟩ := harc x 0 hI0
    obtain ⟨u, hu, e'⟩ := harc (M.rot x) 0 hI0
    rw [Δ₁.arc_zero] at e e'
    rw [M.vert_rot_eq] at e'
    rw [← e]
    rw [← e] at e'
    have hne : M.edge x ≠ M.edge (M.rot x) := fun h => by
      rcases (M.edge_eq_iff _ _).1 h with h | h
      · exact hrot x (by rw [h])
      · exact hv x (by rw [← h, M.vert_rot_eq])
    by_cases h0 : t = 0
    · rw [h0, Δ.arc_zero]
    by_cases h0' : u = 0
    · rw [← e', h0', Δ.arc_zero, M.vert_rot_eq]
    by_cases h1 : t = 1
    · by_cases h1' : u = 1
      · rw [h1, h1', arc_one, arc_one] at e'
        exact absurd (Δ.point_injective e').symm (hrot x)
      · exact absurd ⟨M.vert (M.flip x), by rw [e', h1, arc_one]⟩
          (Δ.arc_notMem (M.rot x) u ⟨hu.1.lt_of_ne' h0', hu.2.lt_of_ne h1'⟩)
    · have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1.lt_of_ne' h0, ht.2.lt_of_ne h1⟩
      by_cases h1' : u = 1
      · exact absurd ⟨M.vert (M.flip (M.rot x)), by rw [← e', h1', arc_one]⟩
          (Δ.arc_notMem x t ht')
      · exact absurd e'.symm
          (Δ.arc_disjoint _ _ hne t ht' u ⟨hu.1.lt_of_ne' h0', hu.2.lt_of_ne h1'⟩)
  exact fun x => exists_param_of_mapsTo (continuousOn_iff_continuous_domRestrict.2 (Δ.isPLPath x).1)
    (arc_injOn_Icc Δ (hv x)) (continuousOn_iff_continuous_domRestrict.2 (Δ₁.isPLPath x).1)
    (arc_injOn_Icc Δ₁ (hv x)) (harc x) (by rw [Δ₁.arc_zero, Δ.arc_zero, hpt, id])

end BordismPresentation.StringNets
