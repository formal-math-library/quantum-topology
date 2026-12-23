import Canon.Lemmas.BordismPresentation.StringNet.Cells.DualGraph
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.StraightPoint

/-!
# Straight stretches on dual edges

Every inner point of an edge of a graph that runs along a path of a dual graph lies on a straight
stretch.

## Main results

* `BordismPresentation.StringNets.DualPlaces.exists_stretch`: the stretch.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u t

variable {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

omit [T2Space S] in
/-- A segment inside a polygon is straight in a small disc. -/
theorem exists_cellDisc (Δ : CellDecomposition σ M base) (f : F) {z : ℂ}
    (hz : z ∈ openUnitSquare) :
    ∃ (h : ℂ → S) (r : ℝ), 0 < r ∧ IsEmbeddedDisc σ (range Δ.point)ᶜ h ∧
      ∀ w : ℂ, h (squareCentre + r⁻¹ • (w - z)) = Δ.cell f w := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_openUnitSquare z hz
  set r : ℝ := ε / 2 with hr
  set A : ℂ →ᵃ[ℝ] ℂ := similarity (r : ℂ) (z - (r : ℂ) * squareCentre) with hA
  have hr0 : 0 < r := half_pos hε
  have hAw : ∀ w, A w = (r : ℂ) * w + (z - (r : ℂ) * squareCentre) := fun w => by simp [hA]
  have hAO : A '' unitSquare ⊆ openUnitSquare := by
    rintro _ ⟨w, hw, rfl⟩
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, hAw,
      show (r : ℂ) * w + (z - (r : ℂ) * squareCentre) - z = (r : ℂ) * (w - squareCentre) by ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    have h1 : |(w - squareCentre).re| ≤ 1 / 2 := by
      simp [squareCentre, abs_le]; constructor <;> linarith [hw.1.1, hw.1.2]
    have h2 : |(w - squareCentre).im| ≤ 1 / 2 := by
      simp [squareCentre, abs_le]; constructor <;> linarith [hw.2.1, hw.2.2]
    have := Complex.norm_le_abs_re_add_abs_im (w - squareCentre)
    nlinarith [norm_nonneg (w - squareCentre)]
  have hdet : 0 < LinearMap.det A.linear :=
    det_similarity_linear_pos (Complex.ofReal_ne_zero.2 hr0.ne') _
  refine ⟨Δ.cell f ∘ A, r, hr0,
    ((isPlaneChart_cell Δ f).disc A hdet hAO).mono ?_, fun w => ?_⟩
  · rintro _ ⟨w, hw, rfl⟩ hp
    exact Δ.cell_notMem f w hw (.inl hp)
  · simp only [Function.comp_apply, hAw, Complex.real_smul]
    congr 1
    have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
    push_cast
    field_simp
    ring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {U : Set S}
  (P : DualPlaces M) (Δ : CellDecomposition σ M base)

/-- **Every inner point of a dual edge is on a straight stretch.** -/
theorem DualPlaces.exists_stretch (G : ColouredGraph C σ U) {i : Fin G.numEdges} {d : D}
    (hedge : ∀ t, G.edge i t = P.crossPath Δ d t) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    ∃ (g : ℂ → S) (a b : ℝ), IsEmbeddedDisc σ (range Δ.point)ᶜ g ∧
      IsStraightStretch G.toGraphData g i a b ∧ τ ∈ Ioo a b := by
  rcases lt_trichotomy τ (1 / 2) with hlt | rfl | hgt
  · set A := P.apex (M.face d)
    set B := P.sidePoint base d
    set z := (1 - 2 * τ) • A + (2 * τ) • B
    have hz : z ∈ openUnitSquare :=
      (P.segment_mem (base := base) d ⟨by linarith [hτ.1], by linarith⟩).2 (by linarith)
    obtain ⟨h, r, hr, hd, hh⟩ := exists_cellDisc Δ (M.face d) hz
    have hline : ∀ t : ℝ, squareCentre + r⁻¹ • ((1 - 2 * t) • A + (2 * t) • B - z) =
        (squareCentre + r⁻¹ • (A - z)) + t • ((2 * r⁻¹) • (B - A)) := fun t => by module
    refine exists_isStraightStretch _ hd hτ (p := squareCentre + r⁻¹ • (A - z))
      (q := (2 * r⁻¹) • (B - A)) ?_ (δ := 1 / 2 - τ) (by linarith) (fun t ht => ?_) ?_
    · refine smul_ne_zero (mul_ne_zero two_ne_zero (inv_ne_zero hr.ne')) (sub_ne_zero.2 fun e => ?_)
      exact (P.sidePoint_mem (base := base) d).2 (e.symm ▸ P.apex_mem _ : B ∈ openUnitSquare)
    · have ht' : t ≤ 1 / 2 := by linarith [(abs_le.1 ht).2]
      rw [hedge, DualPlaces.crossPath, if_pos ht', DualPlaces.halfPath, ← hline, hh]
    · rw [← hline, sub_self, smul_zero, add_zero]
      exact interior_unitSquare ▸ squareCentre_mem_interior
  · obtain ⟨h, a, ha, -, -, -, hd, hh⟩ := P.exists_crossingDisc Δ d
    refine exists_isStraightStretch _ hd hτ (p := ⟨1 / 2, 1 / 2 + 1 / (2 * a)⟩)
      (q := ⟨0, -(1 / a)⟩) ?_ (δ := a / 2) (by linarith) (fun t ht => ?_) ?_
    · simp [Complex.ext_iff, ha.ne']
    · obtain ⟨h1, h2⟩ := abs_le.1 ht
      have hv : (t - 1 / 2) / a + 1 / 2 ∈ Icc (0 : ℝ) 1 :=
        ⟨by rw [div_add' _ _ _ ha.ne']; exact div_nonneg (by linarith) ha.le,
          by rw [div_add' _ _ _ ha.ne', div_le_one ha]; linarith⟩
      rw [hedge]
      have e : 1 / 2 + a * ((t - 1 / 2) / a + 1 / 2 - 1 / 2) = t := by field_simp; ring
      rw [← congrArg (P.crossPath Δ d) e, ← (hh _ hv).2]
      congr 1
      apply Complex.ext <;> simp
      field_simp
      ring
    · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> field_simp <;> linarith
  · set A := P.apex (M.face (M.flip d))
    set B := P.sidePoint base (M.flip d)
    set z := (1 - (2 - 2 * τ)) • A + (2 - 2 * τ) • B
    have hz : z ∈ openUnitSquare :=
      (P.segment_mem (base := base) (M.flip d) ⟨by linarith [hτ.2], by linarith⟩).2 (by linarith)
    obtain ⟨h, r, hr, hd, hh⟩ := exists_cellDisc Δ (M.face (M.flip d)) hz
    have hline : ∀ t : ℝ,
        squareCentre + r⁻¹ • ((1 - (2 - 2 * t)) • A + (2 - 2 * t) • B - z) =
        (squareCentre + r⁻¹ • (A + (2 : ℝ) • (B - A) - z)) + t • ((-2 * r⁻¹) • (B - A)) :=
      fun t => by
      module
    refine exists_isStraightStretch _ hd hτ (p := squareCentre + r⁻¹ • (A + (2 : ℝ) • (B - A) - z))
      (q := (-2 * r⁻¹) • (B - A)) ?_ (δ := (τ - 1 / 2) / 2) (by linarith) (fun t ht => ?_) ?_
    · refine smul_ne_zero (mul_ne_zero (by norm_num) (inv_ne_zero hr.ne'))
        (sub_ne_zero.2 fun e => ?_)
      exact (P.sidePoint_mem (base := base) (M.flip d)).2
          (e.symm ▸ P.apex_mem _ : B ∈ openUnitSquare)
    · have ht' : ¬ t ≤ 1 / 2 := by linarith [(abs_le.1 ht).1]
      rw [hedge, DualPlaces.crossPath, if_neg ht', DualPlaces.halfPath, ← hline, hh]
    · rw [← hline, sub_self, smul_zero, add_zero]
      exact interior_unitSquare ▸ squareCentre_mem_interior

end BordismPresentation.StringNets
