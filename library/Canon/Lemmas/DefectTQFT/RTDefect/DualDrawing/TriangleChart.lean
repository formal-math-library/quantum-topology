/-
Charts at the middles of the triangles of a `C¹` triangulated oriented surface.
-/
import Canon.DefectTQFT.RTDefect.Clauses
import Canon.Lemmas.DefectTQFT.RTDefect.DualDrawing.Signs
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.Triangulation.DualEdgeCurve

/-!
# Charts at the middles of triangles

At the middle of a triangle `a b c` of sign `σ` of a `C¹` triangulated oriented surface there is an
oriented smooth chart inside the open triangle in which a fixed combination of the two barycentric
coordinates, `(-v₀ - 2 v₁, 3 σ v₀)`, is the differential: its height grows along the ribbon of
every edge of the triangle in the dual graph.

## Main definitions

* `FieldTheoryResults.RTDefect.triangleFrame σ`: that combination.

## Main results

* `FieldTheoryResults.RTDefect.exists_triangleChart`: the chart.
-/

open Set Filter Topology DefectTQFT.RTDefect TriangulationB
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect

/-- The differential of the chart at the middle of a triangle of sign `σ`, in the coordinates of
the triangle. -/
def triangleFrame (σ : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight !₂[-1, 3 * σ] +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight !₂[-2, 0]

/-- The frame, coordinate by coordinate. -/
theorem triangleFrame_apply (σ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    triangleFrame σ v 0 = -(v 0) - 2 * v 1 ∧ triangleFrame σ v 1 = 3 * σ * v 0 := by
  simp [triangleFrame]
  constructor <;> ring

/-- The determinant of the frame is six times the sign. -/
theorem det_triangleFrame (σ : ℝ) :
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      fun j => triangleFrame σ (EuclideanSpace.single j (1 : ℝ))) = 6 * σ := by
  simp [Module.Basis.det_apply, Matrix.det_fin_two, Module.Basis.toMatrix_apply,
    triangleFrame_apply]
  ring

/-- The frame is bijective for a sign. -/
theorem bijective_triangleFrame {σ : ℝ} (hσ : σ ≠ 0) : Function.Bijective (triangleFrame σ) := by
  have hi : Function.Injective (triangleFrame σ).toLinearMap :=
    (injective_iff_map_eq_zero _).2 fun v hv => by
      change triangleFrame σ v = 0 at hv
      obtain ⟨h0, h1⟩ := triangleFrame_apply σ v
      rw [hv] at h0 h1
      have e0 : v 0 = 0 := by
        have := h1.symm
        simpa [hσ] using this
      refine PiLp.ext fun l => ?_
      fin_cases l
      · simpa using e0
      · simp at h0
        simp
        linarith
  exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

variable {M : Type*} [TopologicalSpace M]

/-- A point lies in an open face when its positive coordinates are those of the face. -/
theorem mem_openFace_of_coord {T : TriangulationB M} {s : Finset (Fin T.numVertices)} {x : M}
    (h : ∀ i, 0 < T.coord x i ↔ i ∈ s) : x ∈ openFace T s :=
  ⟨T.toHomeomorph.symm x, h, T.toHomeomorph.apply_symm_apply x⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  {T : TriangulationB M} {a b c : Fin T.numVertices}

/-- A point with three positive coordinates lies in the open face of their vertices. -/
theorem mem_openFace_triangle (hT : T.IsOfClass (𝓡 2) 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {x : M} (ha : 0 < T.coord x a) (hb : 0 < T.coord x b) (hc : 0 < T.coord x c) :
    T.IsTriangle a b c ∧ x ∈ openFace T {a, b, c} := by
  obtain ⟨ht, h0⟩ := support_subset_triangle hT hab hac hbc ha hb hc
  refine ⟨ht, mem_openFace_of_coord fun i => ⟨fun hi => by_contra fun h => ?_, fun hi => ?_⟩⟩
  · rw [h0 i h] at hi
    exact hi.false
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> assumption

/-- **The chart at the middle of a signed triangle.** -/
theorem exists_triangleChart (hT : T.IsOfClass (𝓡 2) 1) {o : Manifold.Orientation (𝓡 2) M}
    (ht : T.IsTriangle a b c) {ε : ℤˣ} (hε : HasSimplexSign T o ![a, b, c] ε) :
    ∃ χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)),
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ χ.target ∧
      χ.symm 0 = T.triangleMap a b c !₂[1 / 3, 1 / 3] ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ χ χ.source ∧ ContMDiffOn (𝓡 2) (𝓡 2) ∞ χ.symm χ.target ∧
      (∀ y ∈ χ.target, (Manifold.Orientation.euclidean 2).PreservesAt o χ.symm y) ∧
      χ.source ⊆ openFace T {a, b, c} ∧
      HasFDerivAt (χ ∘ T.triangleMap a b c) (triangleFrame ((ε : ℤ) : ℝ)) !₂[1 / 3, 1 / 3] := by
  set eu := Manifold.Orientation.euclidean 2
  set q₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 3, 1 / 3] with hq₀
  have hq : q₀ ∈ openSimplex 2 :=
    mem_openSimplex_two.2 ⟨by simp [hq₀], by simp [hq₀], by simp [hq₀]; norm_num⟩
  set P := T.triangleMap a b c
  set x₀ := P q₀
  set e := chartAt (EuclideanSpace ℝ (Fin 2)) x₀
  have hP := contMDiffAt_triangleMap hT ht hq
  have hPd := hP.mdifferentiableAt one_ne_zero
  have he₀ := mem_chart_source (EuclideanSpace ℝ (Fin 2)) x₀
  have hemd : e.MDifferentiable (𝓡 2) (𝓡 2) := mdifferentiable_chart x₀
  have hed : MDifferentiableAt (𝓡 2) (𝓡 2) e x₀ := hemd.mdifferentiableAt he₀
  have hLb : Function.Bijective (fderiv ℝ (e ∘ P) q₀) := by
    have h2 : mfderiv (𝓡 2) (𝓡 2) (e ∘ P) q₀ =
        (mfderiv (𝓡 2) (𝓡 2) e x₀).comp (mfderiv (𝓡 2) (𝓡 2) P q₀) := mfderiv_comp q₀ hed hPd
    rw [mfderiv_eq_fderiv] at h2
    rw [h2]
    exact (hemd.mfderiv_bijective he₀).comp (bijective_mfderiv_triangleMap hT ht hq)
  have hL : HasFDerivAt (e ∘ P) (fderiv ℝ (e ∘ P) q₀) q₀ :=
    (mdifferentiableAt_iff_differentiableAt.1 (hed.comp q₀ hPd)).hasFDerivAt
  set σ : ℝ := ((ε : ℤ) : ℝ) with hσ
  have hσ0 : σ ≠ 0 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [hσ]
  let Le : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ P) q₀).toLinearMap hLb).toContinuousLinearEquiv
  let Ge : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearEquiv.ofBijective (triangleFrame σ).toLinearMap
      (bijective_triangleFrame hσ0)).toContinuousLinearEquiv
  let A := Le.symm.trans Ge
  let χ₀ := e.transHomeomorph ((Homeomorph.addRight (-e x₀)).trans A.toHomeomorph)
  have hχ : ∀ x, χ₀ x = A (e x - e x₀) := fun x => congrArg A (sub_eq_add_neg _ _).symm
  have hsm : ContMDiffOn (𝓡 2) (𝓡 2) ∞ χ₀ χ₀.source :=
    ((A.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.comp_contMDiffOn
      contMDiffOn_chart).congr fun x _ => hχ x
  have hsymm : ContMDiffOn (𝓡 2) (𝓡 2) ∞ χ₀.symm χ₀.target := by
    refine contMDiffOn_chart_symm.comp
      (t := e.target) ((A.symm.contDiff.add contDiff_const).contMDiff.contMDiffOn) fun y hy => ?_
    exact hy
  have hd : HasFDerivAt (χ₀ ∘ P) (triangleFrame σ) q₀ := by
    have h1 := (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.comp q₀
      (hL.sub_const (e x₀))
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun z => hχ (P z))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    show triangleFrame σ (Le.symm (Le v)) = triangleFrame σ v
    rw [Le.symm_apply_apply]
  have hx₀ : χ₀ x₀ = 0 := by rw [hχ, sub_self, map_zero]
  have hχd : MDifferentiableAt (𝓡 2) (𝓡 2) χ₀ x₀ :=
    (hsm.contMDiffAt (χ₀.open_source.mem_nhds he₀)).mdifferentiableAt (by simp)
  -- the chart carries the orientation to the standard one
  have hfwd : o.PreservesAt eu χ₀ x₀ := by
    have hsign := (hasSimplexSign_iff_preservesAt ht hT).1 hε q₀ hq
    have hdet : ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
        fun j => fderiv ℝ (χ₀ ∘ P) q₀ (EuclideanSpace.single j (1 : ℝ))) = 6 * σ := by
      rw [hd.fderiv, det_triangleFrame]
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [if_pos rfl] at hsign
      refine hsign.of_comp_right
        (Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2 ?_) hχd hPd
      rw [hdet, hσ]
      norm_num
    · rw [if_neg (by decide)] at hsign
      have hbij : Function.Bijective (mfderiv (𝓡 2) (𝓡 2) (χ₀ ∘ P) q₀) := by
        rw [mfderiv_eq_fderiv, hd.fderiv]
        exact bijective_triangleFrame hσ0
      have hneg := (eu.preservesAt_or_neg eu hbij).resolve_left fun h => by
        have := Manifold.Orientation.euclidean_preservesAt_iff_det_pos.1 h
        rw [hdet, hσ] at this
        norm_num at this
      exact Manifold.Orientation.preservesAt_neg_neg_iff.1 (hsign.of_comp_right hneg hχd hPd)
  have hback : eu.PreservesAt o χ₀.symm 0 := by
    have hid : χ₀.symm ∘ χ₀ =ᶠ[𝓝 x₀] id := χ₀.eventually_left_inverse he₀
    rw [← hx₀]
    refine hfwd.of_comp_right ((o.preservesAt_id x₀).congr_of_eventuallyEq hid.symm) ?_ hχd
    exact (hsymm.contMDiffAt (χ₀.open_target.mem_nhds (χ₀.map_source he₀))).mdifferentiableAt
      (by simp)
  have hW : IsOpen {y | y ∈ χ₀.target ∧ eu.PreservesAt o χ₀.symm y} :=
    isOpen_iff_mem_nhds.2 fun y hy => by
      filter_upwards [χ₀.open_target.mem_nhds hy.1, hy.2.eventually
        ((hsymm.contMDiffAt (χ₀.open_target.mem_nhds hy.1)).of_le (by simp))] with z hz hz'
      exact ⟨hz, hz'⟩
  set O : Set M := χ₀.source ∩ χ₀ ⁻¹' {y | y ∈ χ₀.target ∧ eu.PreservesAt o χ₀.symm y} ∩
    {x | 0 < T.coord x a ∧ 0 < T.coord x b ∧ 0 < T.coord x c}
  have hO : IsOpen O := (χ₀.isOpen_inter_preimage hW).inter
    ((isOpen_lt continuous_const (T.continuous_coord a)).inter
      ((isOpen_lt continuous_const (T.continuous_coord b)).inter
        (isOpen_lt continuous_const (T.continuous_coord c))))
  have hxO : x₀ ∈ O := by
    refine ⟨⟨he₀, ?_, ?_⟩, ?_⟩
    · exact χ₀.map_source he₀
    · rw [hx₀]; exact hback
    · obtain ⟨ha, hb, hc, -⟩ := trianglePoint_apply ht q₀
      rw [mem_ofPred_eq]
      simp only [x₀, P, hq₀, coord_triangleMap ht mem_cornerTriangle_third]
      rw [hq₀] at ha hb hc
      rw [ha, hb, hc]
      norm_num
  refine ⟨χ₀.restrOpen O hO, ?_, ?_, ?_, ?_, ?_, ?_, hd⟩
  · rw [← hx₀]
    exact (χ₀.restrOpen O hO).map_source ⟨he₀, hxO⟩
  · show χ₀.symm 0 = x₀
    rw [← hx₀, χ₀.left_inv he₀]
  · exact hsm.mono fun x hx => hx.1
  · exact hsymm.mono fun y hy => hy.1
  · rintro y ⟨hy, hyO⟩
    have h := hyO.1.2.2
    rwa [χ₀.right_inv hy] at h
  · exact fun x hx =>
      (mem_openFace_triangle hT ht.ne_ab ht.ne_ac ht.ne_bc hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2).2

end FieldTheoryResults.RTDefect

end
