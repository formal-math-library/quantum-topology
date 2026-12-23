/-
Tests for the instanton homology of a surface.
-/
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic
import Canon.InstantonFloer.Admissible.SuturedHomology
import Canon.Lemmas.InstantonFloer.Admissible.OperatorLaws
import Canon.Lemmas.InstantonFloer.Admissible.TorusData
import Canon.Lemmas.LinearAlgebra.CommonEigenvector
import Canon.Lemmas.LinearAlgebra.DiagonalEigenspace
import Canon.Lemmas.FurtherProofs.AdmissibleFloer.Summands
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.DualCollar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Data
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.OddSphere
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TorusValue
import Canon.Lemmas.Surface.EulerType
import Canon.Sutured.Models.FlatTorusClosure
import Canon.Lemmas.InstantonFloer.Admissible.NearbyFibres
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.InstantonFloer.Admissible.OddTorus
import Canon.Lemmas.InstantonFloer.Admissible.ParallelTori
import Canon.Lemmas.InstantonFloer.Admissible.TouchingCurve
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.ProductFrames

/-!
# Tests for the instanton homology of a surface

For a torus `R` in the flat three-torus `S¹ × R` the homology `I_*(S¹ × R|R)_w` is a line in the
plane `I_*(S¹ × R)_w`, for every curve `w` that crosses `R` an odd number of times and all data, and
such curves and data exist.  The exterior of the unknot has this closure, so that its sutured
homology is a line.  It is a line too for a curve that touches the torus, and for two parallel tori.
For a sphere the homology is zero, and so it is, by convention, for a curve that misses the surface.
On every closed connected manifold with a frame data exist, and all data give isomorphic homologies.
There the homology contains common eigenvectors of `μ(R)` and `μ(point)` for `2g - 2` and `2` unless
it is zero, and a line consists of them.  In coordinate spaces the eigenspaces pick the coordinates
that their values say, with Jordan blocks whole.
-/

noncomputable section

namespace InstantonFloer.Admissible.SuturedHomologySanity

open scoped Manifold ContDiff
open Set Module Manifold FurtherProofs.InstantonKnot
open TorusModel (crossTorus)
open Module.End (coordScaling)

/-- A surface is the fibre of its map to the circle. -/
theorem carrier_eq {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace H Y] (R : FibreSurface I Y) : R.carrier = {y | R.map y = 1} :=
  R.2.1

/-! ### The parity of a bundle on a surface -/

section Odd

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y]
  {R : FibreSurface (𝓡 3) Y} {w : Set Y}

/-- **The parity does not depend on the fibre**: it may be read at every fibre to which the curve is
transverse. -/
theorem isOdd_iff_odd_ncard {z : Circle} (h : IsTransverseCurve (𝓡 3) (fun y => z * R.map y) w) :
    R.IsOdd w ↔ Odd (w ∩ {y | z * R.map y = 1}).ncard :=
  ⟨fun ⟨_, h', ho⟩ => (Supplements.odd_ncard_turn_iff ⟨R.2.2.1, R.2.2.2.1⟩ h' h).1 ho,
    fun ho => ⟨z, h, ho⟩⟩

omit [T2Space Y] in
/-- There is such a fibre for every closed curve. -/
theorem exists_isTransverseCurve_turn {E : Y → ℂ} (h : IsTransverseCurve (𝓡 3) E w) :
    ∃ z : Circle, IsTransverseCurve (𝓡 3) (fun y => z * R.map y) w :=
  Supplements.exists_isTransverseCurve_turn h ⟨R.2.2.1, R.2.2.2.1⟩

/-- For a curve that is transverse to the surface itself it is the parity of the crossings. -/
theorem isOdd_iff_meetsOddly (h : IsTransverseCurve (𝓡 3) R.map w) :
    R.IsOdd w ↔ MeetsOddly R w := by
  rw [isOdd_iff_odd_ncard (z := 1) (by simpa using h), MeetsOddly, carrier_eq]
  simp [h]

/-- A curve that misses the surface is not odd on it. -/
theorem not_isOdd_of_disjoint (h : Disjoint w R.carrier) : ¬R.IsOdd w := by
  intro hw
  obtain ⟨z, ⟨n, c, h1, h2, h3, h4⟩, -⟩ := id hw
  have ht : IsTransverseCurve (𝓡 3) R.map w := ⟨n, c, h1, h2, h3, fun k t => ⟨(h4 k t).1, fun h5 =>
    (disjoint_left.1 h (h3 ▸ mem_iUnion_of_mem k (mem_range_self _)) ((carrier_eq R).ge h5)).elim⟩⟩
  simpa [h.inter_eq] using ((isOdd_iff_meetsOddly ht).1 hw).2

end Odd

/-! ### The three-torus -/

/-- A surface is determined by its map to the circle. -/
theorem eq_of_map_eq {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace H Y] {R R' : FibreSurface I Y} (h : R.map = R'.map) : R = R' := by
  have hc : R.carrier = R'.carrier := by rw [carrier_eq, carrier_eq, h]
  exact Subtype.ext (Prod.ext hc h)

/-- The genus of a surface of type `g` is `g`. -/
theorem genus_of_isOfType {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {Y : Type} [TopologicalSpace Y]
    [T2Space Y] [ChartedSpace H Y] (R : FibreSurface I Y) {g : ℕ}
    (h : Surface.IsOfType R.carrier g 0 0) : R.genus = g := by
  rw [FibreSurface.genus, h.eulerCharacteristic_eq_of_punctured]
  push_cast
  omega

/-- The coordinate torus has genus one. -/
theorem genus_crossTorus : crossTorus.genus = 1 := by
  obtain ⟨h, -⟩ := isProductOf_threeTorus
  exact genus_of_isOfType _ h.isOfType

section Torus

variable {w : Set (FlatTorus 3)} {a : FloerData (FlatTorus.orientation 3) w} (d : OrientationData a)

/-- **The value for a torus times a circle**: `I_*(S¹ × R|R)_w` is a line in the plane
`I_*(S¹ × R)_w`, for every curve that is odd on the torus `R`. -/
theorem finrank_suturedHomology_torus (hw : crossTorus.IsOdd w) :
    finrank ℂ ↥(d.suturedHomology crossTorus) = 1 ∧ finrank ℂ d.homology = 2 := by
  obtain ⟨z, h, ho⟩ := id hw
  obtain ⟨h2, h0, -, h1⟩ := Supplements.values_oddCurve h ho d
  have hμ : (d.mu crossTorus : End ℂ d.homology) = 0 :=
    h0 _ ⟨crossTorus.2.2.1, crossTorus.2.2.2.1⟩
  refine ⟨?_, h2⟩
  rw [OrientationData.suturedHomology, if_neg fun h => h.2 hw, genus_crossTorus, topEigenspace, hμ,
    inf_eq_right.2, h1]
  exact fun x _ => (End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simp⟩

/-- The exterior of the great circle has a closure on the three-torus whose surface is the
coordinate torus. -/
theorem exists_closure : ∃ C : Sutured.SolidTorus.sutures.Closure (FlatTorus.orientation 3),
    C.fibreSurface = crossTorus := by
  obtain ⟨C, hC, -⟩ := Sutured.SolidTorus.exists_flatClosure
  let S : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
    ⟨!![0, 1, 0; 0, 0, 1; 1, 0, 0], by simp [Matrix.det_fin_three]⟩
  refine ⟨C.transport (FlatTorus.matrixDiffeo S) (FlatTorus.preserves_matrixDiffeo S),
    eq_of_map_eq (funext fun q => ?_)⟩
  obtain ⟨p, rfl⟩ := (FlatTorus.matrixDiffeo S).surjective q
  obtain ⟨x, rfl⟩ := FlatTorus.proj_surjective p
  show C.dual ((FlatTorus.matrixDiffeo S).symm (FlatTorus.matrixDiffeo S (FlatTorus.proj x))) =
    FlatTorus.torusPhase (Pi.single 2 1) (FlatTorus.matrixDiffeo S (FlatTorus.proj x))
  rw [Diffeomorph.symm_apply_apply, hC, FlatTorus.matrixDiffeo_proj, FlatTorus.torusPhase_proj,
    FlatTorus.torusPhase_proj]
  simp [FlatTorus.latticeMap_apply, Fin.sum_univ_three, S]

end Torus

/-! ### Closed manifolds with a frame -/

section Frame

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {w : Set Y} {R : FibreSurface (𝓡 3) Y}

/-- The manifold with the surface and the curve. -/
def marked (o : Manifold.Orientation (𝓡 3) Y) (h : MeetsOddly R w) : Marked where
  Y := Y
  orientation := o
  surface := R.map
  contMDiff_surface := R.2.2.1
  norm_surface := R.2.2.2.1
  regular_surface := R.2.2.2.2
  grading := R.map
  contMDiff_grading := R.2.2.1
  norm_grading := R.2.2.2.1
  curve := w
  isTransverseCurve := h.1
  odd_ncard := carrier_eq R ▸ h.2
  genus := R.genus

/-- **Data exist** on every closed connected manifold with a frame. -/
theorem exists_data (e : InstantonFloer.Closed.OrientedFrame o) (h : MeetsOddly R w) :
    ∃ a : FloerData o w, Nonempty (OrientationData a) :=
  (marked o h).exists_orientationData ⟨e⟩

/-- **The data do not matter**: all give isomorphic homologies. -/
theorem nonempty_equiv_suturedHomology (e : InstantonFloer.Closed.OrientedFrame o)
    {a b : FloerData o w} (d : OrientationData a) (d' : OrientationData b)
    (R : FibreSurface (𝓡 3) Y) :
    Nonempty (↥(d.suturedHomology R) ≃ₗ[ℂ] ↥(d'.suturedHomology R)) := by
  obtain ⟨S, hS⟩ := a.isAdmissible
  obtain ⟨L, h1, h2, -⟩ := (marked o hS).exists_equiv_homology ⟨e⟩ d d'
  by_cases h : IsConnected R.carrier ∧ ¬R.IsOdd w
  · rw [OrientationData.suturedHomology, OrientationData.suturedHomology, if_pos h, if_pos h]
    exact ⟨0, 0, fun x => Subsingleton.elim _ _, fun x => Subsingleton.elim _ _⟩
  · rw [OrientationData.suturedHomology, OrientationData.suturedHomology, if_neg h, if_neg h]
    exact FurtherProofs.AdmissibleFloer.nonempty_topEigenspace_equiv L
      (h1 R.map ⟨R.2.2.1, R.2.2.2.1⟩) h2 R.genus

omit [ConnectedSpace Y] in
open Classical in
/-- **The parity does not depend on the fibre**: for a connected surface it may be read at every
fibre to which the curve is transverse, and there are such fibres. -/
theorem suturedHomology_eq_ite {a : FloerData o w} (d : OrientationData a)
    (hR : IsConnected R.carrier) :
    (∃ z : Circle, IsTransverseCurve (𝓡 3) (fun y => z * R.map y) w) ∧
      ∀ z : Circle, IsTransverseCurve (𝓡 3) (fun y => z * R.map y) w →
        d.suturedHomology R = if Odd (w ∩ {y | z * R.map y = 1}).ncard then
          topEigenspace (d.mu R) d.muPoint R.genus else ⊥ := by
  obtain ⟨S, hS⟩ := a.isAdmissible
  refine ⟨exists_isTransverseCurve_turn hS.1, fun z h => ?_⟩
  by_cases ho : Odd (w ∩ {y | z * R.map y = 1}).ncard <;>
    simp [OrientationData.suturedHomology, isOdd_iff_odd_ncard h, hR, ho]

omit [ConnectedSpace Y] in
/-- **The elements**: for a surface of genus `g` that the curve crosses an odd number of times they
are the classes that powers of `μ(R) - (2g - 2)` and `μ(point) - 2` kill. -/
theorem mem_suturedHomology {a : FloerData o w} (d : OrientationData a) {g : ℕ}
    (hR : Surface.IsOfType R.carrier g 0 0) (h : MeetsOddly R w) (x : d.homology) :
    x ∈ d.suturedHomology R ↔ ∃ k l : ℕ,
      (((d.mu R : End ℂ d.homology) - (2 * g - 2 : ℂ) • 1) ^ k) x = 0 ∧
        (((d.muPoint : End ℂ d.homology) - (2 : ℂ) • 1) ^ l) x = 0 := by
  rw [d.suturedHomology_eq h, topEigenspace, genus_of_isOfType R hR, Submodule.mem_inf,
    End.mem_maxGenEigenspace, End.mem_maxGenEigenspace]
  simp

omit [ConnectedSpace Y] in
/-- For a connected surface that the curve misses it is zero. -/
theorem suturedHomology_eq_bot_of_disjoint {a : FloerData o w} (d : OrientationData a)
    (hR : IsConnected R.carrier) (h : Disjoint w R.carrier) : d.suturedHomology R = ⊥ :=
  if_pos ⟨hR, not_isOdd_of_disjoint h⟩

/-- **The value for spheres**: `I_*(Y|S)_w` is zero for a sphere `S`, as flat bundles are even on
spheres. -/
theorem suturedHomology_sphere (e : InstantonFloer.Closed.OrientedFrame o)
    (hR : Surface.IsOfType R.carrier 0 0 0) {a : FloerData o w} (d : OrientationData a) :
    d.suturedHomology R = ⊥ := by
  have hc : IsConnected R.carrier := isConnected_iff_connectedSpace.2 hR.connectedSpace
  by_cases h : R.IsOdd w
  · obtain ⟨z, ht, ho⟩ := h
    obtain ⟨z, g, hS, hg⟩ := Supplements.exists_isOddSurface o hc ht ho
    obtain rfl : g = 0 := by exact_mod_cast hg.trans (genus_of_isOfType R hR)
    obtain ⟨_, d', _⟩ := exists_subsingleton_homology_of_orientedFrame (A := hS.marked o) hS e
    obtain ⟨L, -⟩ := (hS.marked o).exists_equiv_homology ⟨e⟩ d d'
    have : Subsingleton d.homology := L.toEquiv.subsingleton
    exact Submodule.eq_bot_of_subsingleton
  · exact if_pos ⟨hc, h⟩

omit [ConnectedSpace Y] in
/-- **The simultaneous eigenspace** of `μ(R)` and `μ(point)` for `2g - 2` and `2` lies in the
homology, and is zero only if the homology is. -/
theorem eigenspace_le_suturedHomology (e : InstantonFloer.Closed.OrientedFrame o)
    (h : MeetsOddly R w) {a : FloerData o w} (d : OrientationData a) :
    End.eigenspace (d.mu R) (2 * (R.genus : ℂ) - 2) ⊓ End.eigenspace d.muPoint 2 ≤
        d.suturedHomology R ∧
      (End.eigenspace (d.mu R) (2 * (R.genus : ℂ) - 2) ⊓ End.eigenspace d.muPoint 2 = ⊥ ↔
        d.suturedHomology R = ⊥) := by
  rw [d.suturedHomology_eq h, topEigenspace]
  exact ⟨inf_le_inf End.eigenspace_le_maxGenEigenspace End.eigenspace_le_maxGenEigenspace,
    End.inf_eigenspace_eq_bot_iff (d.commute_muPoint ⟨e⟩ R)⟩

omit [ConnectedSpace Y] in
/-- **A line is the simultaneous eigenspace** of `μ(R)` and `μ(point)` for `2g - 2` and `2`. -/
theorem suturedHomology_eq_eigenspace (e : InstantonFloer.Closed.OrientedFrame o)
    {a : FloerData o w} (d : OrientationData a) (h : finrank ℂ ↥(d.suturedHomology R) = 1) :
    d.suturedHomology R =
      End.eigenspace (d.mu R) (2 * (R.genus : ℂ) - 2) ⊓ End.eigenspace d.muPoint 2 := by
  by_cases hw : IsConnected R.carrier ∧ ¬R.IsOdd w
  · rw [show d.suturedHomology R = ⊥ from if_pos hw, finrank_bot] at h
    exact absurd h zero_ne_one
  · rw [show d.suturedHomology R = topEigenspace (d.mu R) d.muPoint R.genus from if_neg hw] at h ⊢
    exact End.inf_maxGenEigenspace_eq_inf_eigenspace (d.commute_muPoint ⟨e⟩ R) h

omit [ConnectedSpace Y] in
/-- **For diagonalisable operators** it is the simultaneous eigenspace too. -/
theorem suturedHomology_eq_eigenspace_of_isFinitelySemisimple (h : MeetsOddly R w)
    {a : FloerData o w} (d : OrientationData a) (hR : End.IsFinitelySemisimple (d.mu R))
    (hP : End.IsFinitelySemisimple d.muPoint) :
    d.suturedHomology R =
      End.eigenspace (d.mu R) (2 * (R.genus : ℂ) - 2) ⊓ End.eigenspace d.muPoint 2 := by
  rw [d.suturedHomology_eq h, topEigenspace, hR.maxGenEigenspace_eq_eigenspace,
    hP.maxGenEigenspace_eq_eigenspace]

end Frame

/-- The circle in the third direction crosses the coordinate torus once. -/
theorem meetsOddly_dualCircle : MeetsOddly crossTorus GaugeAnalysis.TwistedTorus.dualCircle := by
  refine ⟨GaugeAnalysis.TwistedTorus.isTransverseCurve_dualCircle, ?_⟩
  rw [TorusModel.dualCircle_inter_crossTorus, ncard_singleton]
  exact odd_one

/-- **The simultaneous eigenspace on the three-torus**: there are a curve and data for which
`I_*(S¹ × R|R)_w` is a line, and it consists of the common eigenvectors of `μ(R)` and `μ(point)` for
`0` and `2`. -/
theorem exists_suturedHomology_eq_eigenspace :
    ∃ (w : Set (FlatTorus 3)) (a : FloerData (FlatTorus.orientation 3) w) (d : OrientationData a),
      finrank ℂ ↥(d.suturedHomology crossTorus) = 1 ∧ d.suturedHomology crossTorus =
        End.eigenspace (d.mu crossTorus) 0 ⊓ End.eigenspace d.muPoint 2 := by
  obtain ⟨e⟩ : Nonempty (InstantonFloer.Closed.OrientedFrame (FlatTorus.orientation 3)) :=
    isProductOf_threeTorus.nonempty_orientedFrame
  have hw : MeetsOddly crossTorus GaugeAnalysis.TwistedTorus.dualCircle := by
    refine ⟨GaugeAnalysis.TwistedTorus.isTransverseCurve_dualCircle, ?_⟩
    rw [TorusModel.dualCircle_inter_crossTorus, ncard_singleton]
    exact odd_one
  obtain ⟨a, ⟨d⟩⟩ := exists_data e hw
  have h := (finrank_suturedHomology_torus d hw.isOdd).1
  refine ⟨_, a, d, h, (suturedHomology_eq_eigenspace e d h).trans ?_⟩
  rw [genus_crossTorus]
  norm_num

/-- **The curve may touch the surface**: there are a connected surface in the three-torus, a curve
that is odd on it and touches it, and data for which the homology is a line. -/
theorem exists_touched :
    ∃ (R : FibreSurface (𝓡 3) (FlatTorus 3)) (w : Set (FlatTorus 3))
      (a : FloerData (FlatTorus.orientation 3) w) (d : OrientationData a),
      IsConnected R.carrier ∧ ¬IsTransverseCurve (𝓡 3) R.map w ∧
        finrank ℂ ↥(d.suturedHomology R) = 1 := by
  obtain ⟨e⟩ : Nonempty (InstantonFloer.Closed.OrientedFrame (FlatTorus.orientation 3)) :=
    isProductOf_threeTorus.nonempty_orientedFrame
  have hc : IsConnected crossTorus.carrier :=
    isConnected_iff_connectedSpace.2 isProductOf_threeTorus.1.isOfType.connectedSpace
  obtain ⟨z, ht, ho⟩ := Supplements.exists_odd_touchingCircle
  obtain ⟨_, _, hS, -⟩ := Supplements.exists_isOddSurface (FlatTorus.orientation 3) hc ht ho
  obtain ⟨a, ⟨d⟩⟩ := (hS.marked (FlatTorus.orientation 3)).exists_orientationData ⟨e⟩
  exact ⟨crossTorus, _, a, d, hc, Supplements.not_isTransverseCurve_touchingCircle,
    (finrank_suturedHomology_torus d ⟨z, ht, ho⟩).1⟩

/-- **Several components**: for two parallel tori, on each of which the curve is odd, the homology is
a line, though the curve is even on their union. -/
theorem exists_disconnected :
    ∃ (R : FibreSurface (𝓡 3) (FlatTorus 3)) (w : Set (FlatTorus 3))
      (a : FloerData (FlatTorus.orientation 3) w) (d : OrientationData a),
      ¬R.IsOdd w ∧ finrank ℂ ↥(d.suturedHomology R) = 1 := by
  obtain ⟨w, a, d, h, -⟩ := exists_suturedHomology_eq_eigenspace
  have hw : crossTorus.IsOdd w := by
    by_contra hw
    rw [OrientationData.suturedHomology, if_pos ⟨isConnected_iff_connectedSpace.2
      isProductOf_threeTorus.1.isOfType.connectedSpace, hw⟩, finrank_bot] at h
    exact zero_ne_one h
  refine ⟨Supplements.parallelTori, w, a, d, Supplements.not_isOdd_parallelTori w, ?_⟩
  rw [OrientationData.suturedHomology,
    if_neg fun h => Supplements.not_isConnected_parallelTori h.1]
  exact Supplements.finrank_topEigenspace_parallelTori hw d

/-! ### Eigenspaces -/

/-- For genus two the values `(2, 2)` are kept, and `(-2, 2)`, `(2, -2)` and `(0, 2)` are not. -/
theorem mem_topEigenspace_two (x : Fin 4 → ℂ) :
    x ∈ topEigenspace (coordScaling ![2, -2, 2, 0]) (coordScaling ![2, 2, -2, 2]) 2 ↔
      x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := by
  rw [topEigenspace, Submodule.mem_inf, End.mem_maxGenEigenspace_coordScaling,
    End.mem_maxGenEigenspace_coordScaling]
  simp [Fin.forall_fin_succ]
  norm_num
  tauto

/-- For genus one the value of `R` is `0`, for genus three it is `4`. -/
theorem mem_topEigenspace_one_three (x : Fin 2 → ℂ) :
    (x ∈ topEigenspace (coordScaling ![0, 4]) (coordScaling ![2, 2]) 1 ↔ x 1 = 0) ∧
      (x ∈ topEigenspace (coordScaling ![0, 4]) (coordScaling ![2, 2]) 3 ↔ x 0 = 0) := by
  simp only [topEigenspace, Submodule.mem_inf, End.mem_maxGenEigenspace_coordScaling]
  simp [Fin.forall_fin_succ]
  norm_num

/-- A Jordan block belongs wholly to its eigenspace. -/
theorem topEigenspace_jordan :
    topEigenspace (Matrix.toLin' !![(2 : ℂ), 1; 0, 2]) (coordScaling ![2, 2]) 2 = ⊤ := by
  refine eq_top_iff.2 fun x _ =>
    ⟨?_, (End.mem_maxGenEigenspace_coordScaling _ _ x).2 fun k hk => ?_⟩
  · refine (End.mem_maxGenEigenspace _ _ _).2 ⟨2, ?_⟩
    ext k
    fin_cases k <;> simp [pow_two, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two,
      Matrix.vecHead, Matrix.vecTail] <;> ring
  · fin_cases k <;> simp at hk

/-- The index `i` picks the value `2 i` within the given subspace. -/
theorem mem_doubledEigenPart (x : Fin 3 → ℂ) :
    (x ∈ doubledEigenPart ⊤ (coordScaling ![2, -2, 1]) 1 ↔ x 1 = 0 ∧ x 2 = 0) ∧
      (x ∈ doubledEigenPart ⊤ (coordScaling ![2, -2, 1]) (-1) ↔ x 0 = 0 ∧ x 2 = 0) ∧
      (x ∈ doubledEigenPart ⊥ (coordScaling ![2, -2, 1]) 1 ↔ x = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [doubledEigenPart, Submodule.mem_inf, Submodule.mem_top, true_and,
      End.mem_maxGenEigenspace_coordScaling]
    simp [Fin.forall_fin_succ]
    norm_num
  · simp only [doubledEigenPart, Submodule.mem_inf, Submodule.mem_top, true_and,
      End.mem_maxGenEigenspace_coordScaling]
    simp [Fin.forall_fin_succ]
    norm_num
  · simp [doubledEigenPart]

/-- Two even classes and one odd have the difference `1`, one even and two odd `-1`. -/
theorem gradedDifference_three :
    gradedDifference (⊤ : Submodule ℂ (Fin 3 → ℂ))
        (fun p => End.maxGenEigenspace (coordScaling ![0, 0, 1]) (p.val : ℂ)) = 1 ∧
      gradedDifference (⊤ : Submodule ℂ (Fin 3 → ℂ))
        (fun p => End.maxGenEigenspace (coordScaling ![1, 1, 0]) (p.val : ℂ)) = -1 := by
  classical
  have h0 : ((0 : ZMod 2).val : ℂ) = 0 := by simp
  have h1 : ((1 : ZMod 2).val : ℂ) = 1 := by simp [ZMod.val_one]
  constructor
  all_goals
    unfold gradedDifference
    beta_reduce
    rw [End.finrank_top_inf_maxGenEigenspace_coordScaling,
      End.finrank_top_inf_maxGenEigenspace_coordScaling, h0, h1]
    simp only [Fintype.card_subtype]
    rw [Finset.card_filter, Finset.card_filter]
    simp [Fin.sum_univ_succ, -Finset.sum_boole]

end InstantonFloer.Admissible.SuturedHomologySanity

end
