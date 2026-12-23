/-
Triangulations match decorated complexes with decorated manifolds.
-/
import Canon.Lemmas.DefectTQFT.Bord.Examples.Line
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.CurveModels
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.ExistsTriangulation
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.SameBordism
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.SameTriangulation
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.SmoothBordism
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.SpaceModels
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.Triangulable

/-!
# Triangulations match decorated complexes with decorated manifolds

In dimensions up to three, the bordisms of decorated complexes over defect data match those of
decorated manifolds with smooth strata for the adjacency maps that the defect data triangulate.

## Main result

* `DefectTQFT.triangulationsMatch`
-/

open OrientedStratified DefectTQFT.StratifiedComplex FurtherTheory.PointDefects

universe u

namespace DefectTQFT

variable {n : ℕ} {D : DefectData.{u} (n + 1)} {F : (adjacencyLevel.{u} (n + 1)).Maps D.Label}

/-- **Triangulations are modelled on the defect data.**  In dimensions up to three, a complex of
which a neighbourhood that adjacency maps allow is an open part is modelled at the vertices there on
the defect data that triangulate these maps. -/
theorem StratifiedComplex.isModelledAt_of_isOpenPart {D : DefectData.{u} n}
    {F : (adjacencyLevel.{u} n).Maps D.Label} (hF : D.IsTriangulationOf F) (hn : n ≤ 3)
    {P : StratifiedComplex D.Label 0} {T : Decorated fullSpace D.Label (Euc n)}
    (hT : T ∈ (adjacencyLevel n).models F) {f : Euc n → P.Space}
    (hf : P.IsOpenPart T.toStratification T.label f) {y : Euc n} {v : ℕ}
    (hv : (f y).1 = Pi.single v 1) : IsModelledAt D.adjacency P v := by
  obtain rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  · exact Witness.isModelledAt_of_shift_eq _ (mem_vertices_of_mem (f y).2.2.2.1
      ((ne_zero_iff_mem_support (f y) v).1 (by simp [hv])))
  · exact isModelledAt_of_isOpenPart_curve hF hT hf hv
  · exact isModelledAt_of_isOpenPart_surface hF hT hf hv
  · exact isModelledAt_of_isOpenPart_space hF hT hf hv

/-- The vertices of a triangulation of a decorated manifold are modelled on the defect data. -/
theorem DecoratedClosed.isModelledAt (hF : D.IsTriangulationOf F) (hn : n ≤ 2)
    {X : DecoratedClosed F} {K : StratifiedComplex D.Label 1} {k : K.Space ≃ₜ X.carrier}
    (hk : K.IsLabelledTriangulation X.strat X.label k) {v : ℕ} (hv : v ∈ K.vertices) :
    IsModelledAt D.adjacency K v := by
  obtain ⟨P, rfl⟩ := exists_raise_eq K
  have hx : Pi.single v 1 ∈ (raise P).points := single_mem_points hv
  obtain ⟨_, ⟨T, hT, rfl⟩, f, hf, ⟨y, hy⟩, hfi⟩ := X.isLabelledAt (k ⟨_, hx⟩)
  have h := (hk.isOpenPart rfl X.isTopOriented X.mem_stratum).comp hf.injective fun y => (hfi y).1
  rw [show X.label ∘ f = Decorated.raise ∘ T.label from funext fun y => (hfi y).2,
    show k.symm ∘ f = raiseSpace P ∘ ((raiseSpace P).symm ∘ k.symm ∘ f) from
      funext fun y => ((raiseSpace P).apply_symm_apply _).symm] at h
  refine isModelledAt_tail_iff.1 (isModelledAt_of_isOpenPart hF.1 (by omega) hT
    (StratifiedComplex.isOpenPart_raise_iff.1 h) (y := y) ?_)
  show (k.symm (f y)).1 = _
  rw [hy, k.symm_apply_apply]

/-- The inner vertices of a triangulation of a decorated bordism are modelled on the defect data. -/
theorem DecoratedBord.isModelledAt (hF : D.IsTriangulationOf F) (hn : n + 1 ≤ 3)
    {X Y : DecoratedClosed F} {B : DecoratedBord X Y} {W : StratifiedComplex D.Label 0}
    {h : W.Space ≃ₜ B.carrier} (hh : W.IsLabelledTriangulation B.strat B.label h) {x : W.Space}
    {v : ℕ} (hx : x.1 = Pi.single v 1) (hi : h x ∈ B.strat.interior) :
    IsModelledAt D.adjacency W v := by
  obtain ⟨_, ⟨T, hT, rfl⟩, f, hf, ⟨y, hy⟩, hfi⟩ := B.isLabelledAt (h x) hi
  have h1 := (hh.isOpenPart rfl B.isTopOriented fun x => ⟨_, rfl, B.mem_stratum x⟩).comp
    hf.injective fun y => (hfi y).1
  rw [show B.label ∘ f = T.label from funext fun y => (hfi y).2] at h1
  refine isModelledAt_of_isOpenPart hF hn hT (isOpenPart_toHalf_iff.1 h1) (y := y) ?_
  show (h.symm (f y)).1 = _
  rw [hy, h.symm_apply_apply, hx]

/-- Decorated manifolds are triangulated by complexes over the defect data. -/
theorem exists_defectObj (hF : D.IsTriangulationOf F) (hn : n ≤ 2) (X : DecoratedClosed F) :
    ∃ M : DefectObj D, Nonempty (Triangulation M X) :=
  have ⟨_, hT⟩ := X.exists_triangulation hn
  exists_defectObj_of_triangulation hT fun _ _ hk _ => DecoratedClosed.isModelledAt hF hn hk

/-- Decorated bordisms are triangulated by bordisms of complexes over the defect data, with given
triangulations at the ends. -/
theorem exists_defectBordism (hF : D.IsTriangulationOf F) (hn : n + 1 ≤ 3) {M N : DefectObj D}
    {X Y : DecoratedClosed F} (a : Triangulation M X) (b : Triangulation N Y)
    (B : DecoratedBord X Y) : ∃ (W : DefectBordism M N) (h : _),
      W.toPrebordism.IsTriangulation B.toLabelledBord a.1 b.1 h := by
  obtain ⟨T, hT, ⟨hi, w, hw⟩, ⟨ho, w', hw'⟩, -⟩ :=
    B.exists_triangulation (by omega) a.2.labelAt_eq b.2.labelAt_eq
  exact exists_defectBordism_of_triangulation a b hT hi ho hw hw'
    (fun Z K k hk v => DecoratedClosed.isModelledAt hF (by omega) hk)
    fun W h hh x v hx hi => DecoratedBord.isModelledAt hF hn hh hx hi

/-- **Decorated complexes and decorated manifolds.**  In dimensions up to three, triangulations
match the bordisms of decorated complexes with those of decorated manifolds with smooth strata. -/
theorem triangulationsMatch (hF : D.IsTriangulationOf F) (hn : n + 1 ≤ 3) :
    TriangulationsMatch D F where
  exists_decoratedClosed M :=
    have ⟨X, a, ha⟩ := exists_decoratedClosed hF (by omega) M
    ⟨X, ⟨a, ha⟩⟩
  exists_defectObj := exists_defectObj hF (by omega)
  exists_decoratedBord a b W := exists_decoratedBord hF (by omega) W a.2 b.2
  exists_defectBordism := exists_defectBordism hF hn
  equiv := DecoratedBord.equiv_of_isTriangulation (by omega)
  isoRelEnds := DefectBordism.isoRelEnds_of_isTriangulation hn

end DefectTQFT
