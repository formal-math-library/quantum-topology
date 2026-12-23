/-
The defect surfaces and cobordisms without points.
-/
import Canon.DefectTQFT.RTDefect.Surface
import Canon.Lemmas.DefectTQFT.Bord.SmallSpheres

/-!
# Defect surfaces and cobordisms without points

For any defect data the empty extended surface with the empty complex is a defect surface, and
an extended bordism without points between two surfaces without points is a defect cobordism, of
any weight.

## Main definitions

* `DefectTQFT.RTDefect.emptyDefectSurface D`, `DefectTQFT.RTDefect.emptyDefectCobordism`.
-/

open scoped Manifold ContDiff
open BordismB Module AbstractSimplicialComplex

noncomputable section

universe u

namespace DefectTQFT.RTDefect

open StratifiedComplex

/-- The triangulation without vertices of a space without points. -/
def emptyTriangulation (X : Type) [TopologicalSpace X] [IsEmpty X] : TriangulationB X where
  numVertices := 0
  faces := ∅
  nonempty_of_mem _ h := h.elim
  down_closed _ h := h.elim
  singleton_mem v := v.elim0
  toHomeomorph :=
    haveI : IsEmpty ↥(⋃ s ∈ (∅ : Set (Finset (Fin 0))), closedFace s) :=
      ⟨fun y => by simpa using y.2⟩
    Homeomorph.empty

/-- The realisation of a complex without simplices by the triangulation without vertices. -/
theorem isRealisation_empty {n c : ℕ} {L : Fin (n + 1) → Type u} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I 1 X] [IsEmpty X] (o : Manifold.Orientation I X) (d : ℕ) :
    IsRealisation (StratifiedComplex.empty L c) (emptyTriangulation X) Fin.elim0 o d := by
  refine ⟨⟨le_rfl, fun s hs => hs.elim⟩, fun i => i.elim0, fun s => ?_, fun t ht => ?_,
    fun a _ h => h.elim⟩
  · simp only [emptyTriangulation, mem_faces, StratifiedComplex.empty, Option.isSome_none,
      Bool.false_eq_true, iff_false]
    exact id
  · simp [mem_faces, StratifiedComplex.empty] at ht

/-- Bordisms without simplices between objects without simplices are isomorphic relative to the
ends. -/
theorem isoRelEnds_of_forall_label_eq_none {n : ℕ} {D : DefectData.{u} n} {M N : DefectObj D}
    {W W' : Prebordism M N} (hM : ∀ s, M.complex.label s = none)
    (hN : ∀ s, N.complex.label s = none) (hW : ∀ s, W.complex.label s = none)
    (hW' : ∀ s, W'.complex.label s = none) : W.IsoRelEnds W' := by
  obtain ⟨e⟩ := equivalent_of_forall_label_eq_none hW hW'
  exact ⟨e, fun s hs => by simp [mem_faces, hM] at hs, fun s hs => by simp [mem_faces, hN] at hs⟩

/-- A collared bordism without simplices between objects without simplices has none. -/
theorem label_collared_eq_none {n : ℕ} {D : DefectData.{u} n} {M N : DefectObj D}
    {W : Prebordism M N} (hM : ∀ s, M.complex.label s = none)
    (hN : ∀ s, N.complex.label s = none) (hW : ∀ s, W.complex.label s = none) (s : Finset ℕ) :
    W.collared.complex.label s = none := by
  simp [Prebordism.collared, Prebordism.comp, Prebordism.cylinder, Prebordism.prism,
    Prebordism.prismLabel, StratifiedComplex.union, StratifiedComplex.map, hM, hN, hW]

variable (D : DefectData.{u} 3)

/-- The object without simplices. -/
def emptyDefectObj : DefectObj D where
  complex := StratifiedComplex.empty D.Label 1
  isModelled v hv := by simp [vertices, mem_faces, StratifiedComplex.empty] at hv

/-- The decorated bordism without simplices. -/
def emptyDefectBordism : DefectBordism (emptyDefectObj D) (emptyDefectObj D) where
  complex := StratifiedComplex.empty D.Label 0
  inMap := id
  outMap := id
  injOn_in := Function.injective_id.injOn
  injOn_out := Function.injective_id.injOn
  label_in s hs := by simp [emptyDefectObj, mem_faces, StratifiedComplex.empty] at hs
  label_out s hs := by simp [emptyDefectObj, mem_faces, StratifiedComplex.empty] at hs
  disjoint_ends := by simp [emptyDefectObj, vertices, mem_faces, StratifiedComplex.empty]
  isModelled v hv := by simp [vertices, mem_faces, StratifiedComplex.empty] at hv
  cone_in v hv := by simp [emptyDefectObj, vertices, mem_faces, StratifiedComplex.empty] at hv
  cone_out v hv := by simp [emptyDefectObj, vertices, mem_faces, StratifiedComplex.empty] at hv

/-- The empty defect surface. -/
def emptyDefectSurface : DefectSurface D where
  toExtendedSurface := ExtendedSurface.empty
  shape := emptyDefectObj D
  triangulation := emptyTriangulation _
  vertex := Fin.elim0
  isRealisation := isRealisation_empty _ 2

variable {D}

/-- An extended bordism without points between empty surfaces as a defect cobordism. -/
def emptyDefectCobordism (W : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
    [IsEmpty W.toBordismB.carrier] :
    DefectCobordism (emptyDefectSurface D) (emptyDefectSurface D) where
  toExtendedBordismB := W
  shape := emptyDefectBordism D
  triangulation := emptyTriangulation _
  vertex := Fin.elim0
  isRealisation := isRealisation_empty _ 3
  in_compat y := (ExtendedSurface.isEmpty_surface_empty.false
    ((emptyDefectSurface D).triangulation.toHomeomorph y)).elim
  out_compat y := (ExtendedSurface.isEmpty_surface_empty.false
    ((emptyDefectSurface D).triangulation.toHomeomorph y)).elim

/-- The cylinder over the empty surface with the weight `n`, as a defect cobordism. -/
def emptyCylinder (n : ℤ) : DefectCobordism (emptyDefectSurface D) (emptyDefectSurface D) :=
  haveI : IsEmpty (BordismB.cylinder ExtendedSurface.empty.surface).carrier :=
    inferInstanceAs (IsEmpty (Set.Icc (0 : ℝ) 1 × ExtendedSurface.empty.surface.carrier))
  emptyDefectCobordism
    ⟨BordismB.cylinder ExtendedSurface.empty.surface, n⟩

end DefectTQFT.RTDefect

end
