/-
Fields of the trivial group, and the fields on empty manifolds.
-/
import Canon.Bordism.Monoidal
import Canon.ChernSimons.Classical.Field
import Canon.ChernSimons.Classical.Line
import Canon.Lemmas.ChernSimons.SurfaceCycles
import Canon.Lemmas.ChernSimons.TrivialGroupData
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Fields of the trivial group

Every closed oriented surface carries a field of the trivial group. The empty three-manifold with
its field is its own cut along the empty surface, and over an empty manifold the constants are
sections of the Chern–Simons line.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

namespace TrivialGroup

attribute [local instance] charts lieGroup

/-- A smooth map is a map of the connections of the trivial group. -/
theorem mem_connectionMaps {EM HM M EN HN N : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]
    {f : M → N} (hf : ContMDiff IM IN ∞ f) :
    (f : (bundle M).E → (bundle N).E) ∈ PrincipalBundle.connectionMaps
      (0 : ∀ q : (bundle N).E, TangentSpace IN q →L[ℝ] GroupLieAlgebra (𝓡 0) Unit)
      (0 : ∀ q : (bundle M).E, TangentSpace IM q →L[ℝ] GroupLieAlgebra (𝓡 0) Unit) :=
  ⟨hf, fun _ _ => rfl,
    fun _ => ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩

/-- The field of the trivial group on a surface. -/
@[reducible] def surfaceField (M : BordismB.ClosedOrientedManifold 2) :
    SurfaceField (𝓡 0) Unit where
  surface := M
  EQ := EuclideanSpace ℝ (Fin 2)
  HQ := EuclideanSpace ℝ (Fin 2)
  IQ := 𝓡 2
  bundle := bundle M.carrier
  isSmooth := isSmooth M.carrier (𝓡 2)
  connection := 0
  isConnection := isConnection M.carrier (𝓡 2)

/-- The field on the empty surface. -/
abbrev emptySurfaceField : SurfaceField (𝓡 0) Unit :=
  surfaceField (BordismB.ClosedOrientedManifold.empty 2)

instance : IsEmpty emptySurfaceField.surface.carrier := inferInstanceAs (IsEmpty Empty)

instance : IsEmpty emptySurfaceField.reverse.surface.carrier := inferInstanceAs (IsEmpty Empty)

instance : IsEmpty emptySurfaceField.bundle.E := inferInstanceAs (IsEmpty Empty)

instance : IsEmpty emptySurfaceField.reverse.bundle.E := inferInstanceAs (IsEmpty Empty)

/-- The field on the empty three-manifold. -/
def emptyField : ThreeManifoldField (𝓡 0) Unit :=
  letI : ChartedSpace (EuclideanHalfSpace 3) Empty := ChartedSpace.empty _ _
  haveI : IsManifold (𝓡∂ 3) ∞ Empty := inferInstance
  { carrier := Empty
    orientation :=
      { toFun := fun x => isEmptyElim x
        locally_const := fun x => isEmptyElim x }
    EP := EuclideanSpace ℝ (Fin 3)
    HP := EuclideanHalfSpace 3
    IP := 𝓡∂ 3
    bundle := bundle Empty
    isSmooth := isSmooth Empty (𝓡∂ 3)
    connection := 0
    isConnection := isConnection Empty (𝓡∂ 3)
    boundary := emptySurfaceField
    incl := fun x => x
    contMDiff_incl := fun x => isEmptyElim x
    isBoundary := ⟨fun x => isEmptyElim x, Topology.IsEmbedding.of_subsingleton _,
      Subsingleton.elim _ _, fun x => isEmptyElim x, by simp, fun x => isEmptyElim x⟩
    restriction := fun x => x
    mem_connectionMaps := mem_connectionMaps fun x => isEmptyElim x
    proj_restriction := fun _ => rfl }

instance : IsEmpty emptyField.carrier := inferInstanceAs (IsEmpty Empty)

instance : IsEmpty emptyField.bundle.E := inferInstanceAs (IsEmpty Empty)

instance : IsEmpty emptyField.boundary.surface.carrier := inferInstanceAs (IsEmpty Empty)

instance : IsEmpty emptyField.boundary.bundle.E := inferInstanceAs (IsEmpty Empty)

/-- The only map out of an empty surface's field. -/
abbrev emptyHom (S' : SurfaceField (𝓡 0) Unit) [IsEmpty S'.surface.carrier] [IsEmpty S'.bundle.E]
    (S : SurfaceField (𝓡 0) Unit) : SurfaceField.Hom S' S where
  base x := isEmptyElim x
  contMDiff_base x := isEmptyElim x
  injective_base x := isEmptyElim x
  preserves x := isEmptyElim x
  map q := isEmptyElim q
  mem_connectionMaps := ⟨fun q => isEmptyElim q, fun _ q => isEmptyElim q, fun q => isEmptyElim q⟩
  proj_map q := isEmptyElim q

/-- The empty three-manifold cut along the empty surface. -/
abbrev emptyCut : emptyField.Cut emptySurfaceField where
  embedding x := isEmptyElim x
  embeddingMap q := isEmptyElim q
  embeddingMap_mem := ⟨fun q => isEmptyElim q, fun _ q => isEmptyElim q, fun q => isEmptyElim q⟩
  proj_embeddingMap q := isEmptyElim q
  cut := emptyField
  glue := id
  preserves x := isEmptyElim x
  glueMap := id
  glueMap_mem := ⟨fun q => isEmptyElim q, fun _ q => isEmptyElim q, fun q => isEmptyElim q⟩
  proj_glueMap _ := rfl
  old := emptyHom _ _
  plus := emptyHom _ _
  minus := emptyHom emptySurfaceField.reverse _
  isCutAlong := ⟨by simp, ⟨fun x => isEmptyElim x, Topology.IsEmbedding.of_subsingleton _,
      fun x => isEmptyElim x, fun p => isEmptyElim p⟩,
    ⟨fun x => isEmptyElim x, Topology.IsEmbedding.of_subsingleton _, fun x => isEmptyElim x⟩,
    ⟨fun x => isEmptyElim x, Topology.IsEmbedding.of_subsingleton _, fun x => isEmptyElim x⟩,
    by simp [Set.range_eq_empty],
    ⟨fun x => isEmptyElim x, isProperMap_id, Function.surjective_id, fun x => isEmptyElim x⟩,
    ⟨funext fun x => isEmptyElim x, funext fun x => isEmptyElim x,
      Subsingleton.elim _ _, Set.injOn_id _⟩,
    Subsingleton.elim _ _⟩
  glue_old := Subsingleton.elim _ _
  glueMap_old := Subsingleton.elim _ _
  glueMap_plus := funext fun q => isEmptyElim q
  glueMap_minus := funext fun q => isEmptyElim q

end TrivialGroup

namespace UniversalData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)
  {EY HY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y]
  [IsManifold IY ∞ Y] [IsEmpty Y] (o : Manifold.Orientation IY Y)
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E]
  (A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G)

/-- Over an empty manifold a constant is a section of the line. -/
theorem const_mem_line (c : ℂ) : (fun _ _ => c) ∈ D.line o A := by
  refine ⟨fun y F₀ F₁ K _ _ _ k hk _ => ?_, fun F y y' w _ f hf _ => ?_⟩
  · show c = _
    rw [Manifold.smoothChain_eq_zero y.chain]
    simp [cylinderPhase, productPhase, cochainPhase]
  · show c = _
    rw [Manifold.smoothChain_eq_zero w]
    simp [cochainPhase]

end UniversalData

end ChernSimons
