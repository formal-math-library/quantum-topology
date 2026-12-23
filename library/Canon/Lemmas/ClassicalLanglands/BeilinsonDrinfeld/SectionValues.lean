import Canon.ClassicalLanglands.BeilinsonDrinfeld
import Canon.ClassicalLanglands.FormalDiscAtPoint
import Canon.LanglandsSatake.Torus.PointDivisor
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.PowerCurve
import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Topology
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.RationalImage

/-!
# The values of a section of the Beilinson–Drinfeld Grassmannian

A section over `X^I` of the Beilinson–Drinfeld Grassmannian has a value at each point of `X^I`.  For
a smooth connected curve `X` the square `X²` is irreducible, so a closed set of rational points that
contains the values of a section over `X²` at the pairs of different points contains all its values.

## Main results

* `LanglandsSatake.exists_ratPoint_mem`, `LanglandsSatake.exists_coord_ne`: rational points.
* `LanglandsSatake.sectionPoint`: the value of a section.
* `LanglandsSatake.sectionPoint_mem_closure_of_ne`: values are limits of those at different points.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Limits Topology
open AlgebraicGeometry.BeilinsonDrinfeld ClassicalLanglands LanglandsSatake.Torus

namespace LanglandsSatake

variable {k : Type u} [Field k]

section RationalPoint

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}

/-- Over an algebraically closed field a non-empty closed set of a smooth scheme has a rational
point. -/
theorem exists_ratPoint_mem [Smooth X.hom] {s : Set X.left} (hs : IsClosed s) (hne : s.Nonempty) :
    ∃ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X, ratPointImage z ∈ s := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨x, hxs, hx⟩ := nonempty_inter_closedPoints hne hs.isLocallyClosed
  refine ⟨Over.homMk (pointOfClosedPoint X.hom x hx) (pointOfClosedPoint_comp X.hom x hx), ?_⟩
  exact Eq.subst (motive := fun y => y ∈ s)
    (pointOfClosedPoint_apply X.hom x hx (IsLocalRing.closedPoint k)).symm hxs

/-- A smooth connected curve has two different rational points, so its square has a rational
point off the diagonal. -/
theorem exists_coord_ne [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left] :
    ∃ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X (ULift.{u} Bool),
      coord z ⟨false⟩ ≠ coord z ⟨true⟩ := by
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have := CurveBridge.nontrivial_space X.hom
  obtain ⟨p, -⟩ := exists_ratPoint_mem (X := X) isClosed_univ Set.univ_nonempty
  obtain ⟨y, hy⟩ := exists_ne (ratPointImage p)
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have hp : IsClosed ({ratPointImage p} : Set X.left) :=
    (pointEquivClosedPoint X.hom ⟨p.left, Over.w p⟩).2
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints (X := X.left)
    (Z := ({ratPointImage p} : Set X.left)ᶜ) ⟨y, hy⟩
    hp.isOpen_compl.isLocallyClosed
  refine ⟨tuple fun i => if i.down then p else
    Over.homMk (pointOfClosedPoint X.hom x hxc) (pointOfClosedPoint_comp X.hom x hxc), ?_⟩
  rw [coord_tuple, coord_tuple]
  intro h
  refine hx (Eq.trans ?_ (congrArg ratPointImage (show _ = p by simpa using h)))
  exact (pointOfClosedPoint_apply X.hom x hxc _).symm

/-- A closed subfunctor of the points of an irreducible scheme that contains the rational points of
a non-empty open subset contains all rational points. -/
theorem mem_of_forall_mem_open {Y : Over (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType Y.hom] [IrreducibleSpace Y.left]
    {Z : Subfunctor (schemePointsUlift.{u, w} Y)} (hZ : IsClosedSubfunctor Z) {U : Set Y.left}
    (hU : IsOpen U) (hne : U.Nonempty)
    (h : ∀ y : algSpecObj (CommAlgCat.of k k) ⟶ Y, y.left (IsLocalRing.closedPoint k) ∈ U →
      ULift.up y ∈ Z.obj (CommAlgCat.of k k)) (y : algSpecObj (CommAlgCat.of k k) ⟶ Y) :
    ULift.up y ∈ Z.obj (CommAlgCat.of k k) := by
  obtain ⟨W, i, hi, hmem⟩ := exists_isClosedImmersion_range_points_eq Z hZ
  have : JacobsonSpace Y.left := LocallyOfFiniteType.jacobsonSpace Y.hom
  have huniv : Set.range i.left = Set.univ := by
    by_contra hr
    have ho : IsOpen (Set.range i.left)ᶜ := i.left.isClosedEmbedding.isClosed_range.isOpen_compl
    obtain ⟨p, hp⟩ := nonempty_preirreducible_inter hU ho hne (Set.nonempty_compl.2 hr)
    obtain ⟨q, hq, hq'⟩ := nonempty_inter_closedPoints ⟨p, hp⟩ (hU.inter ho).isLocallyClosed
    obtain ⟨z, rfl⟩ := range_rationalImage.{u, w}.ge hq'
    obtain ⟨x, hx⟩ := (hmem _ z).1 (h z.down hq.1)
    exact hq.2 ⟨rationalImage x, congrArg rationalImage (ULift.down_injective hx)⟩
  obtain ⟨x, hx⟩ := exists_rationalPoint_of_mem_range.{u, w} i (y := ⟨y⟩)
    (huniv.ge (Set.mem_univ _))
  exact (hmem _ _).2 ⟨x, congrArg ULift.down hx⟩

end RationalPoint

instance : IsIso (algebraPoint k) :=
  have : IsIso ((Over.forget _).map (algebraPoint k)) :=
    inferInstanceAs (IsIso (𝟙 (Spec (CommRingCat.of k))))
  isIso_of_reflects_iso _ (Over.forget _)

variable {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] {I : Type u} [Finite I]

omit [IsSeparated X.hom] in
/-- The slice of the curve over the one point of the spectrum of the field, moved along a point of
the power. -/
theorem slice_algebraPoint (z : algSpecObj (CommAlgCat.of k k) ⟶ power X I) :
    lift (𝟙 X) (toUnit X ≫ algebraPoint k) ≫ X ◁ z =
      lift (𝟙 X) (toUnit X ≫ algebraPoint k ≫ z) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- The complement of the graphs of a rational point of the power, on the curve. -/
theorem preimage_offGraphs_algebraPoint (z : algSpecObj (CommAlgCat.of k k) ⟶ power X I) :
    (lift (𝟙 X) (toUnit X ≫ algebraPoint k)).left ⁻¹ᵁ offGraphs z =
      (lift (𝟙 X) (toUnit X ≫ algebraPoint k ≫ z)).left ⁻¹ᵁ offGraphs (𝟙 (power X I)) := by
  let := Fintype.ofFinite I
  have h : (X ◁ z).left ⁻¹ᵁ offGraphs (𝟙 (power X I)) = offGraphs z := by
    simp only [offGraphs, ClassicalLanglands.preimage_graphsComplementOpens, ← coord_comp,
      Category.comp_id]
  rw [← slice_algebraPoint, ← h]
  rfl

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  (s : TrivialisedTorsor.Class G (openInclusion (offGraphs (𝟙 (power X I)))))

/-- The value at a point of `X^I` of a section over `X^I` of the Beilinson–Drinfeld Grassmannian. -/
def sectionPoint {R : CommAlgCat.{u} k} (z : algSpecObj R ⟶ power X I) :
    (grassmannian X G I).obj R :=
  Point.map z ⟨𝟙 _, s⟩

/-- The values of the unit section are the trivial torsors with their unit sections. -/
theorem sectionPoint_unit [Flat G.hom] [LocallyOfFinitePresentation G.hom] {R : CommAlgCat.{u} k}
    (z : algSpecObj R ⟶ power X I) :
    sectionPoint (TrivialisedTorsor.Class.unit G (openInclusion (offGraphs (𝟙 (power X I))))) z =
      ⟨z, TrivialisedTorsor.Class.unit G _⟩ :=
  Point.ext_of_pullbackOpen (Category.comp_id z)
    ((TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).trans
      (TrivialisedTorsor.Class.pullbackOpen_trivial _ _))

/-- The value over the point `z` lies over `z`. -/
theorem x_sectionPoint {R : CommAlgCat.{u} k} (z : algSpecObj R ⟶ power X I) :
    Point.x (sectionPoint s z) = z :=
  Category.comp_id z

attribute [local instance] zariskiTopologyPoints in
/-- **The values of a section over `X²` are limits of its values at pairs of different points.** -/
theorem sectionPoint_mem_closure_of_ne [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom]
    [ConnectedSpace X.left]
    (s : TrivialisedTorsor.Class G (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool))))))
    {S : Set ((grassmannian X G (ULift.{u} Bool)).obj (CommAlgCat.of k k))}
    (hS : ∀ z : algSpecObj (CommAlgCat.of k k) ⟶ power X (ULift.{u} Bool),
      coord z ⟨false⟩ ≠ coord z ⟨true⟩ → sectionPoint s z ∈ S)
    (z : algSpecObj (CommAlgCat.of k k) ⟶ power X (ULift.{u} Bool)) :
    sectionPoint s z ∈ closure S := by
  let P := power X (ULift.{u} Bool)
  obtain ⟨W, hW, hW'⟩ := (isClosedSubfunctor_pointsClosure S).exists_comap
    (F := schemePointsUlift.{u, u + 1} P) (fun R z => sectionPoint s z.down)
    fun φ z => (Point.map_map _ _ _).symm
  have := isIntegral_power (X := X) (I := ULift.{u} Bool)
  have := (smooth_and_connectedSpace_power (X := X) (I := ULift.{u} Bool)).1
  let D := equalizer.ι (coord (𝟙 P) ⟨false⟩) (coord (𝟙 P) ⟨true⟩)
  have hD : IsOpen (Set.range D.left)ᶜ := D.left.isClosedEmbedding.isClosed_range.isOpen_compl
  have hcoord {T : Over (Spec (CommRingCat.of k))} (z : T ⟶ P) (i : Bool) :
      coord z ⟨i⟩ = z ≫ coord (𝟙 P) ⟨i⟩ := by rw [← coord_comp, Category.comp_id]
  have hne : (Set.range D.left)ᶜ.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := exists_coord_ne (X := X)
    refine ⟨(inv (algebraPoint k) ≫ z₀).left (IsLocalRing.closedPoint k), fun hy => hz₀ ?_⟩
    obtain ⟨x, hx⟩ : ∃ x : algSpecObj (CommAlgCat.of k k) ⟶ _, x ≫ D = inv (algebraPoint k) ≫ z₀ :=
      let ⟨x, hx⟩ := exists_rationalPoint_of_mem_range.{u, u} D (y := ⟨_⟩) hy
      ⟨x.down, congrArg ULift.down hx⟩
    have hD : coord D ⟨false⟩ = coord D ⟨true⟩ :=
      (hcoord D false).trans ((equalizer.condition _ _).trans (hcoord D true).symm)
    rw [← IsIso.hom_inv_id_assoc (algebraPoint k) z₀, ← hx]
    simp only [coord_comp, hD]
  have key := mem_of_forall_mem_open hW hD hne (fun y hy => ?_) z
  · rw [hW'] at key
    exact (pointsClosure_obj_eq_closure _).le key
  · rw [hW']
    refine subset_pointsClosure _ (hS y fun h => hy ?_)
    rw [hcoord, hcoord] at h
    exact ⟨(equalizer.lift y h).left (IsLocalRing.closedPoint k), congrArg
      (fun g : algSpecObj (CommAlgCat.of k k) ⟶ P => g.left (IsLocalRing.closedPoint k))
      (equalizer.lift_ι y h)⟩

end LanglandsSatake

end
