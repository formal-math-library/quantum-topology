import Canon.AlgebraicTopology.ModelCategory.Transferred
import Canon.AlgebraicTopology.SimplicialSet.Pointed
import Canon.Topology.Category.CompactlyGenerated.Pointed
import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

universe u w v u'

open CategoryTheory Limits MonoidalCategory Simplicial HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

/-- The realization `|∗|` of the terminal simplicial set is the one-point space: `∗ ≅ Δ[0]` (both
are terminal) and `|Δ[0]|` has a unique point.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 65, unnumbered.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §19, unnumbered, prose.
Catalogue: ht-def-pointed-geometric-realization-and-singular-complex-adjunctio. -/
noncomputable def SSet.toTopTensorUnitIso : |𝟙_ SSet.{u}| ≅ TopCat.of PUnit.{u + 1} :=
  SSet.toTop.mapIso (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso
      CartesianMonoidalCategory.isTerminalTensorUnit).symm ≪≫
    TopCat.isoOfHomeo (Homeomorph.homeomorphOfUnique _ _)

/-- The pointed geometric realization `|−| : S* ⥤ Top*`: a pointed simplicial set `(X, x₀)` goes to
its realization `|X|`, pointed at the image of `|x₀| : |∗| = ∗ → |X|`, and `f` goes to `|f|`.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 65, unnumbered.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §19, unnumbered, prose.
Catalogue: ht-def-pointed-geometric-realization-and-singular-complex-adjunctio. -/
noncomputable def PointedSSet.toTop : PointedSSet.{u} ⥤ Under (TopCat.of PUnit.{u + 1}) :=
  Under.post SSet.toTop ⋙ (Under.mapIso SSet.toTopTensorUnitIso).symm.functor

/-- The pointed singular complex `Sing : Top* ⥤ S*`: a pointed space `(Y, y)` goes to its singular
simplicial set `Sing Y` (`n`-simplices the maps `Δⁿ → Y`), pointed at the constant simplices at `y`.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 65, unnumbered.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §19, unnumbered, prose.
Catalogue: ht-def-pointed-geometric-realization-and-singular-complex-adjunctio. -/
noncomputable def TopCat.toPointedSSet : Under (TopCat.of PUnit.{u + 1}) ⥤ PointedSSet.{u} :=
  (Under.mapIso SSet.toTopTensorUnitIso).symm.inverse ⋙
    (Under.post TopCat.toSSet ⋙ Under.map (sSetTopAdj.unit.app (𝟙_ SSet.{u})))

/-- The realization–singular adjunction `|−| ⊣ Sing` between pointed simplicial sets and pointed
spaces: Mathlib's `sSetTopAdj` on coslices, composed with the equivalence `Under |∗| ≌ Under ∗`.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 65, unnumbered.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §19, unnumbered, prose.
Catalogue: ht-def-pointed-geometric-realization-and-singular-complex-adjunctio. -/
noncomputable def pointedSSetTopAdj : PointedSSet.toTop.{u} ⊣ TopCat.toPointedSSet.{u} :=
  (Under.postAdjunctionLeft sSetTopAdj).comp
    (Under.mapIso SSet.toTopTensorUnitIso).symm.toAdjunction

/-- The underlying pointed space of a compactly generated pointed space: `T* ⥤ Top*`.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 65, unnumbered.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §19, unnumbered, prose.
Catalogue: ht-def-pointed-geometric-realization-and-singular-complex-adjunctio. -/
def PointedCGWHTop.toPointedTop : PointedCGWHTop.{u, w} ⥤ Under (TopCat.of PUnit.{w + 1}) :=
  Under.post (ObjectProperty.ι _ ⋙ CompactlyGenerated.compactlyGeneratedToTop)

/-- The singular functor `Sing : T* ⥤ S*` of the source: `Sing` of the underlying pointed space.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 65, unnumbered.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §19, unnumbered, prose.
Catalogue: ht-def-pointed-geometric-realization-and-singular-complex-adjunctio. -/
noncomputable def PointedCGWHTop.toPointedSSet : PointedCGWHTop.{u, w} ⥤ PointedSSet.{w} :=
  PointedCGWHTop.toPointedTop ⋙ TopCat.toPointedSSet

namespace TopCat

variable {D : Type u'} [Category.{v} D] (U : D ⥤ TopCat.{w})

/-- The Quillen weak equivalences of a category of spaces with underlying-space functor `U`: maps
`f` with `U f` a weak homotopy equivalence (bijective on `π₀` and on all `πₙ` at all basepoints).
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 65, unnumbered.
Catalogue: ht-def-quillen-model-structure-on-topological-spaces. -/
def quillenWeakEquivalencesOf : MorphismProperty D :=
  DeltaGenerated.weakHomotopyEquivalences.inverseImage (U ⋙ TopCat.toDeltaGenerated)

/-- The Quillen fibrations: maps `f` with `Sing (U f)` a Kan fibration of simplicial sets.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 65, unnumbered.
Catalogue: ht-def-quillen-model-structure-on-topological-spaces. -/
def quillenFibrationsOf : MorphismProperty D :=
  (fibrations SSet.{w}).inverseImage (U ⋙ TopCat.toSSet)

/-- The Quillen cofibrations: the maps with the left lifting property with respect to the maps
that are both Quillen fibrations and Quillen weak equivalences (trivial fibrations).
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 65, unnumbered.
Catalogue: ht-def-quillen-model-structure-on-topological-spaces. -/
def quillenCofibrationsOf : MorphismProperty D :=
  (quillenFibrationsOf U ⊓ quillenWeakEquivalencesOf U).llp

namespace modelCategoryQuillen

/-- The weak equivalences of `T*`.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 65, unnumbered.
Catalogue: ht-def-quillen-model-structure-on-topological-spaces. -/
scoped instance instWeakEquivalencesT : CategoryWithWeakEquivalences PointedCGWHTop.{u, w} :=
  ⟨quillenWeakEquivalencesOf (PointedCGWHTop.toPointedTop ⋙ Under.forget _)⟩

/-- The fibrations of `T*`.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 65, unnumbered.
Catalogue: ht-def-quillen-model-structure-on-topological-spaces. -/
scoped instance instFibrationsT : CategoryWithFibrations PointedCGWHTop.{u, w} :=
  ⟨quillenFibrationsOf (PointedCGWHTop.toPointedTop ⋙ Under.forget _)⟩

/-- The cofibrations of `T*`.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 65, unnumbered.
Catalogue: ht-def-quillen-model-structure-on-topological-spaces. -/
scoped instance instCofibrationsT : CategoryWithCofibrations PointedCGWHTop.{u, w} :=
  ⟨quillenCofibrationsOf (PointedCGWHTop.toPointedTop ⋙ Under.forget _)⟩

/-- The weak equivalences of `K*`.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 65, unnumbered.
Catalogue: ht-def-quillen-model-structure-on-topological-spaces. -/
scoped instance instWeakEquivalencesK :
    CategoryWithWeakEquivalences (Under (CompactlyGenerated.of.{u} PUnit.{w + 1})) :=
  ⟨quillenWeakEquivalencesOf (Under.forget _ ⋙ CompactlyGenerated.compactlyGeneratedToTop)⟩

/-- The fibrations of `K*`.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 65, unnumbered.
Catalogue: ht-def-quillen-model-structure-on-topological-spaces. -/
scoped instance instFibrationsK :
    CategoryWithFibrations (Under (CompactlyGenerated.of.{u} PUnit.{w + 1})) :=
  ⟨quillenFibrationsOf (Under.forget _ ⋙ CompactlyGenerated.compactlyGeneratedToTop)⟩

/-- The cofibrations of `K*`.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 65, unnumbered.
Catalogue: ht-def-quillen-model-structure-on-topological-spaces. -/
scoped instance instCofibrationsK :
    CategoryWithCofibrations (Under (CompactlyGenerated.of.{u} PUnit.{w + 1})) :=
  ⟨quillenCofibrationsOf (Under.forget _ ⋙ CompactlyGenerated.compactlyGeneratedToTop)⟩

/-- The weak equivalences of `Top*`.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 65, unnumbered.
Catalogue: ht-def-quillen-model-structure-on-topological-spaces. -/
scoped instance instWeakEquivalencesTop :
    CategoryWithWeakEquivalences (Under (TopCat.of PUnit.{w + 1})) :=
  ⟨quillenWeakEquivalencesOf (Under.forget _)⟩

/-- The fibrations of `Top*`.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 65, unnumbered.
Catalogue: ht-def-quillen-model-structure-on-topological-spaces. -/
scoped instance instFibrationsTop : CategoryWithFibrations (Under (TopCat.of PUnit.{w + 1})) :=
  ⟨quillenFibrationsOf (Under.forget _)⟩

/-- The cofibrations of `Top*`.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 65, unnumbered.
Catalogue: ht-def-quillen-model-structure-on-topological-spaces. -/
scoped instance instCofibrationsTop : CategoryWithCofibrations (Under (TopCat.of PUnit.{w + 1})) :=
  ⟨quillenCofibrationsOf (Under.forget _)⟩

end modelCategoryQuillen

/-- A commutative square of spaces `g : D → E`, `p : D → A`, `q : E → B`, `f : A → B` with `p`, `q`
Serre fibrations is a homotopy pullback if the induced map `D → A ×_B E` to the pullback is a weak
homotopy equivalence. The Serre hypotheses are part of the notion.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 9.4.
Catalogue: ht-def-homotopy-pullback-3. -/
def IsHomotopyPullback {D E A B : TopCat.{w}} (g : D ⟶ E) (p : D ⟶ A) (q : E ⟶ B) (f : A ⟶ B) :
    Prop :=
  IsSerreFibration p ∧ IsSerreFibration q ∧ ∃ h : p ≫ f = g ≫ q,
    DeltaGenerated.weakHomotopyEquivalences (TopCat.toDeltaGenerated.map (pullback.lift p g h))

end TopCat

namespace HomotopicalAlgebra

variable {C : Type u'} [Category.{v} C] [ModelCategory C]

/-- A commutative square `x : X → X'`, `f : X → Y`, `f' : X' → Y'`, `y : Y → Y'` in a model category
is a homotopy pullback square, exhibiting `X` as the homotopy pullback of `Y → Y' ← X'`: for some
weak equivalence `(a, c, b)` of this cospan to a cospan `Z → W ← Z'` with `W` fibrant and both
legs fibrations, the induced map `X → Z ×_W Z'` is a weak equivalence.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 2.3.22.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definition
3.6.1(ii); Remark 3.5.15(ii); Malkiewich, Spectra and stable homotopy theory (draft, 8 Aug 2023),
Definition 2.4.13.
Catalogue: ht-def-homotopy-pullback-square. -/
def IsHomotopyPullback {X X' Y Y' : C} (x : X ⟶ X') (f : X ⟶ Y) (f' : X' ⟶ Y') (y : Y ⟶ Y') :
    Prop :=
  ∃ (w : f ≫ y = x ≫ f') (Z Z' W : C) (a : Y ⟶ Z) (b : X' ⟶ Z') (c : Y' ⟶ W) (z : Z ⟶ W)
    (z' : Z' ⟶ W) (ha : a ≫ z = y ≫ c) (hb : b ≫ z' = f' ≫ c),
    IsFibrant W ∧ fibrations C z ∧ fibrations C z' ∧ weakEquivalences C a ∧
      weakEquivalences C b ∧ weakEquivalences C c ∧
      weakEquivalences C (pullback.lift (f := z) (g := z') (f ≫ a) (x ≫ b)
        (by simp only [Category.assoc, ha, hb, reassoc_of% w]))

end HomotopicalAlgebra

/-- The pointed realization of `(X, x₀)` has underlying space `|X|`.
Catalogue: ht-def-pointed-geometric-realization-and-singular-complex-adjunctio. -/
@[simp]
lemma PointedSSet.toTop_obj_right (X : PointedSSet.{u}) :
    (PointedSSet.toTop.obj X).right = |X.right| :=
  rfl
