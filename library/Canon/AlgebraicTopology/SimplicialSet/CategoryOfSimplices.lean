import Canon.CategoryTheory.Basic
import Canon.CategoryTheory.Comma.Final
import Canon.CategoryTheory.Functor.KanExtension.Basic
import Canon.CategoryTheory.Limits.Shapes.End
import Canon.CategoryTheory.Limits.Weighted.Basic
import Canon.AlgebraicTopology.SimplicialSet.Subdivision
import Canon.AlgebraicTopology.SimplicialSet.TwistedArrow
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.SimplexCategory.Rev
import Mathlib.CategoryTheory.Functor.Hom

universe v u

open CategoryTheory Limits Opposite Simplicial

namespace CategoryTheory.Functor

/-- A functor `P : B ⥤ C` is a discrete right fibration if every arrow `f : c ⟶ P x'` has a unique
lift with codomain `x'`: the induced map of objects `Over x' → Over (P x')` is bijective.
Original citation: Riehl, Categorical Homotopy Theory, §7.1.
See more: Loregian–Riehl, Categorical notions of fibration, arXiv:1806.06129, Definition 2.1.1; Kock,
Spivak, Decomposition-space slices are toposes, arXiv:1807.06000.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Remark 7.3.6.
See more: Lurie, Kerodon, Definition 4.2.3.1 (Tag 01QH), right covering functor; Loregian–Riehl,
Categorical notions of fibration, arXiv:1806.06129.
Catalogue: ht-def-discrete-right-fibration. -/
def IsDiscreteRightFibration {B : Type u} [Category.{v} B] {C : Type*} [Category* C]
    (P : B ⥤ C) : Prop :=
  ∀ (x' : B) (f : Over (P.obj x')), ∃! g : Over x', (Over.post P).obj g = f

end CategoryTheory.Functor

namespace SSet

/-- The category of simplices `ΔX` of a simplicial set: objects `(⦋n⦌, x ∈ Xₙ)`, morphisms
`(⦋n⦌, x) ⟶ (⦋m⦌, y)` the maps `σ : ⦋n⦌ ⟶ ⦋m⦌` with `σ^* y = x`; the contravariant Grothendieck
construction of `X : Δᵒᵖ ⥤ Type`.
See more: Dugger, A primer on homotopy colimits, §17.6, unnumbered.
Original citation: Riehl, Categorical Homotopy Theory, §4.4.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194, §5,
prose before and after Lemma 5.1.
See more: Lurie, Higher algebra, Notation 6.3.2.5.
Catalogue: ht-def-category-of-simplices. -/
abbrev CategoryOfSimplices (X : SSet.{u}) : Type u := X.Elementsᵒᵖ

/-- The forgetful functor `Σ : ΔX ⥤ Δ`, `(⦋n⦌, x) ↦ ⦋n⦌` (Riehl's `Σ : el ND → Δ` for `X = ND`).
See more: Dugger, A primer on homotopy colimits, §17.6, unnumbered.
Original citation: Riehl, Categorical Homotopy Theory, §4.4.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194, §5.
See more: Lurie, Higher algebra, Notation 6.3.2.5.
Catalogue: ht-def-category-of-simplices. -/
abbrev CategoryOfSimplices.forget (X : SSet.{u}) : X.CategoryOfSimplices ⥤ SimplexCategory :=
  CategoryOfElements.πOp X

/-- A homological coefficient system on `X`: a functor to abelian groups from Dugger's `ΔK`, which
is `X.Elements = (ΔX)ᵒᵖ` (a face `dᵢ` of `X` induces `F(n, a) ⟶ F(n - 1, dᵢ a)`).
See more: Dugger, A primer on homotopy colimits, §17.6, unnumbered.
Catalogue: ht-def-local-coefficient-system-2. -/
abbrev HomologicalCoefficientSystem (X : SSet.{u}) : Type (u + 1) :=
  X.Elements ⥤ AddCommGrpCat.{u}

/-- A cohomological coefficient system on `X`: a functor `ΔX ⥤ Ab` (Dugger's `(ΔK)ᵒᵖ ⥤ Ab`).
See more: Dugger, A primer on homotopy colimits, §17.6, unnumbered.
Catalogue: ht-def-local-coefficient-system-2. -/
abbrev CohomologicalCoefficientSystem (X : SSet.{u}) : Type (u + 1) :=
  X.CategoryOfSimplices ⥤ AddCommGrpCat.{u}

/-- A homological coefficient system is locally constant if it sends every morphism to an
isomorphism.
See more: Dugger, A primer on homotopy colimits, §17.6, unnumbered.
Catalogue: ht-def-local-coefficient-system-2. -/
def HomologicalCoefficientSystem.IsLocallyConstant {X : SSet.{u}}
    (F : X.HomologicalCoefficientSystem) : Prop :=
  ∀ ⦃a b : X.Elements⦄ (f : a ⟶ b), IsIso (F.map f)

namespace HomologicalCoefficientSystem

variable {X : SSet.{u}} (F : X.HomologicalCoefficientSystem)

/-- The simplicial abelian group `[n] ↦ ⊕_{a ∈ Xₙ} F(n, a)`, as the left Kan extension of `F`
along the projection `X.Elements ⥤ Δᵒᵖ` (a chosen one: defined up to unique isomorphism).
Not claimed here: that its faces and degeneracies are Dugger's, the ones induced on the
coproducts by those of `X` and the functoriality of `F`.
See more: Dugger, A primer on homotopy colimits, §17.6, unnumbered.
Catalogue: ht-def-cohomology-with-local-coefficients-2. -/
noncomputable def simplicialObject : SimplicialObject AddCommGrpCat.{u} :=
  (CategoryOfElements.π X).leftKanExtension F

/-- The chain complex `C_*(X; F)`, the alternating face map complex of `simplicialObject F`.
See more: Dugger, A primer on homotopy colimits, §17.6, unnumbered.
Catalogue: ht-def-cohomology-with-local-coefficients-2. -/
noncomputable def chainComplex : ChainComplex AddCommGrpCat.{u} ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex _).obj F.simplicialObject

/-- The homology `Hₙ(X; F)` of `X` with coefficients in `F`.
See more: Dugger, A primer on homotopy colimits, §17.6, unnumbered.
Catalogue: ht-def-cohomology-with-local-coefficients-2. -/
noncomputable def homology (n : ℕ) : AddCommGrpCat.{u} :=
  F.chainComplex.homology n

end HomologicalCoefficientSystem

namespace CohomologicalCoefficientSystem

variable {X : SSet.{u}} (F : X.CohomologicalCoefficientSystem)

/-- The cosimplicial abelian group `[n] ↦ ∏_{a ∈ Xₙ} F(n, a)`, as the right Kan extension of `F`
along `πOp X : ΔX ⥤ Δ` (a chosen one: defined up to unique isomorphism).
Not claimed here: that its cofaces and codegeneracies are Dugger's, the ones induced on the
products by those of `X` and the functoriality of `F`.
See more: Dugger, A primer on homotopy colimits, §17.6, unnumbered.
Catalogue: ht-def-cohomology-with-local-coefficients-2. -/
noncomputable def cosimplicialObject : CosimplicialObject AddCommGrpCat.{u} :=
  (CategoryOfSimplices.forget X).rightKanExtension F

/-- The cochain complex `C^*(X; F)`, the alternating coface map complex.
See more: Dugger, A primer on homotopy colimits, §17.6, unnumbered.
Catalogue: ht-def-cohomology-with-local-coefficients-2. -/
noncomputable def cochainComplex : CochainComplex AddCommGrpCat.{u} ℕ :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).obj F.cosimplicialObject

/-- The cohomology `Hⁿ(X; F)` of `X` with coefficients in `F`.
See more: Dugger, A primer on homotopy colimits, §17.6, unnumbered.
Catalogue: ht-def-cohomology-with-local-coefficients-2. -/
noncomputable def cohomology (n : ℕ) : AddCommGrpCat.{u} :=
  F.cochainComplex.homology n

end CohomologicalCoefficientSystem

end SSet

namespace CategoryTheory

variable (D : Type u) [SmallCategory D]

/-- The source of a composable string: `(⦋n⦌, d₀ → ⋯ → dₙ) ↦ d₀`, covariant on `(nerve D).Elements`
(a morphism over `σ : ⦋m⦌ ⟶ ⦋n⦌` gives `d₀ ⟶ d_{σ 0}`).
Original citation: Riehl, Categorical Homotopy Theory, §4.4.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194, §5,
prose on ΔD.
Catalogue: ht-con-the-source-functor-s-el-nd-d-op. -/
def nerveElementsSource : (nerve D).Elements ⥤ D where
  obj e := e.2.obj 0
  map {e e'} φ := e.2.map (homOfLE (Fin.zero_le _)) ≫ eqToHom (by rw [← φ.2]; rfl)
  map_id := by
    rintro ⟨n, x⟩
    change x.map _ ≫ 𝟙 _ = 𝟙 _
    rw [Category.comp_id]
    exact x.map_id _
  map_comp := by
    rintro ⟨n, x⟩ ⟨m, y⟩ ⟨k, z⟩ ⟨f, hf⟩ ⟨g, hg⟩
    obtain ⟨f, rfl⟩ : ∃ f' : n ⟶ m, f' = f := ⟨f, rfl⟩
    obtain ⟨g, rfl⟩ : ∃ g' : m ⟶ k, g' = g := ⟨g, rfl⟩
    change ((nerve D).map f) x = y at hf
    change ((nerve D).map g) y = z at hg
    subst hf hg
    change x.map _ ≫ 𝟙 _ = (x.map _ ≫ 𝟙 _) ≫ x.map _ ≫ 𝟙 _
    simp only [Category.comp_id]
    exact (congrArg x.map (Subsingleton.elim _ _)).trans (x.map_comp _ _)

/-- Riehl's source functor `S : el(ND) ⥤ Dᵒᵖ` from the category of simplices of the nerve, sending
a composable string to its source.
Original citation: Riehl, Categorical Homotopy Theory, §4.4.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194, §5.
Catalogue: ht-con-the-source-functor-s-el-nd-d-op. -/
def nerveSimplicesSource : (nerve D).CategoryOfSimplices ⥤ Dᵒᵖ :=
  (nerveElementsSource D).op

variable {D} in
/-- The homological coefficient system `([n], i₀ → ⋯ → iₙ) ↦ F(i₀)` on the nerve induced by a
functor `F : D ⥤ Ab`.
See more: Dugger, A primer on homotopy colimits, §17.6, unnumbered.
Catalogue: ht-def-cohomology-with-local-coefficients-2. -/
def nerveCoefficientSystem (F : D ⥤ AddCommGrpCat.{u}) : (nerve D).HomologicalCoefficientSystem :=
  nerveElementsSource D ⋙ F

/-- The twisted arrow category `tw C` of a category `C`, in Riehl's convention: the category of
elements of `Hom : Cᵒᵖ × C ⥤ Type`, with objects the arrows `f : a ⟶ b` and morphisms `f ⟶ f'`
the pairs `(u : a' ⟶ a, v : b ⟶ b')` with `f' = u ≫ f ≫ v`.
Lurie's category `TwArr(C)` (DAG X, Construction 3.3.5) and Cisinski's twisted arrow category
(Remark 5.6.4) are the opposite category. The sources below that start from a simplicial set or
an ∞-category (Barwick, BDGNS, Cisinski 5.6.1 and 5.6.3, Gaitsgory–Rozenblyum, Lurie's
Constructions 4.2.1 and 5.2.1.1, Riehl's footnote 5) are rendered by `SSet.edgewiseSubdivision`.
The nerve of `TwistedArrow C` is isomorphic to `SSet.edgewiseSubdivision.obj (nerve C)`.
See more: Barwick, Spectral Mackey functors I, 2.4, prose.
See more: Lurie, DAG X, Construction 4.2.1.
Original citation: Barwick, Dotto, Glasman, Nardin, Shah, Parametrized higher category theory and higher algebra.
See more: BDGNS, Exposé I, Appendix A, unnumbered (glossary entry for Õ(C)).
See more: Lurie, Higher algebra, Construction 5.2.1.1.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.6.3.
See more: Lurie, Kerodon, Construction 8.1.0.1 (Tag 00AZ).
Original citation: Riehl, Categorical Homotopy Theory, p. 85.
See more: Kock, Spivak, Decomposition-space slices are toposes, arXiv:1807.06000, §2; Lurie, Kerodon,
Remark 8.1.0.3.
See more: Barwick, Spectral Mackey functors I, Notation 2.3.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Remark 5.6.4.
See more: Kock–Spivak, Decomposition-space slices are toposes, arXiv:1807.06000; Lurie, Kerodon,
Remark 8.1.0.3 (Tag 03JC).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.4.3, unnumbered.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 5.6.1.
See more: Kock, Spivak, Decomposition-space slices are toposes, arXiv:1807.06000.
See more: Lurie, DAG X, Construction 3.3.5.
Original citation: Riehl, Categorical Homotopy Theory, p. 94.
See more: Kock, Spivak, Decomposition-space slices are toposes, arXiv:1807.06000, §2; Lurie, Kerodon,
Remark 8.1.0.3.
Catalogue: ht-con-twisted-arrow-category. -/
abbrev TwistedArrow (C : Type*) [Category* C] := (Functor.hom C).Elements

end CategoryTheory
