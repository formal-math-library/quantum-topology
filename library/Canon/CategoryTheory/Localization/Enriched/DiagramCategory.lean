import Canon.CategoryTheory.Localization.Deformation
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

universe w v u

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory

variable (V : Type u) [Category.{v} V] [CartesianMonoidalCategory V] [HasBinaryCoproducts V]

/-- The *disjoint-basepoint functor* `(−)_+ : V ⥤ V_*` of a cartesian monoidal category `V`
with binary coproducts: `v ↦ v ⨿ *`, based at the added copy of the terminal object `* = 𝟙_ V`
(the right coprojection), and `f ↦ f ⨿ *`. Here `V_*` denotes the coslice `Under (𝟙_ V)`.
Regime: a standard treatment assumes `V` cartesian closed symmetric monoidal, complete and cocomplete;
here `V` is cartesian monoidal with binary coproducts, and only its unit `𝟙_ V` (terminal) and
the coproducts are used; recovered by `CartesianMonoidalCategory.ofHasFiniteProducts` and the
binary coproducts of the cocomplete `V`.

Original citation: Riehl, Categorical Homotopy Theory, §3.3.
See more: Lenz, G-global homotopy theory and algebraic K-theory, arXiv:2012.12676, §2.2.2.1; Riehl,
Monoidal algebraic model structures, arXiv:1109.2883, Theorem 7.8.
Catalogue: ht-con-disjoint-basepoint-functor. -/
@[simps]
noncomputable def disjointBasepoint : V ⥤ Under (𝟙_ V) where
  obj v := Under.mk (coprod.inr : 𝟙_ V ⟶ v ⨿ 𝟙_ V)
  map f := Under.homMk (coprod.map f (𝟙 _))
    (by simp only [Under.mk_right, Under.mk_hom, coprod.inr_map, Category.id_comp])
  map_id _ := by
    ext; simp only [Under.mk_right, coprod.map_id_id, Under.homMk_right, Under.id_right]
  map_comp _ _ := by
    ext
    simp only [Under.mk_right, Under.homMk_right, Under.comp_right, coprod.map_map,
      Category.comp_id]

end CategoryTheory

namespace HomotopicalAlgebra

variable (D : Type w) [SmallCategory D] {M : Type u} [Category.{v} M] [HomotopicalCategory M]

/-- The diagram category `D ⥤ M` of a homotopical category `M` is homotopical with the
*pointwise* weak equivalences: `α : F ⟶ G` is one iff every component `α_d` is.

Original citation: Riehl, Categorical Homotopy Theory, §10.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194, §2,
prose after Definition 2.1; Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009,
Definition 9.2.1.
Catalogue: ht-def-bar-and-cobar-v-homotopical-structures-on-a-diagram-category. -/
instance HomotopicalCategory.functorCategory : HomotopicalCategory (D ⥤ M) where
  weakEquivalences := (weakEquivalences M).functorCategory D
  isMultiplicative :=
    { id_mem F := fun d => by
        simpa only [NatTrans.id_app] using (weakEquivalences M).id_mem (F.obj d)
      comp_mem f g hf hg := fun d => by
        simpa only [NatTrans.comp_app] using (weakEquivalences M).comp_mem _ _ (hf d) (hg d) }
  twoOutOfSix := ⟨fun f g h hfg hgh => by
    have H (d : D) := MorphismProperty.HasTwoOutOfSixProperty.of_twoOutOfSix
      (W := weakEquivalences M) (f.app d) (g.app d) (h.app d)
      (by simpa only [NatTrans.comp_app] using hfg d)
      (by simpa only [NatTrans.comp_app] using hgh d)
    exact ⟨fun d => (H d).1, fun d => (H d).2.1, fun d => (H d).2.2.1,
      fun d => by simpa only [NatTrans.comp_app] using (H d).2.2.2⟩⟩

/-- The weak equivalences of `D ⥤ M` are the natural transformations whose components are all
weak equivalences (the instance, unfolded).

Original citation: Riehl, Categorical Homotopy Theory, §10.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194, §2,
prose after Definition 2.1; Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009,
Definition 9.2.1.
Catalogue: ht-def-bar-and-cobar-v-homotopical-structures-on-a-diagram-category. -/
@[simp] lemma weakEquivalences_functorCategory_iff {F G : D ⥤ M} (α : F ⟶ G) :
    weakEquivalences (D ⥤ M) α ↔ ∀ d, weakEquivalences M (α.app d) := Iff.rfl

/-- The *pointwise* left deformation `(Q ∘ −, q ∘ −)` of `D ⥤ M` induced by a left deformation
`(Q, q)` of `M`: `F ↦ F ⋙ Q` with `q_F = F q : F ⋙ Q ⟶ F`. It is the usual deformation of
`M^D` ⸢by postcomposition⸣, available because `D` is unenriched (case (ii)). Not claimed: that
the diagrams `F ⋙ Q` are pointwise cofibrant.

Original citation: Riehl, Categorical Homotopy Theory, §9.2.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 3.1.
Catalogue: ht-def-bar-and-cobar-v-homotopical-structures-on-a-diagram-category. -/
@[simps]
def LeftDeformation.pointwise (Q : LeftDeformation M) : LeftDeformation (D ⥤ M) where
  functor := (Functor.whiskeringRight D M M).obj Q.functor
  ι := { app F := Functor.whiskerLeft F Q.ι }
  weakEquivalence_ι_app F := fun d => Q.weakEquivalence_ι_app (F.obj d)

/-- The *pointwise* right deformation `(R ∘ −, r ∘ −)` of `D ⥤ M` induced by a right deformation
`(R, r)` of `M`: `F ↦ F ⋙ R` with `r_F = F r : F ⟶ F ⋙ R`. It is the dual of the usual
deformation of `M^D` ⸢by postcomposition⸣, available because `D` is unenriched (case (ii)).
Not claimed: that the diagrams `F ⋙ R` are pointwise fibrant.

Original citation: Riehl, Categorical Homotopy Theory, §9.2.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 3.1.
Catalogue: ht-def-bar-and-cobar-v-homotopical-structures-on-a-diagram-category. -/
@[simps]
def RightDeformation.pointwise (R : RightDeformation M) : RightDeformation (D ⥤ M) where
  functor := (Functor.whiskeringRight D M M).obj R.functor
  ι := { app F := Functor.whiskerLeft F R.ι
         naturality _ _ f := by
           ext d
           simpa only [Functor.id_obj, Functor.whiskeringRight_obj_obj, Functor.comp_obj,
             Functor.id_map, NatTrans.comp_app, Functor.whiskerLeft_app,
             Functor.whiskeringRight_obj_map, Functor.whiskerRight_app] using
             R.ι.naturality (f.app d) }
  weakEquivalence_ι_app F := fun d => R.weakEquivalence_ι_app (F.obj d)

/-- Auxiliary: the bar structure with a free resolution on the diagram category `D ⥤ M`, for the
deformations `(Q, q)`, `(R, r)` of `M`: a resolution `bar` standing for `F ↦ B(D, D, F)`, with an
augmentation `ε : bar ⟶ 𝟭` that is a weak equivalence at every `QF`. Its left deformation is
`bar(Q−) → Q− → 1` (`leftDeformation`) and its right deformation is `R ∘ −`. The standard notion,
with `bar` tied to `B(D, D, −)`, is `TwoSidedBarHomotopicalStructure`.
Not claimed: that `bar` is `B(D, D, −)` (it is a field, and the identity functor is an
instance); that `D ⥤ M` with these deformations is a `V`-homotopical
category (Lemma 10.3.2).

Original citation: Riehl, Categorical Homotopy Theory, §10.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Theorem 20.8 (auxiliary; the standard notion is `TwoSidedBarHomotopicalStructure`).
Catalogue: ht-def-bar-and-cobar-v-homotopical-structures-on-a-diagram-category. -/
structure BarHomotopicalStructure (Q : LeftDeformation M) (R : RightDeformation M) where
  /-- The resolution standing for `F ↦ B(D, D, F)`. -/
  bar : (D ⥤ M) ⥤ (D ⥤ M)
  /-- The augmentation `ε : bar F → F`. -/
  augmentation : bar ⟶ 𝟭 (D ⥤ M)
  weakEquivalence_augmentation_app (F : D ⥤ M) :
    weakEquivalences (D ⥤ M) (augmentation.app ((Q.pointwise D).functor.obj F))

variable {D} {Q : LeftDeformation M} {R : RightDeformation M}

/-- The left deformation of the bar structure: `bar(QF) → QF → F` (`B(D, D, QF)` up to `barIso`
for a `TwoSidedBarHomotopicalStructure`), the augmentation at `QF` followed by the pointwise
`q_F`.

Original citation: Riehl, Categorical Homotopy Theory, §10.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Theorem 20.8; Lemma 13.5; Blumberg, Mandell, Localization for THH(ku) and the topological Hochschild
and cyclic homology of Waldhausen categories, arXiv:1111.4003, Definition 1.4.3.
Catalogue: ht-def-bar-and-cobar-v-homotopical-structures-on-a-diagram-category. -/
def BarHomotopicalStructure.leftDeformation (S : BarHomotopicalStructure D Q R) :
    LeftDeformation (D ⥤ M) where
  functor := (Q.pointwise D).functor ⋙ S.bar
  ι := Functor.whiskerLeft (Q.pointwise D).functor S.augmentation ≫ (Q.pointwise D).ι
  weakEquivalence_ι_app F := MorphismProperty.comp_mem _ _ _
    (S.weakEquivalence_augmentation_app _) ((Q.pointwise D).weakEquivalence_ι_app F)

/-- The right deformation of the bar structure: the pointwise `F → RF`.

Original citation: Riehl, Categorical Homotopy Theory, §10.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Theorem 20.8; Lemma 13.5; Blumberg, Mandell, Localization for THH(ku) and the topological Hochschild
and cyclic homology of Waldhausen categories, arXiv:1111.4003, Definition 1.4.3.
Catalogue: ht-def-bar-and-cobar-v-homotopical-structures-on-a-diagram-category. -/
@[nolint unusedArguments]
def BarHomotopicalStructure.rightDeformation (_S : BarHomotopicalStructure D Q R) :
    RightDeformation (D ⥤ M) :=
  R.pointwise D

end HomotopicalAlgebra
