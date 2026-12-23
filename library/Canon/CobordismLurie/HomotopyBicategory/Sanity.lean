import Canon.CobordismLurie.FirstHoCat.Sanity
import Canon.CobordismLurie.HomotopyBicategory
import Canon.CobordismLurie.HomotopyBicategory.Diagram.Bicategory.Sanity
import Canon.HigherCat.ArrowSpace.Sanity
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.DoubleNerveBicategory
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.SimplexFaces
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.BarTwoCells
import Canon.Lemmas.CobordismLurie.FirstHoCat.HoCat
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.LineScalar
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.QuasiInverse
import Canon.Lemmas.HigherCat.InvertibleTriangle
import Canon.Lemmas.HigherCat.SegalInverse
import Canon.Lemmas.HigherCat.InvertibleArrow
import Canon.Lemmas.HigherCat.MonoidNerve
import Mathlib.Algebra.Order.Monoid.Unbundled.TypeTags

/-!
# Tests of the homotopy 2-category

The 1-morphisms are the objects of the mapping objects, the 2-morphisms the path components of
their spaces of arrows. A composition witness composes its sides, the first first, whatever
quasi-inverse was chosen, and in a complete space isomorphic 1-morphisms are those in one path
component. The underlying 1-morphism runs between the two objects and every 1-morphism underlies
one. The associator and the unitors are determined by the foldings, and other quasi-inverses and
other points over the objects give the same composition, identities and coherence. The nerve of a
category gives back the category. In graded lines 2-morphisms have scalars, which compositions and
whiskerings multiply. For the double nerve of a partially ordered monoid the 1-morphisms compose by
the product, there is a 2-morphism from one to another exactly along the order, and among the
unbounded monotone self-maps of the natural numbers the successor has a left and no right adjoint.
An invertible 1-morphism has both adjoints. On a constant space there is a 1-morphism between two
points exactly when they lie in one component, and in a bar construction parallel 2-morphisms may
differ.
-/

namespace CobordismLurie.HomotopyBicategory

namespace Tests

universe u

open CategoryTheory CategoryTheory.Prod Simplicial Opposite HigherCat MonoidalCategory
  CartesianMonoidalCategory HigherCat.NUpleSimplicialSpace

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} {hX : IsNFoldSegal X}
  {a b c d : HomotopyBicategory X hX}

/-- The objects are those of the space, each once. -/
theorem bijective_obj :
    Function.Bijective (HomotopyBicategory.obj : HomotopyBicategory X hX → X.Obj) :=
  ⟨fun ⟨_⟩ ⟨_⟩ e => congrArg HomotopyBicategory.mk e, fun x => ⟨⟨x⟩, rfl⟩⟩

/-- The 1-morphisms from `a` to `b` are the objects of the mapping object, each once. -/
theorem bijective_arrow (a b : HomotopyBicategory X hX) :
    Function.Bijective (fun f : a ⟶ b => Hom.arrow f) :=
  ⟨fun _ _ e => congrArg homMk e, fun x => ⟨homMk x, rfl⟩⟩

/-- The 2-morphisms are the path components of the spaces of 1-morphisms of the mapping
object. -/
theorem twoMorphisms_eq (f g : a ⟶ b) :
    (f ⟶ g) = SSet.π₀ (((X.homSpace a.obj b.obj).homSpace (Hom.arrow f) (Hom.arrow g)).obj
      (op (zeroIndex n))) :=
  rfl

/-- The three edges of some 3-simplex are isomorphic to any three composable 1-morphisms, and over
it the associator is the one 2-morphism that carries the folding on the left to the folding on the
right. -/
theorem associator_characterised (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d) :
    ∃ (W : level (simplexDiagram hX).toFunctor (LabelledSimplex.quadruple a.obj b.obj c.obj d.obj))
      (ix : f ≅ (show a ⟶ b from (pr (simplexDiagram hX).toFunctor
        (quadEdge₀₁ a.obj b.obj c.obj d.obj)).obj W))
      (iy : g ≅ (show b ⟶ c from (pr (simplexDiagram hX).toFunctor
        (quadEdge₁₂ a.obj b.obj c.obj d.obj)).obj W))
      (iz : k ≅ (show c ⟶ d from (pr (simplexDiagram hX).toFunctor
        (quadEdge₂₃ a.obj b.obj c.obj d.obj)).obj W)),
      ∀ θ : (f ≫ g) ≫ k ⟶ f ≫ g ≫ k,
        θ ≫ (isSegalDiagram_simplexDiagram hX).fold (IsSegalDiagram.face₀₁₃ _ _ _ _) ix.hom
            ((isSegalDiagram_simplexDiagram hX).fold (IsSegalDiagram.face₁₂₃ _ _ _ _) iy.hom
              iz.hom) =
          (isSegalDiagram_simplexDiagram hX).fold (IsSegalDiagram.face₀₂₃ _ _ _ _)
            ((isSegalDiagram_simplexDiagram hX).fold (IsSegalDiagram.face₀₁₂ _ _ _ _) ix.hom
              iy.hom) iz.hom ↔
        θ = (Bicategory.associator f g k).hom := by
  have hP := isSegalDiagram_simplexDiagram hX
  have key := hP.assocIso_fold (IsSegalDiagram.face₀₁₂ a.obj b.obj c.obj d.obj)
    (IsSegalDiagram.face₁₂₃ a.obj b.obj c.obj d.obj)
    (IsSegalDiagram.face₀₂₃ a.obj b.obj c.obj d.obj)
    (IsSegalDiagram.face₀₁₃ a.obj b.obj c.obj d.obj)
    (hP.tripleIso₁ f g k).hom (hP.tripleIso₂ f g k).hom (hP.tripleIso₃ f g k).hom
  refine ⟨_, hP.tripleIso₁ f g k, hP.tripleIso₂ f g k, hP.tripleIso₃ f g k,
    fun θ => ⟨fun h => ?_, fun h => h ▸ key⟩⟩
  exact (cancel_mono (hP.fold (IsSegalDiagram.face₀₁₃ a.obj b.obj c.obj d.obj)
    (hP.tripleIso₁ f g k).hom (hP.fold (IsSegalDiagram.face₁₂₃ a.obj b.obj c.obj d.obj)
      (hP.tripleIso₂ f g k).hom (hP.tripleIso₃ f g k).hom))).1 (h.trans key.symm)

/-- The unitors read the degenerate edges over every simplex through an edge isomorphic to the
1-morphism. -/
theorem unitors_fold {t : LabelledSimplex X.Obj} {e : LabelledSimplex.pair a.obj b.obj ⟶ t}
    (w : LabelledSimplex.point a.obj ⟶ t) (w' : LabelledSimplex.point b.obj ⟶ t)
    (hw : LabelledSimplex.pos w 0 = LabelledSimplex.pos e 0)
    (hw' : LabelledSimplex.pos w' 0 = LabelledSimplex.pos e 1)
    {W : level (simplexDiagram hX).toFunctor t} (f : a ⟶ b)
    (i : f ⟶ (show a ⟶ b from (pr (simplexDiagram hX).toFunctor e).obj W)) :
    (Bicategory.leftUnitor f).hom ≫ i =
        (isSegalDiagram_simplexDiagram hX).fold (TriangleOn.unitLeft w e hw)
          ((isSegalDiagram_simplexDiagram hX).baseIso (basePoint hX) w W).hom i ∧
      (Bicategory.rightUnitor f).hom ≫ i =
        (isSegalDiagram_simplexDiagram hX).fold (TriangleOn.unitRight e w' hw') i
          ((isSegalDiagram_simplexDiagram hX).baseIso (basePoint hX) w' W).hom :=
  ⟨(isSegalDiagram_simplexDiagram hX).leftIso_fold _ w hw _ i,
    (isSegalDiagram_simplexDiagram hX).rightIso_fold _ w' hw' _ i⟩

/-- A witness with sides isomorphic to `f` and `g` has a composite isomorphic to `f` followed by
`g`, so the choice of quasi-inverses changes composites only up to isomorphism. -/
theorem nonempty_iso_comp_of_witness {f : a ⟶ b} {g : b ⟶ c}
    (t : (X.compSpace a.obj b.obj c.obj).Obj)
    (i : f ≅ homMk (objMap (X.compFirst a.obj b.obj c.obj) t))
    (j : g ≅ homMk (objMap (X.compSecond a.obj b.obj c.obj) t)) :
    Nonempty (f ≫ g ≅ homMk (objMap (X.compComposite a.obj b.obj c.obj) t)) := by
  have hP := isSegalDiagram_simplexDiagram hX
  let W : level (simplexDiagram hX).toFunctor (LabelledSimplex.triple a.obj b.obj c.obj) :=
    (⟨t⟩ : FirstHoCat (simplexSpace X ![a.obj, b.obj, c.obj]) (isSegalSpace_simplexSpace hX _))
  have e₁ : (pr (simplexDiagram hX).toFunctor (edge₀₁ a.obj b.obj c.obj)).obj W =
      homMk (a := a) (b := b) (objMap (X.compFirst a.obj b.obj c.obj) t) :=
    congrArg (fun φ => (⟨objMap φ t⟩ : FirstHoCat (simplexSpace X ![a.obj, b.obj])
      (isSegalSpace_simplexSpace hX _))) (simplexMap_edge₀₁ X a.obj b.obj c.obj)
  have e₂ : (pr (simplexDiagram hX).toFunctor (edge₁₂ a.obj b.obj c.obj)).obj W =
      homMk (a := b) (b := c) (objMap (X.compSecond a.obj b.obj c.obj) t) :=
    congrArg (fun φ => (⟨objMap φ t⟩ : FirstHoCat (simplexSpace X ![b.obj, c.obj])
      (isSegalSpace_simplexSpace hX _))) (simplexMap_edge₁₂ X a.obj b.obj c.obj)
  have e₀ : (pr (simplexDiagram hX).toFunctor (edge₀₂ a.obj b.obj c.obj)).obj W =
      homMk (a := a) (b := c) (objMap (X.compComposite a.obj b.obj c.obj) t) :=
    congrArg (fun φ => (⟨objMap φ t⟩ : FirstHoCat (simplexSpace X ![a.obj, c.obj])
      (isSegalSpace_simplexSpace hX _))) (simplexMap_edge₀₂ X a.obj b.obj c.obj)
  exact ⟨((isSegalDiagram_simplexDiagram hX).compFunctor a.obj b.obj c.obj).mapIso
    (Iso.prod (i ≪≫ eqToIso e₁.symm) (j ≪≫ eqToIso e₂.symm)) ≪≫
      ((isSegalDiagram_simplexDiagram hX).pairIso a.obj b.obj c.obj).app W ≪≫ eqToIso e₀⟩

/-- A witness composes its first arrow, followed by its second, to its composite. -/
theorem comp_of_witness (t : (X.compSpace a.obj b.obj c.obj).Obj) :
    Nonempty ((show a ⟶ b from homMk (objMap (X.compFirst a.obj b.obj c.obj) t)) ≫
        (show b ⟶ c from homMk (objMap (X.compSecond a.obj b.obj c.obj) t)) ≅
      homMk (objMap (X.compComposite a.obj b.obj c.obj) t)) :=
  nonempty_iso_comp_of_witness t (Iso.refl _) (Iso.refl _)

/-- The comparison of composites of a Segal diagram is natural in the morphisms over a
triangle. -/
theorem hcomp_of_morphism {O : Type u} {P : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{u, u}}
    (hP : IsSegalDiagram P) {x y z : O}
    {T T' : level P (LabelledSimplex.triple x y z)} (φ : T ⟶ T') :
    ((hP.compFunctor x y z).map ((pr P (edge₀₁ x y z)).map φ ×ₘ 𝟙 ((pr P (edge₁₂ x y z)).obj T)) ≫
      (hP.compFunctor x y z).map
        (𝟙 ((pr P (edge₀₁ x y z)).obj T') ×ₘ (pr P (edge₁₂ x y z)).map φ)) ≫
        (hP.pairIso x y z).hom.app T' =
      (hP.pairIso x y z).hom.app T ≫ (pr P (edge₀₂ x y z)).map φ := by
  refine Eq.trans ?_ ((hP.pairIso x y z).hom.naturality φ)
  refine congrArg (· ≫ (hP.pairIso x y z).hom.app T') ?_
  refine ((hP.compFunctor x y z).map_comp ((pr P (edge₀₁ x y z)).map φ ×ₘ 𝟙 _)
    (𝟙 _ ×ₘ (pr P (edge₁₂ x y z)).map φ)).symm.trans ?_
  exact congrArg (hP.compFunctor x y z).map
    (Prod.ext (Category.comp_id _) (Category.id_comp _))

/-- A 2-morphism of witnesses whiskers to its composite face: its first face whiskered by the
second side, followed by its second face whiskered by the first, is its composite face under the
comparisons of composites. -/
theorem hcomp_of_witness
    {T T' : level (simplexDiagram hX).toFunctor (LabelledSimplex.triple a.obj b.obj c.obj)}
    (φ : T ⟶ T') :
    let f : a ⟶ b := (pr (simplexDiagram hX).toFunctor (edge₀₁ a.obj b.obj c.obj)).obj T
    let f' : a ⟶ b := (pr (simplexDiagram hX).toFunctor (edge₀₁ a.obj b.obj c.obj)).obj T'
    let g : b ⟶ c := (pr (simplexDiagram hX).toFunctor (edge₁₂ a.obj b.obj c.obj)).obj T
    let g' : b ⟶ c := (pr (simplexDiagram hX).toFunctor (edge₁₂ a.obj b.obj c.obj)).obj T'
    let α : f ⟶ f' := (pr (simplexDiagram hX).toFunctor (edge₀₁ a.obj b.obj c.obj)).map φ
    let β : g ⟶ g' := (pr (simplexDiagram hX).toFunctor (edge₁₂ a.obj b.obj c.obj)).map φ
    let h : a ⟶ c := (pr (simplexDiagram hX).toFunctor (edge₀₂ a.obj b.obj c.obj)).obj T
    let h' : a ⟶ c := (pr (simplexDiagram hX).toFunctor (edge₀₂ a.obj b.obj c.obj)).obj T'
    let i : f ≫ g ≅ h :=
      ((isSegalDiagram_simplexDiagram hX).pairIso a.obj b.obj c.obj).app T
    let i' : f' ≫ g' ≅ h' :=
      ((isSegalDiagram_simplexDiagram hX).pairIso a.obj b.obj c.obj).app T'
    (Bicategory.whiskerRight α g ≫ Bicategory.whiskerLeft f' β) ≫ i'.hom =
      i.hom ≫ (show h ⟶ h' from
        (pr (simplexDiagram hX).toFunctor (edge₀₂ a.obj b.obj c.obj)).map φ) := by
  intro f f' g g' α β h h' i i'
  exact hcomp_of_morphism (isSegalDiagram_simplexDiagram hX) φ

/-- The quasi-inverses are no structure. Whatever functors `H` take the short sides of the
triangles to their long sides, there is a comparison of the composites with those of `H` that
commutes with both whiskerings, and it carries the associator to every comparison of the two
foldings of `H` over a 3-simplex and the unitors to the foldings of `H` over the degeneracies. -/
theorem comp_independent_of_quasiInverse
    (H : ∀ x y z : X.Obj, level (simplexDiagram hX).toFunctor (LabelledSimplex.pair x y) ×
        level (simplexDiagram hX).toFunctor (LabelledSimplex.pair y z) ⥤
      level (simplexDiagram hX).toFunctor (LabelledSimplex.pair x z))
    (e : ∀ x y z : X.Obj, IsSegalDiagram.pairFunctor (simplexDiagram hX).toFunctor x y z ⋙ H x y z ≅
      pr (simplexDiagram hX).toFunctor (edge₀₂ x y z)) :
    ∃ θ : ∀ {a b c : HomotopyBicategory X hX} (f : a ⟶ b) (g : b ⟶ c),
        f ≫ g ≅ (show a ⟶ c from (H a.obj b.obj c.obj).obj (f, g)),
      (∀ {a b c : HomotopyBicategory X hX} {f f' : a ⟶ b} {g g' : b ⟶ c} (φ : f ⟶ f')
        (ψ : g ⟶ g'),
        Bicategory.whiskerLeft f ψ ≫ (θ f g').hom =
            (θ f g).hom ≫ (H a.obj b.obj c.obj).map (𝟙 f ×ₘ ψ) ∧
          Bicategory.whiskerRight φ g ≫ (θ f' g).hom =
            (θ f g).hom ≫ (H a.obj b.obj c.obj).map (φ ×ₘ 𝟙 g)) ∧
      (∀ {a b c d : HomotopyBicategory X hX} (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d)
        {W : level (simplexDiagram hX).toFunctor
          (LabelledSimplex.quadruple a.obj b.obj c.obj d.obj)}
        (ix : f ≅ (show a ⟶ b from (pr (simplexDiagram hX).toFunctor
          (quadEdge₀₁ a.obj b.obj c.obj d.obj)).obj W))
        (iy : g ≅ (show b ⟶ c from (pr (simplexDiagram hX).toFunctor
          (quadEdge₁₂ a.obj b.obj c.obj d.obj)).obj W))
        (iz : k ≅ (show c ⟶ d from (pr (simplexDiagram hX).toFunctor
          (quadEdge₂₃ a.obj b.obj c.obj d.obj)).obj W))
        (α : (H a.obj c.obj d.obj).obj ((H a.obj b.obj c.obj).obj (f, g), k) ⟶
          (H a.obj b.obj d.obj).obj (f, (H b.obj c.obj d.obj).obj (g, k))),
        α ≫ IsSegalDiagram.foldWith H e (IsSegalDiagram.face₀₁₃ _ _ _ _) ix.hom
            (IsSegalDiagram.foldWith H e (IsSegalDiagram.face₁₂₃ _ _ _ _) iy.hom iz.hom) =
          IsSegalDiagram.foldWith H e (IsSegalDiagram.face₀₂₃ _ _ _ _)
            (IsSegalDiagram.foldWith H e (IsSegalDiagram.face₀₁₂ _ _ _ _) ix.hom iy.hom) iz.hom →
        (θ (f ≫ g) k).hom ≫ (H a.obj c.obj d.obj).map ((θ f g).hom ×ₘ 𝟙 k) ≫ α =
          (Bicategory.associator f g k).hom ≫ (θ f (g ≫ k)).hom ≫
            (H a.obj b.obj d.obj).map (𝟙 f ×ₘ (θ g k).hom)) ∧
      ∀ {a b : HomotopyBicategory X hX} (f : a ⟶ b)
        {W : level (simplexDiagram hX).toFunctor (LabelledSimplex.pair a.obj b.obj)}
        (i : f ⟶ (show a ⟶ b from (pr (simplexDiagram hX).toFunctor (𝟙 _)).obj W)),
        (θ (𝟙 a) f).hom ≫ IsSegalDiagram.foldWith H e
              (TriangleOn.unitLeft ((LabelledSimplex.pair a.obj b.obj).vertex 0) (𝟙 _) rfl)
              ((isSegalDiagram_simplexDiagram hX).baseIso (basePoint hX) _ W).hom i =
            (Bicategory.leftUnitor f).hom ≫ i ∧
          (θ f (𝟙 b)).hom ≫ IsSegalDiagram.foldWith H e
              (TriangleOn.unitRight (𝟙 _) ((LabelledSimplex.pair a.obj b.obj).vertex 1) rfl) i
              ((isSegalDiagram_simplexDiagram hX).baseIso (basePoint hX) _ W).hom =
            (Bicategory.rightUnitor f).hom ≫ i := by
  have hP := isSegalDiagram_simplexDiagram hX
  refine ⟨fun {a b c} f g => (IsSegalDiagram.compareComp H e hP a.obj b.obj c.obj).app (f, g),
    fun {a b c f f' g g'} φ ψ => ⟨IsSegalDiagram.compareComp_whisker H e hP (𝟙 f) ψ,
      IsSegalDiagram.compareComp_whisker H e hP φ (𝟙 g)⟩,
    fun {a b c d} f g k W ix iy iz α hα =>
      IsSegalDiagram.assocIso_unique H e hP _ _ _ _ ix iy iz α hα,
    fun {a b} f W i => ⟨IsSegalDiagram.leftIso_foldWith H e hP _ _ rfl _ i,
      IsSegalDiagram.rightIso_foldWith H e hP _ _ rfl _ i⟩⟩

/-- With other points over the objects the identities change by exactly one family of
isomorphisms that carries all unitors to each other. -/
theorem id_independent_of_point
    (base' : ∀ x : X.Obj, level (simplexDiagram hX).toFunctor (LabelledSimplex.point x)) :
    ∃! u : ∀ x : X.Obj, (show (⟨x⟩ : HomotopyBicategory X hX) ⟶ ⟨x⟩ from 𝟙 _) ≅
        (show (⟨x⟩ : HomotopyBicategory X hX) ⟶ ⟨x⟩ from IsSegalDiagram.unitObj base' x),
      ∀ (x y : X.Obj) (f : (⟨x⟩ : HomotopyBicategory X hX) ⟶ ⟨y⟩),
        Bicategory.whiskerRight (u x).hom f ≫
            ((isSegalDiagram_simplexDiagram hX).leftIso base' f).hom =
          (Bicategory.leftUnitor f).hom ∧
        Bicategory.whiskerLeft f (u y).hom ≫
            ((isSegalDiagram_simplexDiagram hX).rightIso base' f).hom =
          (Bicategory.rightUnitor f).hom :=
  IsSegalDiagram.SpaceTests.existsUnique_iso_id_change_point hX base'

/-- Vertical composition is read off the composition witnesses of the mapping object. -/
theorem vcomp_of_witness {f g k : a ⟶ b}
    (t : (HigherCat.compSpace (X.homSpace a.obj b.obj).zeroSlice
      ((X.homSpace a.obj b.obj).objZero (Hom.arrow f))
      ((X.homSpace a.obj b.obj).objZero (Hom.arrow g))
      ((X.homSpace a.obj b.obj).objZero (Hom.arrow k))) _⦋0⦌) :
    (show f ⟶ g from SSet.π₀.mk ((HigherCat.compSpace.first _ _ _ _).app (op ⦋0⦌) t)) ≫
        (show g ⟶ k from SSet.π₀.mk ((HigherCat.compSpace.second _ _ _ _).app (op ⦋0⦌) t)) =
      (show f ⟶ k from SSet.π₀.mk ((HigherCat.compSpace.composite _ _ _ _).app (op ⦋0⦌) t)) :=
  FirstHoCat.comp_eq (a := f) (b := g) (c := k) ⟨t, rfl, rfl, rfl⟩

/-- The identity 1-morphism is the degenerate arrow with constant paths. -/
theorem arrow_id_eq (a : HomotopyBicategory X hX) : Hom.arrow (𝟙 a) = X.idHom a.obj :=
  arrow_id a

/-- Any object over `a` gives an isomorphic identity, whatever object was chosen. -/
theorem nonempty_iso_id (W : level (simplexDiagram hX).toFunctor (LabelledSimplex.point a.obj)) :
    Nonempty ((show a ⟶ a from
      (pr (simplexDiagram hX).toFunctor (LabelledSimplex.degen a.obj)).obj W) ≅
      𝟙 a) :=
  ⟨(pr (simplexDiagram hX).toFunctor (LabelledSimplex.degen a.obj)).mapIso
    ((isSegalDiagram_simplexDiagram hX).zeroIso W (basePoint hX a.obj))⟩

/-- In a complete space two 1-morphisms are isomorphic exactly when they lie in one path
component of the mapping object. -/
theorem nonempty_iso_iff_of_complete (hc : IsCompleteNFoldSegal X) (f g : a ⟶ b) :
    Nonempty (f ≅ g) ↔
      (SSet.π₀.mk (Hom.arrow f) :
        SSet.π₀ ((X.homSpace a.obj b.obj).obj (op (zeroIndex (n + 1))))) =
          SSet.π₀.mk (Hom.arrow g) := by
  let Y := X.homSpace a.obj b.obj
  have hY : IsCompleteNFoldSegal Y := isCompleteNFoldSegal_homSpace hc a.obj b.obj
  have : SSet.KanComplex (Y.obj (op (zeroIndex (n + 1)))) := hY.2.1 _
  refine ⟨fun ⟨i⟩ => ?_, fun e => @FirstHoCat.nonempty_iso_of_π₀_eq _ _ _ f g this e⟩
  have hz : IsCompleteSegalSpace Y.zeroSlice := by
    rw [← slice_first_eq_zeroSlice]
    have h0 : zeroAfter (0 : Fin (n + 1)) (zeroIndex (n + 1)) = zeroIndex (n + 1) :=
      funext fun j => by simp [zeroAfter]
    simpa only [h0] using hY.2.2 0 (zeroIndex (n + 1))
  obtain ⟨φ, hφ⟩ := SSet.π₀.mk_surjective i.hom
  obtain ⟨e, p, q, hp₀, hp₁, hq₀, hq₁, hp⟩ :=
    mapSpace.exists_eq_pathPoint Y.zeroSlice (SSet.yonedaEquiv.symm φ)
  have hu : SSet.π₀.mk (SSet.yonedaEquiv
      (mapSpace.pathPoint Y.zeroSlice e p q hp₀ hp₁ hq₀ hq₁)) = i.hom :=
    ((congrArg (fun t => SSet.π₀.mk (SSet.yonedaEquiv t)) hp.symm).trans
      (congrArg SSet.π₀.mk (Equiv.apply_symm_apply _ _))).trans hφ
  have he : IsInvertible Y.zeroSlice e := by
    refine (isInvertible_iff_pathPoint Y.zeroSlice hz.1.1 e p q hp₀ hp₁ hq₀ hq₁).2
      ⟨⟨i.inv, ?_⟩, i.inv, ?_⟩ <;> rw [hu]
    · exact (congrArg (IsComposite Y.zeroSlice i.hom i.inv) i.hom_inv_id).mp
        (FirstHoCat.isComposite_comp i.hom i.inv)
    · exact (congrArg (IsComposite Y.zeroSlice i.inv i.hom) i.inv_hom_id).mp
        (FirstHoCat.isComposite_comp i.inv i.hom)
  have h₀ := SSet.π₀.sound (edgeOfEndpoints p hp₀ hp₁)
  have h₁ := SSet.π₀.sound (edgeOfEndpoints q hq₀ hq₁)
  have hk : ∀ {B : SSet.{u}} (z : B _⦋0⦌), SSet.yonedaEquiv (SSet.const z) = z :=
    fun z => SSet.yonedaEquiv_const z
  have e' := ((((congrArg SSet.π₀.mk (hk _)).symm.trans h₀.symm).trans
    (congrArg SSet.π₀.mk (hk _))).trans (π₀_mk_edgeSource_eq_edgeTarget hz he)).trans
      (((congrArg SSet.π₀.mk (hk _)).symm.trans h₁).trans (congrArg SSet.π₀.mk (hk _)))
  let k := (consFunctor n).obj (⦋0⦌, zeroIndex n)
  let v : zeroIndex (n + 1) ⟶ k := fun i => SimplexCategory.const _ _ 0
  have hv : ∀ x : Y.Obj, (Y.map v.op).app (op ⦋0⦌) ((Y.map (toZero k).op).app (op ⦋0⦌) x) = x := by
    intro x
    rw [← NatTrans.comp_app_apply, ← Y.map_comp, ← op_comp,
      hom_zeroIndex_ext (v ≫ toZero k) (𝟙 _), op_id, Y.map_id]
    rfl
  have := ((SSet.mapπ₀_mk (Y.map v.op) _).symm.trans
    (congrArg (SSet.mapπ₀ (Y.map v.op)) e')).trans (SSet.mapπ₀_mk (Y.map v.op) _)
  exact ((congrArg SSet.π₀.mk (hv _)).symm.trans this).trans (congrArg SSet.π₀.mk (hv _))

/-- In a complete space of three or more directions two parallel 2-morphisms, classes of arrows of
the mapping object, are equal exactly when the arrows are isomorphic in their space of arrows. -/
theorem eq_twoMorphism_iff_of_complete {X : NUpleSimplicialSpace.{u} ((n + 1) + 2)}
    {hX : IsNFoldSegal X} (hc : IsCompleteNFoldSegal X) {a b : HomotopyBicategory X hX}
    {f g : Hom a b}
    {h₂ : IsSegalSpace ((X.homSpace a.obj b.obj).homSpace (Hom.arrow f) (Hom.arrow g)).zeroSlice}
    (φ ψ : FirstHoCat ((X.homSpace a.obj b.obj).homSpace (Hom.arrow f) (Hom.arrow g)) h₂) :
    Nonempty (φ ≅ ψ) ↔
      (SSet.π₀.mk φ.obj :
        SSet.π₀ (((X.homSpace a.obj b.obj).homSpace (Hom.arrow f) (Hom.arrow g)).obj
          (op (zeroIndex (n + 1))))) = SSet.π₀.mk ψ.obj :=
  FirstHoCat.Tests.arrows_iso_iff_of_complete (n := n) (Z := X.homSpace a.obj b.obj)
    (h₁ := isSegalSpace_zeroSlice (isCompleteNFoldSegal_homSpace hc a.obj b.obj).1)
    (isCompleteNFoldSegal_homSpace hc a.obj b.obj) (Hom.arrow f) (Hom.arrow g) φ ψ

/-- The category of 1-morphisms from `a` to `b` of a 2-fold space is the homotopy category of
the mapping object. -/
theorem nonempty_hom_equivalence_hoCat {X : NUpleSimplicialSpace.{u} 2} {hX : IsNFoldSegal X}
    (a b : HomotopyBicategory X hX) :
    Nonempty ((a ⟶ b) ≌ hoCat (X.homSpace a.obj b.obj)) :=
  have := FirstHoCat.isEquivalence_toHoCat (Y := simplexSpace X ![a.obj, b.obj])
    (h := isSegalSpace_simplexSpace hX ![a.obj, b.obj])
  ⟨((FirstHoCat.toHoCat (Y := simplexSpace X ![a.obj, b.obj])
    (h := isSegalSpace_simplexSpace hX ![a.obj, b.obj])).asEquivalence :)⟩

/-- Any functor that takes the two short sides of every triangle to its long side composes
1-morphisms and 2-morphisms as the chosen composition does, up to natural isomorphism. -/
theorem nonempty_iso_of_folds (a b c : HomotopyBicategory X hX)
    (F : level (simplexDiagram hX).toFunctor (LabelledSimplex.pair a.obj b.obj) ×
        level (simplexDiagram hX).toFunctor (LabelledSimplex.pair b.obj c.obj) ⥤
      level (simplexDiagram hX).toFunctor (LabelledSimplex.pair a.obj c.obj))
    (e : IsSegalDiagram.pairFunctor (simplexDiagram hX).toFunctor a.obj b.obj c.obj ⋙ F ≅
      pr (simplexDiagram hX).toFunctor (edge₀₂ a.obj b.obj c.obj)) (f : a ⟶ b) (g : b ⟶ c) :
    Nonempty ((show a ⟶ c from F.obj (f, g)) ≅ f ≫ g) := by
  have := (isSegalDiagram_simplexDiagram hX).isEquivalence_pairFunctor a.obj b.obj c.obj
  let E :=
    (IsSegalDiagram.pairFunctor (simplexDiagram hX).toFunctor a.obj b.obj c.obj).asEquivalence
  exact ⟨((Functor.leftUnitor F).symm ≪≫ Functor.isoWhiskerRight E.counitIso.symm F ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft E.inverse e).app (f, g)⟩

/-- The source of the underlying 1-morphism lies in the component of the source object and its
target in that of the target object. -/
theorem edge_ends (f : a ⟶ b) :
    SSet.π₀.mk ((((X.cells 1).δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) (edge f)) =
        SSet.π₀.mk ((X.map (toZero ((cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌))).op).app
          (op ⦋0⦌) a.obj) ∧
      SSet.π₀.mk ((((X.cells 1).δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) (edge f)) =
        SSet.π₀.mk ((X.map (toZero ((cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌))).op).app
          (op ⦋0⦌) b.obj) := by
  have hidx : (cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌) =
      (consFunctor (n + 1)).obj (⦋0⦌, zeroIndex (n + 1)) := by
    funext i
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => ?_) j) i
    simp [cellIndexFunctor, consFunctor]
  let ι := eqToHom hidx
  have key := hoPullback.π₀_mk_app_fst_eq _ _ (Hom.arrow f)
  let e := (hoPullback.fst _ _).app (op ⦋0⦌) (Hom.arrow f)
  have hface : ∀ (j v : Fin 2), (SimplexCategory.δ j : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌) =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ v →
      (((X.cells 1).δ j).app (op ⦋0⦌)).app (op ⦋0⦌) (edge f) =
        (X.map ι.op).app (op ⦋0⦌)
          (((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op (zeroIndex (n + 1)))).app
            (op ⦋0⦌) e) := by
    intro j v hjv
    have hθ : (cellIndexFunctor 1 (n + 2)).map
          ((SimplexCategory.δ j, 𝟙 _) : ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶
            (⦋1⦌, ⦋0⦌)) ≫ eqToHom (cellIndexFunctor_one_obj n) =
        ι ≫ (consFunctor (n + 1)).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ v, 𝟙 _) :
          ((⦋0⦌, zeroIndex (n + 1)) : SimplexCategory × (Fin (n + 1) → SimplexCategory)) ⟶
            (⦋1⦌, zeroIndex (n + 1))) := by
      funext i
      rw [Pi.comp_apply, Pi.comp_apply]
      induction i using Fin.cases with
      | zero =>
        have heqi : ∀ {K L : Fin (n + 2) → SimplexCategory} (h : K = L),
            (eqToHom h : K ⟶ L) 0 = eqToHom (congrFun h 0) := fun h => by
          subst h
          rfl
        simp only [ι]
        rw [hjv, heqi, heqi]
        exact (Category.comp_id (obj := SimplexCategory) (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)).trans
          (Category.id_comp (obj := SimplexCategory) (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)).symm
      | succ i => exact Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _
    refine Eq.trans ?_ ((congrArg
      (fun θ => (X.map (Quiver.Hom.op θ)).app (op ⦋0⦌) e) hθ).trans ?_)
    · simp only [op_comp, Functor.map_comp]
      rfl
    · simp only [op_comp, Functor.map_comp]
      rfl
  have hobj : ∀ x : X.Obj, (X.map ι.op).app (op ⦋0⦌)
      ((X.map (toZero ((consFunctor (n + 1)).obj (⦋0⦌, zeroIndex (n + 1)))).op).app (op ⦋0⦌) x) =
      (X.map (toZero ((cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌))).op).app (op ⦋0⦌) x :=
    fun x => by
      rw [← NatTrans.comp_app_apply, ← X.map_comp, ← op_comp,
        hom_zeroIndex_ext (ι ≫ toZero _) (toZero _)]
  have hc : ∀ {A B : SSet.{u}} (y : B _⦋0⦌) (w : A _⦋0⦌),
      (SSet.const y : A ⟶ B).app (op ⦋0⦌) w = y := fun y w => by
    simp [SimplexCategory.const_eq_id]
  constructor
  · rw [hface 1 0 SimplexCategory.δ_one_eq_const, ← hobj]
    refine (SSet.mapπ₀_mk (X.map ι.op) _).symm.trans
      ((congrArg (SSet.mapπ₀ (X.map ι.op)) ?_).trans (SSet.mapπ₀_mk _ _))
    refine Eq.trans ?_ (((SSet.mapπ₀_mk (fst _ _) _).symm.trans
      ((congrArg (SSet.mapπ₀ (fst _ _)) key).trans (SSet.mapπ₀_mk _ _))).trans
        (congrArg SSet.π₀.mk ?_))
    · rfl
    · exact hc (A := Δ[0]) _ ((hoPullback.snd _ _).app (op ⦋0⦌) (Hom.arrow f))
  · rw [hface 0 1 SimplexCategory.δ_zero_eq_const, ← hobj]
    refine (SSet.mapπ₀_mk (X.map ι.op) _).symm.trans
      ((congrArg (SSet.mapπ₀ (X.map ι.op)) ?_).trans (SSet.mapπ₀_mk _ _))
    refine Eq.trans ?_ (((SSet.mapπ₀_mk (snd _ _) _).symm.trans
      ((congrArg (SSet.mapπ₀ (snd _ _)) key).trans (SSet.mapπ₀_mk _ _))).trans
        (congrArg SSet.π₀.mk ?_))
    · rfl
    · exact hc (A := Δ[0]) _ ((hoPullback.snd _ _).app (op ⦋0⦌) (Hom.arrow f))

/-- The underlying 1-morphism of an identity is the degenerate 1-morphism of the object. -/
theorem edge_id (a : HomotopyBicategory X hX) :
    edge (𝟙 a) = (X.map (toZero ((cellIndexFunctor 1 (n + 2)).obj (⦋1⦌, ⦋0⦌))).op).app
      (op ⦋0⦌) a.obj := by
  rw [edge, arrow_id]
  have h : (hoPullback.fst _ _).app (op ⦋0⦌) (X.idHom a.obj) =
      ((X.curry.σ 0).app (op (zeroIndex (n + 1)))).app (op ⦋0⦌)
        ((X.map (toZero ((consFunctor (n + 1)).obj (⦋0⦌, zeroIndex (n + 1)))).op).app
          (op ⦋0⦌) a.obj) :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans
      ((SSet.yonedaEquiv_comp _ _).trans (congrArg _ (SSet.yonedaEquiv_const _))))
  refine (congrArg ((X.map (eqToHom (cellIndexFunctor_one_obj n)).op).app (op ⦋0⦌)) h).trans ?_
  change ((X.map _) ≫ (X.map _) ≫ (X.map _)).app (op ⦋0⦌) a.obj = _
  rw [← X.map_comp, ← X.map_comp]
  exact congrArg (fun θ => (X.map θ).app (op ⦋0⦌) a.obj)
    (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))

/-- The underlying 1-morphism of the point of a mapping object at an arrow `e` of the first
direction with the given end points is `e` itself, read in the space of 1-morphisms. -/
theorem edge_homMk_point (e : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (ha : edgeSource X.zeroSlice e = X.objZero a.obj)
    (hb : edgeTarget X.zeroSlice e = X.objZero b.obj) :
    edge (show a ⟶ b from homMk (mapSpace.point X.zeroSlice e ha hb)) =
      (X.map (eqToHom (cellIndexFunctor_one_obj n)).op).app (op ⦋0⦌) e :=
  congrArg ((X.map (eqToHom (cellIndexFunctor_one_obj n)).op).app (op ⦋0⦌))
    ((SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const e)))

/-- Every 1-morphism of the space underlies a 1-morphism of the homotopy 2-category. -/
theorem exists_edge_eq (hX : IsNFoldSegal X) (x : OneMorphism X) :
    ∃ (a b : HomotopyBicategory X hX) (f : a ⟶ b), edge f = x := by
  let e : (X.zeroSlice _⦋1⦌) _⦋0⦌ :=
    (X.map (eqToHom (cellIndexFunctor_one_obj n).symm).op).app (op ⦋0⦌) x
  have hb : Function.Surjective X.objZero := fun z => by
    let g : zeroIndex (n + 2) ⟶ (consFunctor (n + 1)).obj (⦋0⦌, zeroIndex (n + 1)) :=
      fun i => Fin.cases (𝟙 _) (fun _ => 𝟙 _) i
    let t := toZero ((consFunctor (n + 1)).obj (⦋0⦌, zeroIndex (n + 1)))
    refine ⟨(X.map g.op).app (op ⦋0⦌) z, ?_⟩
    have h : X.map g.op ≫ X.map t.op = 𝟙 _ := by
      rw [← X.map_comp, ← op_comp, show t ≫ g = 𝟙 _ from funext (Fin.cases
        (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
        fun i => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _), op_id, X.map_id]
    exact congrArg (fun φ => φ.app (op ⦋0⦌) z) h
  obtain ⟨a, ha⟩ := hb (edgeSource X.zeroSlice e)
  obtain ⟨b, hb'⟩ := hb (edgeTarget X.zeroSlice e)
  refine ⟨⟨a⟩, ⟨b⟩, homMk (hX := hX) (mapSpace.point X.zeroSlice e ha.symm hb'.symm), ?_⟩
  refine (edge_homMk_point (hX := hX) (a := ⟨a⟩) (b := ⟨b⟩) e ha.symm hb'.symm).trans ?_
  have h : X.map (eqToHom (cellIndexFunctor_one_obj n).symm).op ≫
      X.map (eqToHom (cellIndexFunctor_one_obj n)).op = 𝟙 _ := by
    rw [← X.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id, X.map_id]
  exact congrArg (fun φ => φ.app (op ⦋0⦌) x) h

/-- An invertible 1-morphism has both adjoints, and when all 2-morphisms are invertible a
1-morphism with a right adjoint is invertible. -/
theorem adjoints_of_invertible (f : a ⟶ b) :
    ((∃ g : b ⟶ a, Nonempty (𝟙 a ≅ f ≫ g) ∧ Nonempty (g ≫ f ≅ 𝟙 b)) →
      (∃ r, Nonempty (Bicategory.Adjunction f r)) ∧ ∃ l, Nonempty (Bicategory.Adjunction l f)) ∧
    ((∀ (x y : HomotopyBicategory X hX) (p q : x ⟶ y) (φ : p ⟶ q), IsIso φ) →
      (∃ r, Nonempty (Bicategory.Adjunction f r)) →
        ∃ g : b ⟶ a, Nonempty (𝟙 a ≅ f ≫ g) ∧ Nonempty (g ≫ f ≅ 𝟙 b)) := by
  refine ⟨fun ⟨g, ⟨η⟩, ⟨ε⟩⟩ => ?_, fun hiso ⟨r, ⟨A⟩⟩ => ?_⟩
  · let e := Bicategory.Equivalence.mkOfAdjointifyCounit η ε
    let e' := Bicategory.Equivalence.mkOfAdjointifyCounit ε.symm η.symm
    exact ⟨⟨g, ⟨⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩⟩⟩,
      g, ⟨⟨e'.unit.hom, e'.counit.hom, e'.left_triangle_hom, e'.right_triangle_hom⟩⟩⟩
  · have := hiso _ _ _ _ A.unit
    have := hiso _ _ _ _ A.counit
    exact ⟨r, ⟨asIso A.unit⟩, ⟨asIso A.counit⟩⟩

/-- On a constant space, which is an n-fold Segal space, there is a 1-morphism from `x` to `y`
exactly when they lie in one path component: the 1-morphisms come from homotopy fibres. -/
theorem nonempty_hom_const_iff (K : SSet.{u}) [SSet.KanComplex K] :
    ∃ hX : IsNFoldSegal (NUpleSimplicialSpace.const (0 + 2) K), ∀ x y : K _⦋0⦌,
      (Nonempty ((⟨x⟩ : HomotopyBicategory (NUpleSimplicialSpace.const (0 + 2) K) hX) ⟶ ⟨y⟩) ↔
        SSet.π₀.mk x = SSet.π₀.mk y) :=
  ⟨isNFoldSegal_const (0 + 2) K, fun x y =>
    Iff.trans ⟨fun ⟨f⟩ => ⟨Hom.arrow f⟩, fun ⟨f⟩ => ⟨homMk f⟩⟩
      (nonempty_obj_homSpace_const_iff_π₀_mk_eq 1 K x y)⟩

/-- The constant space on the nerve of a groupoid has one object for each object of the groupoid,
however many of them are isomorphic, and a 1-morphism between two of them exactly when they are
isomorphic: objects joined by a path are distinct objects that a 1-morphism connects. -/
theorem objects_groupoid_nerve (G : Type u) [Groupoid.{u} G] :
    ∃ (hX : IsNFoldSegal (NUpleSimplicialSpace.const (0 + 2) (nerve G)))
      (e : HomotopyBicategory (NUpleSimplicialSpace.const (0 + 2) (nerve G)) hX ≃ G),
        ∀ a b, Nonempty (a ⟶ b) ↔ Nonempty (e a ⟶ e b) := by
  have : SSet.KanComplex (nerve G) := kanComplex_nerve_of_groupoid G
  let hX := isNFoldSegal_const (0 + 2) (nerve G)
  let e : HomotopyBicategory (NUpleSimplicialSpace.const (0 + 2) (nerve G)) hX ≃ G :=
    { toFun := fun a => nerveEquiv a.obj
      invFun := fun x => ⟨nerveEquiv.symm x⟩
      left_inv := fun a => congrArg HomotopyBicategory.mk (nerveEquiv.symm_apply_apply a.obj)
      right_inv := fun x => nerveEquiv.apply_symm_apply x }
  refine ⟨hX, e, fun a b => ?_⟩
  refine (Iff.trans ⟨fun ⟨f⟩ => ⟨Hom.arrow f⟩, fun ⟨f⟩ => ⟨homMk f⟩⟩
    (nonempty_obj_homSpace_const_iff_π₀_mk_eq 1 (nerve G) a.obj b.obj)).trans ⟨fun h => ?_, ?_⟩
  · exact (nonempty_edge_of_π₀_mk_eq (nerve G) h).map fun γ => nerve.homEquiv γ
  · exact fun ⟨f⟩ => SSet.π₀.sound (nerve.homEquiv.symm f)

/-- Two components of a space of arrows of a mapping object are two parallel 2-morphisms. -/
theorem exists_two_twoMorphisms_of_cells (a b : HomotopyBicategory X hX)
    (h : ∃ W : (X.homSpace a.obj b.obj).Obj, ∃ u v : SSet.π₀
      (((X.homSpace a.obj b.obj).homSpace W W).obj (op (zeroIndex n))), u ≠ v) :
    ∃ (f : a ⟶ b) (φ ψ : f ⟶ f), φ ≠ ψ := by
  obtain ⟨W, u, v, h⟩ := h
  exact ⟨homMk W, u, v, h⟩

/-- In the twofold bar construction of the natural numbers parallel 2-morphisms differ. -/
theorem bar_exists_two_twoMorphisms :
    ∀ a : HomotopyBicategory (bar (0 + 2) ℕ) (bar_isNFoldSegal ℕ),
      ∃ (f : a ⟶ a) (φ ψ : f ⟶ f), φ ≠ ψ := fun a =>
  exists_two_twoMorphisms_of_cells (n := 0) (X := bar (0 + 2) ℕ) (hX := bar_isNFoldSegal ℕ) a a
    (exists_two_cells_bar a.obj)

/-- The nerve of a category, in the first direction, gives back the category: the 1-morphisms are
its morphisms, each once, from their source to their target and composed in the same order, with
the same identities, and only equal ones are joined by 2-morphisms. -/
theorem nerve_recovers_category (C : Type u) [SmallCategory C] :
    ∃ hX : IsNFoldSegal (IsSegalDiagram.SpaceTests.nerveTwo C),
      ∀ a b c : HomotopyBicategory (n := 0) (IsSegalDiagram.SpaceTests.nerveTwo C) hX,
        Function.Bijective (fun f : a ⟶ b =>
          IsSegalDiagram.SpaceTests.nerveMorphism (hX := hX) f) ∧
        (∀ (f : a ⟶ b) (g : b ⟶ c),
          IsSegalDiagram.SpaceTests.nerveMorphism (hX := hX) (f ≫ g) =
            IsSegalDiagram.SpaceTests.nerveMorphism (hX := hX) f ≫
              IsSegalDiagram.SpaceTests.nerveMorphism (hX := hX) g) ∧
        IsSegalDiagram.SpaceTests.nerveMorphism (hX := hX) (show a ⟶ a from 𝟙 a) =
            𝟙 (nerveEquiv (C := C) a.obj) ∧
        ∀ f g : a ⟶ b, (f ⟶ g) → IsSegalDiagram.SpaceTests.nerveMorphism (hX := hX) f =
          IsSegalDiagram.SpaceTests.nerveMorphism (hX := hX) g :=
  let ⟨hX, h⟩ := IsSegalDiagram.SpaceTests.nerve_recovers_category C
  ⟨hX, fun a b c => h a.obj b.obj c.obj⟩

section GradedLines

/-- In graded lines with scalars in the field with two elements degrees of 1-morphisms multiply,
scalars of 2-morphisms multiply under vertical composition and are kept by both whiskerings, the
coherence isomorphisms have the scalar `1`, and every 2-morphism between different degrees is
zero. -/
theorem gradedLines_composites {A : Type u} [Monoid A] {hX : IsNFoldSegal (lineNerveSpace A)}
    {a b c d : HomotopyBicategory (lineNerveSpace A) hX} {f f' f'' : a ⟶ b} (g : b ⟶ c)
    (k : c ⟶ d) (φ : f ⟶ f') (φ' : f' ⟶ f'') (l : d ⟶ a) :
    lineDegree (Hom.arrow (f ≫ g)) = lineDegree (Hom.arrow f) * lineDegree (Hom.arrow g) ∧
      lineScalar (φ ≫ φ') = (lineScalar φ && lineScalar φ') ∧
      lineScalar (Bicategory.whiskerRight φ g) = lineScalar φ ∧
      lineScalar (Bicategory.whiskerLeft l φ) = lineScalar φ ∧
      lineScalar (Bicategory.associator f g k).hom = true ∧
      lineScalar (Bicategory.leftUnitor f).hom = true ∧
      lineScalar (Bicategory.rightUnitor f).hom = true ∧
      (lineDegree (Hom.arrow f) ≠ lineDegree (Hom.arrow f') → lineScalar φ = false) :=
  ⟨lineDegree_comp f g, lineScalar_comp φ φ', lineScalar_whiskerRight φ g,
    lineScalar_whiskerLeft l φ, lineScalar_of_isIso _, lineScalar_of_isIso _,
    lineScalar_of_isIso _, lineScalar_eq_false_of_lineDegree_ne φ⟩

/-- Lines graded by the natural numbers are not locally thin and not every 2-morphism is
invertible: some endomorphisms of a 1-morphism differ and stay different when whiskered on either
side, and lines of degrees `0` and `1` are joined by a 2-morphism and are not isomorphic. -/
theorem gradedLines_not_thin :
    ∀ (hX : IsNFoldSegal (lineNerveSpace (Multiplicative ℕ)))
      (a b : HomotopyBicategory (lineNerveSpace (Multiplicative ℕ)) hX),
      (∃ (f : a ⟶ b) (φ ψ : f ⟶ f), φ ≠ ψ ∧
        ∀ (c : HomotopyBicategory (lineNerveSpace (Multiplicative ℕ)) hX) (k : b ⟶ c) (l : c ⟶ a),
          Bicategory.whiskerRight φ k ≠ Bicategory.whiskerRight ψ k ∧
            Bicategory.whiskerLeft l φ ≠ Bicategory.whiskerLeft l ψ) ∧
      ∃ f g : a ⟶ b, Nonempty (f ⟶ g) ∧ IsEmpty (f ≅ g) := by
  intro hX a b
  refine ⟨(exists_lineScalar_ne a b).imp fun f h => h.imp fun φ h => h.imp fun ψ h =>
    ⟨fun e => h.1 (congrArg lineScalar e), h.2⟩, ?_⟩
  obtain ⟨f, hf⟩ := lineDegree_surjective a.obj b.obj (Multiplicative.ofAdd 0)
  obtain ⟨g, hg⟩ := lineDegree_surjective a.obj b.obj (Multiplicative.ofAdd 1)
  refine ⟨homMk f, homMk g, nonempty_hom_lineNerveSpace (a := a) (b := b) _ _, ⟨fun i => ?_⟩⟩
  have h := (lineScalar_eq_false_of_lineDegree_ne i.hom fun e => absurd
    (congrArg Multiplicative.toAdd (hf.symm.trans (e.trans hg))) (by decide)).symm.trans
      (lineScalar_of_isIso i.hom)
  exact Bool.false_ne_true h

end GradedLines

section DoubleNerve

/-- In the double nerve of a preordered monoid there is a 2-morphism from one 1-morphism to
another exactly when the first element is below the second, and then one only. -/
theorem doubleNerve_twoMorphisms (M : Type u) [Monoid M] [Preorder M]
    (hX : IsNFoldSegal (doubleNerveSpace M)) (a b : HomotopyBicategory (doubleNerveSpace M) hX)
    (f g : a ⟶ b) :
    (Nonempty (f ⟶ g) ↔ nerveElement (Hom.arrow f) ≤ nerveElement (Hom.arrow g)) ∧
      Subsingleton (f ⟶ g) :=
  ⟨⟨fun ⟨φ⟩ => nerveElement_le_of_hom φ, nonempty_hom_of_nerveElement_le⟩,
    subsingleton_hom_doubleNerveSpace f g⟩

/-- For an antisymmetric order composition is the product, in that order, and identities are
the unit. -/
theorem doubleNerve_comp (M : Type u) [Monoid M] [Preorder M]
    (hanti : ∀ x y : M, x ≤ y → y ≤ x → x = y) (hX : IsNFoldSegal (doubleNerveSpace M))
    {a b c : HomotopyBicategory (doubleNerveSpace M) hX} (f : a ⟶ b) (g : b ⟶ c) :
    nerveElement (Hom.arrow (f ≫ g)) = nerveElement (Hom.arrow f) * nerveElement (Hom.arrow g) ∧
      nerveElement (Hom.arrow (𝟙 a)) = 1 :=
  ⟨nerveElement_comp hanti f g, nerveElement_id a⟩

/-- The homotopy 2-category of the double nerve of a preordered monoid has one object, and every
element of the monoid is an endomorphism of it. -/
theorem doubleNerve_object (M : Type u) [Monoid M] [Preorder M]
    (hX : IsNFoldSegal (doubleNerveSpace M)) :
    Nat.card (HomotopyBicategory (doubleNerveSpace M) hX) = 1 ∧
      ∀ a : HomotopyBicategory (doubleNerveSpace M) hX,
        Function.Surjective (fun f : a ⟶ a => nerveElement (Hom.arrow f)) := by
  refine ⟨Nat.card_eq_one_iff_unique.2 ⟨⟨fun ⟨x⟩ ⟨y⟩ => congrArg HomotopyBicategory.mk
    ((monoidNerveSet_subsingleton M (zeroIndex 2) rfl).elim x y)⟩, ⟨⟨(OrderHom.const (Fin 1)
      (MonoidChain.ofList [] 0) : Fin 1 →o MonoidChain M 0)⟩⟩⟩, fun a x => ?_⟩
  obtain ⟨f, hf⟩ := exists_nerveElement_eq a.obj a.obj x
  exact ⟨homMk f, hf⟩

/-- Endomorphisms of one object compose by the product, the first on the left. -/
theorem doubleNerve_comp_endo (M : Type u) [Monoid M] [Preorder M]
    (hanti : ∀ x y : M, x ≤ y → y ≤ x → x = y) (hX : IsNFoldSegal (doubleNerveSpace M))
    (a : HomotopyBicategory (doubleNerveSpace M) hX) (f g : a ⟶ a) :
    nerveElement (Hom.arrow (f ≫ g)) = nerveElement (Hom.arrow f) * nerveElement (Hom.arrow g) :=
  nerveElement_comp hanti f g

/-- The double nerve of the unbounded monotone self-maps of the natural numbers is a complete
2-fold Segal space in whose homotopy 2-category every 1-morphism has a left adjoint and some
1-morphism has no right adjoint. -/
theorem unboundedEnd_adjoints :
    IsCompleteNFoldSegal (doubleNerveSpace UnboundedEnd) ∧
      ∀ hX : IsNFoldSegal (doubleNerveSpace UnboundedEnd),
        (∀ (a b : HomotopyBicategory (doubleNerveSpace UnboundedEnd) hX) (f : a ⟶ b),
            ∃ l : b ⟶ a, Nonempty (Bicategory.Adjunction l f)) ∧
          ∃ (a : HomotopyBicategory (doubleNerveSpace UnboundedEnd) hX) (f : a ⟶ a),
            ¬ ∃ r : a ⟶ a, Nonempty (Bicategory.Adjunction f r) := by
  have hanti : ∀ x y : UnboundedEnd, x ≤ y → y ≤ x → x = y := fun _ _ =>
    UnboundedEnd.eq_of_le_of_le
  refine ⟨isCompleteNFoldSegal_monoidNerveSet_comp_discrete UnboundedEnd
    (fun _ _ => UnboundedEnd.eq_of_le_of_le) (fun _ => UnboundedEnd.eq_one_of_isUnit),
    fun hX => ⟨fun a b f => ?_, ?_⟩⟩
  · obtain ⟨y, hy⟩ := UnboundedEnd.exists_left_adjoint (nerveElement (Hom.arrow f))
    obtain ⟨l, rfl⟩ := exists_nerveElement_eq b.obj a.obj y
    exact ⟨homMk l, (nonempty_adjunction_iff hanti _ f).2 hy⟩
  · let a : HomotopyBicategory (doubleNerveSpace UnboundedEnd) hX :=
      ⟨(OrderHom.const (Fin 1) (MonoidChain.ofList [] 0) : Fin 1 →o MonoidChain UnboundedEnd 0)⟩
    obtain ⟨f, hf⟩ := exists_nerveElement_eq a.obj a.obj UnboundedEnd.succ
    refine ⟨a, homMk f, fun ⟨r, hr⟩ => UnboundedEnd.not_exists_right_adjoint_succ
      ⟨nerveElement (Hom.arrow r), ?_⟩⟩
    rw [← hf]
    exact (nonempty_adjunction_iff hanti _ r).1 hr

/-- In the double nerve of the unbounded monotone self-maps of the natural numbers, a 2-fold
Segal space, composition is the product, the 2-morphisms follow the order, and some composites
differ in the two orders. -/
theorem unboundedEnd_comp :
    ∃ hX : IsNFoldSegal (doubleNerveSpace UnboundedEnd),
      ∀ a : HomotopyBicategory (doubleNerveSpace UnboundedEnd) hX,
        (∀ f g : a ⟶ a,
          nerveElement (Hom.arrow (f ≫ g)) =
              nerveElement (Hom.arrow f) * nerveElement (Hom.arrow g) ∧
            (Nonempty (f ⟶ g) ↔ nerveElement (Hom.arrow f) ≤ nerveElement (Hom.arrow g))) ∧
          ∃ f g : a ⟶ a, nerveElement (Hom.arrow (f ≫ g)) ≠
            nerveElement (Hom.arrow g) * nerveElement (Hom.arrow f) := by
  refine ⟨unboundedEnd_adjoints.1.1, fun a =>
    ⟨fun f g => ⟨nerveElement_comp (fun _ _ => UnboundedEnd.eq_of_le_of_le) f g,
      (doubleNerve_twoMorphisms UnboundedEnd _ a a f g).1⟩, ?_⟩⟩
  obtain ⟨f, hf⟩ := exists_nerveElement_eq a.obj a.obj UnboundedEnd.succ
  obtain ⟨g, hg⟩ := exists_nerveElement_eq a.obj a.obj
    (⟨⟨fun k => 2 * k, fun _ _ h => Nat.mul_le_mul_left 2 h⟩,
      fun b => ⟨b, Nat.le_mul_of_pos_left b Nat.two_pos⟩⟩ : UnboundedEnd)
  refine ⟨homMk f, homMk g, fun h => ?_⟩
  rw [nerveElement_comp (fun _ _ => UnboundedEnd.eq_of_le_of_le)] at h
  change nerveElement f * nerveElement g = nerveElement g * nerveElement f at h
  rw [hf, hg] at h
  exact absurd (congrArg (fun z => z.toOrderHom 0) h) (by decide)

/-- The double nerve of the natural numbers under addition is a 2-fold Segal space. -/
theorem isNFoldSegal_doubleNerve_nat :
    IsNFoldSegal (doubleNerveSpace (Multiplicative ℕ)) :=
  (isCompleteNFoldSegal_monoidNerveSet_comp_discrete (Multiplicative ℕ)
    (fun _ _ => le_antisymm) fun x hx => by
      obtain ⟨y, hy⟩ := hx.exists_right_inv
      have h : x.toAdd + y.toAdd = 0 := congrArg Multiplicative.toAdd hy
      exact Multiplicative.toAdd.injective (show x.toAdd = 0 by omega)).1

/-- In the double nerve of the natural numbers under addition two endomorphisms of the one
object have different underlying 1-morphisms. -/
theorem exists_edge_ne :
    ∃ (hX : IsNFoldSegal (doubleNerveSpace (Multiplicative ℕ)))
      (a : HomotopyBicategory (doubleNerveSpace (Multiplicative ℕ)) hX) (f g : a ⟶ a),
        edge f ≠ edge g := by
  let hX := isNFoldSegal_doubleNerve_nat
  let a : HomotopyBicategory (doubleNerveSpace (Multiplicative ℕ)) hX :=
    ⟨(OrderHom.const (Fin 1) (MonoidChain.ofList [] 0) :
      Fin 1 →o MonoidChain (Multiplicative ℕ) 0)⟩
  obtain ⟨f, hf⟩ := exists_nerveElement_eq a.obj a.obj (Multiplicative.ofAdd 0)
  obtain ⟨g, hg⟩ := exists_nerveElement_eq a.obj a.obj (Multiplicative.ofAdd 1)
  refine ⟨hX, a, homMk f, homMk g, fun e => ?_⟩
  let ι := (doubleNerveSpace (Multiplicative ℕ)).map (eqToHom (cellIndexFunctor_one_obj 0)).op
  have he := congrArg ((inv ι).app (op ⦋0⦌)) e
  change (ι ≫ inv ι).app (op ⦋0⦌) _ = (ι ≫ inv ι).app (op ⦋0⦌) _ at he
  rw [IsIso.hom_inv_id] at he
  have h : nerveElement (M := Multiplicative ℕ) f = nerveElement g :=
    congrArg (fun z : Fin 1 →o MonoidChain (Multiplicative ℕ) 1 => (z 0).1 0 1) he
  rw [hf, hg] at h
  exact absurd (congrArg Multiplicative.toAdd h) (by simp)

end DoubleNerve

end Tests

end CobordismLurie.HomotopyBicategory
