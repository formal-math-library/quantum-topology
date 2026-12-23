/-
Bicolimit cocones in a bicategory of chains.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Colimits.Bicolimit
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.FixedEnds

/-!
# Bicolimit cocones in a bicategory of chains

The chains of 2-cells of a given length in a bicategory are the 1-cells of a bicategory.  A cocone
under a diagram of constant chains is a chain of cocones, so that a bicolimit cocone gives a
bicolimit cocone of constant chains.

* `ComparisonTheorems.TCPresentation.Chains.ofChainFunctor`: transformations of diagrams of constant
  chains are chains of transformations.
* `ComparisonTheorems.TCPresentation.Diagrams.IsBicolimit.constCocone`: the cocone of constant chains.
-/

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve

universe u v w w'

namespace ComparisonTheorems.TCPresentation

variable {B : Type v} [Bicategory.{w, w'} B] {K : SSet.{u}}

namespace Chains

variable (l : SimplexCategory) (X Y : Diagrams K B)

/-- The transformations of diagrams of constant chains that chains of transformations are. -/
@[simps]
def ofChainFunctor : (Fin (l.len + 1) ⥤ (X ⟶ Y)) ⥤ (constObj l X ⟶ constObj l Y) where
  obj F := ofChain F
  map m := Diagrams.Modification.mk (fun x => Functor.whiskerRight m (appFunctor X Y x))
    fun e => NatTrans.ext (funext fun i => (m.app i).naturality e)

/-- The transformations of diagrams of constant chains are the chains of transformations. -/
instance isEquivalence_ofChainFunctor : (ofChainFunctor l X Y).IsEquivalence where
  faithful := ⟨fun {F G _ _} h => NatTrans.ext (funext fun i => Diagrams.modification_ext fun x =>
    congrArg (fun n : ofChain F ⟶ ofChain G => NatTrans.app (n.app x) i) h)⟩
  full := ⟨fun n => ⟨
    { app i := Diagrams.Modification.mk (fun x => NatTrans.app (n.app x) i)
        fun e => NatTrans.congr_app (n.naturality e) i
      naturality _ _ f := Diagrams.modification_ext fun x => NatTrans.naturality (n.app x) f },
    rfl⟩⟩
  essSurj := ⟨fun T => ⟨toChain T, ⟨Iso.refl _⟩⟩⟩

end Chains

namespace Diagrams

open Chains

variable {X : Diagrams K B} {Y : B}

/-- The cocone of constant chains. -/
abbrev constCocone (l : SimplexCategory) (c : X ⟶ const K Y) :
    constObj l X ⟶ const K (Y : Chains B l) :=
  ofChain ((Functor.const (Fin (l.len + 1))).obj c)

/-- The composites of a chain of 1-cells with the cocone of constant chains. -/
def postConstCoconeIso (l : SimplexCategory) (c : X ⟶ const K Y) (Z : B) :
    (Functor.whiskeringRight (Fin (l.len + 1)) _ _).obj (post c Z) ⋙
      ofChainFunctor l X (const K Z) ≅ post (constCocone l c) (Z : Chains B l) :=
  NatIso.ofComponents
    (fun G => isoMk (fun x => NatIso.ofComponents (fun i => Iso.refl _) fun {i j} f => by
        have h : 𝟙 (c.app x) ▷ G.obj i ≫ c.app x ◁ G.map f = c.app x ◁ G.map f :=
          (congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)
        exact (Category.comp_id _).trans (h.symm.trans (Category.id_comp _).symm))
      fun {x y} e => NatTrans.ext (funext fun i =>
        (congrArg (· ≫ _) (whiskerLeft_id _ _)).trans ((Category.id_comp _).trans
          ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (id_whiskerRight _ _)).symm))))
    fun {G G'} θ => modification_ext fun x => NatTrans.ext (funext fun i =>
      (Category.comp_id _).trans (Category.id_comp _).symm)

/-- If a cocone is a bicolimit cocone, then so is the cocone of constant chains. -/
theorem IsBicolimit.constCocone {c : X ⟶ const K Y} (h : IsBicolimit c) (l : SimplexCategory) :
    IsBicolimit (constCocone l c) := by
  intro (Z : B)
  have := h Z
  have h₁ : ((Functor.whiskeringRight (Fin (l.len + 1)) _ _).obj (post c Z)).IsEquivalence :=
    (post c Z).asEquivalence.congrRight.isEquivalence_functor
  exact (((Functor.whiskeringRight (Fin (l.len + 1)) _ _).obj (post c Z) ⋙
    ofChainFunctor l X (const K Z)).asEquivalence.changeFunctor
      (postConstCoconeIso l c Z)).isEquivalence_functor

end Diagrams

end ComparisonTheorems.TCPresentation
