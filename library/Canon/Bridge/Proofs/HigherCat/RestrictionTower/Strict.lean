import Canon.Lemmas.HigherCat.CoherentRan
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.MappingSpace

/-!
# Strict maps into coherent right Kan extensions

The simplicial set of strict maps out of the bar resolution of a diagram is the simplicial set of
coherent transformations out of the diagram, and strict maps into a coherent right Kan extension
are coherent transformations out of the restriction.

## Main definitions

* `HigherCat.Bridge.barMapIso F G` and `HigherCat.Bridge.ranMapIso f P H`.
* `HigherCat.Bridge.ranReindex f G`: restriction along `f`, as a map of diagrams.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat.Bridge

variable {D E : Type} [SmallCategory D] [SmallCategory E]

/-- Natural families with parameters in `K`, as natural transformations out of the product with
the constant diagram at `K`. -/
def tensorConstEquiv (P G : D ⥤ SSet.{u}) (K : SSet.{u}) :
    (P ⊗ (Functor.const D).obj K ⟶ G) ≃ (P ⋙ tensorRight K ⟶ G) :=
  Equiv.refl _

/-- Coherent transformations out of `F` are the strict maps out of its bar resolution. -/
def barMapIso (F G : D ⥤ SSet.{u}) : coherentNat F G ≅ Canon.mapSpace (coherentBar F) G :=
  NatIso.ofComponents (fun l => ((coherentBar.familyEquiv F G (SSet.stdSimplex.obj l.unop)).trans
    (tensorConstEquiv _ _ _)).toIso) fun _ => rfl

/-- The identification commutes with composition in the target. -/
theorem postcomp_barMapIso (F : D ⥤ SSet.{u}) {G G' : D ⥤ SSet.{u}} (β : G ⟶ G') :
    coherentNat.postcomp F β ≫ (barMapIso F G').hom =
      (barMapIso F G).hom ≫ Canon.mapSpace.postcomp (coherentBar F) β := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun φ => NatTrans.ext (funext fun d =>
    SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (β.naturality
    (z.1 : coherentBar.Simplex F d Δ).arrow) Δ) _).symm

/-- Strict maps into the coherent right Kan extension are coherent transformations out of the
restriction. -/
def ranMapIso (f : E ⥤ D) (P : D ⥤ SSet.{u}) (H : E ⥤ SSet.{u}) :
    Canon.mapSpace P (coherentRan f H) ≅ coherentNat (f ⋙ P) H :=
  NatIso.ofComponents (fun l => ((tensorConstEquiv _ _ _).symm.trans
    (coherentRan.homEquiv f P H (SSet.stdSimplex.obj l.unop))).toIso) fun _ => rfl

/-- Restriction along `f`, from the coherent Yoneda diagram of `G` to the coherent right Kan
extension of the restriction of `G`. -/
def ranReindex (f : E ⥤ D) (G : D ⥤ SSet.{u}) : cobar G ⟶ coherentRan f (f ⋙ G) where
  app d := coherentNat.reindex f (corepresented.{u} d ⋙ discrete) G
  naturality _ _ h :=
    (coherentNat.precomp_reindex f (Functor.whiskerRight (corepresented.map h) discrete) G)

/-- Strict maps into the coherent Yoneda diagram are coherent transformations, compatibly with
restriction. -/
theorem ranMapIso_reindex (f : E ⥤ D) (P G : D ⥤ SSet.{u}) :
    (ranMapIso (𝟭 D) P G).hom ≫ coherentNat.reindex f P G =
      Canon.mapSpace.postcomp P (ranReindex f G) ≫ (ranMapIso f P (f ⋙ G)).hom :=
  rfl

end HigherCat.Bridge
