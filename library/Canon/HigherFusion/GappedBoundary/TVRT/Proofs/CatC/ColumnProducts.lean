import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Segal
import Canon.Lemmas.HigherCat.NUplePi
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.CoreProduct

/-!
# Products of simplicial categories

A product of simplicial categories of strings is one, its invertible strings are the families of
invertible strings, and its space is the product of the spaces.

## Main definitions

* `FurtherProofs.CatC.piColumn`: the product, with `piEval` and `piLift`.
-/

open CategoryTheory Limits HigherCat Simplicial Opposite
open BraidedDualizability.BrTensModel.Universe

universe w

namespace FurtherProofs.CatC

variable {J : Type} (C : J → SimplexCategoryᵒᵖ ⥤ Cat.{w, w})

/-- The product of a family of simplicial categories. -/
def piColumn : SimplexCategoryᵒᵖ ⥤ Cat.{w, w} where
  obj b := Cat.of (∀ j, (C j).obj b)
  map f := (Functor.pi fun j => ((C j).map f).toFunctor).toCatHom
  map_id b := by
    have : (fun j => ((C j).map (𝟙 b)).toFunctor) = fun j => 𝟭 _ :=
      funext fun j => congrArg Cat.Hom.toFunctor ((C j).map_id b)
    rw [this]
    rfl
  map_comp f g := by
    have : (fun j => ((C j).map (f ≫ g)).toFunctor) =
        fun j => ((C j).map f).toFunctor ⋙ ((C j).map g).toFunctor :=
      funext fun j => congrArg Cat.Hom.toFunctor ((C j).map_comp f g)
    rw [this]
    rfl

variable {C}

/-- The projections of the product. -/
def piEval (j : J) : piColumn C ⟶ C j where
  app b := (Pi.eval (fun j => ((C j).obj b : Type w)) j).toCatHom

/-- The map to the product given by a family of maps. -/
def piLift {D : SimplexCategoryᵒᵖ ⥤ Cat.{w, w}} (φ : ∀ j, D ⟶ C j) : D ⟶ piColumn C where
  app b := (Functor.pi' fun j => ((φ j).app b).toFunctor).toCatHom
  naturality b b' f := by
    have h : (fun j => (D.map f).toFunctor ⋙ ((φ j).app b').toFunctor) =
        fun j => ((φ j).app b).toFunctor ⋙ ((C j).map f).toFunctor :=
      funext fun j => congrArg Cat.Hom.toFunctor ((φ j).naturality f)
    exact congrArg (fun F : ∀ j, D.obj b ⥤ (C j).obj b' => (Functor.pi' F).toCatHom) h

/-- A product of simplicial categories of strings is one. -/
theorem isStringColumn_piColumn (hC : ∀ j, IsStringColumn (C j)) : IsStringColumn (piColumn C) where
  isThin x y := ⟨fun f g => funext fun j => ((hC j).isThin (x j) (y j)).allEq (f j) (g j)⟩
  isGroupoid := ⟨fun f => (isIso_pi_iff f).2 fun j => (hC j).isGroupoid.all_isIso (f j)⟩
  exists_lift i x y e := by
    choose x' e' h using fun j => (hC j).exists_lift i (x j) (y j) (Pi.isoApp e j)
    exact ⟨x', ⟨Pi.isoMk fun j => (e' j).some⟩, funext h⟩
  hom_ext u v h h' := funext fun j => (hC j).hom_ext (u j) (v j) (congrFun h j) (congrFun h' j)
  exists_hom u v := by
    choose w h h' using fun j => (hC j).exists_hom (u j) (v j)
    exact ⟨w, funext h, funext h'⟩
  exists_obj x y h := by
    choose z a b using fun j => (hC j).exists_obj (x j) (y j) (congrFun h j)
    exact ⟨z, ⟨Pi.isoMk fun j => (a j).some⟩, ⟨Pi.isoMk fun j => (b j).some⟩⟩

/-- A family of invertible strings is invertible. -/
theorem isInvertibleString_piColumn {f : (piColumn C).obj (op ⦋1⦌)}
    (hf : ∀ j, IsInvertibleString (C j) (f j)) : IsInvertibleString (piColumn C) f := by
  choose s z a b using fun j => (hf j).1
  choose t z' a' b' using fun j => (hf j).2
  exact ⟨⟨s, z, ⟨Pi.isoMk fun j => (a j).some⟩, ⟨Pi.isoMk fun j => (b j).some⟩⟩,
    t, z', ⟨Pi.isoMk fun j => (a' j).some⟩, ⟨Pi.isoMk fun j => (b' j).some⟩⟩

/-- The levels of the space of a simplicial category are Kan complexes. -/
theorem kanComplex_columnNerve (C : SimplexCategoryᵒᵖ ⥤ Cat.{w, w})
    (K : (Fin 2 → SimplexCategory)ᵒᵖ) : SSet.KanComplex ((columnNerve.obj C).obj K) :=
  kanComplex_coreNerve _

/-- The space of a product is the product of the spaces. -/
theorem isWeakEquivalence_columnNerve_piEval (K : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((Pi.lift fun j => columnNerve.map (piEval (C := C) j)).app K) :=
  (isWeakEquivalence_pi_lift_app_iff _ _ K).2 ((Bridge.isWeakEquivalence_iff _).1
    (isWeakEquivalence_coreNerve_pi (fun j => (C j).obj (op (K.unop 0))) (op (K.unop 1))))

end FurtherProofs.CatC
