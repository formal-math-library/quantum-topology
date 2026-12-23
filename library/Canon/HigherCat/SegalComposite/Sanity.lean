import Canon.HigherCat.SegalComposite
import Canon.Lemmas.HigherCat.MonoidNerveFibre

/-!
# Tests of horizontal composition

Composition sends the two short edges of every triangle to its long edge, and this determines it
up to isomorphism. In the double nerve of a monoid it is the product, first arrow first, which
is visible for the noncommutative monoid of monotone maps of `false < true`.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

namespace SegalCompositeSanity

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsNFoldSegal X)

/-- The long edge of every witness is isomorphic to the composite of its two arrows, naturally
in the witness. -/
theorem nonempty_longEdge_iso (x y z : X.Obj) :
    Nonempty (X.longEdge x y z ≅
      (X.firstEdge x y z).prod' (X.secondEdge x y z) ⋙ horizontalComp hX x y z) :=
  have := isEquivalence_twoEdges hX x y z
  ⟨(Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (X.twoEdges x y z).asEquivalence.unitIso (X.longEdge x y z) ≪≫
      Functor.associator _ _ _⟩

/-- Every pair of composable arrows has a witness, whose long edge is their composite. -/
theorem exists_witness {x y z : X.Obj} (f : ArrowCat X x y) (g : ArrowCat X y z) :
    ∃ t : FibreCat X ![x, y, z], Nonempty ((X.firstEdge x y z).obj t ≅ f) ∧
      Nonempty ((X.secondEdge x y z).obj t ≅ g) ∧
      Nonempty ((X.longEdge x y z).obj t ≅ (horizontalComp hX x y z).obj (f, g)) := by
  have := isEquivalence_twoEdges hX x y z
  obtain ⟨α⟩ := nonempty_longEdge_iso hX x y z
  obtain ⟨t, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := X.twoEdges x y z) (f, g)
  exact ⟨t, ⟨(CategoryTheory.Prod.fst _ _).mapIso e⟩, ⟨(CategoryTheory.Prod.snd _ _).mapIso e⟩,
    ⟨α.app t ≪≫ (horizontalComp hX x y z).mapIso e⟩⟩

/-- Composition is the only functor up to isomorphism that sends the two arrows of the witnesses
to their composites, naturally. -/
theorem nonempty_iso_of_longEdge {x y z : X.Obj}
    (F : ArrowCat X x y × ArrowCat X y z ⥤ ArrowCat X x z)
    (e : X.longEdge x y z ≅ (X.firstEdge x y z).prod' (X.secondEdge x y z) ⋙ F) :
    Nonempty (F ≅ horizontalComp hX x y z) := by
  have := isEquivalence_twoEdges hX x y z
  obtain ⟨α⟩ := nonempty_longEdge_iso hX x y z
  exact ⟨((Functor.whiskeringLeft _ _ _).obj (X.twoEdges x y z)).preimageIso
    ((e : X.longEdge x y z ≅ X.twoEdges x y z ⋙ F).symm ≪≫ α)⟩

/-- In the double nerve of monotone maps of `false < true` the constant map at `false` followed
by the constant map at `true` is the constant map at `true`, and at `false` in the other
order. -/
theorem value_const_comp (hS : IsNFoldSegal (monoidFibre.space (MonotoneEnd Bool)))
    (a b c : (monoidFibre.space (MonotoneEnd Bool)).Obj)
    (f : ArrowCat (monoidFibre.space (MonotoneEnd Bool)) a b)
    (g : ArrowCat (monoidFibre.space (MonotoneEnd Bool)) b c) (v w : Bool)
    (hf : monoidFibre.value f = ⟨OrderHom.const Bool v⟩)
    (hg : monoidFibre.value g = ⟨OrderHom.const Bool w⟩) :
    monoidFibre.value ((horizontalComp hS a b c).obj (f, g)) = ⟨OrderHom.const Bool w⟩ := by
  obtain ⟨t, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := exists_witness hS f g
  rw [← monoidFibre.value_eq_of_iso hS e₃, monoidFibre.value_longEdge,
    monoidFibre.value_eq_of_iso hS e₁, monoidFibre.value_eq_of_iso hS e₂, hf, hg]
  rfl

/-- Both constant maps are elements of arrows, and the double nerve is a 2-fold Segal space. -/
theorem exists_const :
    IsNFoldSegal (monoidFibre.space (MonotoneEnd Bool)) ∧
      ∀ (a b : (monoidFibre.space (MonotoneEnd Bool)).Obj) (v : Bool),
        ∃ f : ArrowCat (monoidFibre.space (MonotoneEnd Bool)) a b,
          monoidFibre.value f = ⟨OrderHom.const Bool v⟩ :=
  ⟨monoidFibre.isNFoldSegal_space, fun a b _ => monoidFibre.exists_value_eq a b _⟩

end SegalCompositeSanity

end HigherCat
