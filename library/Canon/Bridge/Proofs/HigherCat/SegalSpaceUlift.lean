import Canon.Other.Proofs.HigherCategory.SegalSpace.NFold
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.Ulift
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.UliftMap

/-!
# Segal spaces in a larger universe

The homotopy fibre product of simplicial sets is computed in the same way in every universe, so
homotopy pullback squares, Segal spaces and `n`-fold Segal spaces stay what they are when they
are lifted to a larger universe.

## Main results

* `Canon.IsHomotopyPullback.uliftFunctor`
* `Canon.MultiSimplicialSpace.IsNFoldSegalSpace.uliftFunctor`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace SSet

/-- A map of lifted simplicial sets, as a map of the simplicial sets. -/
private def uliftDown {A B : SSet.{0}} (p : uliftFunctor.{u, 0}.obj A ⟶ uliftFunctor.{u, 0}.obj B) :
    A ⟶ B where
  app m := ↾fun x ↦ (p.app m ⟨x⟩).down
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun x ↦
    congrArg ULift.down (NatTrans.naturality_apply p g ⟨x⟩)

/-- The cylinder on a simplex in a larger universe. -/
def cylinderUliftIso (l : SimplexCategory) :
    uliftFunctor.{u, 0}.obj ((stdSimplex.obj l : SSet.{0}) ⊗ Δ[1]) ≅
      (stdSimplex.obj l : SSet.{u}) ⊗ Δ[1] :=
  tensorUliftIso _ _ ≪≫ tensorIso (stdSimplexUliftIso l.len) (stdSimplexUliftIso 1)

end SSet

namespace Canon

variable {X Y Z W : SSet.{0}} [SSet.KanComplex Z]

section
variable [SSet.KanComplex (SSet.uliftFunctor.{u, 0}.obj Z)] (f : X ⟶ Z) (g : Y ⟶ Z)

/-- The comparison of the homotopy fibre product in a larger universe with the lifted one. -/
def homotopyFiberProduct.uliftComparison :
    SSet.uliftFunctor.{u, 0}.obj (homotopyFiberProduct f g) ⟶
      homotopyFiberProduct (SSet.uliftFunctor.{u, 0}.map f)
        (SSet.uliftFunctor.{u, 0}.map g) where
  app l := ↾fun s ↦
    { fst := ⟨s.down.fst⟩
      snd := ⟨s.down.snd⟩
      path := (SSet.cylinderUliftIso l.unop).inv ≫ SSet.uliftFunctor.{u, 0}.map s.down.path
      path_zero := by
        refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        exact congrArg ULift.up (ConcreteCategory.congr_hom
          (NatTrans.congr_app s.down.path_zero m)
          ((SSet.stdSimplexUliftIso.{u} l.unop.len).inv.app m x).down)
      path_one := by
        refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        exact congrArg ULift.up (ConcreteCategory.congr_hom
          (NatTrans.congr_app s.down.path_one m)
          ((SSet.stdSimplexUliftIso.{u} l.unop.len).inv.app m x).down) }
  naturality l l' a := ConcreteCategory.hom_ext _ _ fun s ↦
    HomotopyFiberProductSimplex.ext rfl rfl (SSet.hom_ext fun m ↦
      ConcreteCategory.hom_ext _ _ fun x ↦ rfl)

/-- The homotopy fibre product commutes with the larger universe. -/
theorem homotopyFiberProduct.isIso_uliftComparison :
    IsIso (homotopyFiberProduct.uliftComparison.{u} f g) := by
  have : ∀ l, IsIso ((homotopyFiberProduct.uliftComparison.{u} f g).app l) := fun l ↦ by
    rw [isIso_iff_bijective]
    refine ⟨fun s t h ↦ ULift.ext _ _ (HomotopyFiberProductSimplex.ext
      (congrArg ULift.down (congrArg HomotopyFiberProductSimplex.fst h))
      (congrArg ULift.down (congrArg HomotopyFiberProductSimplex.snd h))
      (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)), fun s ↦ ?_⟩
    · exact congrArg ULift.down (ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg HomotopyFiberProductSimplex.path h) m)
        ((SSet.cylinderUliftIso l.unop).hom.app m ⟨x⟩))
    · refine ⟨⟨{
        fst := s.fst.down
        snd := s.snd.down
        path := SSet.uliftDown ((SSet.cylinderUliftIso l.unop).hom ≫ s.path)
        path_zero := SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦
          congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app s.path_zero m)
            ((SSet.stdSimplexUliftIso.{u} l.unop.len).hom.app m ⟨x⟩))
        path_one := SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦
          congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app s.path_one m)
            ((SSet.stdSimplexUliftIso.{u} l.unop.len).hom.app m ⟨x⟩)) }⟩, ?_⟩
      exact HomotopyFiberProductSimplex.ext rfl rfl (SSet.hom_ext fun m ↦
        ConcreteCategory.hom_ext _ _ fun x ↦ rfl)
  exact NatIso.isIso_of_isIso_app _

/-- The comparison carries the lifted map of a square to the map of the lifted square. -/
theorem homotopyFiberProduct.map_lift_comp_uliftComparison (p : W ⟶ X) (q : W ⟶ Y)
    (w : p ≫ f = q ≫ g) :
    SSet.uliftFunctor.{u, 0}.map (homotopyFiberProduct.lift p q w) ≫
        homotopyFiberProduct.uliftComparison.{u} f g =
      homotopyFiberProduct.lift (SSet.uliftFunctor.{u, 0}.map p)
        (SSet.uliftFunctor.{u, 0}.map q)
        (by rw [← Functor.map_comp, ← Functor.map_comp, w]) :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    HomotopyFiberProductSimplex.ext rfl rfl (SSet.hom_ext fun _ ↦
      ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

end

/-- A homotopy pullback square over a Kan complex stays one in a larger universe. -/
theorem IsHomotopyPullback.uliftFunctor {f : X ⟶ Z} {g : Y ⟶ Z} {p : W ⟶ X} {q : W ⟶ Y}
    {w : p ≫ f = q ≫ g} (h : IsHomotopyPullback p q w) :
    haveI := SSet.kanComplex_uliftFunctor.{u} Z
    IsHomotopyPullback (f := SSet.uliftFunctor.{u, 0}.map f)
      (g := SSet.uliftFunctor.{u, 0}.map g) (SSet.uliftFunctor.{u, 0}.map p)
      (SSet.uliftFunctor.{u, 0}.map q)
      (by rw [← Functor.map_comp, ← Functor.map_comp, w]) := by
  have := SSet.kanComplex_uliftFunctor.{u} Z
  have := homotopyFiberProduct.isIso_uliftComparison.{u} f g
  rw [IsHomotopyPullback, ← homotopyFiberProduct.map_lift_comp_uliftComparison f g p q w]
  exact (IsWeakEquivalence.uliftFunctor_map h).comp (IsWeakEquivalence.of_isIso _)

/-- A Segal space stays one in a larger universe. -/
theorem SimplicialSpace.IsSegalSpace.uliftFunctor {X : SimplicialSpace.{0}}
    (h : X.IsSegalSpace) :
    SimplicialSpace.IsSegalSpace.{u} (X ⋙ SSet.uliftFunctor.{u, 0}) where
  isKan a := haveI := h.isKan a; SSet.kanComplex_uliftFunctor _
  segal m l := haveI := h.isKan (op ⦋0⦌); (h.segal m l).uliftFunctor

namespace MultiSimplicialSpace

variable {n : ℕ}

/-- An `n`-fold Segal space stays one in a larger universe. -/
theorem IsNFoldSegalSpace.uliftFunctor {X : MultiSimplicialSpace.{0} n}
    (h : X.IsNFoldSegalSpace) :
    MultiSimplicialSpace.IsNFoldSegalSpace.{u} (X ⋙ SSet.uliftFunctor.{u, 0}) where
  isKan k := haveI := h.isKan k; SSet.kanComplex_uliftFunctor _
  isSegal i k := SimplicialSpace.IsSegalSpace.uliftFunctor (h.isSegal i k)
  essentiallyConstant i k hk := IsWeakEquivalence.uliftFunctor_map (h.essentiallyConstant i k hk)

end MultiSimplicialSpace

end Canon
