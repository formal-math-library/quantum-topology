import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.Criterion
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.Points
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.Semisimple

/-!
# Points as 3-morphisms of `BrFus`

Over a multifusion category, acting on a compact object preserves compact objects, so the points of
loops at the product of two objects are 3-morphisms of `BrFus`. Through the points, an
endomorphism of a loop is invertible as soon as every 3-morphism out of the identity lifts along
it.

* `BraidedDualizability.TwoCells.preservesCompactObjects_actionLeft`: compactness of the points.
* `BraidedDualizability.TwoCells.exists_loopPoint_three`: points out of the identity of a loop.
* `BraidedDualizability.TwoCells.exists_equivalence_of_lifts`: the criterion for loops.
-/

universe u

namespace BraidedDualizability.TwoCells

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type u} [Field k]

/-- Over a multifusion central algebra, acting on a compact object preserves compact objects. -/
theorem preservesCompactObjects_actionLeft {A B : BrTensCat k} {C D : CentralAlg A B}
    (hD : SubBrTens.IsBrFus.IsOne D) {M : CenteredBimod C D}
    (hM : SubBrTens.IsBrFus.IsTwo M) (m : M.carrier) (hm : IsFinitelyPresentable.{u} m) :
    PreservesCompactObjects (MonoidalRightAction.actionLeft D.carrier m) := by
  have : MonoidalPreadditive D.carrier := D.toTensCat.isPrTensor.monoidalPreadditiveB
  have : MonoidalLinear k D.carrier := D.toTensCat.isPrTensor.monoidalLinear
  obtain ⟨iD, _⟩ := Closure.exists_isIndMultifusionCategory D.toTensCat hD
  obtain ⟨iM, _⟩ := Closure.exists_isIndFiniteSemisimple hM
  let _ := iD.abelian
  let _ := iM.abelian
  intro d hd
  exact Canon.isCompactPreserving_actionRight (k := k) (A := D.carrier) (M := M.carrier)
    (fun a => isCocontinuousLinear_iff.1 (M.toBimodCatB.rightAction_bilinear.1 a)) d m hm

variable {S : SubBrTens k} (hS : S.IsBrFus) {X Y : S.Obj} {W : BrTensCat k}
  {π : BrTensCat.Product X.1 Y.1.bop W}

include hS

/-- A simple object of a loop is, up to isomorphism, the value at the unit of a 3-morphism from
the identity. -/
theorem exists_loopPoint_three
    (M : S.Two ⟨productAlg π, one_productAlg π hS X.2 Y.2⟩
      ⟨productAlg π, one_productAlg π hS X.2 Y.2⟩)
    (m : M.1.carrier) [Simple m] :
    ∃ f : S.Three ⟨CenteredBimod.regular (productAlg π),
          S.two_regular (one_productAlg π hS X.2 Y.2)⟩ M,
      Nonempty (f.1.toHom.toBimoduleFunctor.toFunctor.obj (𝟙_ W.carrier) ≅ m) := by
  obtain ⟨f, hf⟩ := exists_loopPoint π M.1 m
  obtain ⟨iM, _⟩ := Closure.exists_isIndFiniteSemisimple ((hS.2.2.2.1 M.1).1 M.2)
  let _ := iM.abelian
  have hm := Canon.IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) m ‹_›
  let M₀ : S.Two ⟨productAlg π, one_productAlg π hS X.2 Y.2⟩
      ⟨productAlg π, one_productAlg π hS X.2 Y.2⟩ :=
    ⟨CenteredBimod.regular (productAlg π), S.two_regular (one_productAlg π hS X.2 Y.2)⟩
  have h : SubBrTens.IsBrFus.IsThree f := by
    change PreservesCompactObjects f.toHom.toBimoduleFunctor.toFunctor
    rw [hf]
    exact preservesCompactObjects_actionLeft ((hS.2.2.1
      (C := productAlg π) (X := X) (Y := Y)).1
      (one_productAlg π hS X.2 Y.2)) ((hS.2.2.2.1 M.1).1 M.2) m hm
  exact ⟨⟨f, (hS.2.2.2.2 (M := M₀) (N := M) f).2 h⟩,
    ⟨eqToIso (congrArg (fun F => F.obj (𝟙_ W.carrier)) hf) ≪≫ ρᵣ m⟩⟩

/-- An endomorphism of a loop along which every 3-morphism from the identity lifts up to
isomorphism is an equivalence in `BrFus`. -/
theorem exists_equivalence_of_lifts
    {M : S.Two ⟨productAlg π, one_productAlg π hS X.2 Y.2⟩
      ⟨productAlg π, one_productAlg π hS X.2 Y.2⟩} (z : S.Three M M)
    (h : ∀ t : S.Three ⟨CenteredBimod.regular (productAlg π),
          S.two_regular (one_productAlg π hS X.2 Y.2)⟩ M,
      ∃ l : S.Three ⟨CenteredBimod.regular (productAlg π),
          S.two_regular (one_productAlg π hS X.2 Y.2)⟩ M, Nonempty (l.1 ≫ z.1 ≅ t.1)) :
    ∃ e : Bicategory.Equivalence M.1 M.1, e.hom = z.1 ∧ S.three e.inv :=
  exists_equivalence_of_surjective hS z fun m _ => by
    obtain ⟨t, ⟨i⟩⟩ := exists_loopPoint_three hS M m
    obtain ⟨l, ⟨j⟩⟩ := h t
    exact ⟨l.1.toHom.toBimoduleFunctor.toFunctor.obj (𝟙_ W.carrier),
      ⟨⟨j.hom.1.app _, j.inv.1.app _,
        congrArg (fun η : l.1 ≫ z.1 ⟶ l.1 ≫ z.1 => η.1.app _) j.hom_inv_id,
        congrArg (fun η : t.1 ⟶ t.1 => η.1.app _) j.inv_hom_id⟩ ≪≫ i⟩⟩

end BraidedDualizability.TwoCells
