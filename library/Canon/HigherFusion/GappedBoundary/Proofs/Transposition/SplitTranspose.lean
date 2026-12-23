/-
Splittings in the target of a map from splittings of transposed idempotents.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.DualityData
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.MappedTranspose

/-!
# Splitting after transposition

An exact idempotent of an arrow between objects with duals splits in the target of a map as soon
as the exact idempotents of the arrows into units split there.

* `HigherFusion.SplitsIdempotents`: exact idempotents of arrows split in the target.
* `HigherFusion.exists_exactPairing_left`: every object of a space with duals has a dual on the
  right.
* `HigherFusion.splitsIdempotents_of_transposition`: the splitting.
-/

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

variable {m : ℕ} {A B A' B' : NUpleSimplicialSpace.{0} (m + 2)}

/-- The idempotent classes of retracts of identities split after the map `f`. -/
def SplitsIdempotents (f : A ⟶ B) : Prop :=
  ∀ (l : A.Obj) (e : hoCat.mk l ⟶ hoCat.mk l), IsIdRetractClass e → e ≫ e = e →
    ∃ (k : B.Obj) (π : hoCat.mk (objMap f l) ⟶ hoCat.mk k)
      (j : hoCat.mk k ⟶ hoCat.mk (objMap f l)), j ≫ π = 𝟙 _ ∧ π ≫ j = (hoCat.map f).map e

/-- Splitting passes back along a functor of the sources that keeps classes of retracts of
identities and is undone in the targets. -/
theorem SplitsIdempotents.of_retraction {f : A ⟶ B} {g : A' ⟶ B'} (h : SplitsIdempotents g)
    (W : hoCat A ⥤ hoCat A') (hW : KeepsIdRetracts W) (G : hoCat B' ⥤ hoCat B)
    (i : W ⋙ hoCat.map g ⋙ G ≅ hoCat.map f) : SplitsIdempotents f := by
  intro l e he hee
  obtain ⟨k, π, j, h₁, h₂⟩ := h _ (W.map e) (hW _ _ he)
    ((W.map_comp e e).symm.trans (congrArg W.map hee))
  refine ⟨(G.obj (hoCat.mk k)).as, (i.app (hoCat.mk l)).inv ≫ G.map π,
    G.map j ≫ (i.app (hoCat.mk l)).hom, ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (G.map j ≫ ·)
      (Iso.hom_inv_id_assoc _ _)).trans ((G.map_comp j π).symm.trans
        ((congrArg G.map h₁).trans (G.map_id _))))
  · exact (Category.assoc _ _ _).trans ((congrArg ((i.app (hoCat.mk l)).inv ≫ ·)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (i.app (hoCat.mk l)).hom)
        ((G.map_comp π j).symm.trans (congrArg G.map h₂))))).trans (NatIso.naturality_1 i e))

variable {D C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hD : IsSymmetricMonoidalComplete D)
  (hC : IsSymmetricMonoidalComplete C) (ι : D ⟶ C)

/-- In a space with duals every object is the left member of an exact pairing. -/
theorem exists_exactPairing_left (hd : HasDuals D) (p : (D.obj (1 : ℕ)).Obj) :
    letI := tensorCategory hD
    ∃ q : (D.obj (1 : ℕ)).Obj, Nonempty (ExactPairing (hoCat.mk p) (hoCat.mk q)) := by
  let m := tensorCategory hD
  let s := (FusionFieldTheory.segalDiagram_hoDiagram hD).symmetricCategory
  obtain ⟨y, h, -, -⟩ := FusionFieldTheory.exists_exactPairing_of_hasDuals hD hD.1 hd (𝟙 D) p
    (IsEquivalentObj.refl _ p)
  obtain ⟨q, rfl⟩ := hoCat.mk_bijective.2 y
  exact ⟨q, ⟨@BraidedCategory.exactPairing_swap _ _ m s.toBraidedCategory _ _ h⟩⟩

include hD hC in
/-- **Splitting after transposition.** An idempotent class of a retract of an identity on an
arrow from `x` to `p` splits in the target of `ι` when those on arrows from objects `q ⊗ x` to
units do, `q` being dual to `p`. -/
theorem splitsIdempotents_of_transposition {x p q : (D.obj (1 : ℕ)).Obj}
    (hpq : @ExactPairing _ _ (tensorCategory hD) (hoCat.mk p) (hoCat.mk q))
    (hs : ∀ (z d : (D.obj (1 : ℕ)).Obj), TensorCat.IsUnitObj D d →
      (letI := tensorCategory hD; Nonempty (hoCat.mk z ≅ hoCat.mk q ⊗ hoCat.mk x)) →
      SplitsIdempotents (homSpaceMap (ι.app (1 : ℕ)) z d)) :
    SplitsIdempotents (homSpaceMap (ι.app (1 : ℕ)) x p) := by
  obtain ⟨z, d, W, hd, hz, hW, G, ⟨i⟩⟩ := exists_transposition_retraction hD hC ι hpq x
  exact (hs z d hd hz).of_retraction W hW G i

end HigherFusion

end
