import Canon.DGGPR.StateSpace.Proofs.Words.Finger
import Canon.Lemmas.TensorCat.CoendPairing
import Canon.Lyubashenko.Proofs.Contraction.Slices
import Canon.TensorCat.CoendHopfPairing

/-!
# The coaction of the coend beside a projective strand

The coend of `Xᘁ ⊗ X` coacts on every object `X`.  When the Hopf pairing of the coend is
non-degenerate, the coaction beside a projective strand is a coupon on this strand, linked with the
strand of `X`.

## Main definitions

* `DGGPR.coaction`: the coaction `X ⟶ X ⊗ F`.

## Main results

* `DGGPR.doubleBraidingLink_comp_evaluation`: a strand linked with a pair that closes.
* `DGGPR.exists_emission`: the coupon.
-/

open CategoryTheory MonoidalCategory ExactPairing
open Canon Canon.SlicedTangle TensorCat Lyubashenko.Contraction

noncomputable section

namespace DGGPR

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] {F : C} (j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F)

omit [BraidedCategory C] [Canon.RibbonCategory C] in
/-- The coaction of the coend of `Xᘁ ⊗ X` on `X`. -/
def coaction (X : C) : X ⟶ X ⊗ F :=
  (λ_ X).inv ≫ η_ X (Xᘁ : C) ▷ X ≫ (α_ X (Xᘁ : C) X).hom ≫ X ◁ j X

/-- The coaction on the strand at the end `e`, as a coupon. -/
def coactionBox (e : TangleEnd C) : Box C [e] [e, (F, true)] :=
  (ρ_ (endObject id e)).hom ≫ coaction j (endObject id e) ≫ endObject id e ◁ (ρ_ F).inv

variable {j}

omit [Canon.RibbonCategory C] in
/-- A strand linked with a pair that then closes is the coaction on the strand, followed by the
pairing of the coend with the leg of the pair. -/
theorem doubleBraidingLink_comp_evaluation {w : F ⊗ F ⟶ 𝟙_ C}
    (hw : ∀ X Y : C, (j X ⊗ₘ j Y) ≫ w = rightCoendPairingTangle X Y) (X G : C) :
    doubleBraidingLink X (Gᘁ : C) G ≫ X ◁ ε_ G (Gᘁ : C) =
      coaction j X ▷ ((Gᘁ : C) ⊗ G) ≫ (α_ X F ((Gᘁ : C) ⊗ G)).hom ≫ X ◁ (F ◁ j G ≫ w) := by
  obtain ⟨T, hT⟩ : ∃ T, T = doubleBraidingLink X (Gᘁ : C) G ≫ X ◁ ε_ G (Gᘁ : C) := ⟨_, rfl⟩
  rw [← hT]
  symm
  calc
    _ = 𝟙 _ ⊗≫ η_ X (Xᘁ : C) ▷ X ▷ ((Gᘁ : C) ⊗ G) ⊗≫ X ◁ ((j X ⊗ₘ j G) ≫ w) := by
      rw [MonoidalCategory.tensorHom_def, coaction]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ X (Xᘁ : C) ▷ (X ⊗ (Gᘁ : C) ⊗ G) ≫ (X ⊗ (Xᘁ : C)) ◁ T) ⊗≫
          X ◁ ε_ X (Xᘁ : C) ⊗≫ 𝟙 _ := by
      rw [hw, hT, rightCoendPairingTangle, doubleBraidingLink, MonoidalCategory.tensorHom_def']
      monoidal
    _ = 𝟙 _ ⊗≫ T ⊗≫ (η_ X (Xᘁ : C) ▷ X ⊗≫ X ◁ ε_ X (Xᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = T := by rw [evaluation_coevaluation'']; monoidal

omit [Canon.RibbonCategory C] in
/-- Beside a projective object `P` the coaction is a morphism from `P`, linked with the strand. -/
theorem exists_link_eq_coaction {w : F ⊗ F ⟶ 𝟙_ C}
    (hw : ∀ X Y : C, (j X ⊗ₘ j Y) ≫ w = rightCoendPairingTangle X Y) {c : 𝟙_ C ⟶ F ⊗ F}
    (hc : (ρ_ F).inv ≫ F ◁ c ≫ (α_ F F F).inv ≫ w ▷ F ≫ (λ_ F).hom = 𝟙 F) (G : C) [Epi (j G)]
    (P : C) [Projective P] :
    ∃ h : P ⟶ (Gᘁ : C) ⊗ G ⊗ F ⊗ P, ∀ X : C,
      𝟙 (X ⊗ P) ⊗≫ X ◁ h ⊗≫
          (doubleBraidingLink X (Gᘁ : C) G ≫ X ◁ ε_ G (Gᘁ : C)) ▷ (F ⊗ P) ⊗≫ 𝟙 (X ⊗ F ⊗ P) =
        coaction j X ▷ P ⊗≫ 𝟙 (X ⊗ F ⊗ P) := by
  have := (tensorRightAdjunction (F ⊗ P) ((F ⊗ P)ᘁ)).isLeftAdjoint
  have : Epi (j G ▷ (F ⊗ P)) := (tensorRight (F ⊗ P)).map_epi (j G)
  obtain ⟨h, hh⟩ : ∃ h : P ⟶ ((Gᘁ : C) ⊗ G) ⊗ (F ⊗ P),
      h ≫ j G ▷ (F ⊗ P) = (λ_ P).inv ≫ c ▷ P ≫ (α_ F F P).hom :=
    ⟨Projective.factorThru _ _, Projective.factorThru_comp _ _⟩
  refine ⟨h ≫ (α_ (Gᘁ : C) G (F ⊗ P)).hom, fun X => ?_⟩
  calc
    _ = 𝟙 _ ⊗≫ (X ◁ h ≫ coaction j X ▷ (((Gᘁ : C) ⊗ G) ⊗ (F ⊗ P))) ⊗≫
        X ◁ (F ◁ j G ≫ w) ▷ (F ⊗ P) ⊗≫ 𝟙 _ := by
      rw [doubleBraidingLink_comp_evaluation hw]; monoidal
    _ = 𝟙 _ ⊗≫ coaction j X ▷ P ⊗≫ X ◁ F ◁ (h ≫ j G ▷ (F ⊗ P)) ⊗≫ X ◁ w ▷ (F ⊗ P) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ coaction j X ▷ P ⊗≫
        X ◁ ((ρ_ F).inv ≫ F ◁ c ≫ (α_ F F F).inv ≫ w ▷ F ≫ (λ_ F).hom) ▷ P ⊗≫ 𝟙 _ := by
      rw [hh]; monoidal
    _ = _ := by rw [hc]; monoidal

/-- **The coaction beside a projective strand** is a coupon on this strand and a double crossing. -/
theorem exists_emission {w : F ⊗ F ⟶ 𝟙_ C}
    (hw : ∀ X Y : C, (j X ⊗ₘ j Y) ≫ w = rightCoendPairingTangle X Y) {c : 𝟙_ C ⟶ F ⊗ F}
    (hc : (ρ_ F).inv ≫ F ◁ c ≫ (α_ F F F).inv ≫ w ▷ F ≫ (λ_ F).hom = 𝟙 F) (G : C) [Epi (j G)]
    (p : TangleEnd C) [Projective (lineObj [p])] :
    ∃ h : Box C [p] [(G, false), (G, true), (F, true), p], ∀ e : TangleEnd C,
      Same (emissionWord h e) [⟨[], .coupon (coactionBox j e), [p]⟩] := by
  have hp : Projective (endObject id p ⊗ 𝟙_ C) := inferInstanceAs (Projective (lineObj [p]))
  obtain ⟨h, hh⟩ := exists_link_eq_coaction hw hc G (endObject id p ⊗ 𝟙_ C)
  refine ⟨h, fun e => ⟨[e, p], [e, (F, true), p], ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩⟩
  change 𝟙 (lineObj [e, p]) ≫ Slice.eval id boxMap ⟨[e],
        .coupon (show Box C [p] [(G, false), (G, true), (F, true), p] from h), []⟩ ≫
      𝟙 (lineObj [e, (G, false), (G, true), (F, true), p]) ≫ Slice.eval id boxMap
        ⟨[], .crossing e (G, false) true, [(G, true), (F, true), p]⟩ ≫
      𝟙 (lineObj [(G, false), e, (G, true), (F, true), p]) ≫ Slice.eval id boxMap
        ⟨[], .crossing (G, false) e true, [(G, true), (F, true), p]⟩ ≫
      𝟙 (lineObj [e, (G, false), (G, true), (F, true), p]) ≫
      Slice.eval id boxMap ⟨[e], .cap (G, false), [(F, true), p]⟩ ≫
      𝟙 (lineObj [e, (F, true), p]) =
    𝟙 (lineObj [e, p]) ≫ Slice.eval id boxMap ⟨[], .coupon (coactionBox j e), [p]⟩ ≫
      𝟙 (lineObj [e, (F, true), p])
  simp only [boxMap, Slice.eval, padEnds, Generator.eval, crossingMap, capMap, Generator.src,
    Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, Canon.tensorList_cons,
    Canon.tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, coactionBox]
  have e' := hh (endObject id e)
  clear hh hp
  generalize endObject _root_.id p = Q at h e' ⊢
  generalize endObject _root_.id e = X at e' ⊢
  dsimp only [endObject, signedObject, TangleEnd.flip, _root_.id, cond_true, cond_false,
    Bool.not_false]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 (X ⊗ Q ⊗ 𝟙_ C) ⊗≫ X ◁ h ⊗≫
          (doubleBraidingLink X (Gᘁ : C) G ≫ X ◁ ε_ G (Gᘁ : C)) ▷ (F ⊗ Q ⊗ 𝟙_ C) ⊗≫
            𝟙 (X ⊗ F ⊗ Q ⊗ 𝟙_ C)) ⊗≫ 𝟙 _ := by
      rw [doubleBraidingLink]; monoidal
    _ = _ := by rw [e']; monoidal

end DGGPR

end
