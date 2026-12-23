/-
Exchanges by flips of passages keep the twists of segments.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.EffectPlanar
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Flip
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.LayerMoves

/-!
# Exchanges by flips are stable

The flip of the passage of two different colours is their passage the other way round.  An
exchange of one colour differs from the exchange by the flip by the loop of two equal colours,
which by the balance equation consists of the inverse twist of the merged letter and the twists of
the two letters.  So the exchange by the flip carries automorphisms as the exchange does, up to
conjugation by twists of segments, and keeps these twists.

## Main results

* `Push.Move.pull_thenAut`, `Push.Move.pull_lift_thenAut`: moves followed by an automorphism.
* `Push.isStable_exchange_flip`: an exchange by a flip is stable.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (tensorObj tensorHom tensorHom₂ tensorIso compTensorLeft)

noncomputable section

namespace BordismPresentation.Push

section Generic

variable {B : Type*} [Bicategory B] {X Y Y' : B} {f : Y ⟶ X} {f' : Y' ⟶ X}

/-- A move followed by an automorphism carries by conjugates. -/
theorem Move.pull_thenAut (ν : Move f f') (u : Aut f') (x : Aut f) :
    (Move.mk ν.map (ν.iso ≪≫ u)).pull x = u * ν.pull x * u⁻¹ :=
  Iso.ext (by
    change (u.inv ≫ ν.iso.inv) ≫ ν.map ◁ x.hom ≫ ν.iso.hom ≫ u.hom =
      u.inv ≫ (ν.iso.inv ≫ ν.map ◁ x.hom ≫ ν.iso.hom) ≫ u.hom
    simp only [Category.assoc])

variable {M : Type*} [Bicategory M] [Canon.SymmetricMonoidalBicategory M] {a Z W W' : M}
  {p : tensorObj a Z ⟶ Z} {g : W ⟶ Z} {g' : W' ⟶ Z}

/-- A move followed by an automorphism is, behind a letter, followed by it behind the letter. -/
theorem Move.pull_lift_thenAut (ν : Move g g') (u : Aut g') (x : Aut (cons p g)) :
    ((Move.mk ν.map (ν.iso ≪≫ u)).lift (p := p)).pull x =
      behindLetter p g' u * (ν.lift (p := p)).pull x * (behindLetter p g' u)⁻¹ := by
  rw [← Move.pull_thenAut]
  congr 2
  refine Move.mk.injEq .. |>.mpr ⟨rfl, heq_of_eq ?_⟩
  ext
  have h : tensorHom₂ (𝟙 (𝟙 a)) (ν.iso.hom ≫ u.hom) =
      tensorHom₂ (𝟙 (𝟙 a)) ν.iso.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) u.hom := by
    rw [← Canon.HomFunctor.tensorHom₂_comp, Category.id_comp]
  change (α_ _ _ _).inv ≫ ((compTensorLeft a ν.map g).hom ≫
      tensorHom₂ (𝟙 (𝟙 a)) (ν.iso.hom ≫ u.hom)) ▷ p =
    ((α_ _ _ _).inv ≫ ((compTensorLeft a ν.map g).hom ≫
      tensorHom₂ (𝟙 (𝟙 a)) ν.iso.hom) ▷ p) ≫ tensorHom₂ (𝟙 (𝟙 a)) u.hom ▷ p
  rw [h]
  simp only [comp_whiskerRight, Category.assoc]

end Generic

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q : ℕ}

/-- The automorphism by which an exchange of one colour differs from the exchange by the flip. -/
def selfTwists (D : ModularObjectData N) (c : Fin q) (L : List PUnit.{u + 1})
    (cs : NestColouring q L) :
    Aut (Forest.openForest D.mul D.unit q (L := PUnit.unit :: PUnit.unit :: L) (c, c, cs)) :=
  behindLetter (Forest.act D.mul q c) _
      (letterLoop (Forest.act D.mul q c) (Forest.openForest D.mul D.unit q cs) D.twist) *
    letterLoop (Forest.act D.mul q c) _ D.twist *
    (Move.merge (Forest.openForest D.mul D.unit q cs) (Forest.merge D.mul D.assoc q c)).pull
      (letterLoop (Forest.act D.mul q c) _ D.twist⁻¹)

/-- The automorphism is a twist of segments. -/
theorem selfTwists_mem (c : Fin q) (L : List PUnit.{u + 1}) (cs : NestColouring q L) :
    selfTwists D c L cs ∈ segments D (L := PUnit.unit :: PUnit.unit :: L) (c, c, cs) := by
  refine mul_mem (mul_mem (behindLetter_mem PUnit.unit (letterLoop_mem PUnit.unit L cs))
    (letterLoop_mem PUnit.unit (PUnit.unit :: L) (c, cs))) (merge_mem PUnit.unit ?_)
  erw [map_inv]
  exact inv_mem (letterLoop_mem PUnit.unit L cs)

/-- The exchange of one colour is the exchange by the flip followed by that automorphism. -/
theorem exchange_passSelf_eq
    (hb : BalancedPseudomonoid.BalanceLaw N.symmetric.syllepsis D.mul D.braid D.twist)
    (c : Fin q) (L : List PUnit.{u + 1}) (cs : NestColouring q L) :
    (Move.exchange (Forest.openForest D.mul D.unit q cs)
        (Forest.passSelf D.mul D.assoc D.braid q c)).iso =
      (Move.exchange (Forest.openForest D.mul D.unit q cs)
        (Forest.passSelf D.mul D.assoc D.braid q c).flip).iso ≪≫ selfTwists D c L cs :=
  Iso.ext ((exchangeCell_passSelf_hom (D := D) c cs).trans
    (congrArg (_ ≫ ·) (pairWordLoop_selfLoop D hb c cs)))

/-- **An exchange by the flip of a passage keeps the twists of segments.** -/
theorem isStable_exchange_flip
    (hb : BalancedPseudomonoid.BalanceLaw N.symmetric.syllepsis D.mul D.braid D.twist)
    (hl : HasPlanarColourLaws D q) (c d : Fin q) (L : List PUnit.{u + 1})
    (cs : NestColouring q L) :
    IsStable D (L := PUnit.unit :: PUnit.unit :: L) (L' := PUnit.unit :: PUnit.unit :: L)
      (cs := (c, d, cs)) (cs' := (d, c, cs))
      (Move.exchange (Forest.openForest D.mul D.unit q cs)
        (Forest.pass D.mul D.assoc D.braid q d c).flip) := by
  have h := isStable_exchange hl c d L cs
  by_cases hcd : c = d
  · cases hcd
    have he : Forest.pass D.mul D.assoc D.braid q c c =
        Forest.passSelf D.mul D.assoc D.braid q c := dif_pos rfl
    have e : Move.exchange (Forest.openForest D.mul D.unit q cs)
        (Forest.pass D.mul D.assoc D.braid q c c) =
      Move.mk (Move.exchange (Forest.openForest D.mul D.unit q cs)
          (Forest.pass D.mul D.assoc D.braid q c c).flip).map
        ((Move.exchange (Forest.openForest D.mul D.unit q cs)
          (Forest.pass D.mul D.assoc D.braid q c c).flip).iso ≪≫ selfTwists D c L cs) := by
      rw [he, ← exchange_passSelf_eq hb c L cs]
      rfl
    have hu := selfTwists_mem (D := D) c L cs
    refine ⟨Subgroup.map_le_iff_le_comap.2 fun g hg => ?_, fun x j => ?_⟩
    · have k := h.pull_mem hg
      rw [e, Move.pull_thenAut, Subgroup.mul_mem_cancel_right _ (inv_mem hu),
        Subgroup.mul_mem_cancel_left _ hu] at k
      exact k
    · have k := h.2 x j
      have hv := behindLetter_mem (c := x) PUnit.unit hu
      rw [e, Move.pull_lift_thenAut, Subgroup.mul_mem_cancel_right _ (inv_mem hv),
        Subgroup.mul_mem_cancel_left _ hv] at k
      exact k
  · have he : (Forest.pass D.mul D.assoc D.braid q d c).flip =
        Forest.pass D.mul D.assoc D.braid q c d := by
      simp only [Forest.pass, hcd, Ne.symm hcd, dite_false]
      rw [Forest.passDistinct_symm D.mul c d hcd, Forest.Carries.flip_flip]
    rwa [he]

end BordismPresentation.Push
