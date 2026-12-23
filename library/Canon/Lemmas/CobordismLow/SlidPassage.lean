import Canon.Lemmas.CobordismLow.SlidMates

/-!
# Passing a factor around a loop

A loop through two endomorphisms becomes the loop through them in the other order by passing the
second around it: it slides off the 1-morphism to a partner, is exchanged with the first and moved
back at the cup. Where the endomorphisms are powers of the first generator, the partner is the
inverse power of the second and the slide and the exchange are those of the family, the passage is
a shift of a trace.

## Main definitions

* `CobordismLow.SlidPowers.passage`: a factor passed around a loop.
* `CobordismLow.SlidPowers.mateOf`: the mate of the slide between powers given by one between
  isomorphic endomorphisms.

## Main results

* `CobordismLow.SlidPowers.passage_eq_shift`: passages are shifts.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace CobordismLow

variable {B : Type u} [Bicategory.{w, v} B] {o P : B} {ev : P ⟶ o}

namespace SlidPowers

variable {C : o ⟶ P} {f g h : P ⟶ P}

/-- The second factor of a loop slid off the 1-morphism, exchanged with the first and moved back
at the cup. -/
def passage (sw : f ≫ h ≅ h ≫ f) (φ : g ≫ ev ≅ h ≫ ev) (ψ : C ≫ g ≅ C ≫ h) :
    (C ≫ f ≫ g) ≫ ev ⟶ (C ≫ g ≫ f) ≫ ev :=
  𝟙 _ ⊗≫ (C ≫ f) ◁ φ.hom ⊗≫ C ◁ sw.hom ▷ ev ⊗≫ ψ.inv ▷ f ▷ ev ⊗≫ 𝟙 _

variable (S : SlidPowers ev) {i j : ℤ} (b : g ≅ S.pow (j, 0)) (c : h ≅ S.pow (0, -j))

/-- The mate of the slide between powers given by a mate between isomorphic endomorphisms. -/
def mateOf (ψ : C ≫ g ≅ C ≫ h) : C ≫ S.pow (0, -j) ≅ C ≫ S.pow (j, 0) :=
  whiskerLeftIso C c.symm ≪≫ ψ.symm ≪≫ whiskerLeftIso C b

variable {φ : g ≫ ev ≅ h ≫ ev} (hφ : φ.hom ≫ c.hom ▷ ev = b.hom ▷ ev ≫ (S.slideSide j).hom)
  (ψ : C ≫ g ≅ C ≫ h)

variable (a : f ≅ S.pow (i, 0)) {sw : f ≫ h ≅ h ≫ f}
  (hsw : sw.hom ≫ h ◁ a.hom ≫ c.hom ▷ S.pow (i, 0) =
    a.hom ▷ h ≫ S.pow (i, 0) ◁ c.hom ≫ (S.swap (i, 0) (0, -j)).hom)

include hφ hsw in
/-- A passage between powers of the first generator is a shift of a trace. -/
theorem passage_eq_shift {n : ℤ} (hn : ((i, 0) : ℤ × ℤ) + (j, 0) = (n, 0))
    (hn' : ((j, 0) : ℤ × ℤ) + (i, 0) = (n, 0)) :
    passage sw φ ψ ≫ (C ◁ (b.hom ▷ f ≫ S.pow (j, 0) ◁ a.hom ≫ (S.add hn').hom)) ▷ ev =
      (C ◁ (a.hom ▷ g ≫ S.pow (i, 0) ◁ b.hom ≫ (S.add hn).hom)) ▷ ev ≫
        S.shift (S.cupSlide (S.mateOf b c ψ)) n := by
  symm
  calc _ = (C ◁ a.hom ▷ g ≫ C ◁ S.pow (i, 0) ◁ b.hom) ▷ ev ≫
        ((C ◁ (S.add hn).hom) ▷ ev ≫ S.shift (S.cupSlide (S.mateOf b c ψ)) n) := by simp
    _ = 𝟙 _ ⊗≫ C ◁ a.hom ▷ g ▷ ev ⊗≫
        (C ≫ S.pow (i, 0)) ◁ (b.hom ▷ ev ≫ (S.slideSide j).hom) ⊗≫
        C ◁ (S.swap (i, 0) (0, -j)).hom ▷ ev ⊗≫ (S.mateOf b c ψ).hom ▷ S.pow (i, 0) ▷ ev ⊗≫
        (C ◁ (S.add hn').hom) ▷ ev := by
        rw [S.add_shift_cupSlide (S.mateOf b c ψ) hn hn']; bicategory
    _ = 𝟙 _ ⊗≫ ((C ◁ a.hom) ▷ (g ≫ ev) ≫ (C ≫ S.pow (i, 0)) ◁ φ.hom) ⊗≫
        C ◁ (S.pow (i, 0) ◁ c.hom ≫ (S.swap (i, 0) (0, -j)).hom) ▷ ev ⊗≫
        (S.mateOf b c ψ).hom ▷ S.pow (i, 0) ▷ ev ⊗≫
        (C ◁ (S.add hn').hom) ▷ ev := by
        rw [← hφ]; bicategory
    _ = 𝟙 _ ⊗≫ (C ≫ f) ◁ φ.hom ⊗≫
        C ◁ (a.hom ▷ h ≫ S.pow (i, 0) ◁ c.hom ≫ (S.swap (i, 0) (0, -j)).hom) ▷ ev ⊗≫
        (S.mateOf b c ψ).hom ▷ S.pow (i, 0) ▷ ev ⊗≫
        (C ◁ (S.add hn').hom) ▷ ev := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (C ≫ f) ◁ φ.hom ⊗≫ C ◁ sw.hom ▷ ev ⊗≫ C ◁ h ◁ a.hom ▷ ev ⊗≫
        C ◁ (c.hom ≫ c.inv) ▷ S.pow (i, 0) ▷ ev ⊗≫ ψ.inv ▷ S.pow (i, 0) ▷ ev ⊗≫
        C ◁ b.hom ▷ S.pow (i, 0) ▷ ev ⊗≫ (C ◁ (S.add hn').hom) ▷ ev := by
        rw [← hsw]
        simp only [mateOf, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (C ≫ f) ◁ φ.hom ⊗≫ C ◁ sw.hom ▷ ev ⊗≫
        ((C ≫ h) ◁ a.hom ≫ ψ.inv ▷ S.pow (i, 0)) ▷ ev ⊗≫
        C ◁ b.hom ▷ S.pow (i, 0) ▷ ev ⊗≫ (C ◁ (S.add hn').hom) ▷ ev := by
        rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ (C ≫ f) ◁ φ.hom ⊗≫ C ◁ sw.hom ▷ ev ⊗≫ ψ.inv ▷ f ▷ ev ⊗≫
        C ◁ (g ◁ a.hom ≫ b.hom ▷ S.pow (i, 0)) ▷ ev ⊗≫ (C ◁ (S.add hn').hom) ▷ ev := by
        rw [whisker_exchange (θ := a.hom)]; bicategory
    _ = _ := by rw [whisker_exchange]; dsimp [passage]; bicategory

end SlidPowers

end CobordismLow
