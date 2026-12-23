import Canon.Bridge.Proofs.MullerSkein.BoxStraight

/-!
# From a straight picture to the crossed picture

The three segments from the picture with the upper end on the line of slope `1` to the crossed
picture give isotopies of the tangles in a box; the ends of the straight pictures are at the
heights of the two ends in the box and of the link elsewhere.

## Main results

* `Canon.MarkedSurface.ExchangeBox.lineHeight_end`: the heights of the ends;
* `Canon.MarkedSurface.ExchangeBox.mk_negPicture_eq_crossPicture`: the classes agree.
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

/-- A segment of pictures has smooth slopes. -/
lemma BoxPicture.contDiff_lerp_slope (P Q : BoxPicture) (hsep) (k : Bool) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => (P.lerp Q hsep q.1).slope k q.2 :=
  ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul
      ((P.contDiff_slope k).comp contDiff_snd)).add
    ((smoothTransition.contDiff.comp contDiff_fst).mul ((Q.contDiff_slope k).comp contDiff_snd))

/-- A segment of pictures has smooth heights. -/
lemma BoxPicture.contDiff_lerp_height (P Q : BoxPicture) (hsep) (k : Bool) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => (P.lerp Q hsep q.1).height k q.2 :=
  ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul
      ((P.contDiff_height k).comp contDiff_snd)).add
    ((smoothTransition.contDiff.comp contDiff_fst).mul ((Q.contDiff_height k).comp contDiff_snd))

variable {S : MarkedSurface} {L : Link S} {h : Fin L.numCurves → ℝ → ℝ} {r : ℝ} {a b : L.ends}

namespace ExchangeBox

variable (B : ExchangeBox L h a b)

/-- The height of a straight picture at an end. -/
theorem lineHeight_end (hab : a ≠ b) (r : ℝ) (P : BoxPicture) (z : L.ends) :
    B.lineHeight r P z.1.1 (endParam z.1.2) =
      if z = a then 4 * r * P.height false 0
      else if z = b then 4 * r * P.height true 0
      else h z.1.1 (endParam z.1.2) := by
  have hwin : ∀ k, B.Win k z.1.1 (endParam z.1.2) ↔ z = cond k b a := by
    intro k
    constructor
    · rintro ⟨hi, hd⟩
      refine Subtype.ext (Prod.ext hi ?_)
      have hl := (B.len_mem k).2
      simp only [dist] at hd
      show z.1.2 = (cond k b a).1.2
      revert hd
      simp only [side]
      generalize (cond k b a).1.2 = c
      cases c <;> cases z.1.2 <;> simp [endParam] <;> linarith
    · rintro rfl
      refine ⟨rfl, ?_⟩
      have h0 : B.dist k (endParam (cond k b a).1.2) = 0 := by
        cases hs : (cond k b a).1.2 <;> simp [dist, side, hs, endParam]
      rw [h0]
      exact left_mem_Icc.2 (B.len_pos k).le
  have hval : ∀ k, z = cond k b a →
      B.lineHeight r P z.1.1 (endParam z.1.2) = 4 * r * P.height k 0 := by
    rintro k rfl
    rw [B.lineHeight_win hab r P ((hwin k).2 rfl)]
    have h0 : B.dist k (endParam (cond k b a).1.2) = 0 := by
      cases hs : (cond k b a).1.2 <;> simp [dist, side, hs, endParam]
    rw [h0, lineLevel, B.switch_eq_zero k (by linarith [B.len_pos k]), B.reach_zero]
    ring
  split_ifs with h1 h2
  · exact hval false h1
  · exact hval true h2
  · exact B.lineHeight_out r P fun k hk => by
      have := (hwin k).1 hk
      cases k
      exacts [h1 this, h2 this]

variable {R : Type*} [CommRing R] (hS : S.BoundaryMarked)
  (o : _root_.Manifold.Orientation (𝓡∂ 2) S.carrier) (q : Rˣ)

/-- The class of the tangle does not change along a path of pictures. -/
lemma mk_picTangle_path (hab : a ≠ b) (H : IsLiftHeight L h r) (hr : r ≤ 1 / 4)
    {P : ℝ → BoxPicture} (hPs : ∀ k, ContDiff ℝ ∞ fun q : ℝ × ℝ => (P q.1).slope k q.2)
    (hPh : ∀ k, ContDiff ℝ ∞ fun q : ℝ × ℝ => (P q.1).height k q.2) :
    _root_.Skein.MullerSkein.mk o (S.marked : Set S.carrier) R q
        (B.picTangle hS hab H hr (P 0)) =
      _root_.Skein.MullerSkein.mk o (S.marked : Set S.carrier) R q
        (B.picTangle hS hab H hr (P 1)) :=
  _root_.Skein.MullerSkein.mk_eq_of_isotopic _ _ _ _ (B.isotopicB_picTangle hS hab H hr hPs hPh)

/-- The lift with the second end above has the class of the crossed picture. -/
theorem mk_negPicture_eq_crossPicture (hab : a ≠ b) (H : IsLiftHeight L h r) (hr : r ≤ 1 / 4) :
    _root_.Skein.MullerSkein.mk o (S.marked : Set S.carrier) R q
        (liftTangle hS (B.isLiftHeight_lineHeight hab H hr negPicture)) =
      _root_.Skein.MullerSkein.mk o (S.marked : Set S.carrier) R q
        (B.picTangle hS hab H hr crossPicture) := by
  rw [← B.picTangle_eq_liftTangle hS hab H hr negPicture fun k x => rfl]
  have h1 := B.mk_picTangle_path hS o q hab H hr (P := raisingPath)
    (BoxPicture.contDiff_lerp_slope _ _ _) (BoxPicture.contDiff_lerp_height _ _ _)
  have h2 := B.mk_picTangle_path hS o q hab H hr (P := passingPath)
    (BoxPicture.contDiff_lerp_slope _ _ _) (BoxPicture.contDiff_lerp_height _ _ _)
  have h3 := B.mk_picTangle_path hS o q hab H hr (P := hillPath)
    (BoxPicture.contDiff_lerp_slope _ _ _) (BoxPicture.contDiff_lerp_height _ _ _)
  simp only [raisingPath, BoxPicture.lerp_zero, BoxPicture.lerp_one] at h1
  simp only [passingPath, BoxPicture.lerp_zero, BoxPicture.lerp_one] at h2
  simp only [hillPath, BoxPicture.lerp_zero, BoxPicture.lerp_one] at h3
  exact h1.trans (h2.trans h3)

end ExchangeBox

end Canon.MarkedSurface

end
