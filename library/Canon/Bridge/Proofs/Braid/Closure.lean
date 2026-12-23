import Canon.Bridge.Proofs.Knot.Link
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Closure
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Closed braids and closure diagrams

A braid word has two models of its closed braid: `Braid.IsClosedBraid`, in which a letter is a
half turn of two strands and the slot `k` has radius `n - k`, and `Canon.BraidWord.closedLink`,
in which the two strands slide past each other and the slot `k` has radius `exp (-(k + 1))`.
They are isotopic, the component through every slot being kept, so a link that is a closure of
the braid of a word is represented by the closure diagram of that word.

## Main results

* `Braid.ofWord_eq_ofWord_of_mk_eq`: words of one braid are words of one braid of the other
  presentation.
* `Braid.IsClosedBraidFrom.isIsotopicMatching_closedLink`: the two models are isotopic.
* `Braid.IsClosure.closureDiagram_represents`: a closure of the braid of a word is represented
  by the closure diagram of the word.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Function Set

namespace Braid

variable {n : ℕ}

/-- The other presentation sends a word to the braid that Artin's presentation gives it. -/
theorem ofWord_eq_presentedGroup_mk (w : List (Fin (n - 1) × Bool)) :
    Canon.BraidGroup.ofWord w = PresentedGroup.mk (Canon.braidRels n) (FreeGroup.mk w) := by
  induction w with
  | nil => exact (map_one (PresentedGroup.mk (Canon.braidRels n))).symm
  | cons a w ih =>
    have h : (FreeGroup.mk (a :: w) : FreeGroup (Fin (n - 1))) =
        FreeGroup.mk [a] * FreeGroup.mk w := by
      rw [FreeGroup.mul_mk]
      rfl
    have h2 : (cond a.2 (Canon.BraidGroup.σ a.1) (Canon.BraidGroup.σ a.1)⁻¹ :
        Canon.BraidGroup n) = PresentedGroup.mk (Canon.braidRels n) (FreeGroup.mk [a]) := by
      obtain ⟨i, b⟩ := a
      cases b
      · exact (map_inv (PresentedGroup.mk (Canon.braidRels n)) (FreeGroup.of i)).symm
      · rfl
    rw [Canon.BraidGroup.ofWord_cons, ih, h2, h, map_mul]
    rfl

/-- Words of one braid are words of one braid in the other presentation. -/
theorem ofWord_eq_ofWord_of_mk_eq {v w : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk v) = BraidGroup.mk n (FreeGroup.mk w)) :
    Canon.BraidGroup.ofWord v = Canon.BraidGroup.ofWord w := by
  rw [ofWord_eq_presentedGroup_mk, ofWord_eq_presentedGroup_mk]
  exact h

/-- The transposition of a letter is the same in both presentations. -/
theorem adjSwap_eq_swap (i : Fin (n - 1)) :
    BraidGroup.adjSwap n i =
      Equiv.swap (Canon.BraidGroup.left i) (Canon.BraidGroup.right i) :=
  rfl

/-- The permutation of the strands of a word is that of its track. -/
theorem track_perm_eq_strandPerm (w : List (Fin (n - 1) × Bool)) :
    (Canon.BraidWord.track w).perm = strandPerm w := by
  show (Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w))⁻¹ = strandPerm w
  induction w with
  | nil => simp
  | cons a w ih => rw [Canon.BraidWord.toPerm_cons, ih, strandPerm_cons, adjSwap_eq_swap]

namespace ClosedBraid

open Canon.BraidWord (strandX strandY layerBump)

/-- Half way between the sliding strands and the turning strands, in the weight `u`. -/
def blendPoint (w : List (Fin (n - 1) × Bool)) (u : ℝ) (p : Fin n) (t : ℝ) : ℝ × ℝ :=
  ((1 - u) * strandX w p t + u * ((strand w p t).re + 1),
    (1 - u) * -strandY w p t + u * -(strand w p t).im)

/-- The blend is smooth in the weight and the time. -/
theorem contDiff_blendPoint (w : List (Fin (n - 1) × Bool)) (p : Fin n) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => blendPoint w x.1 p x.2 := by
  have hX := (Canon.BraidWord.contDiff_strandX w p).comp
    (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hY := (Canon.BraidWord.contDiff_strandY w p).comp
    (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hS := (contDiff_strand w p).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hre := Complex.reCLM.contDiff.comp hS
  have him := Complex.imCLM.contDiff.comp hS
  exact (((contDiff_const.sub contDiff_fst).mul hX).add
      (contDiff_fst.mul (hre.add contDiff_const))).prodMk
    (((contDiff_const.sub contDiff_fst).mul hY.neg).add (contDiff_fst.mul him.neg))

/-- Above the word all strands of the blend rest in their slots. -/
theorem blendPoint_before (w : List (Fin (n - 1) × Bool)) (u : ℝ) (p : Fin n) {t : ℝ}
    (ht : t ≤ 0) : blendPoint w u p t = Canon.StrandSystem.base p := by
  simp only [blendPoint, Canon.BraidWord.strandX_above w p ht,
    Canon.BraidWord.strandY_above w p ht, strand_of_nonpos w p ht, Complex.natCast_re,
    Complex.natCast_im, Canon.StrandSystem.base]
  ext <;> simp ; ring

/-- Below the word all strands of the blend rest in the slots of the permutation. -/
theorem blendPoint_after (w : List (Fin (n - 1) × Bool)) (u : ℝ) (p : Fin n) {t : ℝ}
    (ht : (w.length : ℝ) ≤ t) :
    blendPoint w u p t = Canon.StrandSystem.base (strandPerm w p) := by
  have h : (Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w))⁻¹ = strandPerm w :=
    track_perm_eq_strandPerm w
  simp only [blendPoint, Canon.BraidWord.strandX_below w p ht,
    Canon.BraidWord.strandY_below w p ht, strand_of_length_le w p ht, Complex.natCast_re,
    Complex.natCast_im, Canon.StrandSystem.base, h]
  ext <;> simp ; ring

/-- From depth one on the blend of `a :: w` is that of `w`. -/
theorem blendPoint_cons_of_one_le (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool))
    (u : ℝ) (p : Fin n) {t : ℝ} (ht : 1 ≤ t) :
    blendPoint (a :: w) u p t = blendPoint w u (BraidGroup.adjSwap n a.1 p) (t - 1) := by
  simp only [blendPoint, strand_cons_of_one_le a w p ht, strandX, strandY,
    Real.smoothTransition.one_of_one_le ht,
    Canon.BraidWord.layerBump_outside (Or.inr ht), adjSwap_eq_swap]
  simp

/-- The side to which a letter moves a strand in height: `1` up, `-1` down. -/
def letterSide (a : Fin (n - 1) × Bool) (p : Fin n) : ℝ :=
  if p = Canon.BraidGroup.left a.1 then (if a.2 then -1 else 1)
  else if p = Canon.BraidGroup.right a.1 then (if a.2 then 1 else -1) else 0

/-- The height of the blend in the layer of a letter. -/
theorem blendPoint_cons_snd (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) (u : ℝ)
    (p : Fin n) {t : ℝ} (ht : t ≤ 1) :
    (blendPoint (a :: w) u p t).2 = letterSide a p *
      (((1 - u) * layerBump t + u * Real.sin (π * Real.smoothTransition t)) / 2) := by
  have hY : strandY (a :: w) p t = (if p = Canon.BraidGroup.left a.1 then (if a.2 then 1 else -1)
      else if p = Canon.BraidGroup.right a.1 then (if a.2 then -1 else 1) else 0) *
        (layerBump t / 2) := by
    simp only [strandY, Canon.BraidWord.strandY_above w _ (by linarith : t - 1 ≤ 0), zero_add]
  have hne : (Canon.BraidGroup.right a.1 : Fin n) ≠ Canon.BraidGroup.left a.1 := by
    simp [Canon.BraidGroup.left, Canon.BraidGroup.right, Fin.ext_iff]
  simp only [blendPoint, strand_cons_of_le a w p ht, hY, letterSide]
  rcases eq_or_ne p (Canon.BraidGroup.left a.1) with rfl | hl
  · rw [halfTurn_left a (by simp [Canon.BraidGroup.left]), if_pos rfl, if_pos rfl]
    simp only [Complex.sub_im, Complex.add_im, Complex.natCast_im, Complex.mul_im,
      Complex.exp_ofReal_mul_I_im, Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im,
      Complex.one_im]
    cases a.2 <;> simp [turnAngle] <;> ring
  rcases eq_or_ne p (Canon.BraidGroup.right a.1) with rfl | hr
  · rw [halfTurn_right a (by simp [Canon.BraidGroup.right]), if_neg hl, if_pos rfl, if_neg hl,
      if_pos rfl]
    simp only [Complex.add_im, Complex.natCast_im, Complex.mul_im, Complex.exp_ofReal_mul_I_im,
      Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im]
    cases a.2 <;> simp [turnAngle] <;> ring
  · rw [halfTurn_other a (fun h => hl (Fin.ext h)) (fun h => hr (Fin.ext h))]
    simp [hl, hr]

/-- A strand that is not moved by a letter stays in its slot during the layer of the letter. -/
theorem blendPoint_cons_fst_of_ne (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool))
    (u : ℝ) {p : Fin n} (hl : p ≠ Canon.BraidGroup.left a.1)
    (hr : p ≠ Canon.BraidGroup.right a.1) {t : ℝ} (ht : t ≤ 1) :
    (blendPoint (a :: w) u p t).1 = (p : ℝ) + 1 := by
  simp only [blendPoint, strand_cons_of_le a w p ht,
    halfTurn_other a (fun h => hl (Fin.ext h)) (fun h => hr (Fin.ext h)), strandX,
    Equiv.swap_apply_of_ne_of_ne hl hr,
    Canon.BraidWord.strandX_above w p (by linarith : t - 1 ≤ 0)]
  simp
  ring

/-- In every blend distinct strands are at distinct points. -/
theorem blendPoint_injective (w : List (Fin (n - 1) × Bool)) {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1)
    (t : ℝ) : Injective fun p : Fin n => blendPoint w u p t := by
  induction w generalizing t with
  | nil =>
    intro p q h
    have h := congrArg Prod.fst h
    simp only [blendPoint, strandX, strand_nil, Complex.natCast_re] at h
    have : (p : ℝ) = q := by linarith
    exact Fin.ext (by exact_mod_cast this)
  | cons a w ih =>
    intro p q h
    simp only at h
    rcases le_or_gt 1 t with ht | ht
    · rw [blendPoint_cons_of_one_le a w u p ht, blendPoint_cons_of_one_le a w u q ht] at h
      exact (BraidGroup.adjSwap n a.1).injective (ih _ h)
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [blendPoint_before _ u p ht0, blendPoint_before _ u q ht0] at h
      exact Canon.StrandSystem.base_injective h
    set D := ((1 - u) * layerBump t + u * Real.sin (π * Real.smoothTransition t)) / 2
    have hB := Canon.BraidWord.layerBump_pos ht0 ht
    have hS : 0 < Real.sin (π * Real.smoothTransition t) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (Real.smoothTransition.pos_of_pos ht0))
        (mul_lt_of_lt_one_right pi_pos (Real.smoothTransition.lt_one_of_lt_one ht))
    have hD : 0 < D := by
      refine div_pos ?_ two_pos
      rcases h₀.lt_or_eq with hu | hu
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hB.le) (mul_pos hu hS)
      · subst hu; simpa using hB
    have h2 := congrArg Prod.snd h
    rw [blendPoint_cons_snd a w u p ht.le, blendPoint_cons_snd a w u q ht.le] at h2
    have hside : letterSide a p = letterSide a q := mul_right_cancel₀ hD.ne' h2
    have hne : (Canon.BraidGroup.right a.1 : Fin n) ≠ Canon.BraidGroup.left a.1 := by
      simp [Canon.BraidGroup.left, Canon.BraidGroup.right, Fin.ext_iff]
    rcases eq_or_ne p (Canon.BraidGroup.left a.1) with hp | hp <;>
      rcases eq_or_ne q (Canon.BraidGroup.left a.1) with hq | hq
    · exact hp.trans hq.symm
    · simp only [letterSide, hp, hq, if_true, if_false] at hside
      split_ifs at hside <;> norm_num at hside
    · simp only [letterSide, hp, hq, if_true, if_false] at hside
      split_ifs at hside <;> norm_num at hside
    rcases eq_or_ne p (Canon.BraidGroup.right a.1) with hp' | hp' <;>
      rcases eq_or_ne q (Canon.BraidGroup.right a.1) with hq' | hq'
    · exact hp'.trans hq'.symm
    · simp only [letterSide, hq, hp', hq', if_true, if_false] at hside
      split_ifs at hside <;> norm_num at hside
    · simp only [letterSide, hp, hp', hq', if_true, if_false] at hside
      split_ifs at hside <;> norm_num at hside
    · have h1 := congrArg Prod.fst h
      rw [blendPoint_cons_fst_of_ne a w u hp hp' ht.le,
        blendPoint_cons_fst_of_ne a w u hq hq' ht.le, add_left_inj] at h1
      exact Fin.ext (by exact_mod_cast h1)

/-- The track of the turning strands of a word, drawn in the coordinates of `Canon.BraidWord`. -/
def turningTrack (w : List (Fin (n - 1) × Bool)) : Canon.StrandSystem.Track n where
  perm := strandPerm w
  len := w.length
  point p t := blendPoint w 1 p t
  len_nonneg := Nat.cast_nonneg _
  contDiff p := (contDiff_blendPoint w p).comp (contDiff_const.prodMk contDiff_id)
  injective t := blendPoint_injective w zero_le_one le_rfl t
  before p _ ht := blendPoint_before w 1 p ht
  after p _ ht := blendPoint_after w 1 p ht

/-- The turning strands close to a link isotopic to the link of the sliding strands, the
component through every slot kept. -/
theorem isIsotopicMatching_closedLink_turningTrack (w : List (Fin (n - 1) × Bool)) :
    (Canon.BraidWord.closedLink w).IsIsotopicMatching
      ((turningTrack w).close (max (w.length : ℝ) 1) (le_max_left _ _)
        (lt_max_of_lt_right one_pos)).toLink
      (Canon.BraidWord.componentAt w)
      ((turningTrack w).close (max (w.length : ℝ) 1) (le_max_left _ _)
        (lt_max_of_lt_right one_pos)).componentOf := by
  set L := max (w.length : ℝ) 1
  have hL : 0 < L := lt_max_of_lt_right one_pos
  have hlen : (w.length : ℝ) ≤ L := le_max_left _ _
  refine ((Canon.BraidWord.track w).isIsotopicMatching_close
    (Canon.BraidWord.length_le_succ w) (Canon.BraidWord.succ_length_pos w) hlen hL).trans ?_
  refine Canon.StrandSystem.Track.isIsotopicMatching_close_of_family
    (fun u p t => blendPoint w u p (t * L))
    (fun p => (contDiff_blendPoint w p).comp
      (contDiff_fst.prodMk (contDiff_snd.mul contDiff_const)))
    (fun u _ p t ht => blendPoint_before w u p (mul_nonpos_of_nonpos_of_nonneg ht hL.le))
    (fun u _ p t ht => ?_)
    (fun u hu t => blendPoint_injective w hu.1 hu.2 _) (fun p t => ?_) (fun p t => rfl)
  · rw [track_perm_eq_strandPerm]
    exact blendPoint_after w u p (hlen.trans (le_mul_of_one_le_left hL.le ht))
  · simp [blendPoint, Canon.BraidWord.track]

/-- The change of radii from `exp (-x)` to `n + 1 - x`, in the weight `u`. -/
def radialShift (n : ℕ) (u x : ℝ) : ℝ :=
  -Real.log ((1 - Real.smoothTransition u) * Real.exp (-x) +
    Real.smoothTransition u * ((n : ℝ) + 1 - x))

/-- The radii that the change of radii interpolates are positive on the slots. -/
theorem radialShift_arg_pos (n : ℕ) (u : ℝ) {x : ℝ} (hx : x ≤ n) :
    0 < (1 - Real.smoothTransition u) * Real.exp (-x) +
      Real.smoothTransition u * ((n : ℝ) + 1 - x) := by
  have h0 := Real.smoothTransition.nonneg u
  have h1 := Real.smoothTransition.le_one u
  have he := Real.exp_pos (-x)
  rcases h0.lt_or_eq with h | h
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) he.le) (mul_pos h (by linarith))
  · rw [← h]; simpa using he

/-- At each weight the change of radii is strictly monotone on the slots. -/
theorem radialShift_injOn (n : ℕ) (u : ℝ) : InjOn (radialShift n u) {x : ℝ | x ≤ n} := by
  intro x hx y hy h
  have h := Real.log_injOn_pos (radialShift_arg_pos n u hx) (radialShift_arg_pos n u hy)
    (neg_injective h)
  have h0 := Real.smoothTransition.nonneg u
  have h1 := Real.smoothTransition.le_one u
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have he : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.2 (by linarith)
    rcases h0.lt_or_eq with h2 | h2
    · nlinarith
    · rw [← h2] at h; simp at h; linarith
  · have he : Real.exp (-x) < Real.exp (-y) := Real.exp_lt_exp.2 (by linarith)
    rcases h0.lt_or_eq with h2 | h2
    · nlinarith
    · rw [← h2] at h; simp at h; linarith

/-- The positions of the turning strands stay on the slots. -/
theorem repeat_turningTrack_fst_le (w : List (Fin (n - 1) × Bool)) (L : ℝ)
    (hL : (turningTrack w).len ≤ L) (hL' : 0 < L) (p : Fin n) (t : ℝ) :
    (((turningTrack w).close L hL hL').point p t).1 ≤ n := by
  simp only [Canon.StrandSystem.Track.close, Canon.StrandSystem.repeatPoint, turningTrack,
    blendPoint]
  have := (strand_re_mem w ((strandPerm w ^ ⌊t⌋) p) (Int.fract t * L)).2
  linarith

end ClosedBraid

open ClosedBraid in
/-- **The two models of a closed braid agree.** A closed braid of a word, with the component
`comp k` through the slot `k`, is isotopic to the link of the closed-up word, the component
through every slot being kept. -/
theorem IsClosedBraidFrom.isIsotopicMatching_closedLink {w : List (Fin (n - 1) × Bool)} {m : ℕ}
    {f : Fin m → Fin n}
    {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraidFrom w f L₀) (comp : Fin n → Fin m)
    (hcomp : ∀ k, (strandPerm w).SameCycle (f (comp k)) k) :
    L₀.toPeriodOne.IsIsotopicMatching (Canon.BraidWord.closedLink w) comp
      (Canon.BraidWord.componentAt w) := by
  refine (Canon.Link.IsIsotopicMatching.trans ?_
    (isIsotopicMatching_closedLink_turningTrack w).symm)
  set L := max (w.length : ℝ) 1
  set P := (turningTrack w).close L (le_max_left _ _) (lt_max_of_lt_right one_pos) with hP
  have hle : ∀ p t, (P.point p t).1 ≤ n := fun p t => repeat_turningTrack_fst_le w L _ _ p t
  let H : ℝ → Fin n → ℝ → ℝ × ℝ := fun u p t =>
    (radialShift n u (P.point p t).1, (P.point p t).2)
  have hH : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => H x.1 p x.2 := fun p => by
    have hs : ContDiff ℝ ∞ fun x : ℝ × ℝ => Real.smoothTransition x.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have hp := (P.contDiff p).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    refine (ContDiff.log ?_ fun x => (radialShift_arg_pos n x.1 (hle p x.2)).ne').neg.prodMk
      hp.snd
    exact ((contDiff_const.sub hs).mul hp.fst.neg.exp).add
      (hs.mul (contDiff_const.sub hp.fst))
  have hinj : ∀ u t, Injective fun p => H u p t := fun u t p q hpq => by
    simp only [H, Prod.mk.injEq] at hpq
    exact P.injective t (Prod.ext (radialShift_injOn n u (hle p t) (hle q t) hpq.1) hpq.2)
  let Q : Canon.StrandSystem n :=
    ⟨P.perm, H 1, fun p => (hH p).comp (contDiff_const.prodMk contDiff_id),
      fun p t => by simp only [H, P.point_add_one], hinj 1⟩
  have hPQ : P.toLink.IsIsotopicMatching Q.toLink P.componentOf Q.componentOf :=
    Canon.StrandSystem.isIsotopicMatching_of_family hH
      (fun u _ p t => by simp only [H, P.point_add_one]) (fun u _ t => hinj u t)
      (fun p t => by simp [H, radialShift]) (fun p t => rfl) rfl
  refine Canon.Link.IsIsotopicMatching.trans ?_ hPQ.symm
  have hsame : ∀ c : Q.Component, Q.perm.SameCycle c.out (f (comp c.out)) := fun c =>
    (hcomp c.out).symm
  have hbij : Bijective fun c : Q.Component => comp c.out := by
    constructor
    · intro c d hcd
      simp only at hcd
      have : (strandPerm w).SameCycle c.out d.out :=
        ((hcomp c.out).symm.trans (by rw [hcd])).trans (hcomp d.out)
      rw [← Quotient.out_eq c, ← Quotient.out_eq d]
      exact Quotient.sound this
    · intro i
      refine ⟨Quotient.mk _ (f i), ?_⟩
      have h1 : (strandPerm w).SameCycle (Quotient.mk (Equiv.Perm.SameCycle.setoid Q.perm)
          (f i)).out (f i) :=
        Quotient.exact (s := Equiv.Perm.SameCycle.setoid Q.perm) (Quotient.out_eq _)
      exact (h.1 _).unique (hcomp _) h1.symm
  have key := (Q.isIsotopicMatching_toLink (L := L₀.toPeriodOne)
    (Equiv.ofBijective _ hbij) (fun c => f (comp c.out)) hsame fun c t => ?_).comp
    (Quotient.mk _)
  · have heq : (Equiv.ofBijective _ hbij) ∘ Quotient.mk (Equiv.Perm.SameCycle.setoid Q.perm) =
        comp := funext fun k => (h.1 k).unique
      ((hcomp _).trans (Quotient.exact (s := Equiv.Perm.SameCycle.setoid Q.perm)
        (Quotient.out_eq (Quotient.mk _ k)))) (hcomp k)
    exact (congrArg (fun g => L₀.toPeriodOne.IsIsotopicMatching Q.toLink g Q.componentOf) heq).mp
        key
  · show L₀ (comp c.out) (2 * π * t) = _
    have hturn : Q.turnCount c = Function.minimalPeriod (strandPerm w) (f (comp c.out)) :=
      minimalPeriod_eq_of_sameCycle (ρ := strandPerm w) (hcomp c.out).symm
    rw [h.2, hturn]
    set d : ℝ := (Function.minimalPeriod (strandPerm w) (f (comp c.out)) : ℝ)
    have hθ : d * (2 * π * t) / (2 * π) = d * t := by field_simp
    have hr : (w.length : ℝ) * Int.fract (d * t) = Int.fract (d * t) * L ∨ w = [] := by
      rcases List.eq_nil_or_concat' w with rfl | ⟨v, a, rfl⟩
      · exact Or.inr rfl
      · left
        rw [mul_comm]
        congr 1
        exact (max_eq_left (by simp)).symm
    have hs : ∀ k, strand w k ((w.length : ℝ) * Int.fract (d * t)) =
        strand w k (Int.fract (d * t) * L) := fun k => by
      rcases hr with hr | rfl
      · rw [hr]
      · rfl
    have hpos : ∀ k : Fin n, 0 < (n : ℝ) - (strand w k (Int.fract (d * t) * L)).re := fun k => by
      have := (strand_re_mem w k (Int.fract (d * t) * L)).2
      linarith
    simp only [Q, H, radialShift, hP, Canon.StrandSystem.Track.close,
      Canon.StrandSystem.repeatPoint, turningTrack, blendPoint, strandPos, pagePos, hθ, hs,
      Real.smoothTransition.one, sub_self, zero_mul, zero_add, one_mul, neg_neg,
      Canon.StrandSystem.sweep, cyl]
    have e : ∀ x : ℝ, (n : ℝ) + 1 - (x + 1) = (n : ℝ) - x := fun x => by ring
    rw [e, Real.exp_log (hpos _), show 2 * π * (d * t) = d * (2 * π * t) by ring]

/-- A closed braid of a word is isotopic to the link of the closed-up word. -/
theorem IsClosedBraid.isIsotopic_closedLink {w : List (Fin (n - 1) × Bool)} {m : ℕ}
    {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraid w L₀) : L₀.toPeriodOne.IsIsotopic (Canon.BraidWord.closedLink w) := by
  obtain ⟨f, hf⟩ := h
  exact (hf.isIsotopicMatching_closedLink (fun k => (hf.1 k).exists.choose)
    fun k => (hf.1 k).exists.choose_spec).isIsotopic

/-- A closure of the braid of a word is isotopic to the link of the closed-up word. -/
theorem IsClosure.isIsotopic_closedLink {w : List (Fin (n - 1) × Bool)} {m : ℕ}
    {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L₀) :
    L₀.toPeriodOne.IsIsotopic (Canon.BraidWord.closedLink w) := by
  obtain ⟨v, L₁, hv, hL₁, hiso⟩ := h
  exact ((Knot.Link.isIsotopic_toPeriodOne hiso).symm.trans hL₁.isIsotopic_closedLink).trans
    (Canon.BraidWord.isIsotopic_closedLink_of_ofWord_eq (ofWord_eq_ofWord_of_mk_eq hv))

/-- **A closure of the braid of a word is represented by the closure diagram of the word.** -/
theorem IsClosure.closureDiagram_represents {w : List (Fin (n - 1) × Bool)} {m : ℕ}
    {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L₀) :
    (Canon.BraidWord.closureDiagram w).Represents L₀.toPeriodOne :=
  ⟨_, h.isIsotopic_closedLink, Canon.BraidWord.isProjectionOf_closedLink w⟩

end Braid

end
