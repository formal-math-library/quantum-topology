/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Basic
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.ScreenCurve
import Canon.Lemmas.RibbonGraph.Assembly
import Canon.Lemmas.RibbonGraph.EvalLaws.Relabel

/-!
# The pieces of a picture on the ribbons of its diagram

The pieces of a picture are affine stretches of the ribbons of its diagram and cover them.  So is
it for a diagram assembled from the pieces without closed ribbons, and it stays so when ribbons are
run the other way.  Then what is known of the pieces is known of the ribbons.

## Main definitions

* `RibbonGraphB.Diagram.ShowsPieces`: pieces as stretches of the ribbons.
* `RibbonGraphB.Diagram.ShowsPieces.relabel`: for a relabelled diagram.
* `RibbonGraphB.Diagram.ShowsPieces.follows`: the ribbon follows a piece on the screen.

## Main results

* `RibbonGraphB.Diagram.ShowsPieces.deriv_eq`: the velocity of a piece.
* `RibbonGraphB.Assembly.exists_showsPieces`: for an assembly.
-/

open Set CategoryTheory MonoidalCategory
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- **The pieces of a picture are stretches of the ribbons of a diagram**, run affinely, and every
time of a ribbon is on one. -/
structure ShowsPieces {P : Type*} (D : Diagram A B) (γ : P → ℝ → ℝ × ℝ × ℝ) where
  /-- The ribbon of a piece. -/
  ribbon : P → Fin D.graph.ribbons
  /-- The time of the first point of a piece. -/
  first : P → ℝ
  /-- The rate of a piece on its ribbon. -/
  rate : P → ℝ
  /-- Whether the piece is run forwards. -/
  forward : P → Bool
  rate_pos : ∀ p, 0 < outward (forward p) * rate p
  time_mem : ∀ p, ∀ u ∈ Icc (0 : ℝ) 1, first p + rate p * u ∈ Icc (0 : ℝ) 1
  strand_eq : ∀ p, ∀ u ∈ Icc (0 : ℝ) 1, D.strand (ribbon p) (first p + rate p * u) = γ p u
  covered : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1,
    ∃ p, ∃ u ∈ Icc (0 : ℝ) 1, ribbon p = r ∧ first p + rate p * u = t

namespace ShowsPieces

variable {P : Type*} {D : Diagram A B} {γ : P → ℝ → ℝ × ℝ × ℝ} (Q : D.ShowsPieces γ)

/-- The time of a point of a piece. -/
def time (p : P) (u : ℝ) : ℝ :=
  Q.first p + Q.rate p * u

theorem rate_ne_zero (p : P) : Q.rate p ≠ 0 :=
  right_ne_zero_of_mul (Q.rate_pos p).ne'

/-- **The velocity of a piece** is the rate times that of the ribbon. -/
theorem deriv_eq {p : P} (hγ : Differentiable ℝ (γ p)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    deriv (γ p) u = Q.rate p • deriv (D.strand (Q.ribbon p)) (Q.time p u) := by
  have h : HasDerivAt (fun x => D.strand (Q.ribbon p) (Q.time p x))
      (Q.rate p • deriv (D.strand (Q.ribbon p)) (Q.time p u)) u :=
    ((D.strand_contDiff _).differentiable (by simp) _).hasDerivAt.scomp u
      ((((hasDerivAt_id u).const_mul (Q.rate p)).const_add (Q.first p)).congr_deriv (mul_one _))
  exact (uniqueDiffOn_Icc zero_lt_one u hu).eq_deriv _ (hγ u).hasDerivAt.hasDerivWithinAt
    (h.hasDerivWithinAt.congr (fun y hy => (Q.strand_eq p y hy).symm) (Q.strand_eq p u hu).symm)

theorem hasDerivAt_time (p : P) (u : ℝ) : HasDerivAt (Q.time p) (Q.rate p) u :=
  (((hasDerivAt_id u).const_mul (Q.rate p)).const_add (Q.first p)).congr_deriv (mul_one _)

theorem contDiff_time (p : P) : ContDiff ℝ ∞ (Q.time p) :=
  contDiff_const.add (contDiff_const.mul contDiff_id)

theorem strand_time (p : P) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    D.strand (Q.ribbon p) (Q.time p u) = γ p u :=
  Q.strand_eq p u hu

/-- **The ribbon follows a piece on the screen.** -/
def follows {p : P} (hγ : ContDiff ℝ ∞ (γ p)) :
    D.FollowsCurve (fun u => (γ p u).2) (Icc 0 1) where
  ribbon := Q.ribbon p
  time := Q.time p
  forward := Q.forward p
  scale := (1, 1)
  centre := (0, 0)
  scale_pos := ⟨one_pos, one_pos⟩
  contDiff := Q.contDiff_time p
  contDiff_curve := contDiff_snd.comp (contDiff_snd.comp hγ)
  time_mem := Q.time_mem p
  deriv_time u _ := by
    rw [(Q.hasDerivAt_time p u).deriv]
    exact Q.rate_pos p
  strand_time u hu := by
    simp [time, Q.strand_eq p u hu]

/-- **Pieces stay stretches** when the ribbons are numbered and run in other ways. -/
def relabel {Γ : RibbonGraphB} {col : Γ.Colouring C} (R : D.Relabelling Γ col) :
    (D.relabel R).ShowsPieces γ where
  ribbon p := R.ribbon (Q.ribbon p)
  first p := flipParam (R.flip (Q.ribbon p)) (Q.first p)
  rate p := outward (!R.flip (Q.ribbon p)) * Q.rate p
  forward p := Q.forward p == !R.flip (Q.ribbon p)
  rate_pos p := by
    have h := Q.rate_pos p
    cases R.flip (Q.ribbon p) <;> cases hf : Q.forward p <;> simp [hf, outward] at h ⊢ <;> linarith
  time_mem p u hu := by
    have h := Q.time_mem p u hu
    cases R.flip (Q.ribbon p) <;> simp [flipParam, outward, mem_Icc] at h ⊢ <;>
      constructor <;> linarith [h.1, h.2]
  strand_eq p u hu := by
    rw [relabel_strand_ribbon, ← Q.strand_eq p u hu]
    cases R.flip (Q.ribbon p) <;> simp [flipParam, outward]; ring_nf
  covered r t ht := by
    obtain ⟨r, rfl⟩ := R.ribbon.surjective r
    obtain ⟨p, u, hu, rfl, e⟩ := Q.covered r (flipParam (R.flip r) t) (flipParam_mem_Icc ht)
    refine ⟨p, u, hu, rfl, ?_⟩
    cases h : R.flip (Q.ribbon p) <;> simp [h, flipParam, outward] at e ⊢ <;> linarith

end ShowsPieces

end RibbonGraphB.Diagram

namespace RibbonGraphB.Assembly

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A D : Boundary C} {P K : Type} [Finite P] [Finite K] (T : Assembly A D P K)

/-- **An assembly without closed ribbons shows its pieces**, each run forwards exactly when it is
directed as its ribbon. -/
theorem exists_showsPieces (h : ∀ r, T.graph.annular r = false) :
    ∃ Q : T.diagram.ShowsPieces T.curve,
      ∀ p, T.diagram.graph.dir (Q.ribbon p) = (T.dir p == Q.forward p) ∧
        T.diagram.colouring.ribbon (Q.ribbon p) = T.col p := by
  have key : ∀ p : P, ∃ (r : Fin (Nat.card T.M.Chain)) (a k : ℝ) (fwd : Bool),
      0 < outward fwd * k ∧ T.graph.dir r = (T.dir p == fwd) ∧ T.ribbonCol r = T.col p ∧
        ∀ u ∈ Icc (0 : ℝ) 1, a + k * u ∈ Icc (0 : ℝ) 1 ∧ T.strand r (a + k * u) = T.curve p u := by
    intro p
    obtain ⟨R, j, hj, rfl⟩ := T.M.exists_piece_fst p
    obtain ⟨r, rfl⟩ : ∃ r, T.chain r = R := ⟨T.idx R, T.chain_idx R⟩
    set L : ℝ := (T.M.len (T.chain r) : ℝ)
    have hL : 0 < L := Nat.cast_pos.2 (T.M.len_pos _)
    set x := T.M.piece (T.chain r) j with hx
    refine ⟨r, (j + if x.2 then 1 else 0) / L, (if x.2 then -1 else 1) / L, !x.2, ?_, ?_,
      (T.col_piece _ j).symm, fun u hu => ?_⟩
    · cases x.2 <;> simp [outward, hL, neg_div]
    · show T.fwd (T.M.start (T.chain r)) = _
      rw [← T.fwd_piece _ hj, ← hx, fwd]
    have hu' : (if x.2 then 1 - u else u) ∈ Icc (0 : ℝ) 1 := ite_sub_mem_Icc _ hu
    have hs : (j + if x.2 then 1 else 0) / L + (if x.2 then -1 else 1) / L * u =
        (j + if x.2 then 1 - u else u) / L := by
      cases x.2 <;> simp <;> ring
    have hback : (if x.2 then 1 - (if x.2 then 1 - u else u) else
        (if x.2 then 1 - u else u)) = u := by
      cases x.2 <;> simp
    rw [hs]
    refine ⟨⟨div_nonneg (add_nonneg (Nat.cast_nonneg j) hu'.1) hL.le, (div_le_one hL).2 ?_⟩, ?_⟩
    · have : ((j + 1 : ℕ) : ℝ) ≤ L := Nat.cast_le.2 hj
      push_cast at this
      linarith [hu'.2]
    · rw [T.strand_apply r hj hu', hback]
  choose r a k fwd hk hdir hcol hu using key
  refine ⟨{
    ribbon := r
    first := a
    rate := k
    forward := fwd
    rate_pos := hk
    time_mem := fun p u hu' => (hu p u hu').1
    strand_eq := fun p u hu' => (hu p u hu').2
    covered := fun r' t ht => ?_ }, fun p => ⟨hdir p, hcol p⟩⟩
  obtain ⟨j, hj, u, hu', rfl, hst, -, -⟩ := T.exists_local r' ht
  have hv := ite_sub_mem_Icc (T.M.piece (T.chain r') j).2 hu'
  obtain ⟨hm, e⟩ := hu (T.M.piece (T.chain r') j).1 _ hv
  obtain ⟨hr, hs⟩ := T.strand_inj _ _ hm ht (e.trans hst.symm)
  rcases hs with hs | ⟨ha, -⟩
  · exact ⟨_, _, hv, hr, hs⟩
  · rw [h] at ha
    exact absurd ha Bool.false_ne_true

end RibbonGraphB.Assembly

end
