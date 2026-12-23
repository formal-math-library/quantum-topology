/-
The word of a planar diagram without coupons and with at most one turn.
-/
import Canon.Lemmas.RibbonGraph.Eval.Drawing.PlanarTangle

/-!
# Planar diagrams with at most one turn

A diagram without coupons in the plane of the centres whose ribbons are horizontal at one point at
most, a nondegenerate one, reads as the empty word or as one cup or cap between vertical strands.

## Main results

* `RibbonGraphB.Diagram.InCentrePlane.exists_isMorseWord`: its word.
-/

open CategoryTheory MonoidalCategory Set Autonomous Autonomous.WordCat
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}

/-- The run ribbons are horizontal at one point at most, and there the height is nondegenerate. -/
def HasAtMostOneTurn (D : Diagram A B) : Prop :=
  ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (D.course r) t).2.2 = 0 → t ∈ Ioo (0 : ℝ) 1 ∧
    iteratedDeriv 2 (fun τ => (D.course r τ).2.2) t ≠ 0 ∧
    ∀ r', ∀ t' ∈ Icc (0 : ℝ) 1, (deriv (D.course r') t').2.2 = 0 → r' = r ∧ t' = t

/-- An inner point of a run ribbon lies in the open box. -/
theorem course_mem_Ioo (D : Diagram A B) (r : Fin D.graph.ribbons) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    (D.course r t).1 ∈ Ioo (0 : ℝ) 1 ∧ (D.course r t).2.2 ∈ Ioo (0 : ℝ) 1 := by
  have hs := dirParam_mem_Ioo (d := !D.graph.dir r) ht
  have hm := D.strand_mem_openCube r _ (Ioo_subset_Icc_self hs) fun e _ he => by
    cases e <;> simp [level, he] at hs
  exact ⟨hm.1.2, hm.2⟩

namespace InCentrePlane

variable (h0 : D.graph.coupons = 0) (hA : A.IsCentred) (hB : B.IsCentred)
  (hann : ∀ r, D.graph.annular r = false)

include hann in
/-- **The word of a diagram with at most one turn.** -/
theorem exists_isMorseWord (hD : D.InCentrePlane) (hone : D.HasAtMostOneTurn) :
    ∃ W, (D.tangle h0 hA hB).toTangleB.IsMorseWord W ∧
      (W = [] ∨ ∃ (l : List Bool) (s : Bool) (r : List Bool),
        W = [(⟨l, .cup s, r⟩ : Slab TangleB.RibbonCat.sig)] ∨
          W = [(⟨l, .cap s, r⟩ : Slab TangleB.RibbonCat.sig)]) := by
  classical
  have hc := isEmpty_circles hann (D := D)
  have halone : ∀ j ∈ (D.tangle h0 hA hB).toTangleB.jets,
      ∀ j' ∈ (D.tangle h0 hA hB).toTangleB.jets, TangleB.proj j'.1 = TangleB.proj j.1 →
        j'.1 = j.1 := fun j hj j' hj' hp => TangleB.eq_of_proj_eq_of_depth_eq hp
      ((hD.jets_snd_fst h0 hA hB hann hj').trans (hD.jets_snd_fst h0 hA hB hann hj).symm)
  by_cases hflat : ∀ j ∈ (D.tangle h0 hA hB).toTangleB.jets, j.2.2.2 ≠ 0
  · exact ⟨[], TangleB.isMorseWord_nil_of_alone _ fun j hj => ⟨hflat j hj, halone j hj⟩,
      Or.inl rfl⟩
  push Not at hflat
  obtain ⟨j₀, hj₀, hj₀0⟩ := hflat
  obtain ⟨i, t₀, ht₀, rfl⟩ | ⟨k, -⟩ := hj₀
  swap
  · exact hc.elim k
  obtain ⟨hin, hnd, huniq⟩ := hone _ t₀ ht₀ hj₀0
  have hreg : ∀ j ∈ (D.tangle h0 hA hB).toTangleB.jets,
      j.1 ≠ D.course (D.graph.arcEquiv i).1 t₀ → j.2.2.2 ≠ 0 := by
    intro j hj hne h
    obtain ⟨i', t, ht, rfl⟩ | ⟨k, -⟩ := hj
    · obtain ⟨e1, rfl⟩ := huniq _ t ht h
      exact hne (congrArg (D.course · t) e1)
    · exact hc.elim k
  obtain ⟨p, hp⟩ : ∃ p, p = D.course (D.graph.arcEquiv i).1 t₀ := ⟨_, rfl⟩
  obtain ⟨hx, hz⟩ := D.course_mem_Ioo (D.graph.arcEquiv i).1 hin
  rw [← hp] at hreg hx hz
  have hfin : {j | j ∈ (D.tangle h0 hA hB).toTangleB.jets ∧ j.1.2.2 = p.2.2}.Finite := by
    refine TangleB.finite_jets_height_eq_of_nondegenerate _ fun κ t ht _ h => ?_
    rcases κ with i' | k
    · obtain ⟨-, h2, -⟩ := hone _ t ht h
      exact h2
    · exact hc.elim k
  have hside : ∀ x₀ x₁ : ℝ, (x₁ ≤ p.1 ∨ p.1 ≤ x₀) →
      ∃ l, (D.tangle h0 hA hB).toTangleB.IsStrandWord x₀ x₁ p.2.2 l := fun x₀ x₁ hx' =>
    TangleB.exists_isStrandWord_of_alone _ hfin fun j hj => ⟨hreg j hj.1 fun e => by
      rcases hx' with h | h
      · exact absurd (e ▸ hj.2.2.2) (not_lt.2 h)
      · exact absurd (e ▸ hj.2.2.1) (not_lt.2 h), halone j hj.1⟩
  obtain ⟨l, hl⟩ := hside 0 p.1 (Or.inl le_rfl)
  obtain ⟨r, hr⟩ := hside p.1 1 (Or.inr le_rfl)
  have hx0 : (deriv (D.course (D.graph.arcEquiv i).1) t₀).1 ≠ 0 :=
    (hD.deriv_course_ne_zero' _ ht₀).resolve_right (not_not.2 hj₀0)
  obtain ⟨top, htop⟩ : ∃ top, top = decide
      (iteratedDeriv 2 (fun τ => (D.course (D.graph.arcEquiv i).1 τ).2.2) t₀ < 0) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = decide (0 < (deriv (D.course (D.graph.arcEquiv i).1) t₀).1) := ⟨_, rfl⟩
  have hturn : (D.tangle h0 hA hB).toTangleB.IsTurn (p.1, p.2.2) top s := by
    refine ⟨Sum.inl i, t₀, ht₀, ?_, hj₀0, ?_, hx0, ?_, fun j hj hpj => ?_⟩
    · rw [hp]
      rfl
    · subst htop
      rcases lt_or_gt_of_ne hnd with h | h
      · rw [if_pos (decide_eq_true h)]
        exact h
      · rw [if_neg (by simp [h.le])]
        exact h
    · subst hs
      simp [TangleB.comp]
      rfl
    · refine halone _ (Or.inl ⟨i, t₀, ht₀, rfl⟩) j hj (hpj.trans ?_)
      rw [hp]
      rfl
  have hlayer : ∀ g, (D.tangle h0 hA hB).toTangleB.IsNode (p.1, p.2.2) g →
      (D.tangle h0 hA hB).toTangleB.IsMorseWord [⟨l, g, r⟩] := fun g hg =>
    ⟨[p.2.2], [[⟨l, g, r⟩]], List.pairwise_singleton _ _, fun z hz' => by
        rw [List.mem_singleton.1 hz']
        exact hz,
      List.Forall₂.cons (Or.inl ⟨fun _ hm => absurd hm List.not_mem_nil, ⟨l, g, r⟩,
        ⟨TangleB.isClearLevel_zero_width _ _, p.1, hx.1, hx.2, hg, hl, hr⟩, rfl⟩)
        List.Forall₂.nil,
      rfl, fun z _ hz' => ⟨TangleB.exists_isLevelWord_of_alone _ fun j hj hjz =>
        ⟨hreg j hj fun e => hz' (List.mem_singleton.2 (hjz.symm.trans (by rw [e]))), halone j hj⟩,
          fun _ hm => absurd hm List.not_mem_nil⟩⟩
  cases top
  · exact ⟨_, hlayer (.cup s) hturn, Or.inr ⟨l, s, r, Or.inl rfl⟩⟩
  · exact ⟨_, hlayer (.cap s) hturn, Or.inr ⟨l, s, r, Or.inr rfl⟩⟩

end InCentrePlane

end RibbonGraphB.Diagram

end
