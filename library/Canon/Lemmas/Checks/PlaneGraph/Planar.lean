/-
Graphs drawn in the plane are planar.
-/
import Canon.Graph.Planar
import Canon.Lemmas.Checks.PlaneGraph.Euler
import Canon.Lemmas.Checks.PlaneGraph.Trim
import Canon.Lemmas.Checks.PlaneMap.Drawing

/-!
# Graphs drawn in the plane are planar

A finite multigraph drawn in the plane by arbitrary curves, without crossings, is planar in the
combinatorial sense: the order in which the ends of the edges leave the vertices is a rotation
system that satisfies Euler's formula.

## Main results

* `Checks.PlaneMap.IsDrawing.isPlanar`

This file contains lemmas and auxiliary definitions only.
-/

open Set Graph Jordan Checks.PlaneGraph

namespace Checks.PlaneMap

/-- The parameter on an edge of a point on one of its halves, which begin at the two ends. -/
noncomputable def halfParam (b : Bool) (t : ℝ) : ℝ := if b then 1 - t / 2 else t / 2

/-- Off its vertex a half consists of inner points of its edge. -/
theorem halfParam_mem {b : Bool} {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    halfParam b t ∈ Ioo (0 : ℝ) 1 := by
  unfold halfParam
  split_ifs <;> constructor <;> linarith [ht.1, ht.2]

/-- The parameter on the edge depends continuously on the one on the half. -/
theorem continuous_halfParam (b : Bool) : Continuous (halfParam b) := by
  unfold halfParam
  cases b <;> simp only [if_true, if_false, Bool.false_eq_true] <;> fun_prop

/-- **Graphs drawn in the plane are planar.** -/
theorem IsDrawing.isPlanar {α β : Type*} {G : Graph α β} {p : α → ℂ} {γ : β → ℝ → ℂ}
    (hV : V(G).Finite) (hE : E(G).Finite) (h : IsDrawing G p γ) : G.IsPlanar := by
  classical
  have : Fintype E(G) := hE.fintype
  choose x y hxy hx hy using fun e : E(G) => h.exists_isLink e e.2
  let b : E(G) × Bool → α := fun d => if d.2 then y d.1 else x d.1
  have hb : ∀ d, b d ∈ V(G) := by
    rintro ⟨e, _ | _⟩
    · exact (hxy e).left_mem
    · exact (hxy e).right_mem
  -- the two halves of an edge, each run through from its vertex
  let η : E(G) × Bool → ℝ → ℂ := fun d t => γ d.1 (halfParam d.2 t)
  have h0 : ∀ d, η d 0 = p (b d) := by
    rintro ⟨e, _ | _⟩
    · simp [η, b, halfParam, hx]
    · simp [η, b, halfParam, hy]
  have hcont : ∀ d, ContinuousOn (η d) (Icc 0 1) := by
    rintro ⟨e, c⟩
    refine (h.continuousOn e e.2).comp (continuous_halfParam c).continuousOn fun t ht => ?_
    unfold halfParam
    cases c <;> constructor <;> simp <;> linarith [ht.1, ht.2]
  have heq : ∀ d d', ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, η d s = η d' t →
      s = 0 ∧ t = 0 ∨ s = t ∧ (d' = d ∨ d' = G.dartFlip d ∧ s = 1) := by
    intro d d' s hs t ht hst
    rcases hs.1.eq_or_lt with rfl | hs0
    · rcases ht.1.eq_or_lt with rfl | ht0
      · exact Or.inl ⟨rfl, rfl⟩
      · rw [h0] at hst
        exact absurd hst.symm (h.vertex_ne _ d'.1.2 _ (halfParam_mem ⟨ht0, ht.2⟩) _ (hb d))
    · rcases ht.1.eq_or_lt with rfl | ht0
      · rw [h0] at hst
        exact absurd hst (h.vertex_ne _ d.1.2 _ (halfParam_mem ⟨hs0, hs.2⟩) _ (hb d'))
      · obtain ⟨h1, h2⟩ := h.eq_of_eq _ d.1.2 _ d'.1.2 _ (halfParam_mem ⟨hs0, hs.2⟩) _
          (halfParam_mem ⟨ht0, ht.2⟩) hst
        obtain ⟨e, c⟩ := d
        obtain ⟨e', c'⟩ := d'
        obtain rfl : e = e' := Subtype.ext h1
        right
        cases c <;> cases c' <;> simp [halfParam, dartFlip] at h2 ⊢
        · exact h2
        · constructor <;> linarith [hs.2, ht.2]
        · constructor <;> linarith [hs.2, ht.2]
        · exact h2
  have hflip : ∀ d, G.dartFlip (G.dartFlip d) = d := by
    rintro ⟨e, _ | _⟩ <;> rfl
  have hflip' : ∀ d, G.dartFlip d ≠ d := by
    rintro ⟨e, _ | _⟩ <;> simp [dartFlip]
  have hH : ∀ d, IsArc (η d '' Icc 0 1) (p (b d)) (η d 1) := fun d =>
    ⟨η d, hcont d, fun s hs t ht hst => by
      rcases heq d d s hs t ht hst with ⟨rfl, rfl⟩ | ⟨h1, -⟩
      · rfl
      · exact h1, rfl, h0 d, rfl⟩
  obtain ⟨A, hA⟩ := exists_straightStarts (α := G.dartFlip) hH (fun d => by
      obtain ⟨e, _ | _⟩ := d <;> norm_num [η, halfParam, dartFlip]) (by
      rintro d d' hne _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
      rcases heq d d' s hs t ht hst.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl | ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨h0 d, hst.symm.trans (h0 d')⟩
      · exact absurd rfl hne
      · exact Or.inr ⟨rfl, rfl⟩)
  obtain ⟨σ, h1, h2, h3⟩ := A.exists_rotation hflip hflip'
  simp only [hA] at h1 h2
  refine ⟨hV, hE, b, σ, ⟨hxy, fun d => h.injOn (hb _) (hb _) (h1 d),
    fun d d' hdd => h2 d d' (by rw [hdd])⟩, ?_⟩
  have h4 := CombinatorialMapB.card_eq_two_mul_numOrbits hflip hflip'
  rw [Fintype.card_prod, Fintype.card_bool, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq] at h4
  have h5 : CombinatorialMapB.numOrbits ({G.dartFlip} : Set (Equiv.Perm (E(G) × Bool))) =
      E(G).ncard := by omega
  rw [h5] at h3
  exact h3

end Checks.PlaneMap
