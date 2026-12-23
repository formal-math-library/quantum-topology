import Canon.FockGoncharov.Flip
import Canon.FockGoncharov.RibbonGraph.Sanity

/-!
# Tests for flips of trivalent ribbon graphs

The vertices of a flipped graph are computed in general and on the examples of the tests for
trivalent ribbon graphs. A flip is undone, up to the names of the two ends of the edge, by a
second flip; it keeps the graph connected; it does not change the surface: the holes of the
flipped graph correspond to the holes of the graph, the hole on the left of an oriented edge
other than the flipped one being the same before and after, so that the number of holes and
the genus are kept; the flip is the only other way to expand the contracted edge and prefers
neither end of it; flips at opposite edges commute and satisfy the pentagon relation at two edges
with one common vertex; and the two trivalent graphs on the sphere with three punctures, the
theta graph and the dumbbell graph, are exchanged by flips.
-/

namespace FockGoncharov

namespace FlipSanity

open TrivalentRibbonGraph RibbonGraphSanity

section General

/-- The product of three transpositions used in the flip is the cyclic permutation of four
different things. -/
theorem fourCycle_apply {D : Type*} [DecidableEq D] {p q r s : D} (hpq : p ≠ q) (hpr : p ≠ r)
    (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    (Equiv.swap p q * Equiv.swap q r * Equiv.swap r s) p = q ∧
    (Equiv.swap p q * Equiv.swap q r * Equiv.swap r s) q = r ∧
    (Equiv.swap p q * Equiv.swap q r * Equiv.swap r s) r = s ∧
    (Equiv.swap p q * Equiv.swap q r * Equiv.swap r s) s = p ∧
    ∀ x, x ≠ p → x ≠ q → x ≠ r → x ≠ s →
      (Equiv.swap p q * Equiv.swap q r * Equiv.swap r s) x = x := by
  have hqp := hpq.symm
  have hrp := hpr.symm
  have hsp := hps.symm
  have hrq := hqr.symm
  have hsq := hqs.symm
  have hsr := hrs.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Equiv.swap_apply_def, *]
  · simp [Equiv.swap_apply_def, *]
  · simp [Equiv.swap_apply_def, *]
  · simp [*]
  · intro x hxp hxq hxr hxs
    simp [Equiv.swap_apply_def, *]

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E)

/-- A loop cannot be flipped: the flip at a loop is the graph itself. -/
theorem flip_of_isLoop (h : Γ.IsLoop k) : Γ.flip k = Γ :=
  if_pos h

omit [DecidableEq E] in
/-- The six edge ends at the two vertices of an edge that is not a loop are pairwise
different. -/
theorem ends_ne (h : ¬ Γ.IsLoop k) :
    (Γ.rot (k, false) ≠ Γ.rot (Γ.rot (k, false)) ∧ Γ.rot (k, false) ≠ Γ.rot (k, true) ∧
      Γ.rot (k, false) ≠ Γ.rot (Γ.rot (k, true)) ∧
      Γ.rot (Γ.rot (k, false)) ≠ Γ.rot (k, true) ∧
      Γ.rot (Γ.rot (k, false)) ≠ Γ.rot (Γ.rot (k, true)) ∧
      Γ.rot (k, true) ≠ Γ.rot (Γ.rot (k, true))) ∧
    ((k, false) ≠ Γ.rot (k, false) ∧ (k, false) ≠ Γ.rot (Γ.rot (k, false)) ∧
      (k, false) ≠ Γ.rot (k, true) ∧ (k, false) ≠ Γ.rot (Γ.rot (k, true))) ∧
    ((k, true) ≠ Γ.rot (k, false) ∧ (k, true) ≠ Γ.rot (Γ.rot (k, false)) ∧
      (k, true) ≠ Γ.rot (k, true) ∧ (k, true) ≠ Γ.rot (Γ.rot (k, true))) := by
  have hab : ((k, false) : E × Bool) ≠ (k, true) := by simp
  have h1 : Γ.rot (k, false) ≠ (k, true) := fun e => h (Or.inl e)
  have h2 : Γ.rot (k, true) ≠ (k, false) := fun e => h (Or.inr e)
  have h3 : Γ.rot (Γ.rot (k, false)) ≠ (k, true) := fun e => h2 (by rw [← e, Γ.rot_rot_rot])
  have h4 : Γ.rot (Γ.rot (k, true)) ≠ (k, false) := fun e => h1 (by rw [← e, Γ.rot_rot_rot])
  refine ⟨⟨(Γ.rot_ne _).symm, fun e => hab (Γ.rot.injective e),
    fun e => h2 (Γ.rot.injective e).symm,
    fun e => h1 (Γ.rot.injective e), fun e => hab (Γ.rot.injective (Γ.rot.injective e)),
    (Γ.rot_ne _).symm⟩, ⟨(Γ.rot_ne _).symm, (rot_rot_ne Γ _).symm, h2.symm, h4.symm⟩,
    ⟨h1.symm, h3.symm, (Γ.rot_ne _).symm, (rot_rot_ne Γ _).symm⟩⟩

/-- The vertices of the flipped graph. Let the ends at the two vertices of an edge `k` that is
not a loop be `(k, false), p, q` and `(k, true), r, s` counterclockwise. Then the flipped graph
has the vertices `(k, false), q, r` and `(k, true), s, p`. -/
theorem flip_rot (h : ¬ Γ.IsLoop k) :
    (Γ.flip k).rot (k, false) = Γ.rot (Γ.rot (k, false)) ∧
    (Γ.flip k).rot (Γ.rot (Γ.rot (k, false))) = Γ.rot (k, true) ∧
    (Γ.flip k).rot (Γ.rot (k, true)) = (k, false) ∧
    (Γ.flip k).rot (k, true) = Γ.rot (Γ.rot (k, true)) ∧
    (Γ.flip k).rot (Γ.rot (Γ.rot (k, true))) = Γ.rot (k, false) ∧
    (Γ.flip k).rot (Γ.rot (k, false)) = (k, true) := by
  obtain ⟨⟨hpq, hpr, hps, hqr, hqs, hrs⟩, ⟨hap, haq, har, has⟩, ⟨hbp, hbq, hbr, hbs⟩⟩ :=
    ends_ne Γ k h
  have hflip : Γ.flip k = Γ.conj (Equiv.swap (Γ.rot (k, false)) (Γ.rot (Γ.rot (k, false))) *
      Equiv.swap (Γ.rot (Γ.rot (k, false))) (Γ.rot (k, true)) *
      Equiv.swap (Γ.rot (k, true)) (Γ.rot (Γ.rot (k, true)))) := if_neg h
  rw [hflip]
  obtain ⟨gp, gq, gr, gs, gx⟩ := fourCycle_apply hpq hpr hps hqr hqs hrs
  have ga := gx _ hap haq har has
  have gb := gx _ hbp hbq hbr hbs
  generalize Equiv.swap (Γ.rot (k, false)) (Γ.rot (Γ.rot (k, false))) *
      Equiv.swap (Γ.rot (Γ.rot (k, false))) (Γ.rot (k, true)) *
      Equiv.swap (Γ.rot (k, true)) (Γ.rot (Γ.rot (k, true))) = g at gp gq gr gs ga gb ⊢
  have hconj : ∀ x : E × Bool, (Γ.conj g).rot (g x) = g (Γ.rot x) := by
    intro x
    simp [TrivalentRibbonGraph.conj]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hconj (k, false)
    rwa [ga, gp] at h
  · have h := hconj (Γ.rot (k, false))
    rwa [gp, gq] at h
  · have h := hconj (Γ.rot (Γ.rot (k, false)))
    rwa [gq, Γ.rot_rot_rot, ga] at h
  · have h := hconj (k, true)
    rwa [gb, gr] at h
  · have h := hconj (Γ.rot (k, true))
    rwa [gr, gs] at h
  · have h := hconj (Γ.rot (Γ.rot (k, true)))
    rwa [gs, Γ.rot_rot_rot, gb] at h

/-- All the other vertices of the flipped graph are those of the given graph. -/
theorem flip_rot_of_ne (d : E × Bool) (hda : d ≠ (k, false)) (hdb : d ≠ (k, true))
    (hdp : d ≠ Γ.rot (k, false)) (hdq : d ≠ Γ.rot (Γ.rot (k, false)))
    (hdr : d ≠ Γ.rot (k, true)) (hds : d ≠ Γ.rot (Γ.rot (k, true))) :
    (Γ.flip k).rot d = Γ.rot d := by
  by_cases h : Γ.IsLoop k
  · rw [flip_of_isLoop Γ k h]
  obtain ⟨⟨hpq, hpr, hps, hqr, hqs, hrs⟩, -, -⟩ := ends_ne Γ k h
  have hflip : Γ.flip k = Γ.conj (Equiv.swap (Γ.rot (k, false)) (Γ.rot (Γ.rot (k, false))) *
      Equiv.swap (Γ.rot (Γ.rot (k, false))) (Γ.rot (k, true)) *
      Equiv.swap (Γ.rot (k, true)) (Γ.rot (Γ.rot (k, true)))) := if_neg h
  rw [hflip]
  obtain ⟨-, -, -, -, gx⟩ := fourCycle_apply hpq hpr hps hqr hqs hrs
  have gd := gx d hdp hdq hdr hds
  have grd := gx (Γ.rot d) (fun e => hda (Γ.rot.injective e)) (fun e => hdp (Γ.rot.injective e))
    (fun e => hdb (Γ.rot.injective e)) (fun e => hdr (Γ.rot.injective e))
  generalize Equiv.swap (Γ.rot (k, false)) (Γ.rot (Γ.rot (k, false))) *
      Equiv.swap (Γ.rot (Γ.rot (k, false))) (Γ.rot (k, true)) *
      Equiv.swap (Γ.rot (k, true)) (Γ.rot (Γ.rot (k, true))) = g at gd grd ⊢
  have hconj : (Γ.conj g).rot (g d) = g (Γ.rot d) := by
    simp [TrivalentRibbonGraph.conj]
  rwa [gd, grd] at hconj

omit [DecidableEq E] in
/-- Two trivalent ribbon graphs with the same rotation are equal. -/
theorem eq_of_rot_eq {Γ Γ' : TrivalentRibbonGraph E} (h : Γ.rot = Γ'.rot) : Γ = Γ' := by
  cases Γ
  cases Γ'
  cases h
  rfl

/-- The edge that was flipped is not a loop of the flipped graph. -/
theorem not_isLoop_flip (h : ¬ Γ.IsLoop k) : ¬ (Γ.flip k).IsLoop k := by
  obtain ⟨-, ⟨-, -, -, has⟩, ⟨-, hbq, -, -⟩⟩ := ends_ne Γ k h
  obtain ⟨h1, -, -, h4, -, -⟩ := flip_rot Γ k h
  rintro (h' | h')
  · rw [h1] at h'
    exact hbq h'.symm
  · rw [h4] at h'
    exact has h'.symm

/-- Flipping twice at an edge that is not a loop gives back the graph, with the two ends of the
edge exchanged. -/
theorem flip_flip (h : ¬ Γ.IsLoop k) :
    (Γ.flip k).flip k = Γ.conj (Equiv.swap (k, false) (k, true)) := by
  obtain ⟨⟨hpq, hpr, hps, hqr, hqs, hrs⟩, ⟨hap, haq, har, has⟩, ⟨hbp, hbq, hbr, hbs⟩⟩ :=
    ends_ne Γ k h
  have hab : ((k, false) : E × Bool) ≠ (k, true) := by simp
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := flip_rot Γ k h
  have h' := not_isLoop_flip Γ k h
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := flip_rot (Γ.flip k) k h'
  simp only [f1, f2, f4, f5] at e1 e2 e3 e4 e5 e6
  have hconj : ∀ d, (Γ.conj (Equiv.swap (k, false) (k, true))).rot d =
      Equiv.swap (k, false) (k, true) (Γ.rot (Equiv.swap (k, false) (k, true) d)) := by
    intro d
    simp [TrivalentRibbonGraph.conj]
  refine eq_of_rot_eq (Equiv.ext fun d => ?_)
  rw [hconj]
  by_cases hda : d = (k, false)
  · rw [hda, e1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne har.symm hbr.symm]
  by_cases hdb : d = (k, true)
  · rw [hdb, e4, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hap.symm hbp.symm]
  by_cases hdp : d = Γ.rot (k, false)
  · rw [hdp, e5, Equiv.swap_apply_of_ne_of_ne hap.symm hbp.symm,
      Equiv.swap_apply_of_ne_of_ne haq.symm hbq.symm]
  by_cases hdq : d = Γ.rot (Γ.rot (k, false))
  · rw [hdq, e6, Equiv.swap_apply_of_ne_of_ne haq.symm hbq.symm, Γ.rot_rot_rot,
      Equiv.swap_apply_left]
  by_cases hdr : d = Γ.rot (k, true)
  · rw [hdr, e2, Equiv.swap_apply_of_ne_of_ne har.symm hbr.symm,
      Equiv.swap_apply_of_ne_of_ne has.symm hbs.symm]
  by_cases hds : d = Γ.rot (Γ.rot (k, true))
  · rw [hds, e3, Equiv.swap_apply_of_ne_of_ne has.symm hbs.symm, Γ.rot_rot_rot,
      Equiv.swap_apply_right]
  have hd' : (Γ.flip k).rot d = Γ.rot d := flip_rot_of_ne Γ k d hda hdb hdp hdq hdr hds
  have hd'' : ((Γ.flip k).flip k).rot d = (Γ.flip k).rot d := by
    refine flip_rot_of_ne (Γ.flip k) k d hda hdb ?_ ?_ ?_ ?_
    · rw [f1]; exact hdq
    · rw [f1, f2]; exact hdr
    · rw [f4]; exact hds
    · rw [f4, f5]; exact hdp
  rw [hd'', hd', Equiv.swap_apply_of_ne_of_ne hda hdb, Equiv.swap_apply_of_ne_of_ne]
  · exact fun e => hdq (by rw [← e, Γ.rot_rot_rot])
  · exact fun e => hds (by rw [← e, Γ.rot_rot_rot])

/-- The flip has no preferred end of the edge: renaming the two ends of `k` before the flip has
the same effect as renaming them after it. -/
theorem flip_conj_swap (h : ¬ Γ.IsLoop k) :
    (Γ.conj (Equiv.swap (k, false) (k, true))).flip k =
      (Γ.flip k).conj (Equiv.swap (k, false) (k, true)) := by
  obtain ⟨⟨hpq, hpr, hps, hqr, hqs, hrs⟩, ⟨hap, haq, har, has⟩, ⟨hbp, hbq, hbr, hbs⟩⟩ :=
    ends_ne Γ k h
  set σ : Equiv.Perm (E × Bool) := Equiv.swap (k, false) (k, true) with hσdef
  have hσ : ∀ x, (Γ.conj σ).rot (σ x) = σ (Γ.rot x) := fun x => by
    simp [TrivalentRibbonGraph.conj]
  have hr : (Γ.conj σ).rot (k, false) = Γ.rot (k, true) := by
    have h' := hσ (k, true)
    rwa [hσdef, Equiv.swap_apply_right, ← hσdef, hσdef,
      Equiv.swap_apply_of_ne_of_ne har.symm hbr.symm] at h'
  have hs : (Γ.conj σ).rot (Γ.rot (k, true)) = Γ.rot (Γ.rot (k, true)) := by
    have h' := hσ (Γ.rot (k, true))
    rwa [hσdef, Equiv.swap_apply_of_ne_of_ne har.symm hbr.symm,
      Equiv.swap_apply_of_ne_of_ne has.symm hbs.symm] at h'
  have hp : (Γ.conj σ).rot (k, true) = Γ.rot (k, false) := by
    have h' := hσ (k, false)
    rwa [hσdef, Equiv.swap_apply_left, ← hσdef, hσdef,
      Equiv.swap_apply_of_ne_of_ne hap.symm hbp.symm] at h'
  have hq : (Γ.conj σ).rot (Γ.rot (k, false)) = Γ.rot (Γ.rot (k, false)) := by
    have h' := hσ (Γ.rot (k, false))
    rwa [hσdef, Equiv.swap_apply_of_ne_of_ne hap.symm hbp.symm,
      Equiv.swap_apply_of_ne_of_ne haq.symm hbq.symm] at h'
  have hl : ¬ (Γ.conj σ).IsLoop k := by
    rintro (e | e)
    · rw [hr] at e
      exact hbr e.symm
    · rw [hp] at e
      exact hap e.symm
  obtain ⟨gp, gq, gr, gs, gx⟩ := fourCycle_apply hpq hpr hps hqr hqs hrs
  obtain ⟨g'r, g's, g'p, g'q, g'x⟩ :=
    fourCycle_apply hrs hpr.symm hqr.symm hps.symm hqs.symm hpq
  have hg : Equiv.swap (Γ.rot (k, true)) (Γ.rot (Γ.rot (k, true))) *
        Equiv.swap (Γ.rot (Γ.rot (k, true))) (Γ.rot (k, false)) *
        Equiv.swap (Γ.rot (k, false)) (Γ.rot (Γ.rot (k, false))) =
      Equiv.swap (Γ.rot (k, false)) (Γ.rot (Γ.rot (k, false))) *
        Equiv.swap (Γ.rot (Γ.rot (k, false))) (Γ.rot (k, true)) *
        Equiv.swap (Γ.rot (k, true)) (Γ.rot (Γ.rot (k, true))) := by
    refine Equiv.ext fun x => ?_
    by_cases x1 : x = Γ.rot (k, false)
    · rw [x1, g'p, gp]
    by_cases x2 : x = Γ.rot (Γ.rot (k, false))
    · rw [x2, g'q, gq]
    by_cases x3 : x = Γ.rot (k, true)
    · rw [x3, g'r, gr]
    by_cases x4 : x = Γ.rot (Γ.rot (k, true))
    · rw [x4, g's, gs]
    rw [g'x x x3 x4 x1 x2, gx x x1 x2 x3 x4]
  have hL : (Γ.conj σ).flip k = (Γ.conj σ).conj
      (Equiv.swap (Γ.rot (k, false)) (Γ.rot (Γ.rot (k, false))) *
        Equiv.swap (Γ.rot (Γ.rot (k, false))) (Γ.rot (k, true)) *
        Equiv.swap (Γ.rot (k, true)) (Γ.rot (Γ.rot (k, true)))) := by
    rw [TrivalentRibbonGraph.flip, if_neg hl, hr, hs, hp, hq, hg]
  rw [hL, TrivalentRibbonGraph.flip, if_neg h]
  have ga := gx _ hap haq har has
  have gb := gx _ hbp hbq hbr hbs
  generalize Equiv.swap (Γ.rot (k, false)) (Γ.rot (Γ.rot (k, false))) *
      Equiv.swap (Γ.rot (Γ.rot (k, false))) (Γ.rot (k, true)) *
      Equiv.swap (Γ.rot (k, true)) (Γ.rot (Γ.rot (k, true))) = g at ga gb ⊢
  have hc : g * σ = σ * g := by
    have e := Equiv.swap_apply_apply g (k, false) (k, true)
    rw [ga, gb, ← hσdef] at e
    exact (eq_mul_inv_iff_mul_eq.1 e).symm
  refine eq_of_rot_eq ?_
  simp only [TrivalentRibbonGraph.conj]
  calc g * (σ * Γ.rot * σ⁻¹) * g⁻¹ = (g * σ) * Γ.rot * (g * σ)⁻¹ := by group
    _ = (σ * g) * Γ.rot * (σ * g)⁻¹ := by rw [hc]
    _ = σ * (g * Γ.rot * g⁻¹) * σ⁻¹ := by group

/-- There is only one other direction. If a graph agrees with `Γ` outside the vertices of an edge
`k` that is not a loop and splits the four ends `p, q, r, s` around the contracted edge as `q, r`
and `s, p`, then it is the flip, possibly with the two ends of `k` renamed. -/
theorem eq_flip_or_conj (h : ¬ Γ.IsLoop k) (Γ' : TrivalentRibbonGraph E)
    (hqr : Γ'.rot (Γ.rot (Γ.rot (k, false))) = Γ.rot (k, true))
    (hsp : Γ'.rot (Γ.rot (Γ.rot (k, true))) = Γ.rot (k, false))
    (hr : (Γ'.rot (Γ.rot (k, true))).1 = k) (hp : (Γ'.rot (Γ.rot (k, false))).1 = k)
    (hrest : ∀ d : E × Bool, d ≠ (k, false) → d ≠ (k, true) → d ≠ Γ.rot (k, false) →
      d ≠ Γ.rot (Γ.rot (k, false)) → d ≠ Γ.rot (k, true) → d ≠ Γ.rot (Γ.rot (k, true)) →
        Γ'.rot d = Γ.rot d) :
    Γ' = Γ.flip k ∨ Γ' = (Γ.flip k).conj (Equiv.swap (k, false) (k, true)) := by
  obtain ⟨⟨-, hpr, -, -, -, -⟩, ⟨hap, haq, har, has⟩, ⟨hbp, hbq, hbr, hbs⟩⟩ := ends_ne Γ k h
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := flip_rot Γ k h
  have hconj : ∀ d, ((Γ.flip k).conj (Equiv.swap (k, false) (k, true))).rot d =
      Equiv.swap (k, false) (k, true)
        ((Γ.flip k).rot (Equiv.swap (k, false) (k, true) d)) := by
    intro d
    simp [TrivalentRibbonGraph.conj]
  have hq' := Γ'.rot_rot_rot (Γ.rot (Γ.rot (k, false)))
  rw [hqr] at hq'
  have hs' := Γ'.rot_rot_rot (Γ.rot (Γ.rot (k, true)))
  rw [hsp] at hs'
  obtain ⟨x, hx⟩ : ∃ x, Γ'.rot (Γ.rot (k, true)) = (k, x) := ⟨_, Prod.ext hr rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, Γ'.rot (Γ.rot (k, false)) = (k, y) := ⟨_, Prod.ext hp rfl⟩
  rw [hx] at hq'
  rw [hy] at hs'
  have hxy : x ≠ y := fun e => hpr (Γ'.rot.injective (by rw [hx, hy, e])).symm
  cases x <;> cases y <;> simp only [ne_eq, not_true_eq_false] at hxy
  · refine Or.inl (eq_of_rot_eq (Equiv.ext fun d => ?_))
    by_cases d1 : d = (k, false)
    · rw [d1, hq', f1]
    by_cases d2 : d = (k, true)
    · rw [d2, hs', f4]
    by_cases d3 : d = Γ.rot (k, false)
    · rw [d3, hy, f6]
    by_cases d4 : d = Γ.rot (Γ.rot (k, false))
    · rw [d4, hqr, f2]
    by_cases d5 : d = Γ.rot (k, true)
    · rw [d5, hx, f3]
    by_cases d6 : d = Γ.rot (Γ.rot (k, true))
    · rw [d6, hsp, f5]
    rw [hrest d d1 d2 d3 d4 d5 d6, flip_rot_of_ne Γ k d d1 d2 d3 d4 d5 d6]
  · refine Or.inr (eq_of_rot_eq (Equiv.ext fun d => ?_))
    rw [hconj]
    by_cases d1 : d = (k, false)
    · rw [d1, hs', Equiv.swap_apply_left, f4,
        Equiv.swap_apply_of_ne_of_ne has.symm hbs.symm]
    by_cases d2 : d = (k, true)
    · rw [d2, hq', Equiv.swap_apply_right, f1,
        Equiv.swap_apply_of_ne_of_ne haq.symm hbq.symm]
    by_cases d3 : d = Γ.rot (k, false)
    · rw [d3, hy, Equiv.swap_apply_of_ne_of_ne hap.symm hbp.symm, f6, Equiv.swap_apply_right]
    by_cases d4 : d = Γ.rot (Γ.rot (k, false))
    · rw [d4, hqr, Equiv.swap_apply_of_ne_of_ne haq.symm hbq.symm, f2,
        Equiv.swap_apply_of_ne_of_ne har.symm hbr.symm]
    by_cases d5 : d = Γ.rot (k, true)
    · rw [d5, hx, Equiv.swap_apply_of_ne_of_ne har.symm hbr.symm, f3, Equiv.swap_apply_left]
    by_cases d6 : d = Γ.rot (Γ.rot (k, true))
    · rw [d6, hsp, Equiv.swap_apply_of_ne_of_ne has.symm hbs.symm, f5,
        Equiv.swap_apply_of_ne_of_ne hap.symm hbp.symm]
    rw [hrest d d1 d2 d3 d4 d5 d6, Equiv.swap_apply_of_ne_of_ne d1 d2,
      flip_rot_of_ne Γ k d d1 d2 d3 d4 d5 d6, Equiv.swap_apply_of_ne_of_ne]
    · exact fun e => d4 (by rw [← e, Γ.rot_rot_rot])
    · exact fun e => d6 (by rw [← e, Γ.rot_rot_rot])

/-- Flips at two edges without a common vertex commute. -/
theorem flip_comm (l : E) (hkl : ∀ a b : Bool, ¬ Γ.rot.SameCycle (k, a) (l, b)) :
    (Γ.flip k).flip l = (Γ.flip l).flip k := by
  by_cases hk : Γ.IsLoop k
  · rw [flip_of_isLoop Γ k hk]
    refine (flip_of_isLoop _ k ?_).symm
    by_cases hl : Γ.IsLoop l
    · rwa [flip_of_isLoop Γ l hl]
    · have e : ∀ a : Bool, (Γ.flip l).rot (k, a) = Γ.rot (k, a) := fun a => by
        refine flip_rot_of_ne Γ l _ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro e
        · exact hkl a false (e ▸ Equiv.Perm.SameCycle.refl _ _)
        · exact hkl a true (e ▸ Equiv.Perm.SameCycle.refl _ _)
        · exact hkl a false ⟨-1, by simp [e]⟩
        · exact hkl a false ⟨1, by simp [e, Γ.rot_rot_rot]⟩
        · exact hkl a true ⟨-1, by simp [e]⟩
        · exact hkl a true ⟨1, by simp [e, Γ.rot_rot_rot]⟩
      simpa [TrivalentRibbonGraph.IsLoop, e] using hk
  -- an end at the vertices of one edge is no end at the vertices of the other
  have hsep : ∀ (a b : Bool) (i j : ℕ), (Γ.rot ^ i) (k, a) ≠ (Γ.rot ^ j) (l, b) := by
    intro a b i j e
    refine hkl a b ⟨(i : ℤ) - j, ?_⟩
    rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, zpow_natCast, e, zpow_neg, zpow_natCast,
      Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  have hkeep : ∀ (b : Bool), (Γ.flip k).rot (l, b) = Γ.rot (l, b) ∧
      (Γ.flip k).rot (Γ.rot (l, b)) = Γ.rot (Γ.rot (l, b)) := fun b =>
    ⟨flip_rot_of_ne Γ k _ (hsep false b 0 0).symm (hsep true b 0 0).symm (hsep false b 1 0).symm
      (hsep false b 2 0).symm (hsep true b 1 0).symm (hsep true b 2 0).symm,
    flip_rot_of_ne Γ k _ (hsep false b 0 1).symm (hsep true b 0 1).symm (hsep false b 1 1).symm
      (hsep false b 2 1).symm (hsep true b 1 1).symm (hsep true b 2 1).symm⟩
  by_cases hl : Γ.IsLoop l
  · rw [flip_of_isLoop Γ l hl]
    refine flip_of_isLoop _ l ?_
    simpa [TrivalentRibbonGraph.IsLoop, (hkeep false).1, (hkeep true).1] using hl
  have hkeep' : ∀ (a : Bool), (Γ.flip l).rot (k, a) = Γ.rot (k, a) ∧
      (Γ.flip l).rot (Γ.rot (k, a)) = Γ.rot (Γ.rot (k, a)) := fun a =>
    ⟨flip_rot_of_ne Γ l _ (hsep a false 0 0) (hsep a true 0 0) (hsep a false 0 1)
      (hsep a false 0 2) (hsep a true 0 1) (hsep a true 0 2),
    flip_rot_of_ne Γ l _ (hsep a false 1 0) (hsep a true 1 0) (hsep a false 1 1)
      (hsep a false 1 2) (hsep a true 1 1) (hsep a true 1 2)⟩
  have hl' : ¬ (Γ.flip k).IsLoop l := by
    simpa [TrivalentRibbonGraph.IsLoop, (hkeep false).1, (hkeep true).1] using hl
  have hk' : ¬ (Γ.flip l).IsLoop k := by
    simpa [TrivalentRibbonGraph.IsLoop, (hkeep' false).1, (hkeep' true).1] using hk
  obtain ⟨⟨kpq, kpr, kps, kqr, kqs, krs⟩, -, -⟩ := ends_ne Γ k hk
  obtain ⟨⟨lpq, lpr, lps, lqr, lqs, lrs⟩, -, -⟩ := ends_ne Γ l hl
  obtain ⟨-, -, -, -, kx⟩ := fourCycle_apply kpq kpr kps kqr kqs krs
  obtain ⟨-, -, -, -, lx⟩ := fourCycle_apply lpq lpr lps lqr lqs lrs
  have hL : (Γ.flip k).flip l = (Γ.flip k).conj (Equiv.swap (Γ.rot (l, false))
      (Γ.rot (Γ.rot (l, false))) * Equiv.swap (Γ.rot (Γ.rot (l, false))) (Γ.rot (l, true)) *
      Equiv.swap (Γ.rot (l, true)) (Γ.rot (Γ.rot (l, true)))) := by
    rw [TrivalentRibbonGraph.flip, if_neg hl', (hkeep false).1, (hkeep true).1, (hkeep false).2,
      (hkeep true).2]
  have hR : (Γ.flip l).flip k = (Γ.flip l).conj (Equiv.swap (Γ.rot (k, false))
      (Γ.rot (Γ.rot (k, false))) * Equiv.swap (Γ.rot (Γ.rot (k, false))) (Γ.rot (k, true)) *
      Equiv.swap (Γ.rot (k, true)) (Γ.rot (Γ.rot (k, true)))) := by
    rw [TrivalentRibbonGraph.flip, if_neg hk', (hkeep' false).1, (hkeep' true).1, (hkeep' false).2,
      (hkeep' true).2]
  rw [hL, hR, TrivalentRibbonGraph.flip, if_neg hk, TrivalentRibbonGraph.flip, if_neg hl]
  generalize Equiv.swap (Γ.rot (k, false)) (Γ.rot (Γ.rot (k, false))) *
      Equiv.swap (Γ.rot (Γ.rot (k, false))) (Γ.rot (k, true)) *
      Equiv.swap (Γ.rot (k, true)) (Γ.rot (Γ.rot (k, true))) = g at kx ⊢
  generalize Equiv.swap (Γ.rot (l, false)) (Γ.rot (Γ.rot (l, false))) *
      Equiv.swap (Γ.rot (Γ.rot (l, false))) (Γ.rot (l, true)) *
      Equiv.swap (Γ.rot (l, true)) (Γ.rot (Γ.rot (l, true))) = g' at lx ⊢
  have hc : g' * g = g * g' := by
    refine (Equiv.Perm.Disjoint.commute fun x => ?_).eq
    by_cases x1 : x = Γ.rot (l, false)
    · exact Or.inr (x1 ▸ kx _ (hsep false false 1 1).symm (hsep false false 2 1).symm
        (hsep true false 1 1).symm (hsep true false 2 1).symm)
    by_cases x2 : x = Γ.rot (Γ.rot (l, false))
    · exact Or.inr (x2 ▸ kx _ (hsep false false 1 2).symm (hsep false false 2 2).symm
        (hsep true false 1 2).symm (hsep true false 2 2).symm)
    by_cases x3 : x = Γ.rot (l, true)
    · exact Or.inr (x3 ▸ kx _ (hsep false true 1 1).symm (hsep false true 2 1).symm
        (hsep true true 1 1).symm (hsep true true 2 1).symm)
    by_cases x4 : x = Γ.rot (Γ.rot (l, true))
    · exact Or.inr (x4 ▸ kx _ (hsep false true 1 2).symm (hsep false true 2 2).symm
        (hsep true true 1 2).symm (hsep true true 2 2).symm)
    exact Or.inl (lx x x1 x2 x3 x4)
  refine eq_of_rot_eq ?_
  simp only [TrivalentRibbonGraph.conj]
  calc g' * (g * Γ.rot * g⁻¹) * g'⁻¹ = (g' * g) * Γ.rot * (g' * g)⁻¹ := by group
    _ = (g * g') * Γ.rot * (g * g')⁻¹ := by rw [hc]
    _ = g * (g' * Γ.rot * g'⁻¹) * g⁻¹ := by group

omit [DecidableEq E] in
/-- Renaming the edge ends by a permutation that respects the pairing into edges conjugates the
left turn. -/
theorem left_conj (σ : Equiv.Perm (E × Bool)) (hσ : σ * otherEnd = otherEnd * σ) :
    (Γ.conj σ).left = σ * Γ.left * σ⁻¹ := by
  have h : σ⁻¹ * otherEnd = otherEnd * σ⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hσ, mul_assoc, mul_inv_cancel, mul_one]
  simp only [TrivalentRibbonGraph.left, TrivalentRibbonGraph.conj, mul_inv_rev, inv_inv, mul_assoc]
  rw [h]

omit [DecidableEq E] in
/-- Renaming the edge ends by a permutation that respects the pairing into edges does not change
the number of holes. -/
theorem card_hole_conj (σ : Equiv.Perm (E × Bool)) (hσ : σ * otherEnd = otherEnd * σ) :
    Nat.card (Γ.conj σ).Hole = Nat.card Γ.Hole := by
  refine (Nat.card_congr (Quotient.congr σ fun a b => ?_)).symm
  change Γ.left.SameCycle a b ↔ (Γ.conj σ).left.SameCycle (σ a) (σ b)
  rw [left_conj Γ σ hσ, Equiv.Perm.sameCycle_conj]
  simp

omit [DecidableEq E] in
/-- Renaming the edge ends by a permutation that respects the pairing into edges keeps a graph
connected. -/
theorem isConnected_conj (σ : Equiv.Perm (E × Bool)) (hσ : σ * otherEnd = otherEnd * σ)
    (hΓ : Γ.IsConnected) : (Γ.conj σ).IsConnected := by
  refine ⟨hΓ.1, fun d d' => ?_⟩
  have h := hΓ.2 (σ⁻¹ d) (σ⁻¹ d')
  have h' : Relation.ReflTransGen (fun a b => b = (Γ.conj σ).rot a ∨ b = otherEnd a)
      (σ (σ⁻¹ d)) (σ (σ⁻¹ d')) := by
    refine Relation.ReflTransGen.lift σ (fun a b hab => ?_) _ _ h
    rcases hab with rfl | rfl
    · exact Or.inl (by simp [TrivalentRibbonGraph.conj])
    · exact Or.inr (by rw [← Equiv.Perm.mul_apply, hσ, Equiv.Perm.mul_apply])
  simpa using h'

/-- Exchanging the two ends of one edge respects the pairing of the edge ends into edges. -/
theorem swap_mul_otherEnd :
    Equiv.swap ((k, false) : E × Bool) (k, true) * otherEnd =
      otherEnd * Equiv.swap ((k, false) : E × Bool) (k, true) := by
  ext ⟨e, b⟩ : 1
  by_cases he : e = k
  · subst he
    cases b <;> simp [otherEnd]
  · have h1 : ∀ b : Bool, ((e, b) : E × Bool) ≠ (k, false) := fun b h => he (congrArg Prod.fst h)
    have h2 : ∀ b : Bool, ((e, b) : E × Bool) ≠ (k, true) := fun b h => he (congrArg Prod.fst h)
    cases b <;>
      simp [otherEnd, Equiv.swap_apply_of_ne_of_ne (h1 _) (h2 _)]

/-- A flip keeps a connected graph connected. -/
theorem isConnected_flip (hΓ : Γ.IsConnected) : (Γ.flip k).IsConnected := by
  by_cases h : Γ.IsLoop k
  · rw [flip_of_isLoop Γ k h]
    exact hΓ
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := flip_rot Γ k h
  have hrot : ∀ x y : E × Bool, y = (Γ.flip k).rot x →
      Relation.ReflTransGen (fun a b => b = (Γ.flip k).rot a ∨ b = otherEnd a) x y :=
    fun x y hxy => Relation.ReflTransGen.single (Or.inl hxy)
  have hab : Relation.ReflTransGen (fun a b => b = (Γ.flip k).rot a ∨ b = otherEnd a)
      (k, false) (k, true) := Relation.ReflTransGen.single (Or.inr rfl)
  have haq := hrot _ _ f1.symm
  have hqr := hrot _ _ f2.symm
  have hbs := hrot _ _ f4.symm
  have hsp := hrot _ _ f5.symm
  have hpb := hrot _ _ f6.symm
  have hra := hrot _ _ f3.symm
  have step : ∀ x : E × Bool,
      Relation.ReflTransGen (fun a b => b = (Γ.flip k).rot a ∨ b = otherEnd a) x (Γ.rot x) := by
    intro x
    by_cases hda : x = (k, false)
    · rw [hda]
      exact hab.trans (hbs.trans hsp)
    by_cases hdb : x = (k, true)
    · rw [hdb]
      exact (reach_symm _ hab).trans (haq.trans hqr)
    by_cases hdp : x = Γ.rot (k, false)
    · rw [hdp]
      exact hpb.trans ((reach_symm _ hab).trans haq)
    by_cases hdq : x = Γ.rot (Γ.rot (k, false))
    · rw [hdq, Γ.rot_rot_rot]
      exact hqr.trans hra
    by_cases hdr : x = Γ.rot (k, true)
    · rw [hdr]
      exact hra.trans (hab.trans hbs)
    by_cases hds : x = Γ.rot (Γ.rot (k, true))
    · rw [hds, Γ.rot_rot_rot]
      exact hsp.trans hpb
    exact hrot _ _ (flip_rot_of_ne Γ k x hda hdb hdp hdq hdr hds).symm
  refine ⟨hΓ.1, fun d d' => ?_⟩
  have hdd := hΓ.2 d d'
  induction hdd with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    rcases hbc with rfl | rfl
    · exact ih.trans (step _)
    · exact ih.tail (Or.inr rfl)

/-- A flip changes neither a connected graph into a disconnected one nor a disconnected graph
into a connected one. -/
theorem isConnected_flip_iff : (Γ.flip k).IsConnected ↔ Γ.IsConnected := by
  refine ⟨fun h' => ?_, isConnected_flip Γ k⟩
  by_cases h : Γ.IsLoop k
  · rwa [flip_of_isLoop Γ k h] at h'
  have h2 := isConnected_flip (Γ.flip k) k h'
  rw [flip_flip Γ k h] at h2
  have h3 := isConnected_conj _ (Equiv.swap ((k, false) : E × Bool) (k, true))
    (swap_mul_otherEnd k) h2
  have h4 : (Γ.conj (Equiv.swap ((k, false) : E × Bool) (k, true))).conj
      (Equiv.swap ((k, false) : E × Bool) (k, true)) = Γ := by
    refine eq_of_rot_eq (Equiv.ext fun d => ?_)
    simp [TrivalentRibbonGraph.conj]
  rwa [h4] at h3

end General

section Holes

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E)

omit [DecidableEq E] in
/-- The left turn after the oriented edge `d` leads to the edge end `y` exactly when `d` arrives
at the end that follows `y` counterclockwise. -/
theorem left_eq_iff (d y : E × Bool) : Γ.left d = y ↔ Γ.rot y = otherEnd d := by
  constructor
  · rintro rfl
    exact rot_left Γ d
  · intro h
    exact Γ.rot.injective ((rot_left Γ d).trans h.symm)

omit [DecidableEq E] in
/-- An edge end that is not one of the two ends of the edge `k` is an end of another edge. -/
theorem fst_ne_of_ne (d : E × Bool) (h1 : d ≠ (k, false)) (h2 : d ≠ (k, true)) : d.1 ≠ k := by
  obtain ⟨e, b⟩ := d
  rintro rfl
  cases b
  · exact h1 rfl
  · exact h2 rfl

omit [DecidableEq E] in
/-- The face paths along an edge `k` that is not a loop: with the ends `(k, false), p, q` and
`(k, true), r, s` at its two vertices, the path along `k` from the first vertex leaves along
`s`, and the path along `k` from the second vertex leaves along `q`. -/
theorem left_ends :
    Γ.left (k, false) = Γ.rot (Γ.rot (k, true)) ∧ Γ.left (k, true) = Γ.rot (Γ.rot (k, false)) :=
  ⟨(left_eq_iff Γ _ _).2 (Γ.rot_rot_rot _), (left_eq_iff Γ _ _).2 (Γ.rot_rot_rot _)⟩

/-- The face paths along the new edge of a flipped graph: the path along `k` from its first
vertex leaves along `p`, and the path from its second vertex leaves along `r`. -/
theorem flip_left_ends (h : ¬ Γ.IsLoop k) :
    (Γ.flip k).left (k, false) = Γ.rot (k, false) ∧
      (Γ.flip k).left (k, true) = Γ.rot (k, true) := by
  obtain ⟨-, -, f3, -, -, f6⟩ := flip_rot Γ k h
  exact ⟨(left_eq_iff _ _ _).2 f6, (left_eq_iff _ _ _).2 f3⟩

/-- Away from the flipped edge the flip does not change the turns of the face paths. If the
oriented edge `d` other than `k` arrives at none of the four other ends at the two vertices of
the edge `k`, then the next oriented edge of its face path and the third edge at its end are
the same before and after the flip, and they are not `k`. -/
theorem flip_left_of_ne (d : E × Bool) (hd : d.1 ≠ k)
    (hp : otherEnd d ≠ Γ.rot (k, false)) (hq : otherEnd d ≠ Γ.rot (Γ.rot (k, false)))
    (hr : otherEnd d ≠ Γ.rot (k, true)) (hs : otherEnd d ≠ Γ.rot (Γ.rot (k, true))) :
    (Γ.flip k).left d = Γ.left d ∧ (Γ.left d).1 ≠ k ∧
      (Γ.flip k).right d = Γ.right d ∧ (Γ.right d).1 ≠ k := by
  have hda : otherEnd d ≠ (k, false) := fun e => hd (congrArg Prod.fst e)
  have hdb : otherEnd d ≠ (k, true) := fun e => hd (congrArg Prod.fst e)
  have hy := rot_left Γ d
  have hya : Γ.left d ≠ (k, false) := fun e => hp (by rw [← hy, e])
  have hyb : Γ.left d ≠ (k, true) := fun e => hr (by rw [← hy, e])
  have hyp : Γ.left d ≠ Γ.rot (k, false) := fun e => hq (by rw [← hy, e])
  have hyq : Γ.left d ≠ Γ.rot (Γ.rot (k, false)) := fun e => hda (by rw [← hy, e, Γ.rot_rot_rot])
  have hyr : Γ.left d ≠ Γ.rot (k, true) := fun e => hs (by rw [← hy, e])
  have hys : Γ.left d ≠ Γ.rot (Γ.rot (k, true)) := fun e => hdb (by rw [← hy, e, Γ.rot_rot_rot])
  refine ⟨(left_eq_iff _ _ _).2 ((flip_rot_of_ne Γ k _ hya hyb hyp hyq hyr hys).trans hy),
    fst_ne_of_ne k _ hya hyb, flip_rot_of_ne Γ k _ hda hdb hp hq hr hs, fst_ne_of_ne k _ ?_ ?_⟩
  · exact fun e => hq ((Γ.rot_rot_rot (otherEnd d)).symm.trans
      (congrArg (fun x => Γ.rot (Γ.rot x)) e))
  · exact fun e => hs ((Γ.rot_rot_rot (otherEnd d)).symm.trans
      (congrArg (fun x => Γ.rot (Γ.rot x)) e))

/-- The face paths near a flipped edge. Let the ends at the two vertices of an edge `k` that is
not a loop be `(k, false), p, q` and `(k, true), r, s`, and let `d` be an oriented edge other
than `k`. If `d` arrives at `p` or at `r`, the face path of `d` runs along `k` before the flip
and not after it; if `d` arrives at `q` or at `s`, it runs along `k` after the flip and not
before it; otherwise `d` arrives at none of these four ends, and the flip does not change the
turns after `d`. -/
theorem flip_left_cases (h : ¬ Γ.IsLoop k) {p q r s : E × Bool}
    (hp : Γ.rot (k, false) = p) (hq : Γ.rot p = q) (hr : Γ.rot (k, true) = r) (hs : Γ.rot r = s)
    (d : E × Bool) :
    (otherEnd d = p ∧ Γ.left d = (k, false) ∧ (Γ.flip k).left d = s) ∨
    (otherEnd d = q ∧ Γ.left d = p ∧ (Γ.flip k).left d = (k, false)) ∨
    (otherEnd d = r ∧ Γ.left d = (k, true) ∧ (Γ.flip k).left d = q) ∨
    (otherEnd d = s ∧ Γ.left d = r ∧ (Γ.flip k).left d = (k, true)) ∨
    (otherEnd d ≠ p ∧ otherEnd d ≠ q ∧ otherEnd d ≠ r ∧ otherEnd d ≠ s) := by
  subst hp hq hr hs
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := flip_rot Γ k h
  by_cases hp : otherEnd d = Γ.rot (k, false)
  · exact Or.inl ⟨hp, (left_eq_iff Γ _ _).2 hp.symm, (left_eq_iff _ _ _).2 (f5.trans hp.symm)⟩
  by_cases hq : otherEnd d = Γ.rot (Γ.rot (k, false))
  · exact Or.inr (Or.inl ⟨hq, (left_eq_iff Γ _ _).2 hq.symm,
      (left_eq_iff _ _ _).2 (f1.trans hq.symm)⟩)
  by_cases hr : otherEnd d = Γ.rot (k, true)
  · exact Or.inr (Or.inr (Or.inl ⟨hr, (left_eq_iff Γ _ _).2 hr.symm,
      (left_eq_iff _ _ _).2 (f2.trans hr.symm)⟩))
  by_cases hs : otherEnd d = Γ.rot (Γ.rot (k, true))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hs, (left_eq_iff Γ _ _).2 hs.symm,
      (left_eq_iff _ _ _).2 (f4.trans hs.symm)⟩)))
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hp, hq, hr, hs⟩)))

omit [DecidableEq E] in
/-- The other four ends at the two vertices of an edge that is not a loop are ends of other
edges. -/
theorem fst_ne_of_not_isLoop (h : ¬ Γ.IsLoop k) :
    (Γ.rot (k, false)).1 ≠ k ∧ (Γ.rot (Γ.rot (k, false))).1 ≠ k ∧ (Γ.rot (k, true)).1 ≠ k ∧
      (Γ.rot (Γ.rot (k, true))).1 ≠ k := by
  obtain ⟨-, ⟨hap, haq, har, has⟩, ⟨hbp, hbq, hbr, hbs⟩⟩ := ends_ne Γ k h
  exact ⟨fst_ne_of_ne k _ hap.symm hbp.symm, fst_ne_of_ne k _ haq.symm hbq.symm,
    fst_ne_of_ne k _ har.symm hbr.symm, fst_ne_of_ne k _ has.symm hbs.symm⟩

omit [DecidableEq E] in
/-- A face path does not run twice in a row along an edge that is not a loop. -/
theorem fst_left_ne (h : ¬ Γ.IsLoop k) (d : E × Bool) (hd : d.1 = k) : (Γ.left d).1 ≠ k := by
  obtain ⟨-, hq, -, hs⟩ := fst_ne_of_not_isLoop Γ k h
  obtain ⟨e, b⟩ := d
  obtain rfl : e = k := hd
  cases b
  · rw [(left_ends Γ e).1]
    exact hs
  · rw [(left_ends Γ e).2]
    exact hq

/-- Before and after a flip, a face path that leaves an oriented edge other than the flipped one
comes to the same next oriented edge other than the flipped one. -/
theorem flip_left_return (d : E × Bool) (hd : ¬ (d.1 = k ∧ ¬ Γ.IsLoop k)) :
    (if (Γ.left d).1 = k ∧ ¬ Γ.IsLoop k then Γ.left (Γ.left d) else Γ.left d) =
      if ((Γ.flip k).left d).1 = k ∧ ¬ Γ.IsLoop k then (Γ.flip k).left ((Γ.flip k).left d)
      else (Γ.flip k).left d := by
  by_cases h : Γ.IsLoop k
  · rw [if_neg fun h' => h'.2 h, if_neg fun h' => h'.2 h, flip_of_isLoop Γ k h]
  have hd' : d.1 ≠ k := fun e => hd ⟨e, h⟩
  obtain ⟨hp, hq, hr, hs⟩ := fst_ne_of_not_isLoop Γ k h
  obtain ⟨la, lb⟩ := left_ends Γ k
  obtain ⟨la', lb'⟩ := flip_left_ends Γ k h
  rcases flip_left_cases Γ k h rfl rfl rfl rfl d with
    ⟨-, e, e'⟩ | ⟨-, e, e'⟩ | ⟨-, e, e'⟩ | ⟨-, e, e'⟩ | ⟨n1, n2, n3, n4⟩
  · rw [e, e', if_pos ⟨rfl, h⟩, if_neg fun h' => hs h'.1, la]
  · rw [e, e', if_neg fun h' => hp h'.1, if_pos ⟨rfl, h⟩, la']
  · rw [e, e', if_pos ⟨rfl, h⟩, if_neg fun h' => hq h'.1, lb]
  · rw [e, e', if_neg fun h' => hr h'.1, if_pos ⟨rfl, h⟩, lb']
  · obtain ⟨e', e, -, -⟩ := flip_left_of_ne Γ k d hd' n1 n2 n3 n4
    rw [e', if_neg fun h' => e h'.1, if_neg fun h' => e h'.1]

/-- The holes of the flipped graph are those of the given graph: the hole on the left of an
oriented edge other than the flipped one is the same hole before and after the flip. -/
def flipHole : Γ.Hole ≃ (Γ.flip k).Hole :=
  cycleEquivOfReturn Γ.left (Γ.flip k).left (fun d => d.1 = k ∧ ¬ Γ.IsLoop k)
    (fun d hd hd' => fst_left_ne Γ k hd.2 d hd.1 hd'.1)
    (fun d hd hd' => fst_left_ne (Γ.flip k) k (not_isLoop_flip Γ k hd.2) d hd.1 hd'.1)
    (flip_left_return Γ k)

/-- The hole on the left of an oriented edge other than the flipped one is the same hole before
and after the flip. -/
theorem flipHole_hole (d : E × Bool) (hd : d.1 ≠ k) :
    flipHole Γ k (Γ.hole d) = (Γ.flip k).hole d :=
  cycleEquivOfReturn_mk _ _ _ _ _ _ d fun h => hd h.1

/-- At a loop, where the flip is the graph itself, the holes correspond to themselves. -/
theorem flipHole_hole_of_isLoop (h : Γ.IsLoop k) (d : E × Bool) :
    flipHole Γ k (Γ.hole d) = (Γ.flip k).hole d :=
  cycleEquivOfReturn_mk _ _ _ _ _ _ d fun h' => h'.2 h

/-- The hole on the left of the flipped edge is followed through the next oriented edge of its
face path. -/
theorem flipHole_hole_left (h : ¬ Γ.IsLoop k) (d : E × Bool) (hd : d.1 = k) :
    flipHole Γ k (Γ.hole d) = (Γ.flip k).hole (Γ.left d) :=
  cycleEquivOfReturn_mk_of_mem _ _ _ _ _ _ d ⟨hd, h⟩

omit [DecidableEq E] in
/-- Every hole has on its boundary an oriented edge other than a given edge that is not a
loop. -/
theorem exists_hole_eq (h : ¬ Γ.IsLoop k) (p : Γ.Hole) :
    ∃ d : E × Bool, d.1 ≠ k ∧ Γ.hole d = p := by
  obtain ⟨d, rfl⟩ := hole_surjective Γ p
  by_cases hd : d.1 = k
  · exact ⟨Γ.left d, fst_left_ne Γ k h d hd, hole_left Γ d⟩
  · exact ⟨d, hd, rfl⟩

/-- A flip does not change the number of holes. -/
theorem card_hole_flip : Nat.card (Γ.flip k).Hole = Nat.card Γ.Hole :=
  (Nat.card_congr (flipHole Γ k)).symm

/-- Two oriented edges other than the flipped one have the same hole on their left after the
flip exactly when they have the same hole on their left before it. -/
theorem hole_flip_eq_iff (d d' : E × Bool) (hd : d.1 ≠ k) (hd' : d'.1 ≠ k) :
    (Γ.flip k).hole d = (Γ.flip k).hole d' ↔ Γ.hole d = Γ.hole d' := by
  rw [← flipHole_hole Γ k d hd, ← flipHole_hole Γ k d' hd', Equiv.apply_eq_iff_eq]

omit [DecidableEq E] in
/-- Renaming the edge ends does not change the number of vertices. -/
theorem card_vertices_conj (σ : Equiv.Perm (E × Bool)) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (Γ.conj σ).rot)) =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid Γ.rot)) := by
  refine (Nat.card_congr (Quotient.congr σ fun a b => ?_)).symm
  change Γ.rot.SameCycle a b ↔ (σ * Γ.rot * σ⁻¹).SameCycle (σ a) (σ b)
  rw [Equiv.Perm.sameCycle_conj]
  simp

/-- A flip does not change the number of vertices. -/
theorem card_vertices_flip :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (Γ.flip k).rot)) =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid Γ.rot)) := by
  by_cases h : Γ.IsLoop k
  · rw [flip_of_isLoop Γ k h]
  · rw [TrivalentRibbonGraph.flip, if_neg h]
    exact card_vertices_conj Γ _

/-- A flip does not change the surface: the flipped graph of a finite graph has genus `g`
exactly when the graph has genus `g`, and it has as many holes. -/
theorem hasGenus_flip [Finite E] (g : ℕ) :
    (toCombinatorialMapB (Γ.flip k)).HasGenus g ↔ (toCombinatorialMapB Γ).HasGenus g := by
  have e : ∀ Γ' : TrivalentRibbonGraph E, (toCombinatorialMapB Γ').HasGenus g ↔
      Γ'.IsConnected ∧
        (Nat.card (Quotient (Equiv.Perm.SameCycle.setoid Γ'.rot)) : ℤ) - Nat.card E +
          Nat.card Γ'.Hole = 2 - 2 * g := fun Γ' => by
    rw [isConnected_iff_closure, and_assoc]
    exact Iff.rfl
  rw [e, e, isConnected_flip_iff, card_vertices_flip, card_hole_flip]

end Holes

section Examples

/-- The theta graph on the torus has no loop. -/
theorem torus_not_isLoop (k : Fin 3) : ¬ torus.IsLoop k := by
  revert k
  decide

/-- The two circles of the dumbbell graph are loops and its bridge is not. -/
theorem dumbbell_isLoop : dumbbell.IsLoop 0 ∧ ¬ dumbbell.IsLoop 1 ∧ dumbbell.IsLoop 2 := by
  decide

/-- The flip at a loop of the dumbbell graph does nothing. -/
theorem dumbbell_flip_loop : dumbbell.flip 0 = dumbbell :=
  flip_of_isLoop dumbbell 0 (by decide)

/-- The flip of the theta graph on the torus at the edge `0`: the new vertices are
`(0, false), (2, false), (1, true)` and `(0, true), (2, true), (1, false)`. -/
theorem torus_flip_rot :
    (torus.flip 0).rot (0, false) = (2, false) ∧ (torus.flip 0).rot (2, false) = (1, true) ∧
    (torus.flip 0).rot (1, true) = (0, false) ∧ (torus.flip 0).rot (0, true) = (2, true) ∧
    (torus.flip 0).rot (2, true) = (1, false) ∧ (torus.flip 0).rot (1, false) = (0, true) := by
  decide

/-- A renaming of the edge ends of a graph with three edges: the edges `1` and `2` are
exchanged, and the two ends of one of them as well. -/
def torusRelabel : Equiv.Perm (Fin 3 × Bool) where
  toFun d := if d.1 = 0 then d else if d.1 = 1 then (2, d.2) else (1, !d.2)
  invFun d := if d.1 = 0 then d else if d.1 = 2 then (1, d.2) else (2, !d.2)
  left_inv := by decide
  right_inv := by decide

/-- The flipped theta graph on the torus is again the theta graph on the torus, with the edges
renamed. -/
theorem torus_flip_eq_conj : torusRelabel * otherEnd = otherEnd * torusRelabel ∧
    torus.flip 0 = torus.conj torusRelabel :=
  ⟨by decide, eq_of_rot_eq (by decide)⟩

/-- Every flip of the theta graph on the torus has one hole again. -/
theorem torus_flip_card_hole (k : Fin 3) : Nat.card (torus.flip k).Hole = 1 :=
  card_quotient_sameCycle (torus.flip k).left (fun _ => 0) (fun _ => rfl)
    (fun _ => ⟨(0, false), Subsingleton.elim _ _⟩)
    (fun a b _ => by
      have h : ∀ (k : Fin 3) (a b : Fin 3 × Bool),
          ∃ m, m < 6 ∧ ((torus.flip k).left ^ m) a = b := by decide
      obtain ⟨m, -, hm⟩ := h k a b
      exact ⟨m, hm⟩)

/-- A renaming of the edge ends of a graph with three edges: the edges `0` and `1` are
exchanged, and the two ends of one of them as well. -/
def dumbbellRelabel : Equiv.Perm (Fin 3 × Bool) where
  toFun d := if d.1 = 2 then d else if d.1 = 0 then (1, d.2) else (0, !d.2)
  invFun d := if d.1 = 2 then d else if d.1 = 1 then (0, d.2) else (1, !d.2)
  left_inv := by decide
  right_inv := by decide

/-- The flip of the dumbbell graph at its bridge is the theta graph in the plane, with the
edges renamed: the two trivalent graphs on the sphere with three punctures are related by a
flip. -/
theorem dumbbell_flip_bridge : dumbbellRelabel * otherEnd = otherEnd * dumbbellRelabel ∧
    dumbbell.flip 1 = pants.conj dumbbellRelabel :=
  ⟨by decide, eq_of_rot_eq (by decide)⟩

/-- The flip of the dumbbell graph at its bridge has three holes again. -/
theorem dumbbell_flip_card_hole : Nat.card (dumbbell.flip 1).Hole = 3 := by
  rw [dumbbell_flip_bridge.2, card_hole_conj pants dumbbellRelabel dumbbell_flip_bridge.1,
    pants_card_hole]

/-- The flip of the theta graph in the plane at an edge makes the other two edges loops: it is
a dumbbell graph. -/
theorem pants_flip_isLoop :
    ¬ (pants.flip 0).IsLoop 0 ∧ (pants.flip 0).IsLoop 1 ∧ (pants.flip 0).IsLoop 2 := by
  decide

/-- A loop cannot be flipped, whichever of its two ends comes first at its vertex: the theta
graph in the plane, flipped at the edge `0`, has the loop `1`, and the flip at this loop does
nothing. -/
theorem pants_flip_flip_loop : (pants.flip 0).rot (1, true) = (1, false) ∧
    ((pants.flip 0).flip 1).rot = (pants.flip 0).rot := by
  decide

/-- A renaming of the edge ends of a graph with six edges: the edges `0` and `1` are exchanged,
and the two ends of one of them as well. -/
def pentagonRelabel : Equiv.Perm (Fin 6 × Bool) where
  toFun d := if d.1 = 0 then (1, d.2) else if d.1 = 1 then (0, !d.2) else d
  invFun d := if d.1 = 1 then (0, d.2) else if d.1 = 0 then (1, !d.2) else d
  left_inv := by decide
  right_inv := by decide

/-- The pentagon relation of flips: five alternating flips at two edges with one common vertex
give the tetrahedron graph back, with the two edges exchanged. -/
theorem tetrahedron_pentagon : pentagonRelabel * otherEnd = otherEnd * pentagonRelabel ∧
    (((((tetrahedron.flip 0).flip 1).flip 0).flip 1).flip 0) =
      tetrahedron.conj pentagonRelabel :=
  ⟨by decide +kernel, eq_of_rot_eq (by decide +kernel)⟩

/-- Flips at two opposite edges of the tetrahedron graph, which have no common vertex,
commute. -/
theorem tetrahedron_flips_commute :
    (tetrahedron.flip 0).flip 4 = (tetrahedron.flip 4).flip 0 :=
  eq_of_rot_eq (by decide)

/-- The faces of the tetrahedron graph flipped at the edge `0` from the centre to a corner: the
two triangles next to that edge have become the faces `2` and `3` with two sides, and the other
triangle and the outer face have become the faces `0` and `1` with four sides. -/
def tetrahedronFlipFace : Fin 6 × Bool → Fin 4
  | (0, false) => 0
  | (1, false) => 0
  | (4, false) => 0
  | (2, true) => 0
  | (0, true) => 1
  | (5, true) => 1
  | (4, true) => 1
  | (3, true) => 1
  | (1, true) => 2
  | (3, false) => 2
  | (2, false) => 3
  | (5, false) => 3

/-- The flip of the tetrahedron graph at an edge has four holes again. -/
theorem tetrahedron_flip_card_hole : Nat.card (tetrahedron.flip 0).Hole = 4 :=
  card_quotient_sameCycle (tetrahedron.flip 0).left tetrahedronFlipFace (by decide) (by decide)
    (fun a b hab => by
      have h : ∀ a b : Fin 6 × Bool, tetrahedronFlipFace a = tetrahedronFlipFace b →
          ∃ m, m < 4 ∧ ((tetrahedron.flip 0).left ^ m) a = b := by decide
      obtain ⟨m, -, hm⟩ := h a b hab
      exact ⟨m, hm⟩)

end Examples

end FlipSanity

end FockGoncharov
