/-
A periodic word of a free group that changes by single letters turns back somewhere.
-/
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Opposite letters of a periodic word

Let a periodic function of time with values in a free group change only at locally finitely many
times, each time by one letter, and at least once.  Next to a time of a longest value it changes
by opposite letters at two consecutive times.

## Main results

* `FloerAnalysis.eq_of_norm_mul_mk_le`: at most one letter does not lengthen a reduced word.
* `FloerAnalysis.exists_opposite_letters`: the two consecutive times.
-/

open Set Filter Topology Function

noncomputable section

namespace FloerAnalysis

variable {α : Type*}

/-- At most one letter does not lengthen a reduced word. -/
theorem eq_of_norm_mul_mk_le [DecidableEq α] {g : FreeGroup α} {p q : α × Bool}
    (hp : (g * FreeGroup.mk [p]).norm ≤ g.norm) (hq : (g * FreeGroup.mk [q]).norm ≤ g.norm) :
    p = q := by
  have key : ∀ r : α × Bool, (g * FreeGroup.mk [r]).norm ≤ g.norm →
      g.toWord.getLast? = some (r.1, !r.2) := fun r hr => by
    by_contra hn
    have hred : FreeGroup.IsReduced (g.toWord ++ [r]) := by
      refine List.isChain_append.2 ⟨FreeGroup.isReduced_toWord, FreeGroup.IsReduced.singleton,
        fun a ha b hb h1 => ?_⟩
      obtain rfl : r = b := by simpa using hb
      by_contra h2
      exact hn (ha.trans (congrArg some (Prod.ext h1 (Bool.eq_not_of_ne h2))))
    rw [FreeGroup.norm, FreeGroup.toWord_mul, FreeGroup.toWord_mk,
      FreeGroup.IsReduced.singleton.reduce_eq, hred.reduce_eq] at hr
    simp [FreeGroup.norm] at hr
  have h := (key p hp).symm.trans (key q hq)
  simp only [Option.some.injEq, Prod.mk.injEq, Bool.not_inj_iff] at h
  exact Prod.ext h.1 h.2

/-- A periodic word that changes by one letter at each time of a non-empty, periodic, locally
finite set and is locally constant elsewhere changes by opposite letters at two consecutive of
these times. -/
theorem exists_opposite_letters {w : ℝ → FreeGroup α} (hper : Periodic w 1) {Z : Set ℝ}
    (hZ : ∀ t ∈ Z, ∀ m : ℤ, t + m ∈ Z) (hfin : ∀ a b : ℝ, {t ∈ Icc a b | t ∈ Z}.Finite)
    (hne : Z.Nonempty) (hconst : ∀ u ∉ Z, ∀ᶠ v in 𝓝 u, w v = w u) {p : ℝ → α × Bool}
    (hpper : ∀ t ∈ Z, p (t + 1) = p t)
    (hjump : ∀ t ∈ Z, ∃ L, (∀ᶠ u in 𝓝[<] t, w u = L) ∧
      ∀ᶠ u in 𝓝[>] t, w u = L * FreeGroup.mk [p t]) :
    ∃ a ∈ Z, ∃ b ∈ Z, a < b ∧ b < a + 1 ∧ (∀ u ∈ Ioo a b, u ∉ Z) ∧ (p b).1 = (p a).1 ∧
      (p b).2 = !(p a).2 := by
  classical
  have hflat : ∀ {a b : ℝ}, (∀ u ∈ Ioo a b, u ∉ Z) →
      ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b, w u = w v := by
    intro a b hfree u hu v hv
    have : PreconnectedSpace (Ioo a b) := Subtype.preconnectedSpace isPreconnected_Ioo
    exact IsLocallyConstant.apply_eq_of_preconnectedSpace (f := fun r : Ioo a b => w r)
      ((IsLocallyConstant.iff_eventually_eq _).2 fun r =>
        (continuous_subtype_val.tendsto r).eventually (hconst r (hfree r r.2))) ⟨u, hu⟩ ⟨v, hv⟩
  choose! L hL hR using hjump
  set R : ℝ → FreeGroup α := fun t => L t * FreeGroup.mk [p t]
  have hLR : ∀ t, L t = R t * FreeGroup.mk [((p t).1, !(p t).2)] := fun t => by
    rw [show FreeGroup.mk [((p t).1, !(p t).2)] = (FreeGroup.mk [p t])⁻¹ by
      simp [FreeGroup.inv_mk, FreeGroup.invRev]]
    exact (mul_inv_cancel_right (L t) _).symm
  have hR' : ∀ t ∈ Z, ∀ᶠ u in 𝓝[>] t, w u = R t := hR
  have hgap : ∀ {a b}, a ∈ Z → b ∈ Z → a < b → (∀ u ∈ Ioo a b, u ∉ Z) → R a = L b := by
    intro a b ha hb hab hfree
    obtain ⟨u, hu, hu'⟩ := ((hR' a ha).and (Ioo_mem_nhdsGT hab)).exists
    obtain ⟨v, hv, hv'⟩ := ((hL b hb).and (Ioo_mem_nhdsLT hab)).exists
    rw [← hu, ← hv, hflat hfree u hu' v hv']
  have hnext : ∀ a ∈ Z, ∃ b ∈ Z, a < b ∧ b ≤ a + 1 ∧ ∀ u ∈ Ioo a b, u ∉ Z := by
    intro a ha
    set S := {t ∈ Z | a < t ∧ t ≤ a + 1}
    have hS : S.Finite := (hfin a (a + 1)).subset fun t ht => ⟨⟨ht.2.1.le, ht.2.2⟩, ht.1⟩
    obtain ⟨b, ⟨hb, hab, hb1⟩, hmin⟩ := hS.exists_minimal
      ⟨a + 1, by simpa using hZ a ha 1, lt_add_one a, le_rfl⟩
    refine ⟨b, hb, hab, hb1, fun u hu hu' => hu.2.not_ge ?_⟩
    exact hmin ⟨hu', hu.1, hu.2.le.trans hb1⟩ hu.2.le
  have hprev : ∀ a ∈ Z, ∃ b ∈ Z, b < a ∧ ∀ u ∈ Ioo b a, u ∉ Z := by
    intro a ha
    set S := {t ∈ Z | a - 1 ≤ t ∧ t < a}
    have hS : S.Finite := (hfin (a - 1) a).subset fun t ht => ⟨⟨ht.2.1, ht.2.2.le⟩, ht.1⟩
    obtain ⟨b, ⟨hb, hb1, hab⟩, hmax⟩ := hS.exists_maximal
      ⟨a - 1, by simpa [sub_eq_add_neg] using hZ a ha (-1), le_rfl, by linarith⟩
    refine ⟨b, hb, hab, fun u hu hu' => hu.1.not_ge ?_⟩
    exact hmax ⟨hu', hb1.trans hu.1.le, hu.2⟩ hu.1.le
  have hRper : ∀ a ∈ Z, ∀ m : ℤ, R (a + m) = R a := by
    intro a ha m
    obtain ⟨u, hu, hu'⟩ := ((hR' a ha).and ((Tendsto.eventually
      (show Tendsto (fun u : ℝ => u + (m : ℝ)) (𝓝[>] a) (𝓝[>] (a + m)) from
        tendsto_nhdsWithin_iff.2 ⟨((continuous_add_const (m : ℝ)).tendsto a).mono_left
          nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun v (hv : a < v) =>
            (add_lt_add_iff_right (m : ℝ)).2 hv⟩)
      (hR' _ (hZ a ha m))))).exists
    rw [← hu, ← hu']
    simpa using hper.int_mul m u
  -- the gap of the longest word
  set P := {t ∈ Z | 0 ≤ t ∧ t < 1}
  have hP : P.Finite := (hfin 0 1).subset fun t ht => ⟨⟨ht.2.1, ht.2.2.le⟩, ht.1⟩
  have hred : ∀ t ∈ Z, ∃ m : ℤ, t + (m : ℝ) ∈ P := fun t ht =>
    ⟨-⌊t⌋, hZ t ht _, by push_cast; linarith [Int.floor_le t],
      by push_cast; linarith [Int.lt_floor_add_one t]⟩
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨m₀, hm₀⟩ := hred t₀ ht₀
  obtain ⟨a, ⟨ha, -, -⟩, hmax⟩ := hP.exists_maximalFor (fun t => (R t).norm) P ⟨_, hm₀⟩
  have hle : ∀ t ∈ Z, (R t).norm ≤ (R a).norm := fun t ht => by
    obtain ⟨m, hm⟩ := hred t ht
    by_contra hlt
    have := hmax hm (show (R a).norm ≤ (R (t + m)).norm by rw [hRper t ht m]; omega)
    simp only [hRper t ht m] at this
    exact hlt this
  obtain ⟨b, hb, hab, hb1, hfree⟩ := hnext a ha
  obtain ⟨c, hc, hca, hfree'⟩ := hprev a ha
  have heq := eq_of_norm_mul_mk_le (g := R a)
    (by rw [← hLR a, ← hgap hc ha hca hfree']; exact hle c hc)
    (show (R a * FreeGroup.mk [p b]).norm ≤ (R a).norm by
      conv_lhs => rw [hgap ha hb hab hfree]
      exact hle b hb)
  refine ⟨a, ha, b, hb, hab, lt_of_le_of_ne hb1 fun e => ?_, hfree,
    (congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩
  have h := congrArg Prod.snd heq
  simp [e, hpper a ha] at h

end FloerAnalysis

end
