/-
Adjoining a vertical strand to a pure braid.
-/
import Canon.Braid.ErasingStrand

/-!
# Adjoining a vertical strand

Adjoining a strand on the right of a pure braid, `Braid.ConfigPureBraidGroup.adjoinStrand`, adds a
vertical strand that the others do not meet: every pure braid is the class of a loop of
configurations that stays to the left of the new point, and this point may then rest.

## Main results

* `Braid.ConfigPureBraidGroup.adjoinStrand_eq_iff`

This file contains lemmas and auxiliary definitions only.
-/

open Function MulOpposite unitInterval

noncomputable section

namespace Braid.ConfigPureBraidGroup

/-- A continuous family of configurations with fixed ends is a homotopy of loops. -/
theorem homotopic_of_family {k : ℕ} {z : TopCat.configurationSpace (Fin k) ℂ} {p q : Path z z}
    (F : I × I → Fin k → ℂ) (hF : ∀ i, Continuous fun x => F x i) (hinj : ∀ x, Injective (F x))
    (h0 : ∀ t, F (0, t) = (p t).1) (h1 : ∀ t, F (1, t) = (q t).1) (hl : ∀ s, F (s, 0) = z.1)
    (hr : ∀ s, F (s, 1) = z.1) : p.Homotopic q :=
  ⟨{  toFun := fun x => ⟨F x, hinj x⟩
      continuous_toFun := UnorderedConfigurationSpace.continuous_tuple hF
      map_zero_left := fun t => Subtype.ext (h0 t)
      map_one_left := fun t => Subtype.ext (h1 t)
      prop' := fun s t ht => by
        rcases ht with rfl | rfl
        · exact Subtype.ext ((hl s).trans (congrArg Subtype.val p.source).symm)
        · exact Subtype.ext ((hr s).trans (congrArg Subtype.val p.target).symm) }⟩

variable {m : ℕ}

/-- The base points are those of one strand less and the point `m + 1`. -/
theorem snoc_orderedBase :
    (Fin.snoc (orderedBase m).1 (slot m) : Fin (m + 1) → ℂ) = (orderedBase (m + 1)).1 := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [orderedBase]
  | cast i => simp [orderedBase]

/-- **A strand that rests on the right of a loop of configurations** is the adjoined strand. -/
theorem adjoinStrand_of_rests {p : Path (orderedBase m) (orderedBase m)}
    {q : Path (orderedBase (m + 1)) (orderedBase (m + 1))} (hp : ∀ t i, ((p t).1 i).re < m + 1)
    (hq : ∀ t, (q t).1 = Fin.snoc (p t).1 (slot m)) :
    adjoinStrand m (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) =
      op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) := by
  have h : ((p.map (adjoinRight m).continuous).cast (adjoinRight_orderedBase m).symm
      (adjoinRight_orderedBase m).symm).Homotopic q := by
    have hl : ∀ w : TopCat.configurationSpace (Fin m) ℂ,
        (adjoinRight m w).1 (Fin.last m) = rightPoint w.1 := fun w =>
      Fin.snoc_last (α := fun _ => ℂ) (rightPoint w.1) w.1
    have hc : Continuous fun x : I × I => rightPoint (p x.2).1 := by
      simp only [← hl]
      exact (UnorderedConfigurationSpace.continuous_entry (M := ℂ) (Fin.last m)).comp
        ((adjoinRight m).continuous.comp (p.continuous.comp continuous_snd))
    have hb : rightPoint (orderedBase m).1 = slot m := by
      rw [← hl, adjoinRight_orderedBase]
      rfl
    have hbase : ∀ (s t : I), p t = orderedBase m → (Fin.snoc (p t).1 (rightPoint (p t).1 +
        (s : ℝ) * (slot m - rightPoint (p t).1)) : Fin (m + 1) → ℂ) = (orderedBase (m + 1)).1 := by
      intro s t ht
      rw [ht, hb, sub_self, mul_zero, add_zero, snoc_orderedBase]
    refine homotopic_of_family (fun x => Fin.snoc (p x.2).1
      (rightPoint (p x.2).1 + (x.1 : ℝ) * (slot m - rightPoint (p x.2).1))) (fun i => ?_)
      (fun x => ?_) (fun t => ?_) (fun t => ?_) (fun s => ?_) fun s => ?_
    · induction i using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        fun_prop
      | cast i =>
        simp only [Fin.snoc_castSucc]
        exact (UnorderedConfigurationSpace.continuous_entry i).comp
          (p.continuous.comp continuous_snd)
    · refine snoc_injective (p x.2).2 fun i h => ?_
      have h1 := convex_Ioi ((p x.2).1 i).re (Set.mem_Ioi.2 (re_lt_rightPoint (p x.2).1 i))
        (Set.mem_Ioi.2 (hp x.2 i)) (sub_nonneg.2 x.1.2.2) x.1.2.1 (sub_add_cancel ..)
      have h2 := congrArg Complex.re h
      simp only [slot, Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re, Complex.natCast_re,
        Complex.one_re] at h2
      simp only [smul_eq_mul, Set.mem_Ioi] at h1
      linarith
    · rw [Set.Icc.coe_zero, Complex.ofReal_zero, zero_mul, add_zero]
      rfl
    · rw [hq, Set.Icc.coe_one, Complex.ofReal_one, one_mul, add_sub_cancel]
    · exact hbase s 0 p.source
    · exact hbase s 1 p.target
  exact congrArg op ((FundamentalGroup.mapOfEq_apply ..).trans (Path.Homotopic.Quotient.eq.2 h))

/-- The real line pushed to the left of `m + 1`, the points up to `m` resting. -/
def pushLeft (m : ℕ) (x : ℝ) : ℝ :=
  min x m + (1 - (1 + max (x - m) 0)⁻¹)

theorem pushLeft_of_le {x : ℝ} (h : x ≤ m) : pushLeft m x = x := by
  simp [pushLeft, h]

theorem pushLeft_lt (x : ℝ) : pushLeft m x < m + 1 := by
  have h : 0 < (1 + max (x - m) 0)⁻¹ := by positivity
  have h' := min_le_right x m
  unfold pushLeft
  linarith

theorem strictMono_pushLeft : StrictMono (pushLeft m) := fun x y h => by
  rcases le_or_gt y m with hy | hy
  · rwa [pushLeft_of_le hy, pushLeft_of_le (h.le.trans hy)]
  · have h1 := min_le_min_right (m : ℝ) h.le
    have h2 : (1 + max (y - m) 0)⁻¹ < (1 + max (x - m) 0)⁻¹ := by
      refine inv_strictAnti₀ (by positivity) (add_lt_add_right (max_lt ?_ ?_) 1) <;>
        rw [max_eq_left (sub_nonneg.2 hy.le)] <;> linarith
    unfold pushLeft
    linarith

/-- **Every loop of configurations can be pushed to the left of a point** on the right of the base
points. -/
theorem exists_homotopic_re_lt (p : Path (orderedBase m) (orderedBase m)) :
    ∃ p' : Path (orderedBase m) (orderedBase m), p.Homotopic p' ∧
      ∀ t i, ((p' t).1 i).re < m + 1 := by
  let f : ℝ → ℂ → ℂ := fun s z => z + ((s * (pushLeft m z.re - z.re) : ℝ) : ℂ)
  have hf : ∀ s : I, Injective (f s) := fun s z w h => by
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [f, Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
      add_zero] at hre him
    refine Complex.ext ?_ him
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt <;>
    · have h1 := convex_Ioi (0 : ℝ) (Set.mem_Ioi.2 (sub_pos.2 hlt))
        (Set.mem_Ioi.2 (sub_pos.2 (strictMono_pushLeft (m := m) hlt))) (sub_nonneg.2 s.2.2) s.2.1
        (sub_add_cancel ..)
      simp only [smul_eq_mul, Set.mem_Ioi] at h1
      linarith
  have hb : ∀ s i, f s ((orderedBase m).1 i) = (orderedBase m).1 i := fun s i => by
    have h : ((orderedBase m).1 i).re ≤ m := by
      have h' : ((i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast i.2
      simpa [orderedBase, slot] using h'
    simp [f, pushLeft_of_le h]
  have hc : Continuous fun x : ℝ × ℂ => f x.1 x.2 := by
    have : ∀ x : ℝ, 1 + max (x - m) 0 ≠ 0 := fun x => by positivity
    unfold f pushLeft
    fun_prop (disch := simp [this])
  have hp : ∀ i, Continuous fun t => (p t).1 i := fun i =>
    (UnorderedConfigurationSpace.continuous_entry i).comp p.continuous
  refine ⟨⟨⟨fun t => ⟨fun i => f 1 ((p t).1 i), (hf 1).comp (p t).2⟩,
    UnorderedConfigurationSpace.continuous_tuple fun i => hc.comp (continuous_const.prodMk (hp i))⟩,
    ?_, ?_⟩, homotopic_of_family (fun x i => f x.1 ((p x.2).1 i)) (fun i => ?_) (fun x => ?_)
      (fun t => ?_) (fun t => ?_) (fun s => ?_) (fun s => ?_), fun t i => ?_⟩
  · exact Subtype.ext (funext fun i => (congrArg (fun w : TopCat.configurationSpace (Fin m) ℂ =>
      f 1 (w.1 i)) p.source).trans (hb 1 i))
  · exact Subtype.ext (funext fun i => (congrArg (fun w : TopCat.configurationSpace (Fin m) ℂ =>
      f 1 (w.1 i)) p.target).trans (hb 1 i))
  · exact hc.comp ((continuous_subtype_val.comp continuous_fst).prodMk ((hp i).comp continuous_snd))
  · exact (hf x.1).comp (p x.2).2
  · funext i
    simp [f]
  · rfl
  · rw [p.source]
    exact funext (hb s)
  · rw [p.target]
    exact funext (hb s)
  · show (f 1 ((p t).1 i)).re < m + 1
    simpa [f] using pushLeft_lt (m := m) ((p t).1 i).re

/-- **Adjoining a strand adds a vertical strand on the right of the others.** The image of a pure
braid is the class of the loops that add to a loop of the braid, on the left of the point `m + 1`, a
strand that rests at this point. -/
theorem adjoinStrand_eq_iff {x : ConfigPureBraidGroup m} {y : ConfigPureBraidGroup (m + 1)} :
    adjoinStrand m x = y ↔ ∃ (p : Path (orderedBase m) (orderedBase m))
      (q : Path (orderedBase (m + 1)) (orderedBase (m + 1))),
      op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = x ∧
        op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) = y ∧
          ∀ t, (∀ i, ((p t).1 i).re < m + 1) ∧ (q t).1 = Fin.snoc (p t).1 (slot m) := by
  refine ⟨?_, fun ⟨p, q, hx, hy, h⟩ => ?_⟩
  · rintro rfl
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath x.unop)
    obtain ⟨p', hpp', hp'⟩ := exists_homotopic_re_lt p
    let q : Path (orderedBase (m + 1)) (orderedBase (m + 1)) :=
      { toFun t := ⟨Fin.snoc (p' t).1 (slot m), snoc_injective (p' t).2 fun i h =>
          (hp' t i).ne (by simp [h, slot])⟩
        continuous_toFun := UnorderedConfigurationSpace.continuous_tuple fun i => by
          induction i using Fin.lastCases with
          | last => simpa using continuous_const
          | cast i =>
            simp only [Fin.snoc_castSucc]
            exact (UnorderedConfigurationSpace.continuous_entry i).comp p'.continuous
        source' := Subtype.ext ((congrArg (fun w : TopCat.configurationSpace (Fin m) ℂ =>
          (Fin.snoc w.1 (slot m) : Fin (m + 1) → ℂ)) p'.source).trans snoc_orderedBase)
        target' := Subtype.ext ((congrArg (fun w : TopCat.configurationSpace (Fin m) ℂ =>
          (Fin.snoc w.1 (slot m) : Fin (m + 1) → ℂ)) p'.target).trans snoc_orderedBase) }
    have hx : op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p')) = x := by
      rw [← Path.Homotopic.Quotient.eq.2 hpp', hp]
      rfl
    exact ⟨p', q, hx, hx ▸ (adjoinStrand_of_rests hp' fun _ => rfl).symm,
      fun t => ⟨hp' t, rfl⟩⟩
  · rw [← hx, ← hy, adjoinStrand_of_rests (fun t => (h t).1) fun t => (h t).2]

end Braid.ConfigPureBraidGroup
