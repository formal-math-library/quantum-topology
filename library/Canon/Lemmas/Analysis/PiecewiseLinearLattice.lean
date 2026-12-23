/-
Piecewise linear functions with integral pieces form a countable free abelian group.
-/
import Canon.Lemmas.Analysis.PiecewiseLinearSelection
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Rat.Denumerable
import Mathlib.GroupTheory.Finiteness
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.LinearCombination

/-!
# Piecewise linear functions on `[0, 2]` with integral pieces

A function on `[0, 2]` that follows lines `t ↦ a t + b` with integers `a`, `b` has all its break
points rational, and is a line plus an integral combination of the functions `t ↦ (t - q)⁺` for
rationals `q` in `(0, 2)`, in exactly one way.  So these functions form a subgroup of a free abelian
group of countable rank.

## Main results

* `PiecewiseLinearLattice.kinkSum`: the line plus the combination of the kinks.
* `PiecewiseLinearLattice.kinkSum_injective`: the presentation is unique.
* `PiecewiseLinearLattice.mem_range_kinkSum`: a continuous selection of integral lines has one.
* `PiecewiseLinearLattice.not_fg_of_forall_exists_not_affine`: a group of piecewise linear
  functions with kinks arbitrarily close to `0` is not finitely generated.
-/

open Set

noncomputable section

namespace PiecewiseLinearLattice

/-- The places where a function with integral pieces can break. -/
abbrev Kink : Type := {q : ℚ // 0 < q ∧ q < 2}

/-- The integral line and the multiplicities of the kinks give a function on `[0, 2]`. -/
def kinkSum : (ℤ × ℤ) × (Kink →₀ ℤ) →+ (Icc (0 : ℝ) 2 → ℝ) where
  toFun x t := x.1.1 * (t : ℝ) + x.1.2 + x.2.sum fun q n => (n : ℝ) * max ((t : ℝ) - q.1) 0
  map_zero' := by funext t; simp
  map_add' x y := by
    funext t
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, Pi.add_apply]
    rw [Finsupp.sum_add_index' (fun q => by simp) fun q m n => by push_cast; ring]
    ring

/-- The value of the function of a line and kinks. -/
theorem kinkSum_apply (x : (ℤ × ℤ) × (Kink →₀ ℤ)) (t : Icc (0 : ℝ) 2) :
    kinkSum x t =
      x.1.1 * (t : ℝ) + x.1.2 + x.2.sum fun q n => (n : ℝ) * max ((t : ℝ) - q.1) 0 :=
  rfl

/-- The line and the multiplicities of the kinks are determined by the function. -/
theorem kinkSum_injective : Function.Injective kinkSum := by
  classical
  rw [injective_iff_map_eq_zero]
  rintro ⟨⟨a, b⟩, c⟩ h
  have hv : ∀ r : ℝ, 0 ≤ r → r ≤ 2 →
      (a : ℝ) * r + b + c.sum (fun q n => (n : ℝ) * max (r - q.1) 0) = 0 :=
    fun r h0 h2 => congrFun h ⟨r, h0, h2⟩
  have hle : ∀ r : ℝ, (∀ q ∈ c.support, r ≤ q.1) →
      c.sum (fun q n => (n : ℝ) * max (r - q.1) 0) = 0 :=
    fun r hr => Finset.sum_eq_zero fun q hq => by
      simp only
      rw [max_eq_right (by linarith [hr q hq]), mul_zero]
  have hb : (b : ℝ) = 0 := by
    have := hv 0 le_rfl zero_le_two
    rw [hle 0 fun q _ => by exact_mod_cast q.2.1.le] at this
    simpa using this
  obtain rfl | hc := eq_or_ne c 0
  · have ha := hv 2 zero_le_two le_rfl
    simp only [Finsupp.sum_zero_index, hb] at ha
    exact Prod.ext (Prod.ext (by exact_mod_cast (show (a : ℝ) = 0 by linarith))
      (by exact_mod_cast hb)) rfl
  exfalso
  obtain ⟨q₀, hq₀, hmin⟩ :=
    Finset.exists_min_image c.support (fun q : Kink => q.1) (Finsupp.support_nonempty_iff.2 hc)
  have hp : (0 : ℝ) < q₀.1 := by exact_mod_cast q₀.2.1
  have hp2 : ((q₀.1 : ℚ) : ℝ) < 2 := by exact_mod_cast q₀.2.2
  have ha : (a : ℝ) = 0 := by
    have := hv q₀.1 hp.le hp2.le
    rw [hle _ fun q hq => by exact_mod_cast hmin q hq, hb] at this
    simpa [hp.ne'] using this
  obtain ⟨r, hr, hr2, hrq⟩ : ∃ r : ℝ, (q₀.1 : ℝ) < r ∧ r ≤ 2 ∧
      ∀ q ∈ c.support.erase q₀, r ≤ q.1 := by
    rcases (c.support.erase q₀).eq_empty_or_nonempty with he | he
    · exact ⟨2, hp2, le_rfl, by simp [he]⟩
    · obtain ⟨q₁, hq₁, hq₁'⟩ := Finset.exists_min_image _ (fun q : Kink => q.1) he
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hq₁
      refine ⟨q₁.1, ?_, by exact_mod_cast q₁.2.2.le, fun q hq => by exact_mod_cast hq₁' q hq⟩
      exact_mod_cast lt_of_le_of_ne (hmin q₁ hmem) fun e => hne (Subtype.ext e.symm)
  have := hv r (hp.le.trans hr.le) hr2
  rw [Finsupp.sum, Finset.sum_eq_single q₀ (fun q hq hne => by
    rw [max_eq_right (by linarith [hrq q (Finset.mem_erase.2 ⟨hne, hq⟩)]), mul_zero])
    (fun h' => absurd hq₀ h'), max_eq_left (by linarith), ha, hb] at this
  have h3 : (c q₀ : ℝ) = 0 := by
    simpa [(sub_pos.2 hr).ne'] using this
  exact Finsupp.mem_support_iff.1 hq₀ (by exact_mod_cast h3)

/-- Two lines that agree at two points are equal. -/
private theorem line_eq {a b a' b' x y : ℝ} (hxy : x ≠ y) (hx : a * x + b = a' * x + b')
    (hy : a * y + b = a' * y + b') : a = a' ∧ b = b' := by
  have : (a - a') * (x - y) = 0 := by linear_combination hx - hy
  have ha : a = a' := sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hxy))
  subst ha
  exact ⟨rfl, by linarith⟩

/-- A continuous function on the line that is an integral line between consecutive points of a
finite subset of `(0, 2)` is a line plus kinks on `[0, 2]`. -/
private theorem exists_kinkSum_eq (P : Finset ℝ) (hP : ∀ p ∈ P, p ∈ Ioo (0 : ℝ) 2) (F : ℝ → ℝ)
    (h : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 2 → Disjoint (Ioo u v) (↑P) →
      ∃ a b : ℤ, EqOn F (fun t => (a : ℝ) * t + b) (Icc u v)) :
    ∃ x, ∀ t : Icc (0 : ℝ) 2, kinkSum x t = F t := by
  classical
  induction P using Finset.strongInduction generalizing F with
  | H P ih =>
  rcases P.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨a, b, hab⟩ := h 0 2 le_rfl two_pos le_rfl (by simp)
    exact ⟨((a, b), 0), fun t => by rw [hab t.2]; simp [kinkSum_apply]⟩
  obtain ⟨p, hp, hmax⟩ := P.exists_max_image id hne
  obtain ⟨hp0, hp2⟩ := hP p hp
  set Q : Finset ℝ := insert 0 (P.erase p) with hQ
  obtain ⟨u, hu, humax⟩ := Q.exists_max_image id ⟨0, Finset.mem_insert_self _ _⟩
  have hu0 : 0 ≤ u := humax 0 (Finset.mem_insert_self _ _)
  have hup : u < p := by
    rcases Finset.mem_insert.1 hu with rfl | hu'
    · exact hp0
    · exact lt_of_le_of_ne (hmax u (Finset.mem_of_mem_erase hu')) (Finset.ne_of_mem_erase hu')
  have hleft : Disjoint (Ioo u p) (↑P) := disjoint_left.2 fun r hr hrP =>
    (not_le.2 hr.1) (humax r (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hr.2.ne, hrP⟩)))
  have hright : Disjoint (Ioo p 2) (↑P) := disjoint_left.2 fun r hr hrP =>
    (not_le.2 hr.1) (hmax r hrP)
  obtain ⟨a, b, hab⟩ := h u p hu0 hup hp2.le hleft
  obtain ⟨a', b', hab'⟩ := h p 2 hp0.le hp2 le_rfl hright
  have hpp : (a : ℝ) * p + b = a' * p + b' :=
    (hab (right_mem_Icc.2 hup.le)).symm.trans (hab' (left_mem_Icc.2 hp2.le))
  set g : ℝ → ℝ := fun t => F t - ((a' : ℝ) - a) * max (t - p) 0 with hg
  have hg' : ∀ s v : ℝ, 0 ≤ s → s < v → v ≤ 2 → Disjoint (Ioo s v) (↑(P.erase p)) →
      ∃ i j : ℤ, EqOn g (fun t => (i : ℝ) * t + j) (Icc s v) := by
    intro s v hs hsv hv hd
    by_cases hpm : p ∈ Ioo s v
    · have hus : u ≤ s := by
        rcases Finset.mem_insert.1 hu with rfl | hu'
        · exact hs
        · by_contra hlt
          exact disjoint_left.1 hd ⟨not_le.1 hlt, hup.trans hpm.2⟩ hu'
      refine ⟨a, b, fun t ht => ?_⟩
      simp only [hg]
      rcases le_total t p with htp | htp
      · rw [hab ⟨hus.trans ht.1, htp⟩, max_eq_right (by linarith), mul_zero, sub_zero]
      · rw [hab' ⟨htp, ht.2.trans hv⟩, max_eq_left (by linarith)]
        linear_combination -hpp
    · have hd' : Disjoint (Ioo s v) (↑P) := disjoint_left.2 fun r hr hrP => by
        by_cases hrp : r = p
        · exact hpm (hrp ▸ hr)
        · exact disjoint_left.1 hd hr (Finset.mem_erase.2 ⟨hrp, hrP⟩)
      obtain ⟨i, j, hij⟩ := h s v hs hsv hv hd'
      rcases le_or_gt v p with hvp | hpv
      · refine ⟨i, j, fun t ht => ?_⟩
        simp only [hg]
        rw [hij ht, max_eq_right (by linarith [ht.2]), mul_zero, sub_zero]
      · have hps : p ≤ s := by
          by_contra hlt
          exact hpm ⟨not_le.1 hlt, hpv⟩
        refine ⟨i - (a' - a), j + (b - b'), fun t ht => ?_⟩
        simp only [hg]
        rw [hij ht, max_eq_left (by linarith [ht.1])]
        push_cast
        linear_combination -hpp
  obtain ⟨x, hx⟩ := ih (P.erase p) (Finset.erase_ssubset hp)
    (fun r hr => hP r (Finset.mem_of_mem_erase hr)) g hg'
  by_cases ha : a' = a
  · exact ⟨x, fun t => by rw [hx t]; simp [hg, ha]⟩
  set q : ℚ := (b - b' : ℤ) / (a' - a : ℤ)
  have hq : (q : ℝ) = p := by
    simp only [q]
    push_cast
    have : ((a' : ℝ) - a) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast ha)
    field_simp
    linarith
  have hqI : 0 < q ∧ q < 2 :=
    ⟨by exact_mod_cast hq ▸ hp0, by exact_mod_cast hq ▸ hp2⟩
  refine ⟨x + ((0, 0), Finsupp.single ⟨q, hqI⟩ (a' - a)), fun t => ?_⟩
  rw [map_add, Pi.add_apply, hx t, kinkSum_apply, Finsupp.sum_single_index (by simp)]
  simp [hg, hq]

/-- **Continuous selections of integral lines are lines plus kinks.** -/
theorem mem_range_kinkSum {f : Icc (0 : ℝ) 2 → ℝ} (hf : Continuous f) (L : Finset (ℤ × ℤ))
    (h : ∀ t : Icc (0 : ℝ) 2, ∃ l ∈ L, f t = (l.1 : ℝ) * t + l.2) : f ∈ kinkSum.range := by
  classical
  obtain ⟨-, P, hP⟩ := mem_piecewiseLinearFunctions_of_selection hf
    (L.image fun l : ℤ × ℤ => ((l.1 : ℝ), (l.2 : ℝ))) fun t => by
      obtain ⟨l, hl, ht⟩ := h t
      exact ⟨_, Finset.mem_image_of_mem _ hl, ht⟩
  set F : ℝ → ℝ := IccExtend zero_le_two f
  have hF : Continuous F := hf.Icc_extend'
  have hFf : ∀ r (hr : r ∈ Icc (0 : ℝ) 2), F r = f ⟨r, hr⟩ :=
    fun r hr => IccExtend_of_mem zero_le_two f hr
  obtain ⟨x, hx⟩ := exists_kinkSum_eq (P.filter fun p => p ∈ Ioo (0 : ℝ) 2)
    (fun p hp => (Finset.mem_filter.1 hp).2) F fun u v hu huv hv hd => by
    obtain ⟨m, c, hmc⟩ := hP u v <| disjoint_left.2 fun r hr hrP => disjoint_left.1 hd hr <|
      Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hrP, hu.trans_lt hr.1, hr.2.trans_le hv⟩)
    have hsub : ∀ r ∈ Ioo u v, r ∈ Icc (0 : ℝ) 2 := fun r hr =>
      ⟨hu.trans hr.1.le, hr.2.le.trans hv⟩
    have hl : ∀ r ∈ Ioo u v, ∃ l ∈ L, m * r + c = (l.1 : ℝ) * r + l.2 := fun r hr => by
      obtain ⟨l, hl, ht⟩ := h ⟨r, hsub r hr⟩
      exact ⟨l, hl, (hmc _ hr).symm.trans ht⟩
    choose ! g hgL hg using hl
    obtain ⟨r₁, hr₁, r₂, hr₂, hne, heq⟩ :=
      (Ioo_infinite huv).exists_ne_map_eq_of_mapsTo hgL L.finite_toSet
    obtain ⟨rfl, rfl⟩ := line_eq hne (hg r₁ hr₁) (heq ▸ hg r₂ hr₂)
    refine ⟨(g r₁).1, (g r₁).2, ?_⟩
    rw [← closure_Ioo huv.ne]
    exact EqOn.closure (fun r hr => by rw [hFf r (hsub r hr)]; exact hmc _ hr) hF (by fun_prop)
  exact ⟨x, funext fun t => (hx t).trans (hFf t t.2)⟩

/-- The functions that are affine on `[0, ε]`. -/
private def affineNearZero (ε : ℝ) : AddSubgroup (Icc (0 : ℝ) 2 → ℝ) where
  carrier := {f | ∃ m c : ℝ, ∀ t : Icc (0 : ℝ) 2, (t : ℝ) ≤ ε → f t = m * t + c}
  zero_mem' := ⟨0, 0, fun t _ => by simp⟩
  add_mem' := by
    rintro f g ⟨m, c, hf⟩ ⟨m', c', hg⟩
    exact ⟨m + m', c + c', fun t ht => by rw [Pi.add_apply, hf t ht, hg t ht]; ring⟩
  neg_mem' := by
    rintro f ⟨m, c, hf⟩
    exact ⟨-m, -c, fun t ht => by rw [Pi.neg_apply, hf t ht]; ring⟩

/-- A piecewise linear function on `[0, 2]` is affine on some `[0, ε]`. -/
theorem exists_affine_near_zero {f : Icc (0 : ℝ) 2 → ℝ} (hf : f ∈ piecewiseLinearFunctions 0 2) :
    ∃ ε > 0, ∃ m c : ℝ, ∀ t : Icc (0 : ℝ) 2, (t : ℝ) ≤ ε → f t = m * t + c := by
  classical
  obtain ⟨hc, P, hP⟩ := hf
  obtain ⟨ε, hε, hεP, hε2⟩ : ∃ ε > 0, (∀ p ∈ P, 0 < p → ε ≤ p) ∧ ε ≤ (2 : ℝ) := by
    set Q := insert (2 : ℝ) (P.filter fun p => 0 < p)
    obtain ⟨ε, hε, hmin⟩ := Q.exists_min_image id ⟨2, Finset.mem_insert_self _ _⟩
    refine ⟨ε, ?_, fun p hp h0 => hmin p (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hp, h0⟩)),
      hmin 2 (Finset.mem_insert_self _ _)⟩
    rcases Finset.mem_insert.1 hε with rfl | h'
    · exact two_pos
    · exact (Finset.mem_filter.1 h').2
  obtain ⟨m, c, hmc⟩ := hP 0 ε (disjoint_left.2 fun r hr hrP => (not_le.2 hr.2) (hεP r hrP hr.1))
  refine ⟨ε, hε, m, c, fun t ht => ?_⟩
  have hEq : EqOn (IccExtend zero_le_two f) (fun r => m * r + c) (closure (Ioo 0 ε)) :=
    EqOn.closure (fun r hr => by
      rw [IccExtend_of_mem zero_le_two f ⟨hr.1.le, hr.2.le.trans hε2⟩]
      exact hmc _ hr) hc.Icc_extend' (by fun_prop)
  rw [closure_Ioo hε.ne] at hEq
  rw [← IccExtend_val zero_le_two f t]
  exact hEq ⟨t.2.1, ht⟩

/-- A group of piecewise linear functions some of which bend in every interval `[0, ε]` is not
finitely generated. -/
theorem not_fg_of_forall_exists_not_affine {H : AddSubgroup (Icc (0 : ℝ) 2 → ℝ)}
    (hH : H ≤ piecewiseLinearFunctions 0 2)
    (h : ∀ ε > 0, ∃ f ∈ H, ¬ ∃ m c : ℝ, ∀ t : Icc (0 : ℝ) 2, (t : ℝ) ≤ ε → f t = m * t + c) :
    ¬ H.FG := by
  rintro ⟨S, rfl⟩
  choose! ε hε m c hmc using fun f (hf : f ∈ S) =>
    exists_affine_near_zero (hH (AddSubgroup.subset_closure hf))
  obtain ⟨e, he, heS⟩ : ∃ e > 0, ∀ f ∈ S, e ≤ ε f := by
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨f₀, hf₀, hmin⟩ := S.exists_min_image ε hS
      exact ⟨ε f₀, hε f₀ hf₀, hmin⟩
  obtain ⟨f, hf, hne⟩ := h e he
  refine hne ?_
  have : AddSubgroup.closure (↑S : Set (Icc (0 : ℝ) 2 → ℝ)) ≤ affineNearZero e :=
    (AddSubgroup.closure_le _).2 fun g hg =>
      ⟨m g, c g, fun t ht => hmc g hg t (ht.trans (heS g hg))⟩
  exact this hf

end PiecewiseLinearLattice

end
