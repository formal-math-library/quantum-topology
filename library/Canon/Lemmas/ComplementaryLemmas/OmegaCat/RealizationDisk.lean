import Canon.CategoryTheory.Omega.Cell.StrictRealization
import Canon.Lemmas.ComplementaryLemmas.OmegaCat.CubeComplex
import Canon.Lemmas.ComplementaryLemmas.OmegaCat.SuspensionCells

/-!
# The realization of the disks

The unit ball in `ℝⁿ` is a strict realization of the `n`-disk.

## Main definitions

* `ComplementaryLemmas.OmegaCat.diskRealization`
-/

open Metric Set Topology CategoryTheory

namespace ComplementaryLemmas.OmegaCat

/-- The unit ball in `ℝⁿ`. -/
abbrev unitBall (n : ℕ) : Set (Fin n → ℝ) := {x | ∑ i, x i ^ 2 ≤ 1}

/-- The center of the unit ball. -/
def ballCenter (n : ℕ) : unitBall n := ⟨0, by simp⟩

variable {n : ℕ}

/-- The point of the unit ball with first coordinate `s` over the point `p` of the ball of lower
dimension. -/
noncomputable def ballCons (s : ℝ) (hs : |s| ≤ 1) (p : unitBall n) : unitBall (n + 1) :=
  ⟨Fin.cons s (√(1 - s ^ 2) • p.1), by
    have h : 0 ≤ 1 - s ^ 2 := sub_nonneg.2 ((sq_le_one_iff_abs_le_one s).2 hs)
    have h' := mul_le_mul_of_nonneg_left p.2 h
    simp only [Finset.mul_sum] at h'
    simp only [mem_ofPred_eq, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply,
      smul_eq_mul, mul_pow, Real.sq_sqrt h]
    linarith⟩

/-- The first coordinate determines a point if it is `1` or `-1`. -/
theorem ballCons_eq {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) (h : |s| = 1) (hst : s = t)
    (p q : unitBall n) : ballCons s hs p = ballCons t ht q := by
  subst hst
  have h' : 1 - s ^ 2 = 0 := by rw [← sq_abs, h]; norm_num
  refine Subtype.ext ?_
  simp only [ballCons, h', Real.sqrt_zero, zero_smul]

/-- A point determines its first coordinate and, if this is not `1` or `-1`, the point below it. -/
theorem eq_of_ballCons_eq {s t : ℝ} {hs : |s| ≤ 1} {ht : |t| ≤ 1} {p q : unitBall n}
    (h : ballCons s hs p = ballCons t ht q) : s = t ∧ (|s| < 1 → p = q) := by
  obtain ⟨rfl, h'⟩ := Fin.cons_injective2 (α := fun _ => ℝ) (congrArg Subtype.val h)
  refine ⟨rfl, fun hs' => Subtype.ext ((smul_right_injective _ ?_) h')⟩
  exact (Real.sqrt_pos.2 (sub_pos.2 ((sq_lt_one_iff_abs_lt_one s).2 hs'))).ne'

/-- Every point of the unit ball has a first coordinate and lies over a point of the ball of lower
dimension. -/
theorem exists_ballCons (x : unitBall (n + 1)) : ∃ s hs, ∃ p : unitBall n, ballCons s hs p = x := by
  obtain ⟨x, hx⟩ := x
  have hx' : x 0 ^ 2 + ∑ i : Fin n, x i.succ ^ 2 ≤ 1 := by
    rwa [mem_ofPred_eq, Fin.sum_univ_succ] at hx
  have h0 : 0 ≤ ∑ i : Fin n, x i.succ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hs : |x 0| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by linarith)
  obtain hs' | hs' := hs.lt_or_eq
  · have hpos : 0 < 1 - x 0 ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 hs')
    refine ⟨x 0, hs, ⟨(√(1 - x 0 ^ 2))⁻¹ • Fin.tail x, ?_⟩, Subtype.ext ?_⟩
    · simp only [mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hpos.le,
        ← Finset.mul_sum]
      rw [inv_mul_le_iff₀ hpos]
      simp only [Fin.tail]
      linarith
    · simp only [ballCons, smul_inv_smul₀ (Real.sqrt_pos.2 hpos).ne', Fin.cons_self_tail]
  · have h1 : x 0 ^ 2 = 1 := by rw [← sq_abs, hs', one_pow]
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1
      (le_antisymm (by linarith) h0)
    refine ⟨x 0, hs, ballCenter n, Subtype.ext (funext fun i => ?_)⟩
    refine Fin.cases rfl (fun i => ?_) i
    simp only [ballCons, ballCenter, smul_zero, Fin.cons_succ, Pi.zero_apply]
    exact (pow_eq_zero_iff two_ne_zero).1 (h2 i (Finset.mem_univ i)) |>.symm

/-- The first coordinates of the poles of the unit ball. -/
def poleSign (i : Bool) : ℝ := if i then 1 else -1

/-- The first coordinates of the poles have absolute value `1`. -/
theorem abs_poleSign (i : Bool) : |poleSign i| = 1 := by
  cases i <;> norm_num [poleSign]

/-- The poles of the unit ball are different. -/
theorem poleSign_injective : Function.Injective poleSign := by
  rintro (_ | _) (_ | _) h <;> first | rfl | norm_num [poleSign] at h

/-- Real numbers of absolute value `1` are first coordinates of poles. -/
theorem exists_poleSign {s : ℝ} (hs : |s| = 1) : ∃ i, s = poleSign i :=
  (eq_or_eq_neg_of_abs_eq hs).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩

/-- The characteristic maps of the unit ball. -/
noncomputable def diskMap : ∀ n k, DiskGen.{0} n k → (Fin k → ℝ) → unitBall n
  | 0, _, _, _ => ballCenter 0
  | n + 1, 0, i, _ => ballCons (poleSign (ULift.down i)) (abs_poleSign _).le (ballCenter n)
  | n + 1, k + 1, e, x => ballCons (coord x 0) (abs_coord_le x 0) (diskMap n k e (Fin.tail x))

/-- The points of a closed cube. -/
theorem mem_closedBall_succ {k : ℕ} {x : Fin (k + 1) → ℝ} :
    x ∈ closedBall 0 1 ↔ |x 0| ≤ 1 ∧ Fin.tail x ∈ closedBall 0 1 := by
  simp only [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_succ]
  rfl

/-- The points of an open cube. -/
theorem mem_ball_succ {k : ℕ} {x : Fin (k + 1) → ℝ} :
    x ∈ ball 0 1 ↔ |x 0| < 1 ∧ Fin.tail x ∈ ball 0 1 := by
  simp only [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one, Fin.forall_fin_succ]
  rfl

/-- The characteristic maps of the unit ball are continuous on cubes. -/
theorem continuousOn_diskMap : ∀ (n k : ℕ) (e : DiskGen.{0} n k),
    ContinuousOn (diskMap n k e) (closedBall 0 1)
  | 0, _, _ => continuousOn_const
  | n + 1, 0, _ => continuousOn_const
  | n + 1, k + 1, e => by
    refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
    have h₀ : Continuous fun x : Fin (k + 1) → ℝ => coord x 0 := continuous_coord 0
    have h₁ : ContinuousOn (fun x : Fin (k + 1) → ℝ => (diskMap n k e (Fin.tail x)).1)
      (closedBall 0 1) := by
      refine continuous_subtype_val.comp_continuousOn ((continuousOn_diskMap n k e).comp
        (continuous_pi fun i => continuous_apply i.succ).continuousOn fun x hx =>
          (mem_closedBall_succ.1 hx).2)
    refine ContinuousOn.finCons (X := fun _ => ℝ) h₀.continuousOn ?_
    exact (Real.continuous_sqrt.comp (continuous_const.sub (h₀.pow 2))).continuousOn.smul h₁

/-- The first coordinates of the characteristic maps. -/
theorem diskMap_cons {k : ℕ} (e : DiskGen.{0} n k) {r : ℝ} (hr : |r| ≤ 1) (t : Fin k → ℝ) :
    diskMap (n + 1) (k + 1) e (Fin.cons r t) = ballCons r hr (diskMap n k e t) := by
  have hr' := abs_le.1 hr
  have h : coord (Fin.cons r t : Fin (k + 1) → ℝ) 0 = r := by
    rw [coord, dif_pos k.succ_pos]
    exact (congrArg (max (-1)) (min_eq_left hr'.2)).trans (max_eq_right hr'.1)
  simp only [diskMap, h, Fin.tail_cons]

/-- The unit ball is made of cubes. -/
theorem isCubeComplex_diskMap : ∀ n : ℕ, IsCubeComplex (diskMap n)
  | 0 =>
    { eventually_isEmpty := Filter.eventually_atTop.2 ⟨1, fun k hk => ⟨fun e => by
        obtain _ | k := k
        · exact absurd hk (by decide)
        · exact nomatch e⟩⟩
      finite := fun k => by
        obtain _ | k := k
        · exact inferInstanceAs (Finite PUnit)
        · exact inferInstanceAs (Finite PEmpty)
      continuousOn := continuousOn_diskMap 0
      eq_of_eq := fun {k m} e e' s hs t ht h => by
        obtain _ | k := k
        · obtain _ | m := m
          · rw [Subsingleton.elim s t]
            rfl
          · exact nomatch e'
        · exact nomatch e
      boundary := fun k e s hs => by
        obtain _ | k := k
        · exact (exists_abs_eq_one hs).choose.elim0
        · exact nomatch e
      cover := fun x => ⟨0, PUnit.unit, 0, mem_closedBall_self zero_le_one,
        Subtype.ext (Subsingleton.elim _ _)⟩ }
  | n + 1 =>
    have h := isCubeComplex_diskMap n
    { eventually_isEmpty := by
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h.eventually_isEmpty
        refine Filter.eventually_atTop.2 ⟨N + 1, fun k hk => ?_⟩
        obtain _ | k := k
        · exact absurd hk (Nat.not_succ_le_zero N)
        · exact hN k (Nat.le_of_succ_le_succ hk)
      finite := fun k => by
        obtain _ | k := k
        · exact inferInstanceAs (Finite (ULift Bool))
        · exact h.finite k
      continuousOn := continuousOn_diskMap (n + 1)
      eq_of_eq := fun {k m} e e' s hs t ht hst => by
        obtain _ | k := k <;> obtain _ | m := m <;> obtain ⟨h₀, h₁⟩ := eq_of_ballCons_eq hst
        · obtain rfl : e = e' := congrArg ULift.up (poleSign_injective h₀)
          rw [Subsingleton.elim s t]
        · exact absurd (abs_coord_lt ht 0) (h₀ ▸ (abs_poleSign _).not_lt)
        · exact absurd (abs_coord_lt hs 0) (h₀ ▸ (abs_poleSign _).not_lt)
        · have h₂ := h.eq_of_eq e e' (Fin.tail s) (mem_ball_succ.1 hs).2 (Fin.tail t)
            (mem_ball_succ.1 ht).2 (h₁ (abs_coord_lt hs 0))
          obtain rfl : k = m := congrArg Sigma.fst h₂
          obtain ⟨rfl, h₃⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj h₂).2)
          have h₄ : s 0 = t 0 := (coord_of_mem (ball_subset_closedBall hs) 0).symm.trans
            (h₀.trans (coord_of_mem (ball_subset_closedBall ht) 0))
          rw [← Fin.cons_self_tail s, ← Fin.cons_self_tail t, h₃, h₄]
      boundary := fun k e s hs => by
        obtain _ | k := k
        · exact (exists_abs_eq_one hs).choose.elim0
        have hs' := sphere_subset_closedBall hs
        obtain ⟨h₀, h₁⟩ := mem_closedBall_succ.1 hs'
        obtain h₂ | h₂ := h₀.lt_or_eq
        · have h₃ : Fin.tail s ∈ sphere 0 1 := by
            refine mem_sphere.2 ((mem_closedBall.1 h₁).antisymm (not_lt.1 fun h₃ => ?_))
            exact (mem_sphere.1 hs).not_lt (mem_ball.1 (mem_ball_succ.2 ⟨h₂, h₃⟩))
          obtain ⟨m, hm, e', t, ht, ht'⟩ := h.boundary k e _ h₃
          refine ⟨m + 1, Nat.succ_lt_succ hm, e', Fin.cons (s 0) t, mem_closedBall_succ.2 ⟨h₀, ht⟩,
            (diskMap_cons e' h₀ t).trans ?_⟩
          exact (congrArg _ ht').trans ((diskMap_cons (n := n) (k := k) e h₀ _).symm.trans
            (congrArg _ (Fin.cons_self_tail s)))
        · obtain ⟨i, hi⟩ := exists_poleSign h₂
          exact ⟨0, k.succ_pos, ⟨i⟩, 0, mem_closedBall_self zero_le_one, ballCons_eq _ _
            (abs_poleSign i) (hi.symm.trans (coord_of_mem hs' 0).symm) _ _⟩
      cover := fun x => by
        obtain ⟨r, hr, p, rfl⟩ := exists_ballCons x
        obtain ⟨k, e, t, ht, rfl⟩ := h.cover p
        exact ⟨k + 1, e, Fin.cons r t, mem_closedBall_succ.2 ⟨hr, ht⟩, diskMap_cons e hr t⟩ }

/-- The characteristic maps of the unit ball are globes. -/
theorem isGlobe_diskMap : ∀ (n k : ℕ) (e : DiskGen.{0} n k), IsGlobe (diskMap n k e)
  | 0, _, _ => fun _ _ _ _ _ _ _ => rfl
  | _ + 1, 0, _ => fun i => i.elim0
  | n + 1, k + 1, e => fun i s hs t ht h hst => by
    have h₀ : coord s 0 = coord t 0 :=
      (coord_of_mem hs 0).trans ((hst 0 (Fin.zero_le i)).trans (coord_of_mem ht 0).symm)
    obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ i
    · exact ballCons_eq _ _ ((congrArg abs (coord_of_mem hs 0)).trans h) h₀ _ _
    · have := isGlobe_diskMap n k e i (Fin.tail s) (mem_closedBall_succ.1 hs).2 (Fin.tail t)
        (mem_closedBall_succ.1 ht).2 h fun j hj => hst j.succ (Fin.succ_le_succ_iff.2 hj)
      simp only [diskMap, h₀, this]

/-- The first hemisphere and the second hemisphere of a cell of the unit ball. -/
theorem diskMap_snoc {k : ℕ} (e : DiskGen.{0} n (k + 1)) (t : Fin (k + 1) → ℝ) (r : ℝ) :
    diskMap (n + 1) (k + 2) e (Fin.snoc t r) = ballCons (coord t 0) (abs_coord_le t 0)
      (diskMap n (k + 1) e (Fin.snoc (Fin.tail t) r)) := by
  have h₀ := (coord_snoc t r).1 0 k.succ_pos
  have h₁ : Fin.tail (Fin.snoc t r : Fin (k + 2) → ℝ) = Fin.snoc (Fin.tail t) r := by
    conv_lhs => rw [← Fin.cons_self_tail t, ← Fin.cons_snoc_eq_snoc_cons]
    rfl
  simp only [diskMap, h₀, h₁]

/-- The hemispheres of a cell of the unit ball are cells of the unit ball. -/
theorem exists_diskMap_eq : ∀ (n k : ℕ) (e : DiskGen.{0} n (k + 1)),
    (∃ v, diskGenCell n k v = (disk n).str.src k (diskGenCell n (k + 1) e) ∧
        (fun t => diskMap n (k + 1) e (Fin.snoc t (-1))) = diskMap n k v) ∧
      ∃ v, diskGenCell n k v = (disk n).str.tgt k (diskGenCell n (k + 1) e) ∧
        (fun t => diskMap n (k + 1) e (Fin.snoc t 1)) = diskMap n k v
  | 0, _, e => nomatch e
  | n + 1, 0, e => by
    have key (i : Bool) (t : Fin 0 → ℝ) : coord (Fin.snoc t (poleSign i) : Fin 1 → ℝ) 0 =
        poleSign i := by
      rw [(coord_snoc t _).2]
      cases i <;> norm_num [poleSign]
    refine ⟨⟨⟨false⟩, rfl, funext fun t => ballCons_eq _ _ ?_ (key false t) _ _⟩,
      ⟨true⟩, rfl, funext fun t => ballCons_eq _ _ ?_ (key true t) _ _⟩
    · exact (congrArg abs (key false t)).trans (abs_poleSign false)
    · exact (congrArg abs (key true t)).trans (abs_poleSign true)
  | n + 1, k + 1, e => by
    obtain ⟨⟨v, hv, hv'⟩, w, hw, hw'⟩ := exists_diskMap_eq n k e
    have h := diskMap_snoc (n := n) (k := k) e
    exact ⟨⟨v, congrArg SuspCell.cell hv, funext fun t => (h t (-1)).trans
        (congrArg (ballCons _ _) (congrFun hv' (Fin.tail t)))⟩,
      w, congrArg SuspCell.cell hw, funext fun t => (h t 1).trans
        (congrArg (ballCons _ _) (congrFun hw' (Fin.tail t)))⟩

/-- **The unit ball is a strict realization of the disk.** -/
noncomputable def diskRealization (n : ℕ) :
    CategoryTheory.Polygraph.StrictRealization (isFreeOn_disk.{0} n).cellComplex where
  space := TopCat.of (unitBall n)
  t2Space := inferInstanceAs (T2Space (unitBall n))
  cwComplex := (isCubeComplex_diskMap n).cwComplex
  atomEquiv k := Equiv.refl (DiskGen n k)
  isGlobe := isGlobe_diskMap n
  follows_src k e := by
    have h : CategoryTheory.Polygraph.atomCell (isFreeOn_disk.{0} n).cellComplex = diskGenCell n :=
      funext₂ (isFreeOn_disk n).atomCell_cellComplex
    obtain ⟨⟨v, hv, hv'⟩, -⟩ := exists_diskMap_eq n k e
    rw [h, ← hv]
    exact hv' ▸ Follows.atom v
  follows_tgt k e := by
    have h : CategoryTheory.Polygraph.atomCell (isFreeOn_disk.{0} n).cellComplex = diskGenCell n :=
      funext₂ (isFreeOn_disk n).atomCell_cellComplex
    obtain ⟨-, v, hv, hv'⟩ := exists_diskMap_eq n k e
    rw [h, ← hv]
    exact hv' ▸ Follows.atom v

end ComplementaryLemmas.OmegaCat
