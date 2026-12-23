import Canon.CobordismSingularities.Structured.Proofs.Extend.Approximation.Defs
import Canon.CobordismSingularities.Structured.Proofs.Extend.BandFacts
import Canon.CobordismSingularities.Structured.Proofs.Extend.Flat
import Canon.CobordismSingularities.Structured.Proofs.Extend.Straight

/-!
# The inverse of a wall in the bands

In a flat bordism with straight walls below the codimension `i + 1` the free part of the wall at a
point with a small radial coordinate is the free part at a point of the deeper stratum changed as
the vector of the link is.  Points of the stratum with the same squashed point have one label and
the same free parts of the walls.

## Main results

* `CobordismSingularities.Extend.exists_band_source`: the product in the bands.
* `CobordismSingularities.Extend.wallFun_eq_of_squashPoint_eq`: the squashed point suffices.
-/

open Bundle Function HigherBord Set

noncomputable section

namespace CobordismSingularities.Extend

variable {n k i : ℕ}

/-- The free part keeps the coordinates that the link uses. -/
theorem freePart_eq_indicator (h : i ≤ k) (x : ℕ → ℝ) :
    freePart k i x = (range (linkCoord k i)).indicator x := by
  classical
  funext c
  by_cases hc : c ∈ range (linkCoord k i)
  · obtain ⟨d, rfl⟩ := hc
    rw [freePart, linkEmb_apply_linkCoord h, indicator_of_mem (mem_range_self d)]
    rfl
  · rw [freePart, linkEmb_eq_zero fun d hd => hc ⟨d, hd⟩, indicator_of_notMem hc]

/-- The free part is additive. -/
theorem freePart_add (h : i ≤ k) (x y : ℕ → ℝ) :
    freePart k i (x + y) = freePart k i x + freePart k i y := by
  simp only [freePart_eq_indicator h, indicator_add']

/-- The free part commutes with multiples. -/
theorem freePart_smul (h : i ≤ k) (t : ℝ) (x : ℕ → ℝ) :
    freePart k i (t • x) = t • freePart k i x := by
  funext c
  simp only [freePart_eq_indicator h, Pi.smul_apply]
  exact congrFun (indicator_const_smul (range (linkCoord k i)) t x) c

/-- A coordinate vector moved. -/
theorem linkEmb_single (h : i ≤ k) (d : ℕ) (a : ℝ) :
    linkEmb k i (Pi.single d a) = Pi.single (linkCoord k i d) a := by
  funext c
  by_cases hc : ∃ e, linkCoord k i e = c
  · obtain ⟨e, rfl⟩ := hc
    rw [linkEmb_apply_linkCoord h]
    rcases eq_or_ne e d with rfl | he
    · simp
    · rw [Pi.single_eq_of_ne he, Pi.single_eq_of_ne ((linkCoord_injective h).ne he)]
  · rw [linkEmb_eq_zero fun e he => hc ⟨e, he⟩, Pi.single_eq_of_ne fun he => hc ⟨d, he.symm⟩]

/-- The squashing identifies two numbers only when they have one absolute value or are small. -/
theorem abs_eq_or_le_of_squashCoord_eq {W a a' : ℝ} (hW : 0 < W)
    (h : squashCoord W a = squashCoord W a') : |a| = |a'| ∨ |a| ≤ W / 2 ∧ |a'| ≤ W / 2 := by
  have key : ∀ {x y : ℝ}, W / 2 < |x| → |y| < |x| → squashCoord W y < squashCoord W x := by
    intro x y hx hy
    have hpos : 0 < Real.smoothTransition (4 * (x / W) ^ 2 - 1) := by
      refine Real.smoothTransition.pos_of_pos ?_
      have : 1 < 4 * (x / W) ^ 2 := by
        rw [show 4 * (x / W) ^ 2 = (2 * |x| / W) ^ 2 by
          rw [div_pow, div_pow, mul_pow, sq_abs]; ring]
        exact one_lt_pow₀ ((one_lt_div hW).2 (by linarith)) two_ne_zero
      linarith
    refine (mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone ?_)
      (abs_nonneg y)).trans_lt (mul_lt_mul_of_pos_right hy hpos)
    have : (y / W) ^ 2 ≤ (x / W) ^ 2 := by
      rw [sq_le_sq, abs_div, abs_div]
      exact div_le_div_of_nonneg_right hy.le (abs_nonneg _)
    linarith
  rcases lt_trichotomy |a| |a'| with h' | h' | h'
  · refine Or.inr ⟨?_, ?_⟩ <;> by_contra h2
    · exact (key (lt_of_lt_of_le (not_le.1 h2) h'.le) h').ne h
    · exact (key (not_le.1 h2) h').ne h
  · exact Or.inl h'
  · refine Or.inr ⟨?_, ?_⟩ <;> by_contra h2
    · exact (key (not_le.1 h2) h').ne h.symm
    · exact (key (lt_of_lt_of_le (not_le.1 h2) h'.le) h').ne h.symm

/-- Squashing is continuous. -/
theorem continuous_squashPoint {l : ℕ} (W : ℝ) :
    Continuous (squashPoint k i W : TotalInf n l → TotalInf n l) := by
  refine (continuous_pi fun c => ?_).prodMk continuous_snd
  have hc : Continuous fun y : TotalInf n l => y.1 c := (continuous_apply c).comp continuous_fst
  by_cases h : c < k - (i + 1)
  · simp only [if_pos h]
    exact (continuous_abs.comp hc).mul (Real.smoothTransition.continuous.comp
      ((continuous_const.mul ((hc.div_const W).pow 2)).sub continuous_const))
  · simpa only [if_neg h] using hc

section Tuple

variable {m l : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k} {i : Fin k}
  {p : X.toStructured.Tuple m K l} {W : ℝ} {β : Fin m}

/-- **The product in the bands.** A source whose wall point has the radial coordinate of a deeper
codimension below the width comes with a source of the deeper stratum: its free part is the
projection of that of the wall, and the difference from the vector of the link is the same. -/
theorem exists_band_source (hflat : IsFlat W p) (hW : 0 < W) (hs : IsStraightBelow X i p)
    (hX : ∀ i x, X.IsLink i x) (hkn : k ≤ n) (m' : Fin (i : ℕ)) {j : Fin ((i : ℕ) + 1)}
    (hj : j ≤ m'.castSucc) {q : FamilyVector n l × PointVector}
    (hq : q ∈ wallSource p i j β) (hlt : (wallFun p i j β q).1 (radialCoord k m') < W) :
    ∃ eS : PointVector, (q.1, eS) ∈ wallSource p i m'.succ β ∧
      ((linkSlots k i m').indicator (freePart k i (wallFun p i j β q).1) =
          freePart k i (wallFun p i m'.succ β (q.1, eS)).1 ∧
        (linkSlots k i m').indicator (freePart k i (wallFun p i j β q).2) =
          freePart k i (wallFun p i m'.succ β (q.1, eS)).2) ∧
      (linkEmb k i q.2.1 - freePart k i (wallFun p i j β q).1 =
          linkEmb k i eS.1 - freePart k i (wallFun p i m'.succ β (q.1, eS)).1 ∧
        linkEmb k i q.2.2 - freePart k i (wallFun p i j β q).2 =
          linkEmb k i eS.2 - freePart k i (wallFun p i m'.succ β (q.1, eS)).2) ∧
      linkEmb k i q.2.1 (radialCoord k m') = (wallFun p i j β q).1 (radialCoord k m') := by
  obtain ⟨j, rfl⟩ : ∃ j' : Fin ((m' : ℕ) + 1), j'.castLE (Nat.succ_le_succ m'.isLt.le) = j :=
    ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩
  set jj := j.castLE (Nat.succ_le_succ m'.isLt.le)
  let i₁ : Fin k := m'.castLE i.isLt.le
  have hm := m'.isLt
  have hi := i.isLt
  have hreg := isRegularLink_toStructured hkn hX
  obtain ⟨zS, hS, zE, hE, hlab, rfl⟩ := id hq
  obtain ⟨v, hv⟩ := (hreg i jj).full zE hE 0 zS.2 hlab.symm
  have hz := mem_strata_of_mem_link (p := p) (β := β) hS hv
  -- the collar of the deeper stratum
  obtain ⟨zS', hS', zE', hE', y, hy, a, b, ha, hzE', hpt, hvec, hval⟩ :=
    (hflat.collared i₁ j β (wallImage p i jj β (zS.1, zE.1.1), v) hlt).1 hz
  rw [hs i₁ j β hm] at hy
  obtain ⟨s, -, hsw⟩ := hy
  obtain rfl : s = (zS'.1, zE'.1.1) := congrArg Prod.fst hsw
  obtain rfl : productPoint k i₁ (zS'.1.1.1, zS'.1.2.1) zE'.1.1 = y := congrArg Prod.snd hsw
  have hC : radialCoord k i ∈ stratumCoords k ((m' : ℕ) + 1) := by
    left
    simp only [radialCoord]
    omega
  have hemb : ∀ (v : ℕ → ℝ) (c : ℕ), c ∈ stratumCoords k ((m' : ℕ) + 1) → linkEmb k m' v c = 0 :=
    fun v c hc => linkEmb_eq_zero
      (fun d hd => ((mem_range_linkCoord (hm.trans hi)).1 ⟨d, hd⟩).1 hc) _
  have hne : ∀ (c : ℕ), c ∈ stratumCoords k ((m' : ℕ) + 1) → c ≠ radialCoord k m' := fun c hc h =>
    radialCoord_notMem_stratumCoords (hm.trans hi) (h ▸ hc)
  have hw1 : (wallFun p i jj β (zS.1, zE.1.1)).1 =
      Pi.single (radialCoord k m') a + (linkEmb k m' zE'.1.1.1 + zS'.1.1.1) :=
    (congrArg Prod.fst hpt :)
  have hw2 : (wallFun p i jj β (zS.1, zE.1.1)).2 =
      Pi.single (radialCoord k m') b + (linkEmb k m' zE'.1.1.2 + zS'.1.2.1) :=
    (congrArg Prod.fst hvec :)
  have hon : ∀ c, c ∈ stratumCoords k ((m' : ℕ) + 1) →
      (wallFun p i jj β (zS.1, zE.1.1)).1 c = zS'.1.1.1 c ∧
      (wallFun p i jj β (zS.1, zE.1.1)).2 c = zS'.1.2.1 c := fun c hc => by
    rw [hw1, hw2]
    simp [hne c hc, hemb _ c hc]
  obtain ⟨hp1, hp2, hr1, hr2⟩ := wallFun_proj hq
  obtain ⟨zS₀, hS₀, eS, heS, hq₀, he₀⟩ := exists_mem_link_of_mem_strata (p := p) (i := i)
    (j := m'.succ) (β := β) (z := zS') hS' ((hon _ hC).1.symm.trans hr1)
    ((hon _ hC).2.symm.trans hr2)
  have hy₀ : wallFun p i m'.succ β (zS₀.1, eS) = (zS'.1.1.1, zS'.1.2.1) :=
    Prod.ext (congrArg (fun y => y.1.1) he₀ :) (congrArg (fun y => y.2.1) he₀ :)
  obtain ⟨hp1', hp2', -, -⟩ := wallFun_proj hq₀
  rw [hy₀] at hp1' hp2'
  have hsub : stratumCoords k ((i : ℕ) + 1) ⊆ stratumCoords k ((m' : ℕ) + 1) :=
    stratumCoords_anti (by omega)
  have h0 : zS₀.1 = zS.1 := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · rw [← hp1, ← hp1']
      refine indicator_congr fun c hc => ?_
      exact (hon c (hsub hc)).1.symm
    · exact (congrArg (fun y => y.1.2) he₀ :).trans (congrArg Prod.snd hpt :).symm
    · rw [← hp2, ← hp2']
      refine indicator_congr fun c hc => ?_
      exact (hon c (hsub hc)).2.symm
    · exact (congrArg (fun y => y.2.2) he₀ :).trans (congrArg Prod.snd hvec :).symm
  -- the nesting
  have haW : a < W := by
    have : (wallFun p i jj β (zS.1, zE.1.1)).1 (radialCoord k m') = a := by
      rw [hw1]
      have h1 : linkEmb k m' zE'.1.1.1 (radialCoord k m') = 0 :=
        linkEmb_eq_zero (fun q => linkCoord_ne_radialCoord (hm.trans hi) q) _
      have h2 : zS'.1.1.1 (radialCoord k m') = 0 :=
        (p.2.2.1 _ β zS' hS' _ (radialCoord_notMem_stratumCoords (hm.trans hi))).1
      simp [h1, h2]
    exact this ▸ hlt
  have hwall : (((zS₀.2.proj, eS), zE'.1.1), productPoint i m' eS zE'.1.1) ∈
      X.toStructured.linkWall i m' j := by
    obtain ⟨z, hzl, hze, -, hzv⟩ := id heS
    obtain ⟨zl, hzl', hzle, -, -⟩ := id hE'
    refine ⟨z, hzl, hze, zl, ?_, hzle, rfl⟩
    have hl : zE'.1.2.2.proj = z.2.proj := by rw [hzE', show z.2 = zS'.2 from hzv]
    exact hl ▸ hzl'
  have hyS' : ((((Pi.single (radialCoord k i) 0 + (wallFun p i m'.succ β (zS₀.1, eS)).1,
        zS₀.1.1.2), (Pi.single (radialCoord k i) 0 +
          (wallFun p i m'.succ β (zS₀.1, eS)).2, zS₀.1.2.2)), zE'.1.1),
      productPoint k i₁ (zS'.1.1.1, zS'.1.2.1) zE'.1.1) ∈ p.walls i₁ j β := by
    rw [hs i₁ j β hm]
    refine ⟨(zS'.1, zE'.1.1), ⟨zS', hS', zE', hE', by rw [hzE'], rfl⟩, ?_⟩
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    rw [← he₀]
    simp [wallImage]
  have hnest := hflat.nested i m' j β zS₀ hS₀ ((eS, (0, zS₀.2)), zS'.2) heS
    (wallFun p i m'.succ β (zS₀.1, eS)) zE'.1.1 _ (productPoint i m' eS zE'.1.1) 0 a 0 b le_rfl
    hW ha haW rfl (mem_walls_iff.2 ⟨hq₀, rfl⟩) hyS' hwall
  obtain ⟨hq₁, hval₁⟩ := mem_walls_iff.1 hnest
  rw [h0] at hq₁ hval₁ hq₀ hy₀
  have hsame : zE.1.1 = cornerPoint i m' a b eS zE'.1.1 := by
    refine (congrArg (fun x : FamilyVector n l × PointVector => x.2)
      (injOn_wallImage hq₁ hq (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)))).symm
    · show (wallFun p i jj β _).1 = (wallFun p i jj β _).1
      rw [hval₁, hw1]
      simp only [Pi.single_zero, sub_zero, productPoint]
      rfl
    · show (wallFun p i jj β _).2 = (wallFun p i jj β _).2
      rw [hval₁, hw2]
      simp only [Pi.single_zero, sub_zero, productPoint]
      rfl
  -- the conclusions
  refine ⟨eS, hq₀, ?_, ?_, ?_⟩
  · have hslot : ∀ c, c ∈ linkSlots k i m' → c ∈ range (linkCoord k i) := fun c hc =>
      linkSlots_subset_range hi m' hc
    simp only [hy₀, freePart_eq_indicator hi.le, indicator_indicator]
    have hns : ∀ c, c ∉ linkSlots k i m' → c ∈ range (linkCoord k i) →
        c ∉ stratumCoords k ((m' : ℕ) + 1) := fun c hc hr h => hc ⟨h, by
      obtain ⟨h1, h2⟩ := (mem_range_linkCoord hi).1 hr
      simp [h1, h2]⟩
    constructor <;> funext c <;> by_cases hc : c ∈ linkSlots k i m'
    · rw [indicator_of_mem (show c ∈ linkSlots k i m' ∩ range (linkCoord k i) from
          ⟨hc, hslot c hc⟩),
        indicator_of_mem (hslot c hc)]
      exact (hon c hc.1).1
    · rw [indicator_of_notMem fun h => hc h.1]
      by_cases hr : c ∈ range (linkCoord k i)
      · rw [indicator_of_mem hr]
        exact (p.2.2.1 _ β zS' hS' c (hns c hc hr)).1.symm
      · rw [indicator_of_notMem hr]
    · rw [indicator_of_mem (show c ∈ linkSlots k i m' ∩ range (linkCoord k i) from
          ⟨hc, hslot c hc⟩),
        indicator_of_mem (hslot c hc)]
      exact (hon c hc.1).2
    · rw [indicator_of_notMem fun h => hc h.1]
      by_cases hr : c ∈ range (linkCoord k i)
      · rw [indicator_of_mem hr]
        exact (p.2.2.1 _ β zS' hS' c (hns c hc hr)).2.symm
      · rw [indicator_of_notMem hr]
  · have hrad : linkCoord k i (radialCoord i m') = radialCoord k m' :=
      Collar.linkCoord_radialCoord hm hi.le
    have hfix : ∀ (t : ℝ) (x : ℕ → ℝ), freePart k i (Pi.single (radialCoord k m') t) =
          Pi.single (radialCoord k m') t ∧
        freePart k i (linkEmb k m' x) = linkEmb k m' x := fun t x => by
      refine ⟨?_, ?_⟩
      · rw [← hrad, ← linkEmb_single hi.le]
        exact congrArg (linkEmb k i) (funext fun c => linkEmb_apply_linkCoord hi.le _ c)
      · rw [← linkEmb_linkEmb hm hi.le]
        exact congrArg (linkEmb k i) (funext fun c => linkEmb_apply_linkCoord hi.le _ c)
    constructor
    · rw [hw1, hy₀, hsame]
      simp only [cornerPoint, productPoint, linkEmb_add hi.le, freePart_add hi.le,
        linkEmb_single hi.le, linkEmb_linkEmb hm hi.le, hrad, (hfix _ 0).1, (hfix 0 _).2]
      abel
    · rw [hw2, hy₀, hsame]
      simp only [cornerPoint, productPoint, linkEmb_add hi.le, freePart_add hi.le,
        linkEmb_single hi.le, linkEmb_linkEmb hm hi.le, hrad, (hfix _ 0).1, (hfix 0 _).2]
      abel
  · rw [hw1, hsame, ← Collar.linkCoord_radialCoord hm hi.le, linkEmb_apply_linkCoord hi.le,
      Collar.linkCoord_radialCoord hm hi.le]
    have h1 : linkEmb k m' zE'.1.1.1 (radialCoord k m') = 0 :=
      linkEmb_eq_zero (fun q => linkCoord_ne_radialCoord (hm.trans hi) q) _
    have h2 : zS'.1.1.1 (radialCoord k m') = 0 :=
      (p.2.2.1 _ β zS' hS' _ (radialCoord_notMem_stratumCoords (hm.trans hi))).1
    have h3 : eS.1 (radialCoord i m') = 0 :=
      (eq_zero_of_mem_link hX heS (radialCoord_notMem_stratumCoords hm)).1
    have h4 : linkEmb i m' zE'.1.1.1 (radialCoord i m') = 0 :=
      linkEmb_eq_zero (fun q => linkCoord_ne_radialCoord hm q) _
    simp [cornerPoint, productPoint, h1, h2, h3, h4]

/-- A small deeper radial coordinate of a point of a stratum is not negative. -/
theorem radialCoord_nonneg (hflat : IsFlat W p) {i' : Fin k} (hlt : i < i')
    {z : X.toStructured.Graph i.succ l} (hz : z ∈ p.strata i.succ β)
    (h : z.1.1.1 (radialCoord k i') < W) : 0 ≤ z.1.1.1 (radialCoord k i') := by
  let i₀ : Fin (i' : ℕ) := ⟨i, hlt⟩
  obtain ⟨zS, -, zE, -, y, hy, a, b, ha, -, hpt, -, -⟩ :=
    (hflat.collared i' i₀.succ β z h).1 hz
  obtain ⟨hq, rfl⟩ := mem_walls_iff.1 hy
  obtain ⟨-, -, hy1, -⟩ := wallFun_proj hq
  rw [show z.1.1.1 = Pi.single (radialCoord k i') a + _ from congrArg Prod.fst hpt,
    Pi.add_apply, Pi.single_eq_same, hy1, add_zero]
  exact ha

/-- **The squashed point suffices.** Two points of the stratum with one squashed point have one
label, and over them the free parts of the walls are the same. -/
theorem wallFun_eq_of_squashPoint_eq (hflat : IsFlat W p) (hW : 0 < W)
    (hX : ∀ i x, X.IsLink i x) (hkn : k ≤ n) {j : Fin ((i : ℕ) + 1)}
    {zS zS' : X.toStructured.Graph i.succ l} (hS : zS ∈ p.strata i.succ β)
    (hS' : zS' ∈ p.strata i.succ β)
    (heq : squashPoint k i W zS.1.1 = squashPoint k i W zS'.1.1) {e : PointVector}
    (hq : ((zS.1.1, 0), e) ∈ wallSource p i j β) :
    zS'.2.proj = zS.2.proj ∧ ((zS'.1.1, 0), e) ∈ wallSource p i j β ∧
      freePart k i (wallFun p i j β ((zS'.1.1, 0), e)).1 =
        freePart k i (wallFun p i j β ((zS.1.1, 0), e)).1 ∧
      freePart k i (wallFun p i j β ((zS'.1.1, 0), e)).2 =
        freePart k i (wallFun p i j β ((zS.1.1, 0), e)).2 := by
  have hi := i.isLt
  have hreg := isRegularLink_toStructured hkn hX
  have ht : zS.1.1.2 = zS'.1.1.2 := (congrArg Prod.snd heq :)
  suffices h : ∀ s : Finset ℕ, ∀ z : X.toStructured.Graph i.succ l, z ∈ p.strata i.succ β →
      squashPoint k i W z.1.1 = squashPoint k i W zS'.1.1 →
      (∀ c ∈ s, c < k - ((i : ℕ) + 1)) → (∀ c ∉ s, z.1.1.1 c = zS'.1.1.1 c) →
      ((z.1.1, 0), e) ∈ wallSource p i j β →
      zS'.2.proj = z.2.proj ∧ ((zS'.1.1, 0), e) ∈ wallSource p i j β ∧
        freePart k i (wallFun p i j β ((zS'.1.1, 0), e)).1 =
          freePart k i (wallFun p i j β ((z.1.1, 0), e)).1 ∧
        freePart k i (wallFun p i j β ((zS'.1.1, 0), e)).2 =
          freePart k i (wallFun p i j β ((z.1.1, 0), e)).2 by
    refine h (Finset.range (k - ((i : ℕ) + 1))) zS hS heq (fun c => Finset.mem_range.1)
      (fun c hc => ?_) hq
    have := congrFun (congrArg Prod.fst heq :) c
    simpa [squashPoint, show ¬c < k - ((i : ℕ) + 1) from fun h => hc (Finset.mem_range.2 h)]
      using this
  intro s
  induction s using Finset.induction with
  | empty =>
    intro z hz hsq _ hsame hzq
    have he : z.1.1 = zS'.1.1 := Prod.ext (funext fun c => hsame c (Finset.notMem_empty c))
      (congrArg Prod.snd hsq :)
    rw [← he]
    exact ⟨proj_eq (p.2.1 i.succ) β hS' hz he.symm, hzq, rfl, rfl⟩
  | @insert c s hc ih =>
    intro z hz hsq hrange hsame hzq
    have hrange' : ∀ c' ∈ s, c' < k - ((i : ℕ) + 1) := fun c' h =>
      hrange c' (Finset.mem_insert_of_mem h)
    by_cases he : z.1.1.1 c = zS'.1.1.1 c
    · exact ih z hz hsq hrange' (fun c' h => if h' : c' = c then h' ▸ he else
        hsame c' (by simp [h, h'])) hzq
    have hck := hrange c (Finset.mem_insert_self c s)
    let i' : Fin k := ⟨k - 1 - c, by omega⟩
    have hii' : i < i' := by
      show (i : ℕ) < k - 1 - c
      omega
    have hci : c = radialCoord k i' := by
      simp only [radialCoord, i']
      omega
    set r := radialCoord k i'
    rw [hci] at he hck hc hsame
    have hsc : squashCoord W (z.1.1.1 r) = squashCoord W (zS'.1.1.1 r) := by
      simpa [squashPoint, hck] using congrFun (congrArg Prod.fst hsq :) r
    have hboth : z.1.1.1 r < W ∧ zS'.1.1.1 r < W ∧ 0 ≤ zS'.1.1.1 r := by
      rcases abs_eq_or_le_of_squashCoord_eq hW hsc with habs | ⟨h1, h2⟩
      · exfalso
        rcases abs_eq_abs.1 habs with h | h
        · exact he h
        · rcases lt_or_ge (z.1.1.1 r) 0 with hneg | hnn
          · linarith [radialCoord_nonneg hflat hii' hz (hneg.trans hW)]
          · rcases hnn.lt_or_eq with hpos | hz0
            · linarith [radialCoord_nonneg hflat hii' hS'
                (show zS'.1.1.1 r < W by linarith)]
            · exact he (by linarith)
      · have h2' : zS'.1.1.1 r < W := by linarith [le_abs_self (zS'.1.1.1 r)]
        exact ⟨by linarith [le_abs_self (z.1.1.1 r)], h2', radialCoord_nonneg hflat hii' hS' h2'⟩
    obtain ⟨ha, hb, hb0⟩ := hboth
    let i₀ : Fin (i' : ℕ) := ⟨i, hii'⟩
    have hz₀ := exists_zero_vector (p.2.1 i.succ) β hz
    obtain ⟨z', hz', hz1, hz2⟩ := exists_mem_setCoord p i' i₀ β (hreg i' i₀.succ)
      (hflat.collared i' i₀.succ β) hz₀ ha (zS'.1.1.1 r) 0 hb0 hb
    obtain ⟨hq', hval⟩ := wallFun_setCoord p i' i₀ j β (hreg i' i₀.succ)
      (exists_linkWall_of_isLinkFibre (SingularityShape.isLinkFibre_toStructured hX i'))
      (hflat.collared i' i₀.succ β) (hflat.nested i' i₀ j β) (fun _ _ => hW) hzq
      (lt_min ha ha) (zS'.1.1.1 r) 0 hb0 (lt_min hb hb)
    have hset : setCoord r (zS'.1.1.1 r) 0 ((z.1.1, 0) : FamilyVector n l) = (z'.1.1, 0) := by
      have h1 : z'.1 = setCoord r (zS'.1.1.1 r) 0 (z.1.1, 0) := hz1
      rw [h1]
      simp [setCoord]
    rw [hset] at hq' hval
    have hpt : z'.1.1 = (update z.1.1.1 r (zS'.1.1.1 r), z.1.1.2) :=
      congrArg Prod.fst hz1
    obtain ⟨h1, h2, h3, h4⟩ := ih z' hz' (by
      rw [← hsq, hpt]
      refine Prod.ext (funext fun c' => ?_) rfl
      rcases eq_or_ne c' r with rfl | hne
      · simp [squashPoint, hck, hsc]
      · simp [squashPoint, update_of_ne hne]) hrange' (fun c' h => by
      rw [hpt]
      rcases eq_or_ne c' r with rfl | hne
      · simp
      · show update z.1.1.1 r _ c' = _
        rw [update_of_ne hne]
        exact hsame c' (by simp [h, hne])) hq'
    have hnot : r ∉ range (linkCoord k i) := fun h => ((mem_range_linkCoord hi).1 h).1 (Or.inl hck)
    have hfree : ∀ (x : ℕ → ℝ) (t : ℝ), freePart k i (update x r t) = freePart k i x := by
      intro x t
      rw [freePart_eq_indicator hi.le, freePart_eq_indicator hi.le]
      exact indicator_congr fun c' hc' => update_of_ne (fun h : c' = r => hnot (by rwa [← h])) _ _
    refine ⟨h1.trans hz2, h2, ?_, ?_⟩
    · rw [h3]
      exact (congrArg (fun y => freePart k i y.1) hval).trans (hfree _ _)
    · rw [h4]
      exact (congrArg (fun y => freePart k i y.2) hval).trans (hfree _ _)

end Tuple

end CobordismSingularities.Extend
