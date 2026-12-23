/-
Planar networks sliced into pieces with one event at most.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.CouponSlab
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Plane
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Straight
import Mathlib.Data.Finset.Sort

/-!
# Slicing planar networks

A planar network has the value and the numbers of colourings of one that is cut into pieces with
one event at most. So the value of a planar network without bottom points depends only on the
linking of its top points.

## Main results

* `DefectTQFT.FrobeniusNetwork.exists_sliced_upright`: the sliced diagram of any colours.
* `DefectTQFT.FrobeniusNetwork.exists_sliced`: the sliced network.
* `DefectTQFT.FrobeniusNetwork.presentedVal_eq_of_same_linking`: planar networks with the same
  linking have the same value.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj Set RibbonGraphB Filter
open scoped ContDiff Topology

noncomputable section

/-- Finitely many disjoint closed intervals inside `(0, 1)` are separated by the cuts of an
increasing sequence from `0` to `1`. -/
theorem RibbonGraphB.exists_slices {κ : Type*} [Finite κ] (lo hi : κ → ℝ)
    (h : ∀ i, 0 < lo i ∧ lo i ≤ hi i ∧ hi i < 1)
    (hd : ∀ i j, i ≠ j → Disjoint (Icc (lo i) (hi i)) (Icc (lo j) (hi j))) :
    ∃ (n : ℕ) (z : Fin (n + 2) → ℝ), StrictMono z ∧ z 0 = 0 ∧ z (Fin.last (n + 1)) = 1 ∧
      (∀ i k, z i ∉ Icc (lo k) (hi k)) ∧
      ∀ (i : Fin (n + 1)) (k : κ),
        (Icc (lo k) (hi k) ∩ Icc (z i.castSucc) (z i.succ)).Nonempty →
          Icc (lo k) (hi k) ⊆ Ioo (z i.castSucc) (z i.succ) ∧
          ∀ k', (Icc (lo k') (hi k') ∩ Icc (z i.castSucc) (z i.succ)).Nonempty → k' = k := by
  classical
  have := Fintype.ofFinite κ
  have hsep : ∀ i j, i ≠ j → hi j < lo i ∨ hi i < lo j := by
    intro i j hij
    by_contra hc
    push Not at hc
    exact disjoint_left.1 (hd i j hij)
      (show max (lo i) (lo j) ∈ Icc (lo i) (hi i) from ⟨le_max_left _ _, max_le (h i).2.1 hc.2⟩)
      ⟨le_max_right _ _, max_le hc.1 (h j).2.1⟩
  have hev : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ i, 0 < lo i - w ∧ ∀ j, hi j < lo i → hi j < lo i - w :=
    eventually_all.2 fun i => ((continuous_const.sub continuous_id).continuousAt.eventually
      (lt_mem_nhds (show 0 < lo i - 0 by simpa using (h i).1))).and
      (eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hj =>
        (continuous_const.sub continuous_id).continuousAt.eventually
          (lt_mem_nhds (show hi j < lo i - 0 by simpa using hj)))
  obtain ⟨w, hw, hw'⟩ :=
    ((eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi (0 : ℝ)).and
      (hev.filter_mono nhdsWithin_le_nhds)).exists
  set L : Finset ℝ := insert 0 (insert 1 (Finset.univ.image fun i => lo i - w))
  have h0L : (0 : ℝ) ∈ L := by simp [L]
  have h1L : (1 : ℝ) ∈ L := by simp [L]
  obtain ⟨n, hn⟩ : ∃ n, L.card = n + 2 := by
    have : 1 < L.card := Finset.one_lt_card.2 ⟨0, h0L, 1, h1L, zero_ne_one⟩
    exact ⟨L.card - 2, by omega⟩
  set z : Fin (n + 2) → ℝ := fun i => L.orderEmbOfFin hn i
  have hz : StrictMono z := (L.orderEmbOfFin hn).strictMono
  have hmem : ∀ i, z i ∈ L := fun i => L.orderEmbOfFin_mem hn i
  have hsurj : ∀ x ∈ L, ∃ i, z i = x := fun x hx =>
    (Set.ext_iff.1 (Finset.range_orderEmbOfFin L hn) x).2 hx
  have hL : ∀ x ∈ L, 0 ≤ x ∧ x ≤ 1 := by
    simp only [L, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    rintro x (rfl | rfl | ⟨i, rfl⟩)
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨(hw' i).1.le, by linarith [(h i).2.1, (h i).2.2, show (0 : ℝ) < w from hw]⟩
  have hout : ∀ i k, z i ∉ Icc (lo k) (hi k) := by
    intro i k hk
    have hi' := hmem i
    simp only [L, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hi'
    rw [mem_Icc] at hk
    rcases hi' with e | e | ⟨j, e⟩
    · linarith [(h k).1]
    · linarith [(h k).2.2]
    · by_cases hjk : j = k
      · subst hjk
        linarith [show (0 : ℝ) < w from hw]
      · rcases hsep j k hjk with h' | h'
        · linarith [(hw' j).2 k h']
        · linarith [(h j).2.1, show (0 : ℝ) < w from hw]
  have hslot : ∀ (i : Fin (n + 1)) (k : κ),
      (Icc (lo k) (hi k) ∩ Icc (z i.castSucc) (z i.succ)).Nonempty →
        z i.castSucc < lo k ∧ hi k < z i.succ := by
    rintro i k ⟨x, ⟨hx1, hx2⟩, hx3, hx4⟩
    constructor
    · by_contra hc
      exact hout i.castSucc k ⟨not_lt.1 hc, hx3.trans hx2⟩
    · by_contra hc
      exact hout i.succ k ⟨hx1.trans hx4, not_lt.1 hc⟩
  refine ⟨n, z, hz, ?_, ?_, hout, fun i k hk => ⟨Icc_subset_Ioo (hslot i k hk).1 (hslot i k hk).2,
    fun k' hk' => by_contra fun hne => ?_⟩⟩
  · obtain ⟨i, hi0⟩ := hsurj 0 h0L
    exact le_antisymm (hi0 ▸ hz.monotone (Fin.zero_le i)) (hL _ (hmem 0)).1
  · obtain ⟨i, hi1⟩ := hsurj 1 h1L
    exact le_antisymm (hL _ (hmem _)).2 (hi1 ▸ hz.monotone (Fin.le_last i))
  · wlog hlt : hi k < lo k' generalizing k k'
    · exact this k' hk' k hk (Ne.symm hne) ((hsep k k' (Ne.symm hne)).resolve_right hlt)
    obtain ⟨j, hj⟩ := hsurj (lo k' - w)
      (by simp [L])
    have h1 : z i.castSucc < z j := by
      rw [hj]
      linarith [(hslot i k hk).1, (h k).2.1, (hw' k').2 k hlt]
    have h2 : z j < z i.succ := by
      rw [hj]
      linarith [(hslot i k' hk').2, (h k').2.1, show (0 : ℝ) < w from hw]
    have h1' := hz.lt_iff_lt.1 h1
    have h2' := hz.lt_iff_lt.1 h2
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1' h2'
    omega

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : Boundary C} [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {A : C} [FrobeniusObj A]

omit [FrobeniusObj A] in
/-- **An upright diagram is sliced without changing its value or its numbers of colourings.** The
sliced one has the same graph and colours, rising ribbons still rise, and points at one height come
in the order of their places in the diagram. -/
theorem exists_sliced_upright (hθ : TensorCat.IsRibbon θ) {D : Diagram X Y}
    (hD : IsUprightDiagram D) (hX : X.IsCentred) (hY : Y.IsCentred) :
    ∃ (P : PlanarCurves D.graph) (E : Diagram X Y) (hE : E.shape = P.shape D.colouring)
      (n : ℕ) (z : Fin (n + 2) → ℝ),
      let D' := E.ofShape _ hE
      IsUprightDiagram D' ∧ D'.IsPlanarFramed ∧
      (∀ r, (∀ s ∈ Icc (0 : ℝ) 1, 0 < (deriv (D.strand r) s).2.2) →
        ∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv (P.height r) s) ∧
      (∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, P.height r s = P.height r' s' →
        (D.strand r s).2.1 < (D.strand r' s').2.1 → (P.curve r s).1 < (P.curve r' s').1) ∧
      (∀ c r, ∀ q ∈ unitSquare, ∀ s ∈ Icc (0 : ℝ) 1, (P.square c q).2 = P.height r s →
        (D.plaque c q).2.1 < (D.strand r s).2.1 → (P.square c q).1 < (P.curve r s).1) ∧
      (∀ b, D.graph.IsFree b → P.curve b.1 (level b.2) = (D.strand b.1 (level b.2)).2) ∧
      D'.presentedVal hθ hX hY = D.presentedVal hθ hX hY ∧
      (∀ g, Nat.card (colourings (planarTrace D')
          (Sum.elim (edgePoints X false) (edgePoints Y true)) g) =
        Nat.card (colourings (planarTrace D)
          (Sum.elim (edgePoints X false) (edgePoints Y true)) g)) ∧
      StrictMono z ∧ z 0 = 0 ∧ z (Fin.last (n + 1)) = 1 ∧
      (∀ i, D'.toSurface.IsCut (z i)) ∧
      ∀ i : Fin (n + 1), IsSlicedBetween D' (z i.castSucc) (z i.succ) := by
  obtain ⟨P₀, h₀, hcurve, hacross⟩ := exists_isRedrawing hD hθ hX hY
  obtain ⟨Q, hQ, hmove, hsep⟩ := exists_isSeparated h₀
  have hG := hQ.isGood
  have := (hG.finite_horizontals hsep.isMorse).fintype
  set lo : Q.horizontals ⊕ Fin D.graph.coupons → ℝ :=
    Sum.elim (fun x => Q.height x.1.1 x.1.2) Q.low
  set hi : Q.horizontals ⊕ Fin D.graph.coupons → ℝ :=
    Sum.elim (fun x => Q.height x.1.1 x.1.2) fun c => Q.low c + Q.high c
  obtain ⟨n, z, hz, hz0, hz1, hout, hslot⟩ := exists_slices lo hi (by
    rintro (x | c)
    · have h1 := (hG.curve_mem_of_horizontal x.2).1
      exact ⟨h1.2.1, le_rfl, h1.2.2⟩
    · obtain ⟨l, r, -, he⟩ := hQ.square_eq c
      have h0 := hG.square_mem c (0, 0) (by simp [unitSquare])
      have h1 := hG.square_mem c (1, 1) (by simp [unitSquare])
      simp only [he, openSquare, mem_prod, mem_Ioo, mul_zero, add_zero] at h0 h1
      exact ⟨h0.2.1, le_add_of_nonneg_right (hG.high_pos c).le,
        by simpa [hi] using h1.2.2⟩) (by
    rintro (x | c) (y | d) hne
    · refine disjoint_left.2 fun v hv hv' => hne ?_
      simp only [lo, hi, Sum.elim_inl, Icc_self, mem_singleton_iff] at hv hv'
      exact congrArg Sum.inl (Subtype.ext (hsep.injOn x.2 y.2 (hv.symm.trans hv')))
    · simp only [lo, hi, Sum.elim_inl, Sum.elim_inr, Icc_self]
      exact disjoint_singleton_left.2 (hsep.notMem_span x.1 x.2 d)
    · simp only [lo, hi, Sum.elim_inl, Sum.elim_inr, Icc_self]
      exact disjoint_singleton_right.2 (hsep.notMem_span y.1 y.2 c)
    · exact hsep.disjoint_span c d fun e => hne (congrArg Sum.inr e))
  have hz01 : ∀ i, z i ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨hz0 ▸ hz.monotone (Fin.zero_le i), hz1 ▸ hz.monotone (Fin.le_last i)⟩
  obtain ⟨P, hP, hPsep, hstr, hspan, hheight, S, hS, hSc, hSq, hSa, hSh, hS0⟩ := exists_isStraightAt hQ hsep
    ((finite_range z).inter_of_left (Ioo 0 1)) inter_subset_right
    (by
      rintro x hx ⟨⟨i, hi'⟩, -⟩
      exact hout i (Sum.inl ⟨x, hx⟩) (by simp [lo, hi, hi']))
    (by
      rintro c _ ⟨⟨i, rfl⟩, -⟩
      exact hout i (Sum.inr c))
  obtain ⟨E, hE, hnet, hfr⟩ := hP.exists_upright hD
  have hrise : ∀ r, (∀ s ∈ Icc (0 : ℝ) 1, 0 < (deriv (D.strand r) s).2.2) →
      ∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv (P.height r) s := fun r hr s hs => by
    rw [hheight r]
    refine hmove.rises r (fun u hu => ?_) s hs
    rw [show P₀.height r = ribbonHeight D r from funext fun v => congrArg Prod.snd (hcurve r v)]
    exact (hasDerivAt_ribbonHeight r u).deriv ▸ hr u hu
  have hfree : ∀ b, D.graph.IsFree b →
      P.curve b.1 (level b.2) = (D.strand b.1 (level b.2)).2 := fun b hb => by
    obtain ⟨top, a, -, -, -, h1, -⟩ := h₀.isGood.free b hb
    have hout : P₀.curve b.1 (level b.2) ∉ openSquare := fun h => by
      rw [h1] at h
      cases top <;> simp [level, openSquare] at h
    have e := hmove.fixed _ _ hout
    refine ((Prod.ext ?_ ?_ : P.curve b.1 (level b.2) = Q.curve b.1 (level b.2))).trans
      (e.trans (hcurve _ _))
    · rw [hSc, hS0 _ (e.symm ▸ hout)]
    · exact congrFun (hheight b.1) (level b.2)
  refine ⟨P, E, hE, n, z, hnet, hfr, hrise, ?_, ?_, hfree, ?_, fun g => ?_, hz, hz0, hz1, fun i => ?_, fun i => ?_⟩
  · intro r r' s _ s' _ he hlt
    rw [hSc, hSc, show Q.curve r s = ((D.strand r s).2.1, Q.height r s) from
      Prod.ext ((hmove.fst r s).trans (congrArg Prod.fst (hcurve r s) :)) rfl,
      show Q.curve r' s' = ((D.strand r' s').2.1, Q.height r s) from
      Prod.ext ((hmove.fst r' s').trans (congrArg Prod.fst (hcurve r' s') :))
        (by rw [← hheight r, he, hheight r']; rfl)]
    exact hS _ hlt
  · intro c r q hq s _ he hlt
    have hacr : P.across c q = Q.across c q := by rw [hSa]
    rw [hSc, show (P.square c q).1 = S (Q.square c q) from hacr.trans (hSq c q hq).symm,
      show Q.square c q = ((D.plaque c q).2.1, Q.height r s) from
      Prod.ext ((congrFun (congrFun hmove.across c) q).trans (hacross c q hq)) (by
        rw [← hheight r, ← he]; exact (hSh c q).symm),
      show Q.curve r s = ((D.strand r s).2.1, Q.height r s) from
      Prod.ext ((hmove.fst r s).trans (congrArg Prod.fst (hcurve r s) :)) rfl]
    exact hS _ hlt
  · rw [Diagram.ofShape_eq]
    exact hP.value E hE
  · exact hP.count g
  · rcases (hz01 i).1.eq_or_lt with e | h0
    · rw [← e]
      exact SurfaceDiagram.isCut_level _ false
    rcases (hz01 i).2.eq_or_lt with e | h1
    · rw [e]
      exact SurfaceDiagram.isCut_level _ true
    obtain ⟨hzc, hzs⟩ := hstr (z i) ⟨mem_range_self i, h0, h1⟩
    refine SurfaceDiagram.IsStraightLevel.isCut
      { avoid := fun c q hq e => hzc c ?_
        speed_ne := fun r s hs e => (hzs r s hs e).1
        straight := fun r s hs e => ?_ } (hz01 i)
    · rw [← show P.low c + P.high c * q.2 = z i from e]
      exact ⟨by nlinarith [hP.isGood.high_pos c, hq.2.1],
        by nlinarith [hP.isGood.high_pos c, hq.2.2]⟩
    · exact (hzs r s hs e).2.mono fun u hu => ⟨Prod.ext rfl hu, rfl, rfl⟩
  have hd1 : ∀ r s, (deriv ((E.ofShape _ hE).strand r) s).2.2 = deriv (P.height r) s := fun r s => by
    show (deriv (fun s => ((1 / 2 : ℝ), P.curve r s)) s).2.2 = _
    rw [PlanarCurves.deriv_inPlane (hP.isGood.contDiff r)]
    exact (hP.isGood.deriv_height r s).symm
  have hmem : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv ((E.ofShape _ hE).strand r) s).2.2 = 0 →
      ((r, s) : Fin D.graph.ribbons × ℝ) ∈ Q.horizontals := fun r s hs h0 => by
    rw [hd1] at h0
    exact ⟨hs, (congrArg (deriv · s) (hheight r)).symm.trans h0⟩
  have hspanmem : ∀ c, ∀ q ∈ unitSquare, P.low c + P.high c * q.2 ∈ Q.span c := fun c q hq => by
    rw [← hspan]
    exact ⟨by nlinarith [hP.isGood.high_pos c, hq.2.1],
      by nlinarith [hP.isGood.high_pos c, hq.2.2]⟩
  have hcoupon : ∀ c, ∀ q ∈ unitSquare,
      ((E.ofShape _ hE).plaque c q).2.2 ∈ Icc (z i.castSucc) (z i.succ) →
      Q.span c ⊆ Ioo (z i.castSucc) (z i.succ) ∧
        ∀ k, (Icc (lo k) (hi k) ∩ Icc (z i.castSucc) (z i.succ)).Nonempty → k = Sum.inr c :=
    fun c q hq hv => hslot i (Sum.inr c) ⟨_, hspanmem c q hq, hv⟩
  have hhor : ∀ r, ∀ s (hs : s ∈ Icc (0 : ℝ) 1),
      ((E.ofShape _ hE).strand r s).2.2 ∈ Icc (z i.castSucc) (z i.succ) →
      ∀ h0 : (deriv ((E.ofShape _ hE).strand r) s).2.2 = 0,
      P.height r s ∈ Ioo (z i.castSucc) (z i.succ) ∧
        ∀ k, (Icc (lo k) (hi k) ∩ Icc (z i.castSucc) (z i.succ)).Nonempty →
          k = Sum.inl ⟨(r, s), hmem r s hs h0⟩ := by
    intro r s hs hv h0
    have e : P.height r s = Q.height r s := congrFun (hheight r) s
    obtain ⟨h1, h2⟩ := hslot i (Sum.inl ⟨(r, s), hmem r s hs h0⟩)
      ⟨P.height r s, by simp [lo, hi, e], hv⟩
    exact ⟨h1 (by simp [lo, hi, e]), h2⟩
  by_cases hc : ∃ c, ∃ q ∈ unitSquare,
      ((E.ofShape _ hE).plaque c q).2.2 ∈ Icc (z i.castSucc) (z i.succ)
  · obtain ⟨c, q, hq, hv⟩ := hc
    obtain ⟨hsub, huniq⟩ := hcoupon c q hq hv
    refine Or.inr ⟨fun r s hs hs' h0 => ?_, c, fun q' hq' => hsub (hspanmem c q' hq'),
      fun c' q' hq' hv' => ?_⟩
    · have := (hhor r s hs hs' h0).2 (Sum.inr c) ⟨_, hspanmem c q hq, hv⟩
      cases this
    · exact Sum.inr.inj (huniq (Sum.inr c') ⟨_, hspanmem c' q' hq', hv'⟩)
  · push Not at hc
    refine Or.inl ⟨hc, fun r s hs hs' h0 => ⟨(hhor r s hs hs' h0).1, ?_, fun r' s' hs₁ hs₂ h0' => ?_⟩⟩
    · rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact hPsep.isMorse (r, s) ⟨hs, hd1 r s ▸ h0⟩
    · have := (hhor r s hs hs' h0).2 (Sum.inl ⟨(r', s'), hmem r' s' hs₁ h0'⟩)
        ⟨P.height r' s', by simp [lo, hi, congrFun (hheight r') s'], hs₂⟩
      exact Prod.mk.inj (Subtype.mk.inj (Sum.inl.inj this))

/-- **A planar network is sliced without changing its value or its numbers of colourings.** -/
theorem exists_sliced (hθ : TensorCat.IsRibbon θ) {D : Diagram X Y} (hD : IsPlanarNetwork A D)
    (hX : X.IsCentred) (hY : Y.IsCentred) :
    ∃ (D' : Diagram X Y) (n : ℕ) (z : Fin (n + 2) → ℝ), IsPlanarNetwork A D' ∧ D'.IsPlanarFramed ∧
      D'.presentedVal hθ hX hY = D.presentedVal hθ hX hY ∧
      (∀ g, Nat.card (colourings (planarTrace D')
          (Sum.elim (edgePoints X false) (edgePoints Y true)) g) =
        Nat.card (colourings (planarTrace D)
          (Sum.elim (edgePoints X false) (edgePoints Y true)) g)) ∧
      StrictMono z ∧ z 0 = 0 ∧ z (Fin.last (n + 1)) = 1 ∧
      (∀ i, D'.toSurface.IsCut (z i)) ∧
      ∀ i : Fin (n + 1), IsSlicedBetween D' (z i.castSucc) (z i.succ) := by
  obtain ⟨P, E, hE, n, z, h, hfr, -, -, -, -, hrest⟩ := exists_sliced_upright hθ hD.isUpright hX hY
  exact ⟨E.ofShape _ hE, n, z,
    ⟨hD.annular, hD.colour, hD.dir, h.inPlane, h.upright, hD.coupon⟩, hfr, hrest⟩

/-- **Planar networks with the same linking have the same value.** -/
theorem presentedVal_eq_of_same_linking (hθ : TensorCat.IsRibbon θ)
    (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) {D D' : Diagram X Y}
    (hD : IsPlanarNetwork A D) (hD' : IsPlanarNetwork A D') (hX : X.IsCentred)
    (hY : Y.IsCentred) (hX0 : X.colWord.length = 0)
    (hlink : ∀ x ∈ planarTrace D,
      ∃ i, x ∈ connectedComponentIn (planarTrace D) (edgePoints Y true i))
    (hlink' : ∀ x ∈ planarTrace D',
      ∃ i, x ∈ connectedComponentIn (planarTrace D') (edgePoints Y true i))
    (h : ∀ i j, edgePoints Y true j ∈ connectedComponentIn (planarTrace D) (edgePoints Y true i) ↔
      edgePoints Y true j ∈ connectedComponentIn (planarTrace D') (edgePoints Y true i)) :
    D.presentedVal hθ hX hY = D'.presentedVal hθ hX hY :=
  presentedVal_eq_of_linked A hθ hs
    (fun hD h1 hX hY hmono => exists_path_of_coupon hθ hD h1 hX hY hmono)
    (fun hD hX hY => exists_sliced hθ hD hX hY) hμΔ hD hD' hX hY hX0 hlink hlink' h

end DefectTQFT.FrobeniusNetwork

end
