/-
Pieces with a gap that returns to one sphere are no more than the edges.
-/
import Canon.Bridge.Proofs.KneserMilnor.Count.Partners
import Canon.Bridge.Proofs.KneserMilnor.Count.Spheres
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The parities of the gaps

Give each family of pieces without vertices the parities of the numbers of its gaps on the edges.
If all are even, the parity of the gaps before a crossing of the family is independent of the
direction of the edge and is kept by partners, so it is constant on each sphere; it changes across
each gap, so no gap of the family returns to one sphere.  So the families of pieces with returning
gaps are told apart by the parities, and these pieces are no more than the edges.

* `KneserMilnor.IsPosition.even_ncard_of_gap_closed`.
* `KneserMilnor.IsPosition.not_returning_of_even`.
* `KneserMilnor.IsPosition.encard_returning_le`.
-/

open Set Metric Filter Topology Geometry Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {K : SimplicialComplex ℝ E} {φ : E → N} {h : N → ℝ} {Y : Set (Set N)} {a b p q r z : E}

/-- The zeros on the segment from `p` to `z` in pieces of the family. -/
def familyZeros (φ : E → N) (h : N → ℝ) (Y : Set (Set N)) (p z : E) : Set E :=
  {w ∈ segment ℝ p z | h (φ w) = 0 ∧ piece h (φ w) ∈ Y}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Two vertices of a triangle are completed by a third one. -/
theorem exists_other_vertex {s : Finset E} (h3 : s.card = 3) (hp : p ∈ s) (hq : q ∈ s)
    (hpq : p ≠ q) : ∃ r, p ≠ r ∧ q ≠ r ∧ s = {p, q, r} := by
  obtain ⟨r, hr, hr'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({p, q} : Finset E).card < s.card by rw [h3, Finset.card_pair hpq]; norm_num)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr'
  refine ⟨r, Ne.symm hr'.1, Ne.symm hr'.2, (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hp (Finset.insert_subset hq (Finset.singleton_subset_iff.2 hr))) ?_).symm⟩
  rw [h3, Finset.card_eq_three.2 ⟨p, q, r, hpq, Ne.symm hr'.1, Ne.symm hr'.2, rfl⟩]

namespace IsPosition

/-- A family of crossings, in pieces without vertices, closed under gaps is even. -/
theorem even_ncard_of_gap_closed (hp : IsPosition K φ h) {R : Set E}
    (hR : ∀ w ∈ R, IsCrossing K (h ∘ φ) w ∧ ∀ v, {v} ∈ K.faces → φ v ∉ piece h (φ w))
    (hcl : ∀ w ∈ R, ∀ y, IsGap K (h ∘ φ) w y → y ∈ R) : Even R.ncard := by
  have hfin : R.Finite := hp.finite_crossings.subset fun w hw => (hR w hw).1
  choose g hg using fun w (hw : w ∈ R) => (hp.existsUnique_gap (hR w hw).1 (hR w hw).2).exists
  have hsum : ∑ _w ∈ hfin.toFinset, (1 : ZMod 2) = 0 := Finset.sum_involution
    (fun w hw => g w (hfin.mem_toFinset.1 hw))
    (fun _ _ => by decide)
    (fun w hw _ => ((hg w (hfin.mem_toFinset.1 hw)).2.1).symm)
    (fun w hw => hfin.mem_toFinset.2
      (hcl w (hfin.mem_toFinset.1 hw) _ (hg w (hfin.mem_toFinset.1 hw))))
    (fun w hw => hp.gap_unique (hg _ _) (hg w (hfin.mem_toFinset.1 hw)).symm)
  rw [Finset.sum_const, nsmul_one, ZMod.natCast_eq_zero_iff_even] at hsum
  rwa [Set.ncard_eq_toFinset_card R hfin]

omit [FiniteDimensional ℝ E] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A gap of an edge is not straddled by a zero on it. -/
theorem le_of_gap {x y : E} {tw ty tz : ℝ}
    (hg : IsGap K (h ∘ φ) x y) (hx : AffineMap.lineMap p q tw = x)
    (hy : AffineMap.lineMap p q ty = y) (hz : h (φ (AffineMap.lineMap p q tz)) = 0)
    (htz : tw < tz) : ty ≤ tz := by
  by_contra! hlt
  have hpos := hg.2.2.2.2 (AffineMap.lineMap p q tz) (by
    rw [← hx, ← hy, openSegment_lineMap p q (htz.trans hlt)]
    exact mem_image_of_mem _ ⟨htz, hlt⟩)
  exact hpos.ne' hz

/-- The parity of the number of zeros of the family up to an end of one of its gaps is odd at the
lower end, and one more at the upper end. -/
theorem odd_familyZeros (hp : IsPosition K φ h)
    (hY : ∀ P ∈ Y, ∀ v, {v} ∈ K.faces → φ v ∉ P) (hne : p ≠ q) (hpq : {p, q} ∈ K.faces)
    (hg : IsGap K (h ∘ φ) a b) (ha : a ∈ segment ℝ p q) (hb : b ∈ segment ℝ p q)
    (hab : a ∈ segment ℝ p b) (haY : piece h (φ a) ∈ Y) :
    Odd (familyZeros φ h Y p a).ncard ∧
      (familyZeros φ h Y p b).ncard = (familyZeros φ h Y p a).ncard + 1 := by
  have hsub : ∀ {z}, z ∈ segment ℝ p q → segment ℝ p z ⊆ segment ℝ p q := fun hz =>
    (convex_segment p q).segment_subset (left_mem_segment ℝ p q) hz
  have hcr : ∀ {z}, z ∈ segment ℝ p q → ∀ w ∈ familyZeros φ h Y p z,
      IsCrossing K (h ∘ φ) w ∧ ∀ v, {v} ∈ K.faces → φ v ∉ piece h (φ w) := fun hz w hw =>
    ⟨⟨hw.2.1, {p, q}, hpq, Finset.card_pair hne, by
      rw [Finset.coe_pair, convexHull_pair]; exact hsub hz hw.1⟩, hY _ hw.2.2⟩
  -- gaps of points of the edge end on the edge
  have hon : ∀ {w y}, w ∈ segment ℝ p q → IsGap K (h ∘ φ) w y → y ∈ segment ℝ p q := by
    rintro w y hw ⟨⟨p', q', hne', hpq', hw', hy'⟩, -, hw0, -⟩
    have : segment ℝ p' q' = segment ℝ p q := by
      rw [← convexHull_pair, ← convexHull_pair, ← Finset.coe_pair, ← Finset.coe_pair,
        hp.isTransverseTo.pair_eq hpq hne hpq' hne' hw hw' hw0]
    exact this ▸ hy'
  have hfin : ∀ {z}, z ∈ segment ℝ p q → (familyZeros φ h Y p z).Finite := fun hz =>
    hp.finite_crossings.subset fun w hw => (hcr hz w hw).1
  have hfa := hfin ha
  have hfb := hfin hb
  have hcrA := hcr ha
  obtain ⟨ta, hta, rfl⟩ := exists_lineMap_eq ha
  obtain ⟨tb, htb, rfl⟩ := exists_lineMap_eq hb
  rw [lineMap_mem_segment_iff hne hta.1 htb.1] at hab
  have hlt : ta < tb := hab.lt_of_ne fun e => hg.2.1 (by rw [e])
  have hbY : piece h (φ (AffineMap.lineMap p q tb)) ∈ Y := by rw [hg.piece_eq hp]; exact haY
  set A := familyZeros φ h Y p (AffineMap.lineMap p q ta) with hA
  refine ⟨?_, ?_⟩
  · have hamem : AffineMap.lineMap p q ta ∈ A := ⟨right_mem_segment ℝ _ _, hg.2.2.1, haY⟩
    have heven : Even (A \ {AffineMap.lineMap p q ta}).ncard := by
      refine hp.even_ncard_of_gap_closed (fun w hw => hcrA w hw.1) ?_
      rintro w ⟨⟨hw, hw0, hwY⟩, hwa⟩ y hwy
      have hy := hon (hsub ha hw) hwy
      obtain ⟨tw, htw, rfl⟩ := exists_lineMap_eq (hsub ha hw)
      obtain ⟨ty, hty, rfl⟩ := exists_lineMap_eq hy
      rw [lineMap_mem_segment_iff hne htw.1 hta.1] at hw
      have htw' : tw < ta := hw.lt_of_ne fun e => hwa (by rw [e]; rfl)
      have hle := le_of_gap hwy rfl rfl hg.2.2.1 htw'
      have hne_ty : ty ≠ ta := fun e => by
        subst e
        have := hp.gap_unique hwy.symm hg
        have := AffineMap.lineMap_injective ℝ hne this
        linarith
      refine ⟨⟨(lineMap_mem_segment_iff hne hty.1 hta.1).2 hle, hwy.2.2.2.1, ?_⟩, fun e => ?_⟩
      · rw [hwy.piece_eq hp]; exact hwY
      · exact hne_ty (AffineMap.lineMap_injective ℝ hne e)
    rw [← Set.ncard_sdiff_singleton_add_one hamem hfa]
    exact heven.add_one
  · have hins : familyZeros φ h Y p (AffineMap.lineMap p q tb) =
        insert (AffineMap.lineMap p q tb) A := by
      ext w
      constructor
      · rintro ⟨hw, hw0, hwY⟩
        obtain ⟨tw, htw, rfl⟩ := exists_lineMap_eq (hsub hb hw)
        rw [lineMap_mem_segment_iff hne htw.1 htb.1] at hw
        rcases hw.eq_or_lt with rfl | hw'
        · exact mem_insert _ _
        refine mem_insert_of_mem _ ⟨(lineMap_mem_segment_iff hne htw.1 hta.1).2 ?_, hw0, hwY⟩
        by_contra! hlt'
        exact (le_of_gap hg rfl rfl hw0 hlt').not_gt hw'
      · rintro (rfl | ⟨hw, hw0, hwY⟩)
        · exact ⟨right_mem_segment ℝ _ _, hg.2.2.2.1, hbY⟩
        refine ⟨(convex_segment p _).segment_subset (left_mem_segment ℝ _ _) ?_ hw, hw0, hwY⟩
        exact (lineMap_mem_segment_iff hne hta.1 htb.1).2 hlt.le
    rw [hins, Set.ncard_insert_of_notMem (fun hmem => ?_) hfa]
    exact hlt.not_ge ((lineMap_mem_segment_iff hne htb.1 hta.1).1 hmem.1)

/-- When every edge has evenly many gaps of the family, the parity of the gaps before a crossing
does not depend on the direction of its edge. -/
theorem familyParity_symm (hp : IsPosition K φ h)
    (hY : ∀ P ∈ Y, ∀ v, {v} ∈ K.faces → φ v ∉ P)
    (h4 : ∀ u v, u ≠ v → {u, v} ∈ K.faces → 4 ∣ (familyZeros φ h Y u v).ncard)
    (hne : p ≠ q) (hpq : {p, q} ∈ K.faces) (hz : z ∈ segment ℝ p q) (hz0 : h (φ z) = 0)
    (hzY : piece h (φ z) ∈ Y) :
    (familyZeros φ h Y p z).ncard / 2 % 2 = (familyZeros φ h Y q z).ncard / 2 % 2 := by
  obtain ⟨y, hy⟩ := (hp.existsUnique_gap (a := z) ⟨hz0, {p, q}, hpq, Finset.card_pair hne, by
    rw [Finset.coe_pair, convexHull_pair]; exact hz⟩ (hY _ hzY)).exists
  obtain ⟨⟨p', q', hne', hpq', hz', hy'⟩, -⟩ := id hy
  have hyq : y ∈ segment ℝ p q := by
    have : segment ℝ p' q' = segment ℝ p q := by
      rw [← convexHull_pair, ← convexHull_pair, ← Finset.coe_pair, ← Finset.coe_pair,
        hp.isTransverseTo.pair_eq hpq hne hpq' hne' hz hz' hz0]
    exact this ▸ hy'
  have hqp : {q, p} ∈ K.faces := by rwa [Finset.pair_comm]
  have hz2 : z ∈ segment ℝ q p := by rwa [segment_symm]
  have hy2 : y ∈ segment ℝ q p := by rwa [segment_symm]
  -- the zeros on the two sides of the crossing make up those of the edge
  have hfin : (familyZeros φ h Y p q).Finite := hp.finite_crossings.subset fun w hw =>
    ⟨hw.2.1, {p, q}, hpq, Finset.card_pair hne, by
      rw [Finset.coe_pair, convexHull_pair]; exact hw.1⟩
  have hsub : familyZeros φ h Y p z ⊆ familyZeros φ h Y p q := fun w hw =>
    ⟨(convex_segment p q).segment_subset (left_mem_segment ℝ p q) hz hw.1, hw.2⟩
  have hsub' : familyZeros φ h Y q z ⊆ familyZeros φ h Y p q := fun w hw =>
    ⟨(convex_segment p q).segment_subset (right_mem_segment ℝ p q) hz hw.1, hw.2⟩
  have hsplit : familyZeros φ h Y p z ∪ familyZeros φ h Y q z = familyZeros φ h Y p q := by
    refine subset_antisymm (union_subset hsub hsub') fun w hw => ?_
    rcases mem_segment_or_mem_segment hne hw.1 hz with h' | h'
    exacts [.inl ⟨h', hw.2⟩, .inr ⟨mem_segment_reverse hne hz hw.1 h', hw.2⟩]
  have hcommon : familyZeros φ h Y p z ∩ familyZeros φ h Y q z = {z} := by
    refine subset_antisymm (fun w ⟨hw, hw'⟩ => ?_) (singleton_subset_iff.2
      ⟨⟨right_mem_segment ℝ _ _, hz0, hzY⟩, right_mem_segment ℝ _ _, hz0, hzY⟩)
    have hwpq := (hsub hw).1
    obtain ⟨tw, htw, rfl⟩ := exists_lineMap_eq hwpq
    obtain ⟨tz, htz, rfl⟩ := exists_lineMap_eq hz
    have h1 := (lineMap_mem_segment_iff hne htw.1 htz.1).1 hw.1
    have h2 := hw'.1
    rw [← AffineMap.lineMap_apply_one_sub q p tw, ← AffineMap.lineMap_apply_one_sub q p tz,
      lineMap_mem_segment_iff hne.symm (sub_nonneg.2 htw.2) (sub_nonneg.2 htz.2)] at h2
    rw [mem_singleton_iff, show tw = tz by linarith]
  have hcard := Set.ncard_union_add_ncard_inter (familyZeros φ h Y p z) (familyZeros φ h Y q z)
    (hfin.subset hsub) (hfin.subset hsub')
  rw [hsplit, hcommon, Set.ncard_singleton] at hcard
  have hT := h4 p q hne hpq
  have hyY : piece h (φ y) ∈ Y := by rw [hy.piece_eq hp]; exact hzY
  rcases mem_segment_or_mem_segment hne hz hyq with hzy | hyz
  · obtain ⟨hodd, -⟩ := hp.odd_familyZeros hY hne hpq hy hz hyq hzy hzY
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨l, hl⟩ := hT
    omega
  · obtain ⟨hodd, -⟩ := hp.odd_familyZeros hY hne.symm hqp hy hz2 hy2
      (mem_segment_reverse hne hyq hz hyz) hzY
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨l, hl⟩ := hT
    omega

/-- When every edge has evenly many gaps of the family, no gap of the family returns. -/
theorem not_returning_of_even [T2Space N] [IsManifold (𝓡 3) ∞ N] (hp : IsPosition K φ h)
    (hY : ∀ P ∈ Y, ∀ v, {v} ∈ K.faces → φ v ∉ P)
    (h4 : ∀ u v, u ≠ v → {u, v} ∈ K.faces → 4 ∣ (familyZeros φ h Y u v).ncard)
    (hg : IsGap K (h ∘ φ) a b) (haY : piece h (φ a) ∈ Y) :
    φ b ∉ connectedComponentIn {u | h u = 0} (φ a) := by
  intro hret
  obtain ⟨p, q, hne, hpq, ha, hb⟩ := hg.1
  let κ : E → E → ℕ := fun u w => (familyZeros φ h Y u w).ncard / 2 % 2
  -- the parity is the same from every end of every edge through the crossing
  have hwell : ∀ {u v u' v' w}, u ≠ v → {u, v} ∈ K.faces → w ∈ segment ℝ u v → u' ≠ v' →
      {u', v'} ∈ K.faces → w ∈ segment ℝ u' v' → h (φ w) = 0 → piece h (φ w) ∈ Y →
      κ u w = κ u' w := by
    intro u v u' v' w hne₁ huv hw hne₂ huv' hw' hw0 hwY
    have heq := hp.isTransverseTo.pair_eq huv hne₁ huv' hne₂ hw hw' hw0
    have hu' : u' = u ∨ u' = v := by
      have hmem : u' ∈ ({u, v} : Finset E) := heq ▸ Finset.mem_insert_self u' {v'}
      simpa using hmem
    rcases hu' with rfl | rfl
    · rfl
    · exact hp.familyParity_symm hY h4 hne₁ huv hw hw0 hwY
  have hinv : ∀ w, IsLinked K (h ∘ φ) a w → piece h (φ w) ∈ Y ∧ h (φ w) = 0 ∧
      ∀ u v, u ≠ v → {u, v} ∈ K.faces → w ∈ segment ℝ u v → κ u w = κ p a := by
    intro w hw
    induction hw with
    | refl =>
      exact ⟨haY, hg.2.2.1, fun u v hne' huv hw => hwell hne' huv hw hne hpq ha hg.2.2.1 haY⟩
    | @tail w w' _ hstep ih =>
      obtain ⟨hwY, hw0, hκ⟩ := ih
      obtain ⟨s, hs, h3, hpart⟩ := hstep
      obtain ⟨u, hu, v, hv, huv, hwuv⟩ := hpart.2.2.1
      obtain ⟨r, hur, hvr, rfl⟩ := exists_other_vertex h3 hu hv huv
      have hw'0 : h (φ w') = 0 := hpart.eq_zero.2
      have hw'Y : piece h (φ w') ∈ Y := by rw [hp.piece_eq_of_partners hs hpart]; exact hwY
      refine ⟨hw'Y, hw'0, fun u' v' hne' huv' hw'seg => ?_⟩
      have hedge : ∀ {c d}, c ∈ ({u, v, r} : Finset E) → d ∈ ({u, v, r} : Finset E) →
          ({c, d} : Finset E) ∈ K.faces := fun hc hd => K.down_closed hs
        (Finset.insert_subset hc (Finset.singleton_subset_iff.2 hd)) (Finset.insert_nonempty _ _)
      have key : ∀ {c d e}, c ≠ d → c ≠ e → d ≠ e → ({c, d, e} : Finset E) = {u, v, r} →
          w ∈ segment ℝ c d → w' ∈ segment ℝ c e → κ u' w' = κ p a := by
        intro c d e hcd hce hde hset hwc hw'c
        have hc : c ∈ ({u, v, r} : Finset E) := hset ▸ by simp
        have hd : d ∈ ({u, v, r} : Finset E) := hset ▸ by simp
        have he : e ∈ ({u, v, r} : Finset E) := hset ▸ by simp
        rw [hwell hne' huv' hw'seg hce (hedge hc he) hw'c hw'0 hw'Y,
          ← hκ c d hcd (hedge hc hd) hwc]
        have := ncard_corner hp.isTransverseTo hp.isSmoothNear hp.hasNormalTrace
          (Q := fun x => piece h (φ x) ∈ Y) (p := c) (q := d) (r := e)
          (fun x y hxy hx => by rw [hp.piece_eq_of_partners (hset ▸ hs) hxy]; exact hx)
          (hset ▸ hs) hcd hce hde hwc hw'c (hset ▸ hpart)
        exact congrArg (fun n => n / 2 % 2) this.symm
      rcases partner_mem_side hp.isTransverseTo hp.hasNormalTrace hs huv hur hvr hwuv hpart with
        ⟨h', -⟩ | ⟨h', -⟩
      · exact key huv hur hvr rfl hwuv h'
      · exact key huv.symm hvr hur (Finset.insert_comm v u {r}) (segment_symm ℝ u v ▸ hwuv) h'
  have hcb : IsCrossing K (h ∘ φ) b := hg.symm.isCrossing
  obtain ⟨hbY, hb0, hκb⟩ := hinv b (hp.linked_of_mem_sphere hg.isCrossing hcb hret)
  have hone : ∀ {u v}, u ≠ v → {u, v} ∈ K.faces → a ∈ segment ℝ u v → b ∈ segment ℝ u v →
      a ∈ segment ℝ u b → False := by
    intro u v hne' huv hau hbu hlt
    obtain ⟨⟨k, hk⟩, hsucc⟩ := hp.odd_familyZeros hY hne' huv hg hau hbu hlt haY
    have h1 : κ u b = κ p a := hκb u v hne' huv hbu
    have h2 : κ u a = κ p a := hwell hne' huv hau hne hpq ha hg.2.2.1 haY
    simp only [κ] at h1 h2
    omega
  rcases mem_segment_or_mem_segment hne ha hb with h' | h'
  · exact hone hne hpq ha hb h'
  · exact hone hne.symm (by rwa [Finset.pair_comm]) (segment_symm ℝ p q ▸ ha)
      (segment_symm ℝ p q ▸ hb) (mem_segment_reverse hne hb ha h')

/-- The pieces without vertices with a returning gap are no more than the edges. -/
theorem encard_returning_le [T2Space N] [IsManifold (𝓡 3) ∞ N] (hp : IsPosition K φ h)
    {A : Set (Set N)} (hv : ∀ P ∈ A, ∀ v, {v} ∈ K.faces → φ v ∉ P)
    (hret : ∀ P ∈ A, ∃ a b, IsGap K (h ∘ φ) a b ∧ piece h (φ a) = P ∧
      φ b ∈ connectedComponentIn {u | h u = 0} (φ a)) :
    A.encard ≤ {t ∈ K.faces | t.card = 2}.ncard := by
  classical
  set I := {t ∈ K.faces | t.card = 2}
  have hI : I.Finite := hp.isMesh.finite.sep _
  let cnt : Set (Set N) → Finset E → ℕ := fun Y t =>
    {w ∈ convexHull ℝ (t : Set E) | h (φ w) = 0 ∧ piece h (φ w) ∈ Y}.ncard
  have hseg : ∀ (Y : Set (Set N)) u v, familyZeros φ h Y u v =
      {w ∈ convexHull ℝ (({u, v} : Finset E) : Set E) | h (φ w) = 0 ∧ piece h (φ w) ∈ Y} :=
    fun Y u v => by rw [Finset.coe_pair, convexHull_pair]; rfl
  have hfin : ∀ (Y : Set (Set N)), ∀ t ∈ I,
      {w ∈ convexHull ℝ (t : Set E) | h (φ w) = 0 ∧ piece h (φ w) ∈ Y}.Finite := fun Y t ht =>
    hp.finite_crossings.subset fun w hw => ⟨hw.2.1, t, ht.1, ht.2, hw.1⟩
  -- disjoint families add
  have hadd : ∀ {Y Y' : Set (Set N)}, Disjoint Y Y' → ∀ t ∈ I,
      cnt (Y ∪ Y') t = cnt Y t + cnt Y' t := by
    intro Y Y' hd t ht
    rw [← Set.ncard_union_eq (disjoint_left.2 fun w hw hw' =>
      disjoint_left.1 hd hw.2.2 hw'.2.2) (hfin Y t ht) (hfin Y' t ht)]
    exact congrArg ncard (ext fun w => by simp only [mem_union, mem_ofPred_eq]; tauto)
  -- the number of ends is even
  have heven : ∀ {Y : Set (Set N)}, Y ⊆ A → ∀ t ∈ I, Even (cnt Y t) := by
    intro Y hYA t ht
    refine hp.even_ncard_of_gap_closed (fun w hw => ⟨⟨hw.2.1, t, ht.1, ht.2, hw.1⟩,
      hv _ (hYA hw.2.2)⟩) fun w hw y hwy => ⟨?_, hwy.2.2.2.1, by
        rw [hwy.piece_eq hp]; exact hw.2.2⟩
    obtain ⟨⟨p', q', hne', hpq', hw', hy'⟩, -⟩ := hwy
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 ht.2
    have hwseg : w ∈ segment ℝ u v := by
      have := hw.1
      rwa [Finset.coe_pair, convexHull_pair] at this
    rw [hp.isTransverseTo.pair_eq ht.1 huv hpq' hne' hwseg hw' hw.2.1, Finset.coe_pair,
      convexHull_pair]
    exact hy'
  suffices hfinset : ∀ 𝒜 : Finset (Set N), ↑𝒜 ⊆ A → 𝒜.card ≤ I.ncard by
    by_contra! hlt
    obtain ⟨D, hDA, hD⟩ := exists_subset_encard_eq
      (Order.add_one_le_of_lt hlt : (I.ncard : ℕ∞) + 1 ≤ A.encard)
    have hDf : D.Finite := Set.finite_of_encard_eq_coe (k := I.ncard + 1) (by simpa using hD)
    have h1 := hfinset hDf.toFinset (by simpa using hDA)
    rw [hDf.encard_eq_coe_toFinset_card, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_inj] at hD
    omega
  intro 𝒜 h𝒜
  let par : Finset (Set N) → (hI.toFinset → Bool) := fun B t =>
    decide (cnt (↑B) t.1 / 2 % 2 = 1)
  have hinj : Set.InjOn par 𝒜.powerset := by
    intro B hB B' hB' he
    rw [Finset.mem_coe, Finset.mem_powerset] at hB hB'
    -- the symmetric difference has evenly many gaps on each edge
    have hBA : (↑(B \ B' ∪ (B' \ B)) : Set (Set N)) ⊆ A := fun P hP => h𝒜 (by
      simp only [Finset.coe_union, Finset.coe_sdiff, mem_union, Set.mem_sdiff, Finset.mem_coe] at hP
      exact hP.elim (fun h' => hB h'.1) fun h' => hB' h'.1)
    have h4 : ∀ u v, u ≠ v → {u, v} ∈ K.faces →
        4 ∣ (familyZeros φ h (↑(B \ B' ∪ (B' \ B))) u v).ncard := by
      intro u v huv huvK
      have ht : ({u, v} : Finset E) ∈ I := ⟨huvK, Finset.card_pair huv⟩
      have h0 := congrFun he ⟨{u, v}, hI.mem_toFinset.2 ht⟩
      simp only [par, decide_eq_decide] at h0
      set C := (↑(B ∩ B') : Set (Set N))
      have e1 : cnt (↑B) {u, v} = cnt (↑(B \ B')) {u, v} + cnt C {u, v} := by
        rw [← hadd (Finset.disjoint_coe.2 (Finset.disjoint_sdiff_inter B B')) _ ht,
          ← Finset.coe_union, Finset.sdiff_union_inter]
      have e2 : cnt (↑B') {u, v} = cnt (↑(B' \ B)) {u, v} + cnt C {u, v} := by
        rw [show C = ↑(B' ∩ B) by rw [Finset.inter_comm],
          ← hadd (Finset.disjoint_coe.2 (Finset.disjoint_sdiff_inter B' B)) _ ht,
          ← Finset.coe_union, Finset.sdiff_union_inter]
      have e3 : cnt (↑(B \ B' ∪ (B' \ B))) {u, v} =
          cnt (↑(B \ B')) {u, v} + cnt (↑(B' \ B)) {u, v} := by
        rw [Finset.coe_union]
        exact hadd (Finset.disjoint_coe.2 disjoint_sdiff_sdiff) _ ht
      obtain ⟨k₁, hk₁⟩ := heven (Y := ↑(B \ B')) (fun P hP =>
        h𝒜 (hB (Finset.mem_sdiff.1 hP).1)) _ ht
      obtain ⟨k₂, hk₂⟩ := heven (Y := ↑(B' \ B)) (fun P hP =>
        h𝒜 (hB' (Finset.mem_sdiff.1 hP).1)) _ ht
      obtain ⟨k₃, hk₃⟩ := heven (Y := C) (fun P hP => h𝒜 (hB (Finset.mem_inter.1 hP).1)) _ ht
      rw [hseg]
      show 4 ∣ cnt (↑(B \ B' ∪ (B' \ B))) {u, v}
      omega
    by_contra hne
    obtain ⟨P, hP⟩ : (B \ B' ∪ (B' \ B)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h'
      obtain ⟨h1, h2⟩ := Finset.union_eq_empty.1 h'
      exact hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 h1)
        (Finset.sdiff_eq_empty_iff_subset.1 h2))
    obtain ⟨a, b, hg, haP, hbS⟩ := hret P (hBA hP)
    exact hp.not_returning_of_even (fun Q hQ => hv Q (hBA hQ)) h4 hg (by rw [haP]; exact hP) hbS
  have hle := Finset.card_le_card_of_injOn par (fun B _ => Finset.mem_univ (par B)) hinj
  rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe] at hle
  rw [Set.ncard_eq_toFinset_card I hI]
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 hle

end IsPosition

end KneserMilnor
