/-
The model of a lollipop tree as a planar spine drawn below a row of holes.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.TreeModel.Unnested
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.TreeDrawing

/-!
# The model of a lollipop tree

Two hanging upright trees of an edge give a planar spine with the same graph, whose points are the
middles of the holes in the order of the leaves and whose part that carries the states lies in the
planar region.  Read upwards, the loops from the left, its bands and discs draw the two trees.

## Main definitions

* `Canon.BHMVPlanar.readStrip`: the reading of a band.

## Main results

* `Canon.LollipopIncidence.exists_treeModel`: the model.
-/

noncomputable section

open Set Complex

namespace Canon

open BHMVPlanar Standardisation

/-- The coordinate of a band at a point of the square of a strip: read from the end `r`, with the
second coordinate multiplied by `s`. -/
def BHMVPlanar.readStrip (r : Bool) (s : ℝ) (p : ℝ × ℝ) : ℂ :=
  if r then 1 - ⟨p.1, s * p.2⟩ else ⟨p.1, s * p.2⟩

namespace TreePlan

variable {nV nE g : ℕ} {ends : Fin nE → Bool → Fin nV} {loop : Fin g → Fin nE}
  {slot : Fin nE → Bool → Fin 3} {π : Fin g ≃ Fin g} {e₀ : Fin nE} {b₀ : Bool}
  (P : TreePlan ends loop slot π e₀ b₀)

/-- A strip of the plan is an edge read upwards. -/
theorem band_readStrip (e : Fin nE) (s : ℝ) (p : ℝ × ℝ) :
    P.band e (readStrip (P.edgeRev e) s p) = P.edgeMap e ⟨p.1, s * p.2⟩ := by
  cases hr : P.edgeRev e <;> simp [band, readStrip, hr]

/-- The middle part of a band fills what its reading upwards fills. -/
theorem band_core_image (e : Fin nE) {z : ℂ} (hz : z ∈ bandCore) :
    ∃ y ∈ bandCore, P.band e z = P.edgeMap e y := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  cases hr : P.edgeRev e
  · exact ⟨z, ⟨⟨h1, h2⟩, h3, h4⟩, by simp [band, hr]⟩
  · exact ⟨1 - z, ⟨⟨by simp; linarith, by simp; linarith⟩, by simp; linarith, by simp; linarith⟩,
      by simp [band, hr]⟩

variable (hg : 2 ≤ g)
include hg

omit hg in
/-- A point of a column at a level of the squares is in the rectangle below the cut. -/
theorem mem_lowBox {v : Fin nV} {z : ℂ} (hx : z.re ∈ P.column v) (h1 : -(19 / 10) ≤ z.im)
    (h2 : z.im ≤ -(101 / 100)) : equivRealProdCLM z ∈ lowBox g := by
  have hc : (P.col v : ℝ) + P.len v ≤ g := by exact_mod_cast P.col_add_len v
  have : (0 : ℝ) ≤ P.col v := Nat.cast_nonneg _
  exact ⟨⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩, by simpa using h1, by simpa using h2⟩

/-- The part of a loop over the cut is in the cell over its hole. -/
theorem loop_cell (i : Fin g) {z : ℂ} (hz : z ∈ bandCore) (ht : z.re ∈ Icc (1 / 8 : ℝ) (7 / 8)) :
    equivRealProdCLM (P.edgeMap (loop i) z) ∈ petalCell (P.mid (ends (loop i) false)) ∧
      ((P.edgeMap (loop i) z).im = -(101 / 100) → z.re = 1 / 8 ∨ z.re = 7 / 8) := by
  have hz' : z ∈ bandRect := bandCore_subset hz
  obtain ⟨hre, ⟨-, him⟩, -, -, htop⟩ := P.loop_mem hg i hz'
  obtain ⟨h1, h2, h3⟩ := htop ht (abs_le.2 ⟨hz.2.1, hz.2.2⟩)
  refine ⟨⟨?_, ⟨?_, ?_⟩, ?_⟩, h2⟩
  · simp only [equivRealProdCLM_apply]
    linarith [hz.2.2]
  · simpa using h1
  · simp only [equivRealProdCLM_apply]
    linarith [hz.2.2]
  · simpa using h3

/-- The part of the spine that carries the states lies in the planar region. -/
theorem core_subset (hI : LollipopIncidence ends loop slot) :
    equivRealProdCLM '' (P.spine hg hI).core ⊆ (planarRegion g : Set (ℝ × ℝ)) := by
  obtain ⟨hu, hu'⟩ := unit_pos hg
  have hbox : ∀ {z : ℂ} {v : Fin nV}, z.re ∈ P.column v → -(19 / 10) ≤ z.im →
      z.im ≤ -(101 / 100) → equivRealProdCLM z ∈ (planarRegion g : Set (ℝ × ℝ)) :=
    fun hx h1 h2 => lowBox_subset (by omega) (P.mem_lowBox hx h1 h2)
  have hsq : ∀ v, ∀ w ∈ stdSquare,
      equivRealProdCLM (P.square hg v w) ∈ (planarRegion g : Set (ℝ × ℝ)) := fun v w hw => by
    obtain ⟨h1, h2, h3⟩ := P.square_mem hg v hw
    obtain ⟨h4, h5⟩ := P.height_mem hg v
    exact hbox h1 (by linarith) (by linarith)
  rintro _ ⟨x, ((hx | hx) | hx), rfl⟩
  · obtain ⟨v, w, hw, rfl⟩ := mem_iUnion.1 hx
    exact hsq v w (stateRect_subset hw)
  · obtain ⟨e, hx⟩ := mem_iUnion.1 hx
    obtain ⟨b, w, hw, rfl⟩ := mem_iUnion.1 hx
    exact hsq _ w (armRect_subset _ hw)
  · obtain ⟨e, z, hz, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨y, hy, hye⟩ := P.band_core_image e hz
    rw [show (P.spine hg hI).band e z = _ from hye]
    have hy' := bandCore_subset hy
    by_cases hl : e ∈ range loop
    · obtain ⟨i, rfl⟩ := hl
      by_cases ht : y.re ∈ Icc (1 / 8 : ℝ) (7 / 8)
      · have := (P.loop_cell hg i hy ht).1
        rw [(P.leaf i).2.2] at this
        exact petalCell_subset _ this
      · obtain ⟨-, ⟨h2, -⟩, -, hleg, -⟩ := P.loop_mem hg i hy'
        obtain ⟨h3, -⟩ := hleg (by
          rw [mem_Icc, not_and_or, not_le, not_le] at ht
          exact ht.imp le_of_lt le_of_lt)
        refine hbox (P.edgeMap_loop_mem hg i hy').1 ?_ h3
        linarith [(P.height_mem hg (ends (loop i) false)).1]
    rcases eq_or_ne e e₀ with rfl | h0
    · obtain ⟨hre, h1, h2, -⟩ := P.root_mem hg hy'
      refine lowBox_subset (by omega) ⟨by simpa using hre, by simpa using h1.le, ?_⟩
      have := (P.height_mem hg (ends e b₀)).2
      simp only [equivRealProdCLM_apply]
      linarith
    · obtain ⟨h1, ⟨h2, h3⟩, -⟩ := P.rising_mem hg hl h0 hy'
      refine hbox h1 ?_ ?_
      · linarith [(P.height_mem hg (ends e (P.edgeRev e))).1]
      · linarith [(P.height_mem hg (ends e (!P.edgeRev e))).2]

/-- A rising edge read with the second coordinate reversed is a rising strip. -/
theorem isRisingStrip (hI : LollipopIncidence ends loop slot) {e : Fin nE} (hl : e ∉ range loop)
    (h0 : e ≠ e₀) {strip : Fin nE → ℝ × ℝ → ℝ × ℝ}
    (hs : ∀ p : ℝ × ℝ, strip e p = equivRealProdCLM (P.edgeMap e ⟨p.1, -p.2⟩)) :
    IsRisingStrip P.mid P.height (unit g) strip e
      (P.mid (ends e (P.edgeRev e)) + windowWarp (slotX (slot e (P.edgeRev e))))
      (P.height (ends e (P.edgeRev e)) + unit g) (ends e (!P.edgeRev e))
      (P.col (ends e (!P.edgeRev e))) (P.len (ends e (!P.edgeRev e))) := by
  obtain ⟨hu, -⟩ := unit_pos hg
  obtain ⟨hk, hk', hd, -⟩ := (P.edgeRev_spec e).2.2 hl h0
  have hslot : ∀ i b, slot (loop i) b ≠ slot (loop i) (!b) := fun i c h => by
    simpa using congrArg Prod.snd (hI.slot_injective (loop i, c) (loop i, !c)
      ((hI.ends_loop i c).trans (hI.ends_loop i (!c)).symm) h)
  have hloop : ∀ i, ends (loop i) true = ends (loop i) false := fun i => hI.ends_loop i true
  refine ⟨?_, fun s hs' => ?_, fun p hp => ?_⟩
  · rw [height, height, hd]
    push_cast
    linarith
  · have h1 : |-s| ≤ 9 / 4 := abs_le.2 ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
    have hsign : slotSign (slot e (P.edgeRev e)) = 1 := by
      generalize slot e (P.edgeRev e) = k at hk
      fin_cases k <;> simp_all [slotSign]
    rw [hs, hs, P.edgeMap_start hg hslot hloop _ (z := ⟨0, -s⟩) h1 (by norm_num),
      P.edgeMap_end hg hslot hloop _ (z := ⟨1, -s⟩) h1 (by norm_num),
      P.square_arm hg _ _ (z := ⟨0, -s⟩) h1, P.square_arm hg _ _ (z := ⟨1, -s⟩) h1, hsign, hk',
      windowWarp_slotX.1]
    constructor <;> simp [slotSign] <;> ring
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    obtain ⟨a1, a2, a3, a4⟩ := P.rising_mem hg hl h0
      (z := ⟨p.1, -p.2⟩) ⟨⟨h1, h2⟩, by simp only; linarith, by simp only; linarith⟩
    rw [hs]
    refine ⟨⟨by simpa using a1.1, ?_⟩, by simpa using a2, by simpa using a3, by simpa using a4⟩
    simp only [equivRealProdCLM_apply]
    linarith [a1.2]

end TreePlan

namespace LollipopIncidence

open EdgeTree (InPair)

variable {nV nE g : ℕ} {ends : Fin nE → Bool → Fin nV} {loop : Fin g → Fin nE}
  {slot : Fin nE → Bool → Fin 3} (hI : LollipopIncidence ends loop slot)
include hI

/-- **The model of two trees of an edge**: a planar spine with their graph that is unnested, with
the middles of the holes for its points and with bands and discs that draw the trees. -/
theorem exists_treeModel (hg : 2 ≤ g) {L R : EdgeTree nE g} (hL : L.Hangs ends loop slot)
    (hR : R.Hangs ends loop slot) (hLR : R.label = (L.label.1, !L.label.2))
    (hLu : L.Upright slot) (hRu : R.Upright slot) {π : Fin g ≃ Fin g}
    (hπ : L.leaves ++ R.leaves = List.ofFn π) :
    ∃ (S₀ : PlanarSpine nV nE g) (X Y : Fin nV → ℝ) (η τ : ℝ) (rev : Fin nE → Bool),
      S₀.ends = ends ∧ S₀.loop = loop ∧ S₀.slot = slot ∧ S₀.IsUnnested ∧ S₀.IsTree ∧
      (∀ i, S₀.puncture i = (petalCentre (π.symm i) : ℂ)) ∧
      equivRealProdCLM '' S₀.core ⊆ (planarRegion g : Set (ℝ × ℝ)) ∧
      rev L.label.1 = L.label.2 ∧ (∀ i, slot (loop i) (rev (loop i)) = 2) ∧
      (∀ e, e ∉ range loop → e ≠ L.label.1 → slot e (rev e) ≠ 0) ∧
      IsTreeDrawing ends loop X Y η τ
        (fun e p => equivRealProdCLM
          (S₀.band e (readStrip (rev e) (if e = L.label.1 then 1 else -1) p)))
        (fun v => equivRealProdCLM '' (S₀.chart v '' (stateRect ∪ ⋃ k, armRect k))) L R := by
  obtain ⟨P, hP⟩ := hI.exists_treePlan hL hR hLR hLu hRu hπ
  obtain ⟨hu, hu'⟩ := TreePlan.unit_pos hg
  have hslot : ∀ i b, slot (loop i) b ≠ slot (loop i) (!b) := fun i c h => by
    simpa using congrArg Prod.snd (hI.slot_injective (loop i, c) (loop i, !c)
      ((hI.ends_loop i c).trans (hI.ends_loop i (!c)).symm) h)
  have hloop : ∀ i, ends (loop i) true = ends (loop i) false := fun i => hI.ends_loop i true
  have hrev0 := (P.edgeRev_spec L.label.1).1 rfl
  have hw := TreePlan.windowWarp_slotX
  refine ⟨P.spine hg hI, P.mid, P.height, TreePlan.unit g, 1 / 8, P.edgeRev, rfl, rfl, rfl,
    P.isUnnested_spine hg hI, P.isTree_spine hg hI, fun i => rfl, P.core_subset hg hI, hrev0,
    fun i => ((P.edgeRev_spec _).2.1 (mem_range_self i) hslot).1,
    fun e he hne => ((P.edgeRev_spec e).2.2 he hne).1, ?_⟩
  -- the strips of the plan
  set strip := fun e (p : ℝ × ℝ) => equivRealProdCLM
    ((P.spine hg hI).band e (readStrip (P.edgeRev e) (if e = L.label.1 then 1 else -1) p))
    with hstrip
  have hrd : ∀ e, e ≠ L.label.1 → ∀ p : ℝ × ℝ,
      strip e p = equivRealProdCLM (P.edgeMap e ⟨p.1, -p.2⟩) := fun e he p => by
    simp only [hstrip, if_neg he]
    rw [show (P.spine hg hI).band e _ = _ from P.band_readStrip e (-1) p, neg_one_mul]
  have hrd0 : ∀ p : ℝ × ℝ, strip L.label.1 p = equivRealProdCLM (P.edgeMap L.label.1 ⟨p.1, p.2⟩) :=
    fun p => by
    simp only [hstrip, if_true]
    rw [show (P.spine hg hI).band L.label.1 _ = _ from P.band_readStrip _ 1 p, one_mul]
  have hcore : ∀ p ∈ stripSquare, (⟨p.1, p.2⟩ : ℂ) ∈ bandCore ∧ (⟨p.1, -p.2⟩ : ℂ) ∈ bandCore :=
    fun p ⟨⟨h1, h2⟩, h3, h4⟩ =>
      ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨⟨h1, h2⟩, by simp only; linarith, by simp only; linarith⟩⟩
  have hend : ∀ {s : ℝ} (t : ℝ), s ∈ Icc (-1 : ℝ) 1 → |(⟨t, -s⟩ : ℂ).im| ≤ 9 / 4 :=
    fun {s} t hs => abs_le.2 ⟨by simp only; linarith [hs.2], by simp only; linarith [hs.1]⟩
  have hroot : P.height (ends L.label.1 L.label.2) = -(8 / 5) ∧
      P.height (ends L.label.1 (!L.label.2)) = -(8 / 5) := by
    simp [TreePlan.height, P.root.2.2.2.1, P.root.2.2.2.2.1]
  have hdrawn : ∀ S a b, InPair L R S a b →
      DrawnTree ends loop P.mid P.height (TreePlan.unit g) (1 / 8) strip S a := by
    intro S
    induction S with
    | leaf h i =>
      intro a b hp
      obtain ⟨hv1, -, -, hv4⟩ := hP _ a b hp
      have hv : ends h.1 h.2 = ends (loop i) false := (hp.hangs hL hR).2
      refine ⟨hv4, ?_⟩
      rw [hv]
      have hne : loop i ≠ L.label.1 := fun e => hL.label_notMem ⟨i, e⟩
      obtain ⟨hk, hk'⟩ := (P.edgeRev_spec _).2.1 (mem_range_self i) hslot
      have hY : P.height (ends (loop i) false) + TreePlan.unit g < -(101 / 100) := by
        linarith [(P.height_mem hg (ends (loop i) false)).2]
      have hcol : P.col (ends (loop i) false) = a := hv ▸ hv1
      refine ⟨hY, fun s hs => ?_, fun p hp' ht => ?_, fun p hp' ht => ?_⟩
      · simp only [hrd _ hne]
        have hm : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → (⟨t, -s⟩ : ℂ) ∈ bandCore := fun t ht =>
          ⟨ht, by simp only; linarith [hs.2], by simp only; linarith [hs.1]⟩
        have hb : ∀ c, ends (loop i) c = ends (loop i) false := hI.ends_loop i
        have hlegs : ∀ t : ℝ, (t = 1 / 8 ∨ t = 7 / 8) →
            (P.edgeMap (loop i) ⟨t, -s⟩).im = -(101 / 100) := fun t ht => by
          obtain ⟨-, -, -, hleg, htop⟩ := P.loop_mem hg i
            (bandCore_subset (hm t (by rcases ht with rfl | rfl <;> norm_num)))
          obtain ⟨h1, -⟩ := hleg (by rcases ht with rfl | rfl <;> norm_num)
          obtain ⟨h2, -⟩ := htop (by rcases ht with rfl | rfl <;> norm_num)
            (abs_le.2 ⟨by simp only; linarith [hs.2], by simp only; linarith [hs.1]⟩)
          linarith
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [P.edgeMap_start hg hslot hloop _ (hend 0 hs) (by norm_num),
            P.square_arm hg _ _ (hend 0 hs), hk, hw.2.2, hb]
          simp [slotSign]
          ring
        · obtain ⟨-, -, -, hleg, -⟩ := P.loop_mem hg i (bandCore_subset (hm (1 / 8) (by norm_num)))
          have := (hleg (.inl le_rfl)).2.1 le_rfl
          refine Prod.ext ?_ (hlegs _ (.inl rfl))
          simp only [equivRealProdCLM_apply, this]
          ring
        · obtain ⟨-, -, -, hleg, -⟩ := P.loop_mem hg i (bandCore_subset (hm (7 / 8) (by norm_num)))
          have := (hleg (.inr le_rfl)).2.2.1 le_rfl
          rw [show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num]
          refine Prod.ext ?_ (hlegs _ (.inr rfl))
          simp only [equivRealProdCLM_apply, this]
          ring
        · rw [P.edgeMap_end hg hslot hloop _ (hend 1 hs) (by norm_num),
            P.square_arm hg _ _ (hend 1 hs), hk', hw.2.1, hb]
          simp [slotSign]
          ring
      · rw [show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num] at ht ⊢
        have hz := bandCore_subset (hcore p hp').2
        obtain ⟨-, ⟨h2, -⟩, h3, hleg, -⟩ := P.loop_mem hg i hz
        obtain ⟨l1, l2, l3, l4⟩ := hleg ht
        have hcl := (P.edgeMap_loop_mem hg i hz).1
        have him : |p.2| ≤ 1 := abs_le.2 hp'.2
        obtain ⟨i1, i2⟩ := abs_le.1 him
        rw [hrd _ hne]
        refine ⟨⟨?_, ?_⟩, ⟨by simpa using h2, by simpa using l1⟩, fun h => ?_, fun h => ?_,
          by simpa using h3, by simpa using l4⟩
        · have := hcl.1
          rw [hcol] at this
          simpa using this
        · have := hcl.2
          rw [hcol, (P.leaf i).2.1] at this
          simp only [equivRealProdCLM_apply]
          push_cast at this ⊢
          linarith
        · have := l2 h
          simp only [equivRealProdCLM_apply, this]
          linarith
        · have := l3 h
          simp only [equivRealProdCLM_apply, this]
          linarith
      · rw [show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num] at ht ⊢
        obtain ⟨h1, h2⟩ := P.loop_cell hg i (hcore p hp').2 ht
        rw [hrd _ hne]
        exact ⟨h1, by simpa using h2⟩
    | node h l r ihl ihr =>
      intro a b hp
      obtain ⟨-, -, -, hv4⟩ := hP _ a b hp
      obtain ⟨hpl, hpr⟩ := hp.children
      obtain ⟨-, -, -, hlv, hrv, hls, hrs⟩ := hp.hangs hL hR
      have h0 : slot h.1 h.2 = 0 := (hp.upright hLu hRu).slot_label
      simp only [h0, zero_add] at hls hrs
      have key : ∀ (c : EdgeTree nE g) (a' : ℕ) (k : Fin 3), InPair L R c a' (b + 1) → k ≠ 0 →
          ends c.label.1 (!c.label.2) = ends h.1 h.2 → slot c.label.1 (!c.label.2) = k →
          IsRisingStrip P.mid P.height (TreePlan.unit g) strip c.label.1
            (P.mid (ends h.1 h.2) + windowWarp (slotX k))
            (P.height (ends h.1 h.2) + TreePlan.unit g) (ends c.label.1 c.label.2) a'
            c.leaves.length := by
        intro c a' k hc hk0 hev hs
        obtain ⟨hc1, hc2, -, -⟩ := hP c a' (b + 1) hc
        have hl : c.label.1 ∉ range loop := (hc.hangs hL hR).label_notMem
        have hne : c.label.1 ≠ L.label.1 := fun e => by
          rw [e] at hs
          rcases LollipopIncidence.bool_cases L.label.2 (!c.label.2) with e' | e' <;> rw [e'] at hs
          · exact hk0 (hs ▸ P.root.2.1)
          · exact hk0 (hs ▸ P.root.2.2.1)
        obtain ⟨hr, -⟩ := (P.edgeRev_spec c.label.1).2.2 hl hne
        have hrev : P.edgeRev c.label.1 = !c.label.2 := by
          rcases LollipopIncidence.bool_cases c.label.2 (P.edgeRev c.label.1) with e' | e'
          · exact absurd (e' ▸ (hc.upright hLu hRu).slot_label) hr
          · exact e'
        have := P.isRisingStrip hg hI hl hne (strip := strip) (hrd _ hne)
        rw [hrev, Bool.not_not, hev, hs, hc1, hc2] at this
        exact this
      refine ⟨hv4, ?_, ?_, ihl a (b + 1) hpl, ihr _ (b + 1) hpr⟩
      · have := key l a 2 hpl (by decide) hlv hls
        rwa [hw.2.2, ← sub_eq_add_neg] at this
      · have := key r _ 1 hpr (by decide) hrv hrs
        rwa [hw.2.1] at this
  refine ⟨hu, ⟨by norm_num, by norm_num⟩, ?_, ?_, fun s hs => ?_, fun p hp => ?_,
    hdrawn L 0 0 (.inl (.here _ _ _)), hdrawn R _ 0 (.inr (.here _ _ _))⟩
  · rintro v _ ⟨_, ⟨w, hw', rfl⟩, rfl⟩
    have hsq : w ∈ stdSquare := by
      rcases hw' with hw' | hw'
      · exact stateRect_subset hw'
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hw'
        exact armRect_subset k hk
    obtain ⟨⟨w1, w2⟩, w3, w4⟩ := hsq
    simp only [show (P.spine hg hI).chart v = P.square hg v from rfl, equivRealProdCLM_apply,
      P.square_apply, add_sub_cancel_left, mem_Icc]
    refine ⟨(abs_windowWarp_le (abs_le.2 ⟨w1, w2⟩) (by norm_num)).trans (by norm_num),
      ⟨by nlinarith, by nlinarith⟩, fun e => ?_, fun e => ?_⟩
    · have hi : w.im = -1 := by nlinarith
      rcases hw' with hw' | hw'
      · linarith [hw'.2.1]
      obtain ⟨k, hk, hk'⟩ := mem_iUnion.1 hw'
      fin_cases k <;> simp [slotSign, hi, slotX] at hk hk' ⊢ <;> norm_num at hk'
      rw [windowWarp_middle (hk.trans (by norm_num)), abs_div]
      norm_num
      linarith
    · have hi : w.im = 1 := by nlinarith
      rcases hw' with hw' | hw'
      · linarith [hw'.2.2]
      obtain ⟨k, hk, hk'⟩ := mem_iUnion.1 hw'
      fin_cases k <;> simp [slotSign, hi, slotX] at hk hk' ⊢ <;> norm_num at hk'
      · obtain ⟨k1, k2⟩ := abs_le.1 hk
        refine .inr (abs_le.2 ?_)
        rw [windowWarp_right (by linarith)]
        constructor <;> linarith
      · obtain ⟨k1, k2⟩ := abs_le.1 hk
        refine .inl (abs_le.2 ?_)
        rw [windowWarp_left (by linarith)]
        constructor <;> linarith
  · rw [hLR, hroot.1, hroot.2]
  · have h1 : |s| ≤ 9 / 4 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [hrd0, hrd0, hLR, P.edgeMap_start hg hslot hloop _ (z := ⟨0, s⟩) h1 (by norm_num),
      P.edgeMap_end hg hslot hloop _ (z := ⟨1, s⟩) h1 (by norm_num), hrev0,
      P.square_arm hg _ _ (z := ⟨0, s⟩) h1, P.square_arm hg _ _ (z := ⟨1, s⟩) h1, P.root.2.1,
      P.root.2.2.1, hw.1, hroot.1, hroot.2]
    constructor <;> refine Prod.ext ?_ ?_ <;> simp [slotSign] <;> ring
  · obtain ⟨hre, h1, h2, h3⟩ := P.root_mem hg (bandCore_subset (hcore p hp).1)
    rw [hrd0]
    refine ⟨⟨by simpa using hre, ⟨by simpa using h1.le, ?_⟩⟩, by simpa using h1,
      by simpa using h2, fun e => ?_⟩
    · simp only [equivRealProdCLM_apply]
      linarith [hroot.1]
    · exact (h3 (by simpa using e)).imp (fun h => h.1) fun h => h.1

end LollipopIncidence

end Canon

end
