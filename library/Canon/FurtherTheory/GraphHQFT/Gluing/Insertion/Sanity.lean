import Canon.FurtherTheory.GraphHQFT.Gluing.Insertion
import Canon.Lemmas.FurtherTheory.GraphHQFT.DividedArc
import Canon.Lemmas.FurtherTheory.GraphHQFT.Pieces

/-!
# Tests for coupons inserted in arcs

* A coupon can be inserted in every arc, with either of its sides as the bottom base, and so that it
  avoids finitely many points.
* The new graph has one arc and one coupon more.  So no graph has a coupon inserted in itself, and
  in a graph without arcs no coupon can be inserted.
* The coupon divides one arc in two different pieces.  Every end of an arc away from it is the same
  end of the old arc, so no arc changes its direction.  The bands of the other arcs are kept.
* The points of the new graph are those of the old one and of the new coupon.
* The framing is kept: pushed along it, the divided arc is still made up of its pieces and of the
  middle line of the coupon, which is therefore not twisted.
-/

namespace FurtherTheory.GraphHQFT.InsertionSanity

open Set Topology
open RibbonGraphB (level)
open FieldTheoryResults.SurgeryHQFT (box)
open scoped Manifold unitInterval

variable {W : HQFT.Cobordism.{0} 2} {Γ Γ' : RibbonGraph W}

/-- **Example.**  A coupon can be inserted in every arc, so that it avoids finitely many points off
the graph.  The arc on its bottom base runs out of the coupon if `e` is `true`. -/
theorem exists_insertion (Γ : RibbonGraph W) (r : Fin Γ.arcs) (e : Bool) {A : Set W.W}
    (hA : A.Finite) (h : Disjoint A Γ.support) : ∃ (Γ' : RibbonGraph W) (J : Γ.Insertion Γ'),
      J.arc J.below.1 = r ∧ J.below.2 = e ∧ Disjoint A Γ'.support :=
  Γ.exists_insertion r e hA h

/-- The new graph has one coupon more. -/
theorem coupons_eq (J : Γ.Insertion Γ') : Γ'.coupons = Γ.coupons + 1 :=
  J.coupons_eq

/-- The new graph has one arc more. -/
theorem arcs_eq (J : Γ.Insertion Γ') : Γ'.arcs = Γ.arcs + 1 :=
  J.arcs_eq

/-- **Non-example.**  No graph has a coupon inserted in itself. -/
theorem isEmpty_insertion_self (Γ : RibbonGraph W) : IsEmpty (Γ.Insertion Γ) :=
  ⟨fun J => absurd J.coupons_eq (by omega)⟩

/-- **Non-example.**  In a graph without arcs no coupon can be inserted. -/
theorem isEmpty_insertion (h : Γ.arcs = 0) : IsEmpty (Γ.Insertion Γ') :=
  ⟨fun J => (Fin.cast h (J.arc J.above)).elim0⟩

/-- The arcs on the two bases of the coupon are different. -/
theorem below_ne_above (J : Γ.Insertion Γ') : J.below.1 ≠ J.above :=
  J.below_ne_above

/-- Every arc has a piece, and only the two arcs at the new coupon are on the same old arc. -/
theorem pieces (J : Γ.Insertion Γ') : Function.Surjective J.arc ∧ ∀ a b, J.arc a = J.arc b ↔
    a = b ∨ a = J.below.1 ∧ b = J.above ∨ a = J.above ∧ b = J.below.1 :=
  ⟨J.arc_surjective, fun _ _ => J.arc_eq_arc_iff⟩

/-- Away from the new coupon every end of an arc is the same end of the old arc. -/
theorem end_eq (J : Γ.Insertion Γ') {a : Fin Γ'.arcs × Bool} (h₀ : a ≠ J.below)
    (h₁ : a ≠ (J.above, !J.below.2)) :
    Γ'.arc a.1 (1 / 2, RibbonGraphB.level a.2, 0) =
      Γ.arc (J.arc a.1) (1 / 2, RibbonGraphB.level a.2, 0) :=
  J.arc_level_eq h₀ h₁

/-- The bands away from the divided arc are kept. -/
theorem band_eq (J : Γ.Insertion Γ') {a : Fin Γ'.arcs} (h : J.arc a ≠ J.arc J.below.1) :
    Γ'.arc a '' box = Γ.arc (J.arc a) '' box :=
  (J.arc_eq_of_ne a h).image_eq

/-- The points of the new graph are those of the old one and of the new coupon. -/
theorem support_eq (J : Γ.Insertion Γ') : Γ'.support = Γ.support ∪
    Γ'.coupon (J.coupon none) '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}) := by
  refine subset_antisymm ?_ (union_subset J.support_subset fun w hw => .inl (mem_iUnion.2 ⟨_, hw⟩))
  rintro w (h | h) <;> simp only [mem_iUnion, mem_image] at h
  · obtain ⟨c, q, hq, rfl⟩ := h
    obtain ⟨_ | c, rfl⟩ := J.coupon.surjective c
    · exact .inr ⟨q, hq, rfl⟩
    · exact .inl (.inl (mem_iUnion.2 ⟨c, q, hq, (J.coupon_eq c
        ⟨hq.1, hq.2.1, by rw [hq.2.2]; norm_num⟩).symm⟩))
  · obtain ⟨r, ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, rfl⟩ := h
    obtain ⟨t', ht', h⟩ := J.exists_arc_mid r ht (z := 0) (by norm_num)
    exact .inl (.inr (mem_iUnion.2 ⟨J.arc r, (1 / 2, t', 0), ⟨rfl, ht', rfl⟩, h.symm⟩))

/-- The middle line of the new coupon, pushed along the framing, runs along the divided arc between
two heights that do not depend on how far it is pushed. -/
theorem exists_height (J : Γ.Insertion Γ') : ∃ x : Bool → I, ∀ z ∈ Icc (-1 : ℝ) 1, ∃ f : I → I,
    Continuous f ∧ Function.Injective f ∧ f 0 = x false ∧ f 1 = x true ∧ ∀ t : I,
      Γ'.coupon (J.coupon none) (1 / 2, t, z) = Γ.arc (J.arc J.below.1) (1 / 2, f t, z) := by
  have hx : ∀ top : Bool, ∃ x : I, ∀ z ∈ Icc (-1 : ℝ) 1, Γ'.coupon (J.coupon none)
      (1 / 2, level top, z) = Γ.arc (J.arc J.below.1) (1 / 2, x, z) := fun top => by
    obtain ⟨a, ha, hr⟩ : ∃ a, Γ'.legs (J.coupon none) top = [a] ∧ J.arc a.1 = J.arc J.below.1 := by
      cases top
      · exact ⟨_, J.legs_false, rfl⟩
      · exact ⟨_, J.legs_true, J.arc_above⟩
    have hn : (Γ'.legs (J.coupon none) top).length = 1 := by rw [ha]; rfl
    let i : Fin (Γ'.legs (J.coupon none) top).length := ⟨0, hn ▸ one_pos⟩
    have hi : (Γ'.legs (J.coupon none) top).get i = a := List.mem_singleton.1
      ((congrArg ((Γ'.legs (J.coupon none) top).get i ∈ ·) ha).mp (List.get_mem _ i))
    obtain ⟨f, -, H⟩ := J.arc_eq a.1
    refine ⟨⟨f (level a.2), (H (1 / 2, level a.2, 0)
      ⟨by norm_num, RibbonGraph.level_mem _, by norm_num⟩).1⟩, fun z hz => ?_⟩
    obtain ⟨-, w, -, h⟩ := H (1 / 2, level a.2, z) ⟨by norm_num, RibbonGraph.level_mem _, hz⟩
    have hc := Γ'.arc_level (J.coupon none) top i (s := 1 / 2) (z := z) (by norm_num) hz
    rw [hi, h, hr, sub_self, mul_zero, add_zero] at hc
    refine Eq.trans (congrArg (Γ'.coupon (J.coupon none)) ?_) hc.symm
    unfold joint
    split_ifs <;> norm_num [FieldTheoryResults.SurgeryHQFT.portPlace, i, hn]
  choose x hx using hx
  refine ⟨x, fun z hz => ?_⟩
  have hb : ∀ t : I, ((1 / 2, (t : ℝ), z) : ℝ × ℝ × ℝ) ∈ box := fun t => ⟨by norm_num, t.2, hz⟩
  have hl : IsClosedEmbedding fun t : I => Γ.arc (J.arc J.below.1) (1 / 2, t, z) :=
    ((Γ.continuousOn_thick (.inl _)).comp_continuous (by fun_prop) hb).isClosedEmbedding
      fun t t' h => Subtype.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
        (Γ.injOn_thick (.inl _) (hb t) (hb t') h))
  choose f hf h using fun t : I => J.inserted t t.2 z hz
  refine ⟨fun t => ⟨f t, hf t⟩, hl.isInducing.continuous_iff.2 ?_, fun t t' e => ?_, ?_, ?_, h⟩
  · exact ((Γ'.continuousOn_thick (.inr (J.coupon none))).comp_continuous (by fun_prop) hb).congr h
  · exact Subtype.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
      (Γ'.injOn_thick (.inr (J.coupon none)) (hb t) (hb t') ((h t).trans
        ((congrArg (fun s : I => Γ.arc (J.arc J.below.1) (1 / 2, s, z)) e).trans (h t').symm))))
  · exact hl.injective ((h 0).symm.trans (hx false z hz))
  · exact hl.injective ((h 1).symm.trans (hx true z hz))

/-- **The framing.**  Pushed along the framing, the divided arc still consists of its two pieces and
the middle line of the coupon.  So the coupon is not twisted. -/
theorem copy_eq (J : Γ.Insertion Γ') {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    Γ.arc (J.arc J.below.1) '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {z}) =
      (Γ'.arc J.below.1 '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {z}) ∪
        Γ'.arc J.above '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {z})) ∪
          Γ'.coupon (J.coupon none) '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {z}) := by
  have hb : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ((1 / 2, t, 0) : ℝ × ℝ × ℝ) ∈ box :=
    fun ht => ⟨by norm_num, ht, by norm_num⟩
  have hp : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      (1 / 2, t, z) ∈ ({1 / 2} ×ˢ Icc 0 1 ×ˢ {z} : Set (ℝ × ℝ × ℝ)) := fun ht => ⟨rfl, ht, rfl⟩
  refine subset_antisymm ?_ (union_subset (union_subset ?_ ?_) ?_) <;>
    rintro _ ⟨⟨s, t, z'⟩, ⟨rfl : s = 1 / 2, ht, rfl : z' = z⟩, rfl⟩
  · rcases J.arc_subset _ (mem_image_of_mem _ (x := (1 / 2, t, 0)) ⟨rfl, ht, rfl⟩) with h | h
    · obtain ⟨r, ⟨s, t', z₀⟩, ⟨rfl : s = 1 / 2, ht', rfl : z₀ = 0⟩, h⟩ := mem_iUnion.1 h
      obtain ⟨f, -, H⟩ := J.arc_eq r
      obtain ⟨hm, w, -, h0⟩ := H _ (hb ht')
      obtain ⟨-, w', -, h1⟩ := H (1 / 2, t', z') ⟨by norm_num, ht', hz⟩
      rw [sub_self, mul_zero, add_zero] at h0 h1
      have hr : J.arc r = J.arc J.below.1 := by
        by_contra hr
        exact (Γ.arc_disjoint _ _ hr).ne_of_mem (mem_image_of_mem _ (hb hm))
          (mem_image_of_mem _ (hb ht)) (h0.symm.trans h)
      have e : f t' = t := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
        (Γ.injOn_thick (.inl _) (hb hm) (hb ht) (hr ▸ h0.symm.trans h))
      have hw : Γ'.arc r (1 / 2, t', z') = Γ.arc (J.arc J.below.1) (1 / 2, t, z') := by
        rw [h1, hr, e]
      rcases J.arc_eq_arc_iff.1 hr with rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [.inl (.inl ⟨_, hp ht', hw⟩), .inl (.inl ⟨_, hp ht', hw⟩), .inl (.inr ⟨_, hp ht', hw⟩)]
    · obtain ⟨⟨s, t', z₀⟩, ⟨rfl : s = 1 / 2, ht', rfl : z₀ = 0⟩, h⟩ := h
      obtain ⟨x, hx⟩ := exists_height J
      obtain ⟨f, hf, hi, h0, h1, H⟩ := hx 0 (by norm_num)
      obtain ⟨g, hg, -, h0', h1', H'⟩ := hx z' hz
      have e : f ⟨t', ht'⟩ = ⟨t, ht⟩ := Subtype.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
        (Γ.injOn_thick (.inl _) (hb (f ⟨t', ht'⟩).2) (hb ht) ((H ⟨t', ht'⟩).symm.trans h)))
      obtain ⟨u, hu⟩ : (⟨t, ht⟩ : I) ∈ range g := by
        rw [← e]
        rcases hf.strictMono_of_inj_boundedOrder' hi with m | m
        · exact mem_range_of_exists_le_of_exists_ge hg
            ⟨0, h0'.trans_le (h0.symm.trans_le (m.monotone bot_le))⟩
            ⟨1, (m.monotone le_top).trans (h1.trans h1'.symm).le⟩
        · exact mem_range_of_exists_le_of_exists_ge hg
            ⟨1, h1'.trans_le (h1.symm.trans_le (m.antitone le_top))⟩
            ⟨0, (m.antitone bot_le).trans (h0.trans h0'.symm).le⟩
      exact .inr ⟨_, hp u.2, (H' u).trans (by rw [hu])⟩
  · obtain ⟨t', ht', h⟩ := J.exists_arc_mid J.below.1 ht hz
    exact ⟨_, hp ht', h.symm⟩
  · obtain ⟨t', ht', h⟩ := J.exists_arc_mid J.above ht hz
    exact ⟨_, hp ht', (J.arc_above ▸ h).symm⟩
  · obtain ⟨t', ht', h⟩ := J.inserted t ht _ hz
    exact ⟨_, hp ht', h.symm⟩

end FurtherTheory.GraphHQFT.InsertionSanity
