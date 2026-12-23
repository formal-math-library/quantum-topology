/-
The structures of nice codes have the shape of nice structures.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.NiceShape.Develop
import Canon.Lemmas.BorderedFloer.CodeGluing.Homology

/-!
# The shape of the structure of a nice code

A band moves the loop point of a generator along its rows from its last ray to its first.  So a
band with three labels is the same as three bands with one label each in the same row, with the
generators between them determined: the coefficient at `ρ₁₂₃` is the composite of the short ones.

## Main statements

* `BorderedFloer.CodeGluing.block_03_eq`: the composite.
* `BorderedFloer.CodeGluing.isNice_of_isLoopCode`: the structure of a nice code is nice.
-/

namespace BorderedFloer.CodeGluing

open Finset Function HeegaardFloer CurveClassification CurveTwist

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
  {x y : Finset (Fin m)} {J J' : Finset (ZMod 4)} {H : ℕ} {a b : ZMod 4}

/-- The first and the last ray of a band are the only outer ones. -/
theorem outer_unique : ∀ J : Finset (ZMod 4), (J = {1} ∨ J = {2} ∨ J = {3} ∨ J = {1, 2, 3}) →
    ∀ a b : ZMod 4, a ∈ J ∧ a - 1 ∉ J → b ∉ J ∧ b - 1 ∈ J → ∀ k : ZMod 4,
      (k ∈ J → k - 1 ∉ J → k = a) ∧ (k ∉ J → k - 1 ∈ J → k = b) := by decide +kernel

/-- A part of a band is a band. -/
theorem IsBand.mono (hb : IsBand p₀ edge P J H) (hJ : IsRun J') (hsub : J' ⊆ J) :
    IsBand p₀ edge P J' H :=
  ⟨hJ, fun j hj => hb.track j (hsub hj), fun j hj => hb.label_notMem j (hsub hj),
    fun j hj => hb.square_notMem j (hsub hj)⟩

/-- The rows of a track join crossings of one β-circle. -/
theorem IsTrack.up_eq (h : IsLoopCode p₀ edge low P)
    (hup : ∀ d, ¬IsAlphaEnd p₀ d → up (edge d).1 = up d.1) {j : ZMod 4}
    (ht : IsTrack p₀ edge j H) :
    up (ray p₀ edge (j + 1) H).1 = up (ray p₀ edge j H).1 := by
  rw [← ht.row H le_rfl]
  refine hup (nearCorner (ray p₀ edge j H)) fun hA => ?_
  have key : ∀ r : ZMod 4, r = 0 ∨ r = 2 → ¬(r - 1 = 0 ∨ r - 1 = 2) := by decide
  exact key _ (ray_loop h ht.clear_left le_rfl).1 (hA.resolve_left (ht.clear_left H le_rfl))

/-- The outer rays of a band end on one β-circle. -/
theorem IsBand.up_eq (h : IsLoopCode p₀ edge low P)
    (hup : ∀ d, ¬IsAlphaEnd p₀ d → up (edge d).1 = up d.1) (hb : IsBand p₀ edge P J H)
    (ha : a ∈ J ∧ a - 1 ∉ J) (hb' : b ∉ J ∧ b - 1 ∈ J) :
    up (ray p₀ edge a H).1 = up (ray p₀ edge b H).1 := by
  have hs : ∀ j k, j ∈ J → k = j + 1 → up (ray p₀ edge k H).1 = up (ray p₀ edge j H).1 :=
    fun j k hj hk => hk ▸ (hb.track j hj).up_eq h hup
  have key : ∀ J : Finset (ZMod 4), (J = {1} ∨ J = {2} ∨ J = {3} ∨ J = {1, 2, 3}) → ∀ a b,
      a ∈ J ∧ a - 1 ∉ J → b ∉ J ∧ b - 1 ∈ J →
        b = a + 1 ∨ a + 1 ∈ J ∧ a + 1 + 1 ∈ J ∧ b = a + 1 + 1 + 1 := by decide +kernel
  rcases key J hb.isRun a b ha hb' with e | ⟨h1, h2, e⟩
  · exact (hs a b ha.1 e).symm
  · exact ((hs _ b h2 e).trans ((hs _ _ h1 rfl).trans (hs a _ ha.1 rfl))).symm

/-- Moving the loop point of a generator along a β-circle. -/
theorem isBorderedGenerator_move (hx : IsBorderedGenerator p₀ low up x) {p q : Fin m}
    {s t : Fin 2} (hq : q ∈ x) (hs : low q = Sum.inr s) (ht : low p = Sum.inr t) (hp : p ≠ p₀)
    (hup : up p = up q) : IsBorderedGenerator p₀ low up (insert p (x.erase q)) := by
  have hp' : p ∉ x.erase q := fun hm => by
    obtain ⟨hne, hm⟩ := Finset.mem_erase.1 hm
    exact hne (Finset.card_le_one.1 (hx.2.1 (up q)).le p (Finset.mem_filter.2 ⟨hm, hup⟩) q
      (Finset.mem_filter.2 ⟨hq, rfl⟩))
  have hcard : ∀ (K : Fin m → Prop) [DecidablePred K], (K p ↔ K q) →
      ((insert p (x.erase q)).filter K).card = (x.filter K).card := fun K _ hiff => by
    rw [Finset.filter_insert, Finset.filter_erase]
    by_cases hK : K q
    · have hm : q ∈ x.filter K := Finset.mem_filter.2 ⟨hq, hK⟩
      rw [if_pos (hiff.2 hK), Finset.card_insert_of_notMem, Finset.card_erase_of_mem hm,
        Nat.sub_add_cancel (Finset.card_pos.2 ⟨q, hm⟩)]
      exact fun hm' => hp' (Finset.erase_subset_erase q (Finset.filter_subset K x) hm')
    · rw [if_neg fun hK' => hK (hiff.1 hK'), Finset.erase_eq_of_notMem]
      exact fun hm => hK (Finset.mem_filter.1 hm).2
  refine ⟨?_, fun j => ?_, fun i => ?_, ?_⟩
  · rw [Finset.mem_insert, not_or]
    exact ⟨fun e => hp e.symm, fun hm => hx.1 (Finset.mem_of_mem_erase hm)⟩
  · rw [hcard _ (by rw [hup])]
    exact hx.2.1 j
  · rw [hcard _ (iff_of_false (fun e => Sum.inr_ne_inl (ht.symm.trans e))
      fun e => Sum.inr_ne_inl (hs.symm.trans e))]
    exact hx.2.2.1 i
  · rw [hcard _ (iff_of_true ⟨t, ht⟩ ⟨s, hs⟩)]
    exact hx.2.2.2

/-- **A band moves the loop point from its last ray to its first.** -/
theorem bandEnds_iff (h : IsLoopCode p₀ edge low P) (hband : IsBand p₀ edge P J H)
    (hx : IsBorderedGenerator p₀ low up x) (hy : IsBorderedGenerator p₀ low up y)
    (ha : a ∈ J ∧ a - 1 ∉ J) (hb : b ∉ J ∧ b - 1 ∈ J) :
    BandEnds p₀ edge J H x y ↔ (ray p₀ edge b H).1 ∈ x ∧
      y = insert (ray p₀ edge a H).1 (x.erase (ray p₀ edge b H).1) := by
  have haR : a ∈ bandRays J := (IsBand.mem_bandRays ha.1).1
  have hbR : b ∈ bandRays J := Finset.mem_filter.2 ⟨Finset.mem_univ b, Or.inr hb.2⟩
  have hab : (ray p₀ edge a H).1 ≠ (ray p₀ edge b H).1 := fun e =>
    hb.1 ((hband.crossing_injective h haR hbR le_rfl le_rfl e).1 ▸ ha.1)
  have hout := outer_unique J hband.isRun a b ha hb
  constructor
  · intro he
    obtain ⟨hay, hax⟩ := he.near a ha.1 ha.2
    obtain ⟨hbx, hby⟩ := he.far b hb.1 hb.2
    refine ⟨hbx, Finset.ext fun p => ?_⟩
    rw [Finset.mem_insert, Finset.mem_erase]
    by_cases hpa : p = (ray p₀ edge a H).1
    · subst hpa
      simp [hay]
    by_cases hpb : p = (ray p₀ edge b H).1
    · subst hpb
      simp [hby, hpa]
    by_cases hp : p = p₀
    · subst hp
      exact iff_of_false hy.1 fun h' => h'.elim hpa fun h' => hx.1 h'.2
    have hiff := he.agree p hp fun k hk hone => by
      rcases (Finset.mem_filter.1 hk).2 with hkJ | hkJ
      · rw [(hout k).1 hkJ (hone.1 hkJ)]
        exact hpa
      · rw [(hout k).2 (fun hk' => hone.1 hk' hkJ) hkJ]
        exact hpb
    simp [hpa, hpb, hiff]
  · rintro ⟨hbx, rfl⟩
    have hlow := fun k (hk : k ∈ bandRays J) i (hi : i ≤ H) => (ray_loop h (hband.clear hk) hi).2
    have hax : (ray p₀ edge a H).1 ∉ x := fun hm =>
      hab (loop_point_unique hx hm hbx (hlow a haR H le_rfl) (hlow b hbR H le_rfl))
    refine ⟨fun k hk hk' => ?_, fun k hk hk' => ?_, fun k hk hk' i hi hm => ?_,
      fun p hp hne => ?_⟩
    · rw [(hout k).1 hk hk']
      exact ⟨Finset.mem_insert_self _ _, hax⟩
    · rw [(hout k).2 hk hk']
      simp [hbx, hab.symm]
    · have hkR := (IsBand.mem_bandRays hk).1
      rcases Finset.mem_union.1 hm with hm | hm
      · have e := loop_point_unique hx hm hbx (hlow k hkR i hi.le) (hlow b hbR H le_rfl)
        exact hi.ne (hband.crossing_injective h hkR hbR hi.le le_rfl e).2
      · have e := loop_point_unique hy hm (Finset.mem_insert_self _ _) (hlow k hkR i hi.le)
          (hlow a haR H le_rfl)
        exact hi.ne (hband.crossing_injective h hkR haR hi.le le_rfl e).2
    · have hpa : p ≠ (ray p₀ edge a H).1 := hne a haR (iff_of_true ha.1 ha.2)
      have hpb : p ≠ (ray p₀ edge b H).1 := hne b hbR (iff_of_false hb.1 fun h' => h' hb.2)
      simp [hpa, hpb]

/-- The count of the labels from a generator whose loop point lies on the last ray. -/
theorem labelCount_eq_move (h : IsLoopCode p₀ edge low P) (hJ : IsRun J)
    (hx : IsBorderedGenerator p₀ low up x) (hy : IsBorderedGenerator p₀ low up y)
    (ha : a ∈ J ∧ a - 1 ∉ J) (hb : b ∉ J ∧ b - 1 ∈ J) (hc : IsClear p₀ edge b H)
    (hm : (ray p₀ edge b H).1 ∈ x) [Decidable (IsBand p₀ edge P J H)] :
    labelCount p₀ edge P J x y = if IsBand p₀ edge P J H ∧
      y = insert (ray p₀ edge a H).1 (x.erase (ray p₀ edge b H).1) then 1 else 0 := by
  classical
  rw [labelCount_eq_band h hJ hx hy]
  refine if_congr ⟨fun ⟨H', hband, he⟩ => ?_, fun ⟨hband, e⟩ => ?_⟩ rfl rfl
  · obtain ⟨hm', e⟩ := (bandEnds_iff h hband hx hy ha hb).1 he
    obtain rfl := row_unique h hx hc
      (hband.clear (Finset.mem_filter.2 ⟨Finset.mem_univ b, Or.inr hb.2⟩)) hm hm'
    exact ⟨hband, e⟩
  · exact ⟨H, hband, (bandEnds_iff h hband hx hy ha hb).2 ⟨hm, e⟩⟩

/-- **The coefficient at `ρ₁₂₃` is the composite of those at `ρ₃`, `ρ₂` and `ρ₁`.** -/
theorem block_03_eq (h : IsLoopCode p₀ edge low P)
    (hup : ∀ d, ¬IsAlphaEnd p₀ d → up (edge d).1 = up d.1) :
    block (typeDMatrix p₀ edge low up P) 0 3 =
      block (typeDMatrix p₀ edge low up P) 2 3 *
        (block (typeDMatrix p₀ edge low up P) 1 2 * block (typeDMatrix p₀ edge low up P) 0 1) := by
  classical
  have r1 : IsRun ({1} : Finset (ZMod 4)) := Or.inl rfl
  have r2 : IsRun ({2} : Finset (ZMod 4)) := Or.inr (Or.inl rfl)
  have r3 : IsRun ({3} : Finset (ZMod 4)) := Or.inr (Or.inr (Or.inl rfl))
  have r123 : IsRun ({1, 2, 3} : Finset (ZMod 4)) := Or.inr (Or.inr (Or.inr rfl))
  ext x y
  obtain ⟨-, -, -, -, e123, -⟩ := block_eq_labelCount h x y
  rw [e123]
  simp only [Matrix.mul_apply, fun u v => (block_eq_labelCount h u v).2.1,
    fun u v => (block_eq_labelCount h u v).2.2.1, fun u v => (block_eq_labelCount h u v).2.2.2.1]
  by_cases hex : ∃ H, IsBand p₀ edge P {3} H ∧ (ray p₀ edge 0 H).1 ∈ x.1
  swap
  · rw [Finset.sum_eq_zero fun z _ => ?_, labelCount_eq_band h r123 x.2 y.2, if_neg]
    · rintro ⟨H, hband, he⟩
      exact hex ⟨H, hband.mono r3 (by decide), (he.far 0 (by decide) (by decide)).1⟩
    · rw [labelCount_eq_band h r3 x.2 z.2, if_neg, zero_mul]
      rintro ⟨H, hband, he⟩
      exact hex ⟨H, hband, (he.far 0 (by decide) (by decide)).1⟩
  obtain ⟨H, h3, hm⟩ := hex
  have hc0 : IsClear p₀ edge 0 H := h3.clear (by decide)
  have hc3 : IsClear p₀ edge 3 H := h3.clear (by decide)
  let z : {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x} :=
    ⟨_, isBorderedGenerator_move x.2 hm (ray_loop h hc0 le_rfl).2 (ray_loop h hc3 le_rfl).2
      (hc3 H le_rfl) (h3.up_eq h hup (a := 3) (b := 0) (by decide) (by decide))⟩
  have hzm : (ray p₀ edge 3 H).1 ∈ z.1 := Finset.mem_insert_self _ _
  rw [Finset.sum_eq_single z]
  rotate_left
  · intro z' _ hne
    rw [labelCount_eq_move h r3 x.2 z'.2 (a := 3) (b := 0) (by decide) (by decide) hc0 hm,
      if_neg fun e => hne (Subtype.ext e.2), zero_mul]
  · exact fun hz => absurd (Finset.mem_univ z) hz
  rw [labelCount_eq_move h r3 x.2 z.2 (a := 3) (b := 0) (by decide) (by decide) hc0 hm,
    if_pos ⟨h3, rfl⟩, one_mul]
  have h123 := labelCount_eq_move h r123 x.2 y.2 (a := 1) (b := 0) (by decide) (by decide) hc0 hm
  by_cases h2 : IsBand p₀ edge P {2} H
  swap
  · rw [Finset.sum_eq_zero fun w _ => ?_, h123, if_neg fun e => h2 (e.1.mono r2 (by decide))]
    rw [labelCount_eq_move h r2 z.2 w.2 (a := 2) (b := 3) (by decide) (by decide) hc3 hzm,
      if_neg fun e => h2 e.1, zero_mul]
  have hc2 : IsClear p₀ edge 2 H := h2.clear (by decide)
  let w : {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x} :=
    ⟨_, isBorderedGenerator_move z.2 hzm (ray_loop h hc3 le_rfl).2 (ray_loop h hc2 le_rfl).2
      (hc2 H le_rfl) (h2.up_eq h hup (a := 2) (b := 3) (by decide) (by decide))⟩
  have hwm : (ray p₀ edge 2 H).1 ∈ w.1 := Finset.mem_insert_self _ _
  rw [Finset.sum_eq_single w]
  rotate_left
  · intro w' _ hne
    rw [labelCount_eq_move h r2 z.2 w'.2 (a := 2) (b := 3) (by decide) (by decide) hc3 hzm,
      if_neg fun e => hne (Subtype.ext e.2), zero_mul]
  · exact fun hw => absurd (Finset.mem_univ w) hw
  rw [labelCount_eq_move h r2 z.2 w.2 (a := 2) (b := 3) (by decide) (by decide) hc3 hzm,
    if_pos ⟨h2, rfl⟩, one_mul, h123,
    labelCount_eq_move h r1 w.2 y.2 (a := 1) (b := 2) (by decide) (by decide) hc2 hwm]
  -- the two moves are the long one
  have hq : ∀ (s : Finset (Fin m)) (p : Fin m), p ∉ s → (insert p s).erase p = s :=
    fun s p hp => Finset.erase_insert hp
  have hn3 : (ray p₀ edge 3 H).1 ∉ x.1.erase (ray p₀ edge 0 H).1 := fun hmem =>
    (Finset.mem_erase.1 hmem).1 (loop_point_unique x.2 (Finset.mem_of_mem_erase hmem) hm
      (ray_loop h hc3 le_rfl).2 (ray_loop h hc0 le_rfl).2)
  have hn2 : (ray p₀ edge 2 H).1 ∉ x.1.erase (ray p₀ edge 0 H).1 := fun hmem =>
    (Finset.mem_erase.1 hmem).1 (loop_point_unique x.2 (Finset.mem_of_mem_erase hmem) hm
      (ray_loop h hc2 le_rfl).2 (ray_loop h hc0 le_rfl).2)
  have hw : w.1.erase (ray p₀ edge 2 H).1 = x.1.erase (ray p₀ edge 0 H).1 := by
    show (insert _ ((insert _ _ : Finset (Fin m)).erase _)).erase _ = _
    rw [hq _ _ hn3, hq _ _ hn2]
  rw [hw]
  refine if_congr ⟨fun ⟨hband, e⟩ => ⟨hband.mono r1 (by decide), e⟩, fun ⟨h1, e⟩ => ⟨⟨r123,
    fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩, e⟩⟩ rfl rfl <;>
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · first
          | exact h1.track _ (by simp)
          | exact h1.label_notMem _ (by simp)
          | exact h1.square_notMem _ (by simp)
      · first
          | exact h2.track _ (by simp)
          | exact h2.label_notMem _ (by simp)
          | exact h2.square_notMem _ (by simp)
      · first
          | exact h3.track _ (by simp)
          | exact h3.label_notMem _ (by simp)
          | exact h3.square_notMem _ (by simp)

/-- **The type D structure of a nice code has the shape of a nice structure.** -/
theorem isNice_of_isLoopCode (h : IsLoopCode p₀ edge low P)
    (hup : ∀ d, ¬IsAlphaEnd p₀ d → up (edge d).1 = up d.1)
    {N : TypeD {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x}}
    (hδ : N.δ = typeDMatrix p₀ edge low up P) : CurvePairing.IsNice N := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [hδ]
  exacts [block_02_eq_zero h, block_13_eq_zero h, block_03_eq h hup]

end BorderedFloer.CodeGluing
