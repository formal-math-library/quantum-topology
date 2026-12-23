/-
The generators of a twisted code.
-/
import Canon.Lemmas.BorderedFloer.CurveTwist.Box
import Canon.Lemmas.BorderedFloer.GeometricTwist.Doubling

/-!
# The generators of a twisted code

A generator of the twisted code is a generator of the old one, or one that occupies the loop of
the vertical axis with that crossing replaced by its copy.  The first keep their idempotent and
the others have `ι₁`, as in the twist of a type D structure.

## Main definitions

* `BorderedFloer.GeometricTwist.TwistSite.generatorMap`: the generator of a generator of the
  twist.

## Main results

* `BorderedFloer.GeometricTwist.TwistSite.generatorMap_bijective`: these are all.
* `BorderedFloer.GeometricTwist.TwistSite.generatorIdem_generatorMap`: their idempotents.
-/

noncomputable section

namespace BorderedFloer.GeometricTwist

open Function HeegaardFloer CurveTwist

variable {m g : ℕ}

namespace TwistSite

variable {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
  {P : Finset (Fin m × ZMod 4)} {n : ℕ} (s : TwistSite p₀ edge low P n)
  {up : Fin m → Fin (g + 1)} {x : Finset (Fin m)} {north : Bool}

@[simp] theorem base_mainCrossing (p : Fin m) : s.base (s.mainCrossing north p) = p := by
  rw [s.mainCrossing_eq]
  split_ifs with h
  · rcases s.pos_eq_zero_or p with h0 | ⟨h1, h2, e⟩
    · omega
    · rw [s.base_copy h1 h2, e]
  · exact s.base_old p

theorem twistLow_mainCrossing (p : Fin m) :
    s.twistLow (s.mainCrossing north p) =
      if north = true ∧ 1 ≤ s.pos p then Sum.inr 1 else low p := by
  rw [s.mainCrossing_eq]
  split_ifs with h
  · rcases s.pos_eq_zero_or p with h0 | ⟨h1, h2, -⟩
    · omega
    · exact s.twistLow_copy h1 h2
  · exact s.twistLow_old p

theorem mainCrossing_eq_inr_iff (p : Fin m) (hp : p ≠ p₀) :
    (∀ i, s.twistLow (s.mainCrossing north p) = Sum.inl i ↔ low p = Sum.inl i) ∧
      ((∃ t, s.twistLow (s.mainCrossing north p) = Sum.inr t) ↔ ∃ t, low p = Sum.inr t) := by
  rw [s.twistLow_mainCrossing]
  split_ifs with h
  · have := (s.low_eq_zero_iff_pos hp).2 h.2
    simp [this]
  · exact ⟨fun _ => Iff.rfl, Iff.rfl⟩

theorem card_filter_image (Q : Fin (m + n) → Prop) [DecidablePred Q] (Q' : Fin m → Prop)
    [DecidablePred Q'] (h : ∀ p ∈ x, Q (s.mainCrossing north p) ↔ Q' p) :
    ((x.image (s.mainCrossing north)).filter Q).card = (x.filter Q').card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ (s.mainCrossing_injective north),
    Finset.filter_congr h]

/-- An old generator gives a generator on either side. -/
theorem isBorderedGenerator_image (hx : IsBorderedGenerator p₀ low up x) (north : Bool) :
    IsBorderedGenerator (old n p₀) s.twistLow (s.twistUp up)
      (x.image (s.mainCrossing north)) := by
  obtain ⟨h0, hup, hlow, hloop⟩ := hx
  have hne : ∀ p ∈ x, p ≠ p₀ := fun p hp e => h0 (e ▸ hp)
  refine ⟨?_, fun j => ?_, fun i => ?_, ?_⟩
  · rw [← s.mainCrossing_self north, s.mem_image_mainCrossing_iff]
    exact h0
  · rw [s.card_filter_image _ (fun p => up p = j) fun p _ => by simp [twistUp], hup]
  · rw [s.card_filter_image _ (fun p => low p = Sum.inl i)
      fun p hp => (s.mainCrossing_eq_inr_iff p (hne p hp)).1 i, hlow]
  · rw [s.card_filter_image _ (fun p => ∃ t, low p = Sum.inr t)
      fun p hp => (s.mainCrossing_eq_inr_iff p (hne p hp)).2, hloop]

/-- A generator meets the loop of the vertical axis at most once. -/
theorem eq_of_pt_mem (hx : IsBorderedGenerator p₀ low up x) {i k : ℕ} (hi : 1 ≤ i) (hi' : i ≤ n)
    (hk : 1 ≤ k) (hk' : k ≤ n) (h : s.pt i ∈ x) (h' : s.pt k ∈ x) : i = k := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 hx.2.2.2
  have key : ∀ {l}, 1 ≤ l → l ≤ n → s.pt l ∈ x → s.pt l = p := fun {l} h1 h2 h3 =>
    Finset.mem_singleton.1 (hp ▸ Finset.mem_filter.2
      ⟨h3, 0, (s.low_eq_zero_iff _ (s.pt_ne h1 h2)).2 ⟨l, h1, h2, rfl⟩⟩)
  exact s.pt_injOn (Set.mem_Iic.2 hi') (Set.mem_Iic.2 hk')
    ((key hi hi' h).trans (key hk hk' h').symm)

include s in
/-- The idempotent `ι₀` means a crossing on the loop of the vertical axis. -/
theorem generatorIdem_eq_zero_iff (hx : IsBorderedGenerator p₀ low up x) :
    generatorIdem low x = 0 ↔ ∃ k, 1 ≤ k ∧ k ≤ n ∧ s.pt k ∈ x := by
  rw [generatorIdem]
  constructor
  · intro h
    split_ifs at h with h'
    · obtain ⟨p, hp, hlow⟩ := h'
      obtain ⟨k, h1, h2, rfl⟩ := (s.low_eq_zero_iff p fun e => hx.1 (e ▸ hp)).1 hlow
      exact ⟨k, h1, h2, hp⟩
    · exact absurd h one_ne_zero
  · rintro ⟨k, h1, h2, hk⟩
    rw [if_pos ⟨s.pt k, hk, (s.low_eq_zero_iff _ (s.pt_ne h1 h2)).2 ⟨k, h1, h2, rfl⟩⟩]

/-- Off the loop the two sides give one generator. -/
theorem image_mainCrossing_of_idem_eq_one (hx : IsBorderedGenerator p₀ low up x)
    (h : generatorIdem low x = 1) :
    x.image (s.mainCrossing true) = x.image (s.mainCrossing false) := by
  refine Finset.image_congr fun p hp => ?_
  rw [s.mainCrossing_eq, s.mainCrossing_eq, if_neg, if_neg (by simp)]
  rintro ⟨-, h'⟩
  rcases s.pos_eq_zero_or p with h0 | ⟨h1, h2, e⟩
  · omega
  · have h0 := (s.generatorIdem_eq_zero_iff hx).2 ⟨_, h1, h2, e.symm ▸ hp⟩
    exact one_ne_zero (h.symm.trans h0)

/-- Membership of the two crossings beside the loop. -/
theorem pt_mem_image_iff {k : ℕ} (h : 1 ≤ k) (h' : k ≤ n) :
    (old n (s.pt k) ∈ x.image (s.mainCrossing north) ↔ north = false ∧ s.pt k ∈ x) ∧
      (s.copy k ∈ x.image (s.mainCrossing north) ↔ north = true ∧ s.pt k ∈ x) := by
  cases north
  · refine ⟨?_, ?_⟩
    · rw [show old n (s.pt k) = s.mainCrossing false (s.pt k) from by simp [s.mainCrossing_eq],
        s.mem_image_mainCrossing_iff]
      simp
    · rw [show s.copy k = s.twinCrossing false k from by simp [s.twinCrossing_eq h h']]
      simp [s.twinCrossing_notMem_image h h']
  · refine ⟨?_, ?_⟩
    · rw [show old n (s.pt k) = s.twinCrossing true k from by simp [s.twinCrossing_eq h h']]
      simp [s.twinCrossing_notMem_image h h']
    · rw [show s.copy k = s.mainCrossing true (s.pt k) from by
        simp [s.mainCrossing_eq, s.pos_pt h h', h], s.mem_image_mainCrossing_iff]
      simp

variable (up) in
/-- The generator of the twisted code of a generator of the twist. -/
def generatorMap {i : {x // IsBorderedGenerator p₀ low up x} → ZMod 2} (u : TwistGen i) :
    {z : Finset (Fin (m + n)) // IsBorderedGenerator (old n p₀) s.twistLow (s.twistUp up) z} :=
  Sum.elim (fun x => ⟨_, s.isBorderedGenerator_image x.2 false⟩)
    (fun x => ⟨_, s.isBorderedGenerator_image x.1.2 true⟩) u

variable {i : {x // IsBorderedGenerator p₀ low up x} → ZMod 2}
  (hi : ∀ x, i x = generatorIdem low x.1)

include hi

/-- **The idempotents are those of the twist.** -/
theorem generatorIdem_generatorMap (u : TwistGen i) :
    generatorIdem s.twistLow (s.generatorMap up u).1 = twistIdem i u := by
  rcases u with x | x
  · show generatorIdem s.twistLow (x.1.image (s.mainCrossing false)) = i x
    simp [hi, generatorIdem, s.twistLow_mainCrossing]
  · show generatorIdem s.twistLow (x.1.1.image (s.mainCrossing true)) = 1
    rw [generatorIdem, if_neg]
    rintro ⟨q, hq, h⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    rw [s.twistLow_mainCrossing] at h
    split_ifs at h with h'
    · exact absurd (Sum.inr_injective h) (by decide)
    · exact h' ⟨rfl, (s.low_eq_zero_iff_pos fun e => x.1.2.1 (e ▸ hp)).1 h⟩

/-- **These are all the generators of the twisted code.** -/
theorem generatorMap_bijective : Bijective (s.generatorMap up : TwistGen i → _) := by
  have hbase : ∀ (x : Finset (Fin m)) (north : Bool),
      (x.image (s.mainCrossing north)).image s.base = x := fun x north => by
    rw [Finset.image_image, show s.base ∘ s.mainCrossing north = id from
      funext s.base_mainCrossing, Finset.image_id]
  refine ⟨fun u v h => ?_, fun z => ?_⟩
  · have hidem := congrArg (fun z => generatorIdem s.twistLow z.1) h
    simp only [s.generatorIdem_generatorMap hi] at hidem
    have hset := congrArg (fun z => z.1.image s.base) h
    rcases u with x | x <;> rcases v with y | y <;>
      simp only [generatorMap, Sum.elim_inl, Sum.elim_inr, hbase] at hset
    · rw [Subtype.ext hset]
    · exact absurd ((hidem.symm.trans (congrArg i (Subtype.ext hset))).trans y.2) one_ne_zero
    · exact absurd ((hidem.trans (congrArg i (Subtype.ext hset.symm))).trans x.2) one_ne_zero
    · rw [Subtype.ext (Subtype.ext hset)]
  obtain ⟨z, h0, hup, hlow, hloop⟩ := z
  have hinj : Set.InjOn s.base ↑z := fun a ha b hb e => Finset.card_le_one.1 (hup _).le a
    (Finset.mem_filter.2 ⟨ha, rfl⟩) b (Finset.mem_filter.2 ⟨hb, congrArg up e.symm⟩)
  have hkind : ∀ q : Fin (m + n), q ≠ old n p₀ → s.base q ≠ p₀ ∧
      (∀ i, s.twistLow q = Sum.inl i ↔ low (s.base q) = Sum.inl i) ∧
        ((∃ t, s.twistLow q = Sum.inr t) ↔ ∃ t, low (s.base q) = Sum.inr t) := by
    intro q hq
    rcases s.eq_old_or_copy q with ⟨p, rfl⟩ | ⟨k, h, h', rfl⟩
    · simp only [s.base_old, s.twistLow_old]
      exact ⟨fun e => hq (congrArg (old n) e), fun _ => trivial, trivial⟩
    · rw [s.base_copy h h', s.twistLow_copy h h',
        (s.low_eq_zero_iff _ (s.pt_ne h h')).2 ⟨k, h, h', rfl⟩]
      exact ⟨s.pt_ne h h', fun _ => by simp, by simp⟩
  have hne : ∀ q ∈ z, q ≠ old n p₀ := fun q hq e => h0 (e ▸ hq)
  have hcard : ∀ (Q : Fin (m + n) → Prop) [DecidablePred Q] (Q' : Fin m → Prop) [DecidablePred Q'],
      (∀ q ∈ z, Q q ↔ Q' (s.base q)) → ((z.image s.base).filter Q').card = (z.filter Q).card := by
    intro Q _ Q' _ hQ
    rw [Finset.filter_image, Finset.card_image_of_injOn
      (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))), Finset.filter_congr hQ]
  have hx : IsBorderedGenerator p₀ low up (z.image s.base) := by
    refine ⟨fun h => ?_, fun j => ?_, fun i => ?_, ?_⟩
    · obtain ⟨q, hq, e⟩ := Finset.mem_image.1 h
      exact (hkind q (hne q hq)).1 e
    · rw [hcard (fun q => s.twistUp up q = j) _ fun q _ => Iff.rfl, hup]
    · rw [hcard (fun q => s.twistLow q = Sum.inl i) _ fun q hq => (hkind q (hne q hq)).2.1 i, hlow]
    · rw [hcard (fun q => ∃ t, s.twistLow q = Sum.inr t) _
        fun q hq => (hkind q (hne q hq)).2.2, hloop]
  by_cases hc : ∃ k, 1 ≤ k ∧ k ≤ n ∧ s.copy k ∈ z
  · obtain ⟨k, hk, hk', hkz⟩ := hc
    have hidem : i ⟨_, hx⟩ = 0 := (hi _).trans ((s.generatorIdem_eq_zero_iff hx).2
      ⟨k, hk, hk', Finset.mem_image.2 ⟨_, hkz, s.base_copy hk hk'⟩⟩)
    refine ⟨.inr ⟨_, hidem⟩, Subtype.ext ?_⟩
    show (z.image s.base).image (s.mainCrossing true) = z
    rw [Finset.image_image]
    refine (Finset.image_congr fun q hq => ?_).trans Finset.image_id
    rcases s.eq_old_or_copy q with ⟨p, rfl⟩ | ⟨l, hl, hl', rfl⟩
    · show s.mainCrossing true (s.base (old n p)) = old n p
      rw [s.base_old, s.mainCrossing_eq, if_neg]
      rintro ⟨-, hp⟩
      have hp0 : p ≠ p₀ := fun e => hne _ hq (congrArg (old n) e)
      have := Finset.card_le_one.1 hloop.le _ (Finset.mem_filter.2 ⟨hkz, 1, s.twistLow_copy hk hk'⟩)
        _ (Finset.mem_filter.2 ⟨hq, 0, (s.twistLow_old p).trans ((s.low_eq_zero_iff_pos hp0).2 hp)⟩)
      exact s.copy_ne_old hk hk' p this
    · show s.mainCrossing true (s.base (s.copy l)) = s.copy l
      rw [s.base_copy hl hl', s.mainCrossing_eq, s.pos_pt hl hl', if_pos ⟨rfl, hl⟩]
  · refine ⟨.inl ⟨_, hx⟩, Subtype.ext ?_⟩
    show (z.image s.base).image (s.mainCrossing false) = z
    rw [Finset.image_image]
    refine (Finset.image_congr fun q hq => ?_).trans Finset.image_id
    rcases s.eq_old_or_copy q with ⟨p, rfl⟩ | ⟨l, hl, hl', rfl⟩
    · simp [s.mainCrossing_eq]
    · exact absurd ⟨l, hl, hl', hq⟩ hc

end TwistSite

end BorderedFloer.GeometricTwist
