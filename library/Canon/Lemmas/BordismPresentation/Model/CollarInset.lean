/-
Straightening a homeomorphism along collars of faces.
-/
import Canon.Lemmas.Manifold.CollarCollapse

/-!
# Straightening a homeomorphism along collars

Let `ψ : X ≃ₜ Y` be a homeomorphism of compact Hausdorff spaces which carries the end of a collar
`c` of `X` to the end of a collar `c'` of `Y`, point by point.  Moving `ψ` inwards along the two
collars gives a homeomorphism which carries a neighbourhood of the end along the collars
(`BordismPresentation.exists_homeomorph_collar_eq`).  If a second pair of collars crosses the
first one in a product near the common corners, what the homeomorphism does on the second pair is
not lost (`BordismPresentation.collar_eq_of_straighten`).

## Main results

* `BordismPresentation.exists_homeomorph_collar_eq`: the straightened homeomorphism.
* `BordismPresentation.exists_collar_overlap`: two collars which cross in a product near the
  corners meet there only, near their ends.
* `BordismPresentation.collar_eq_of_straighten`: straightening along one collar keeps the values
  along a crossing one.
-/

open Set Filter Topology Manifold

noncomputable section

namespace BordismPresentation

/-- The profile of the squeeze which makes room `[0, a]` at the end of a collar: it is
`t ↦ a + t / 2` up to `2 a` and the identity beyond. -/
def insetProfile (a t : ℝ) : ℝ :=
  max (a + t / 2) t

/-- The squeeze is the identity from `2 a` on. -/
theorem insetProfile_of_le {a t : ℝ} (h : 2 * a ≤ t) : insetProfile a t = t :=
  max_eq_right (by linarith)

/-- The squeeze keeps the half line. -/
theorem insetProfile_nonneg {a t : ℝ} (ht : 0 ≤ t) : 0 ≤ insetProfile a t :=
  ht.trans (le_max_right _ _)

/-- The squeeze is strictly increasing. -/
theorem strictMono_insetProfile (a : ℝ) : StrictMono (insetProfile a) := fun s t h =>
  max_lt (lt_max_of_lt_left (by linarith)) (lt_max_of_lt_right h)

/-- On `[0, ∞)` the squeeze starts at `a`. -/
theorem le_insetProfile {a t : ℝ} (ht : 0 ≤ t) : a ≤ insetProfile a t :=
  le_max_of_le_left (by linarith)

/-- The squeeze sends `0` to `a`. -/
theorem insetProfile_zero {a : ℝ} (ha : 0 ≤ a) : insetProfile a 0 = a := by
  simp [insetProfile, ha]

/-- The squeeze maps `[0, ∞)` onto `[a, ∞)`, and no point moves down. -/
theorem exists_insetProfile_eq {a s : ℝ} (ha : 0 ≤ a) (hs : a ≤ s) :
    ∃ t, 0 ≤ t ∧ insetProfile a t = s ∧ t ≤ s := by
  rcases le_total (2 * a) s with h | h
  · exact ⟨s, ha.trans hs, insetProfile_of_le h, le_rfl⟩
  · refine ⟨2 * (s - a), by linarith, ?_, by linarith⟩
    simp only [insetProfile]
    rw [max_eq_left (by linarith)]
    ring

variable {X Y F G K : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace F]
  [TopologicalSpace G] [TopologicalSpace K]
  {c : EuclideanHalfSpace 1 × F → X} {c' : EuclideanHalfSpace 1 × F → Y}

/-- The squeeze along a collar over a compact space is continuous. -/
theorem continuous_collarTwist_insetProfile [T2Space X] [CompactSpace F] (hc : IsOpenEmbedding c)
    (a : ℝ) : Continuous (collarTwist c (insetProfile a)) := by
  have h : Continuous (Function.uncurry fun (_ : Unit) (t : ℝ) => insetProfile a t) := by
    unfold insetProfile Function.uncurry
    fun_prop
  exact (continuous_collarTwist_family hc h (R := 2 * a) fun _ _ ht =>
    insetProfile_of_le ht).comp ((continuous_const (y := ())).prodMk continuous_id)

/-- A squeezed point of the collar with coordinate at most `a` comes from the end. -/
theorem collarTwist_insetProfile_eq_iff (hc : IsOpenEmbedding c) {a : ℝ} (ha : 0 < a)
    {q : EuclideanHalfSpace 1 × F} (hq : halfLineCoord q.1 ≤ a) {x : X} :
    c q = collarTwist c (insetProfile a) x ↔
      halfLineCoord q.1 = a ∧ x = c (halfLineMk 0, q.2) := by
  constructor
  · intro h
    by_cases hx : x ∈ range c
    · obtain ⟨p, rfl⟩ := hx
      rw [collarTwist_apply hc.injective] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hc.injective h)
      have h3 : halfLineCoord q.1 = insetProfile a (halfLineCoord p.1) := by
        rw [h1, halfLineCoord_map (insetProfile_nonneg (halfLineCoord_nonneg _))]
      have hqa : halfLineCoord q.1 = a :=
        le_antisymm hq (h3 ▸ le_insetProfile (halfLineCoord_nonneg _))
      refine ⟨hqa, congrArg c (Prod.ext (halfLine_ext ?_) h2.symm)⟩
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      exact (strictMono_insetProfile a).injective
        (by rw [insetProfile_zero ha.le, ← h3, hqa])
    · rw [collarTwist_of_notMem_range hx] at h
      exact absurd ⟨q, h⟩ hx
  · rintro ⟨hqa, rfl⟩
    rw [collarTwist_apply hc.injective]
    refine congrArg c (Prod.ext (halfLine_ext ?_) rfl)
    rw [halfLineCoord_map (insetProfile_nonneg (halfLineCoord_nonneg _)),
      halfLineCoord_mk_of_nonneg le_rfl, insetProfile_zero ha.le, hqa]

/-- Every point is in the room at the end of the collar or is a squeezed point. -/
theorem mem_room_or_mem_range_collarTwist (hc : IsOpenEmbedding c) {a : ℝ} (ha : 0 < a) (x : X) :
    (∃ q, halfLineCoord q.1 ≤ a ∧ c q = x) ∨ ∃ x', collarTwist c (insetProfile a) x' = x := by
  by_cases hx : ∃ q, halfLineCoord q.1 ≤ a ∧ c q = x
  · exact Or.inl hx
  · refine Or.inr ?_
    have hmem : x ∈ range (collarTwist c (insetProfile a)) := by
      rw [range_collarTwist hc.injective (insetProfile_nonneg le_rfl)
        (fun t ht => by rw [insetProfile_zero ha.le]; exact le_insetProfile ht)
        fun s hs => by
          obtain ⟨t, ht, hts, -⟩ := exists_insetProfile_eq ha.le ((insetProfile_zero ha.le) ▸ hs)
          exact ⟨t, ht, hts⟩]
      rintro ⟨q, hq, rfl⟩
      have hq' : halfLineCoord q.1 < insetProfile a 0 := hq
      rw [insetProfile_zero ha.le] at hq'
      exact hx ⟨q, hq'.le, rfl⟩
    exact hmem

/-- **Straightening along a collar.**  A homeomorphism `ψ` carrying the end of the collar `c` to
the end of the collar `c'` point by point gives a homeomorphism which carries the collar to the
collar up to the level `a` and is `ψ` read through the squeezes on the rest. -/
theorem exists_homeomorph_collar_eq [CompactSpace X] [T2Space X] [T2Space Y] [CompactSpace F]
    (hc : IsOpenEmbedding c) (hc' : IsOpenEmbedding c') (ψ : X ≃ₜ Y)
    (h0 : ∀ y, ψ (c (halfLineMk 0, y)) = c' (halfLineMk 0, y)) {a : ℝ} (ha : 0 < a) :
    ∃ ψ₁ : X ≃ₜ Y, (∀ q, halfLineCoord q.1 ≤ a → ψ₁ (c q) = c' q) ∧
      ∀ x, ψ₁ (collarTwist c (insetProfile a) x) =
        collarTwist c' (insetProfile a) (ψ x) := by
  classical
  have : CompactSpace Y := ψ.compactSpace
  have : CompactSpace {q : EuclideanHalfSpace 1 × F | halfLineCoord q.1 ≤ a} := by
    have h : {q : EuclideanHalfSpace 1 × F | halfLineCoord q.1 ≤ a} =
        {p | halfLineCoord p ≤ a} ×ˢ (univ : Set F) := by
      ext q; simp
    exact isCompact_iff_compactSpace.1 (h ▸ (isCompact_halfLineCoord_le a).prod isCompact_univ)
  let Φ : {q : EuclideanHalfSpace 1 × F | halfLineCoord q.1 ≤ a} ⊕ X → X :=
    Sum.elim (fun q => c q.1) (collarTwist c (insetProfile a))
  let Φ' : {q : EuclideanHalfSpace 1 × F | halfLineCoord q.1 ≤ a} ⊕ X → Y :=
    Sum.elim (fun q => c' q.1) fun x => collarTwist c' (insetProfile a) (ψ x)
  have hΦ : Continuous Φ := continuous_sumElim.2
    ⟨hc.continuous.comp continuous_subtype_val, continuous_collarTwist_insetProfile hc a⟩
  have hΦ' : Continuous Φ' := continuous_sumElim.2
    ⟨hc'.continuous.comp continuous_subtype_val,
      (continuous_collarTwist_insetProfile hc' a).comp ψ.continuous⟩
  have hsurj : Function.Surjective Φ := fun x => by
    rcases mem_room_or_mem_range_collarTwist hc ha x with ⟨q, hq, rfl⟩ | ⟨x', rfl⟩
    · exact ⟨Sum.inl ⟨q, hq⟩, rfl⟩
    · exact ⟨Sum.inr x', rfl⟩
  have hsurj' : Function.Surjective Φ' := fun y => by
    rcases mem_room_or_mem_range_collarTwist hc' ha y with ⟨q, hq, rfl⟩ | ⟨y', rfl⟩
    · exact ⟨Sum.inl ⟨q, hq⟩, rfl⟩
    · exact ⟨Sum.inr (ψ.symm y'), by simp [Φ']⟩
  have htw : Function.Injective (collarTwist c (insetProfile a)) :=
    injective_collarTwist hc.injective (fun t ht => insetProfile_nonneg ht)
      (strictMono_insetProfile a).injective.injOn
  have htw' : Function.Injective (collarTwist c' (insetProfile a)) :=
    injective_collarTwist hc'.injective (fun t ht => insetProfile_nonneg ht)
      (strictMono_insetProfile a).injective.injOn
  have hker : ∀ u v, Φ u = Φ v ↔ Φ' u = Φ' v := by
    have key : ∀ (q : {q : EuclideanHalfSpace 1 × F | halfLineCoord q.1 ≤ a}) (x : X),
        c q.1 = collarTwist c (insetProfile a) x ↔
          c' q.1 = collarTwist c' (insetProfile a) (ψ x) := fun q x => by
      rw [collarTwist_insetProfile_eq_iff hc ha q.2, collarTwist_insetProfile_eq_iff hc' ha q.2,
        ← h0, ψ.injective.eq_iff]
    rintro (q | x) (q' | x') <;> simp only [Φ, Φ', Sum.elim_inl, Sum.elim_inr]
    · rw [hc.injective.eq_iff, hc'.injective.eq_iff]
    · exact key q x'
    · rw [eq_comm, key q' x, eq_comm]
    · rw [htw.eq_iff, htw'.eq_iff, ψ.injective.eq_iff]
  let f : X → Y := fun x => Φ' (Function.surjInv hsurj x)
  have hf : ∀ u, f (Φ u) = Φ' u := fun u => (hker _ _).1 (Function.surjInv_eq hsurj _)
  have hfc : Continuous f := by
    rw [(hΦ.isClosedMap.isQuotientMap hΦ hsurj).continuous_iff]
    exact hΦ'.congr fun u => (hf u).symm
  have hfb : Function.Bijective f := by
    refine ⟨fun x x' h => ?_, fun y => ?_⟩
    · obtain ⟨u, rfl⟩ := hsurj x
      obtain ⟨v, rfl⟩ := hsurj x'
      rw [hf, hf] at h
      exact (hker u v).2 h
    · obtain ⟨u, rfl⟩ := hsurj' y
      exact ⟨Φ u, hf u⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb) hfc,
    fun q hq => hf (Sum.inl ⟨q, hq⟩), fun x => hf (Sum.inr x)⟩

variable {d : EuclideanHalfSpace 1 × G → X} {d' : EuclideanHalfSpace 1 × G → Y}
  {e : EuclideanHalfSpace 1 × K → F} {e' : EuclideanHalfSpace 1 × K → G}

/-- **Crossing collars.**  Let two collars `c` and `d` satisfy `c (s, e (t, x)) = d (t, e' (s, x))`
for small `s` and `t`, and let their ends meet only in the corners `x`.  Near the ends their
ranges meet only in such points. -/
theorem exists_collar_overlap [CompactSpace F] [CompactSpace G] [T2Space X]
    (hc : Continuous c) (hd : IsOpenEmbedding d) (he : IsOpenEmbedding e) {ε : ℝ} (hε : 0 < ε)
    (hcomp : ∀ s t x, halfLineCoord s < ε → halfLineCoord t < ε →
      c (s, e (t, x)) = d (t, e' (s, x)))
    (hface : ∀ y z, c (halfLineMk 0, y) = d (halfLineMk 0, z) →
      ∃ x, y = e (halfLineMk 0, x)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ s y t z, halfLineCoord s < δ → halfLineCoord t < δ →
      c (s, y) = d (t, z) → ∃ x, y = e (t, x) ∧ z = e' (s, x) := by
  let B : Set ((EuclideanHalfSpace 1 × F) × (EuclideanHalfSpace 1 × G)) :=
    ({s | halfLineCoord s ≤ 1} ×ˢ univ) ×ˢ ({t | halfLineCoord t ≤ 1} ×ˢ univ) ∩
      {w | c w.1 = d w.2}
  let O : Set ((EuclideanHalfSpace 1 × F) × (EuclideanHalfSpace 1 × G)) :=
    {w | halfLineCoord w.1.1 < ε} ∩ (fun w => w.1.2) ⁻¹' (e '' {p | halfLineCoord p.1 < ε})
  have hcont : Continuous (halfLineCoord : EuclideanHalfSpace 1 → ℝ) :=
    continuous_halfLineCoord
  have hO : IsOpen O := by
    refine (isOpen_lt (hcont.comp (continuous_fst.comp continuous_fst)) continuous_const).inter ?_
    exact (he.isOpenMap _ (isOpen_lt (hcont.comp continuous_fst) continuous_const)).preimage
      (continuous_snd.comp continuous_fst)
  have hgood : ∀ w ∈ B ∩ O, ∃ x, w.1.2 = e (w.2.1, x) ∧ w.2.2 = e' (w.1.1, x) := by
    rintro ⟨⟨s, y⟩, ⟨t, z⟩⟩ ⟨⟨-, hw⟩, hs, ⟨⟨t', x⟩, ht', rfl⟩⟩
    have h : d (t', e' (s, x)) = d (t, z) := (hcomp s t' x hs ht').symm.trans hw
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hd.injective h)
    exact ⟨x, rfl, rfl⟩
  have hB : IsCompact B :=
    (((isCompact_halfLineCoord_le 1).prod isCompact_univ).prod
      ((isCompact_halfLineCoord_le 1).prod isCompact_univ)).inter_right
      (isClosed_eq (hc.comp continuous_fst) (hd.continuous.comp continuous_snd))
  obtain ⟨m, hm, hmB⟩ : ∃ m, 0 < m ∧
      ∀ w ∈ B \ O, m ≤ max (halfLineCoord w.1.1) (halfLineCoord w.2.1) := by
    refine (hB.diff hO).exists_forall_le' ((hcont.comp (continuous_fst.comp continuous_fst)).max
      (hcont.comp (continuous_fst.comp continuous_snd))).continuousOn fun w hw => ?_
    by_contra hle
    obtain ⟨⟨s, y⟩, ⟨t, z⟩⟩ := w
    have hle' := not_lt.1 hle
    have hs : s = halfLineMk 0 := halfLine_ext (by
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      exact le_antisymm ((le_max_left _ _).trans hle') (halfLineCoord_nonneg _))
    have ht : t = halfLineMk 0 := halfLine_ext (by
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      exact le_antisymm ((le_max_right _ _).trans hle') (halfLineCoord_nonneg _))
    subst hs ht
    obtain ⟨x, rfl⟩ := hface y z hw.1.2
    have h0 : halfLineCoord (halfLineMk 0) < ε := by rwa [halfLineCoord_mk_of_nonneg le_rfl]
    exact hw.2 ⟨h0, ⟨_, h0, rfl⟩⟩
  refine ⟨min ε (min 1 m), lt_min hε (lt_min one_pos hm), min_le_left _ _,
    fun s y t z hs ht h => ?_⟩
  simp only [lt_min_iff] at hs ht
  refine hgood ((s, y), (t, z)) ⟨⟨⟨⟨hs.2.1.le, trivial⟩, ht.2.1.le, trivial⟩, h⟩, ?_⟩
  by_contra hnot
  have := hmB ((s, y), (t, z)) ⟨⟨⟨⟨hs.2.1.le, trivial⟩, ht.2.1.le, trivial⟩, h⟩, hnot⟩
  exact absurd this (not_le.2 (max_lt hs.2.2 ht.2.2))

omit [TopologicalSpace G] [TopologicalSpace K] in
/-- **Straightening keeps crossing collars.**  If `ψ` carries the collar `d` to `d'` up to the
level `τ`, so does the homeomorphism straightened along `c` and `c'` at a small level `a`. -/
theorem collar_eq_of_straighten (hc : IsOpenEmbedding c) (hc' : IsOpenEmbedding c')
    {δ : ℝ}
    (hcomp : ∀ s t x, halfLineCoord s < δ → halfLineCoord t < δ →
      c (s, e (t, x)) = d (t, e' (s, x)))
    (hcomp' : ∀ s t x, halfLineCoord s < δ → halfLineCoord t < δ →
      c' (s, e (t, x)) = d' (t, e' (s, x)))
    (hov : ∀ s y t z, halfLineCoord s < δ → halfLineCoord t < δ →
      c (s, y) = d (t, z) → ∃ x, y = e (t, x) ∧ z = e' (s, x))
    (hov' : ∀ s y t z, halfLineCoord s < δ → halfLineCoord t < δ →
      c' (s, y) = d' (t, z) → ∃ x, y = e (t, x) ∧ z = e' (s, x))
    {ψ ψ₁ : X ≃ₜ Y} {a : ℝ} (ha : 0 < a) (hψ₁ : ∀ q, halfLineCoord q.1 ≤ a → ψ₁ (c q) = c' q)
    (hψ₁' : ∀ x, ψ₁ (collarTwist c (insetProfile a) x) = collarTwist c' (insetProfile a) (ψ x))
    (haδ : 2 * a < δ) {τ : ℝ} (hτ : τ < δ)
    (hd : ∀ q, halfLineCoord q.1 ≤ τ → ψ (d q) = d' q)
    (q : EuclideanHalfSpace 1 × G) (hq : halfLineCoord q.1 ≤ τ) : ψ₁ (d q) = d' q := by
  obtain ⟨t, z⟩ := q
  have ht : halfLineCoord t < δ := lt_of_le_of_lt hq hτ
  by_cases hn : ∃ s y, halfLineCoord s ≤ 2 * a ∧ c (s, y) = d (t, z)
  · obtain ⟨s, y, hs, h⟩ := hn
    obtain ⟨x, rfl, rfl⟩ := hov s y t z (hs.trans_lt haδ) ht h
    rw [← h, ← hcomp' s t x (hs.trans_lt haδ) ht]
    by_cases hsa : halfLineCoord s ≤ a
    · exact hψ₁ (s, e (t, x)) hsa
    · obtain ⟨r, hr, hrs, hrle⟩ := exists_insetProfile_eq ha.le (not_le.1 hsa).le
      have hr' : halfLineCoord (halfLineMk r) < δ := by
        rw [halfLineCoord_mk_of_nonneg hr]
        exact (hrle.trans hs).trans_lt haδ
      have hmap : halfLineMap (insetProfile a) (halfLineMk r) = s := halfLine_ext (by
        rw [halfLineCoord_map (insetProfile_nonneg (halfLineCoord_nonneg _)),
          halfLineCoord_mk_of_nonneg hr, hrs])
      have h1 : ψ (c (halfLineMk r, e (t, x))) = c' (halfLineMk r, e (t, x)) := by
        rw [hcomp _ t x hr' ht, hd (t, e' (halfLineMk r, x)) hq, hcomp' _ t x hr' ht]
      have h2 := hψ₁' (c (halfLineMk r, e (t, x)))
      rw [h1, collarTwist_apply hc.injective, collarTwist_apply hc'.injective, hmap] at h2
      exact h2
  · have hfix : collarTwist c (insetProfile a) (d (t, z)) = d (t, z) := by
      refine collarTwist_of_notMem_image hc.injective (fun _ => insetProfile_of_le) ?_
      rintro ⟨⟨s, y⟩, hs, h⟩
      exact hn ⟨s, y, hs, h⟩
    have hfix' : collarTwist c' (insetProfile a) (d' (t, z)) = d' (t, z) := by
      refine collarTwist_of_notMem_image hc'.injective (fun _ => insetProfile_of_le) ?_
      rintro ⟨⟨s, y⟩, hs, h⟩
      obtain ⟨x, rfl, rfl⟩ := hov' s y t z (lt_of_le_of_lt hs haδ) ht h
      exact hn ⟨s, _, hs, hcomp s t x (lt_of_le_of_lt hs haδ) ht⟩
    have h := hψ₁' (d (t, z))
    rwa [hfix, hd (t, z) hq, hfix'] at h

end BordismPresentation
