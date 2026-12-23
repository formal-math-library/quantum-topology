/-
Two parallel walls that face away from each other are replaced by no wall.
-/
import Canon.DefectTQFT.RTDefect.Clauses
import Canon.Lemmas.DefectTQFT.Bord.Absorb
import Canon.Lemmas.FurtherNotions.RTDefect.SupportSegment
import Canon.Lemmas.StatementNotions.DefectTQFT.SlabBetweenRegions
import Canon.Lemmas.FieldTheoryResults.RTDefect.SideSign
import Canon.Lemmas.FieldTheoryResults.RTDefect.WallSides

/-!
# Parallel walls that face away from each other

A wall can replace two parallel ones when the first leads into the slab between them and the second
out of it.  Where all regions have one label, labels do not tell this: the region on the front side
of the first wall has to be the one that the second wall bounds.

* `FurtherNotions.RTDefect.reversedSlab`: the 3-sphere with two parallel walls, the lower one reversed.
* `FurtherNotions.RTDefect.not_isSlabReplacement_of_reversed`: no wall replaces them.
-/

noncomputable section

open Finset

universe u

namespace FurtherNotions.RTDefect

open DefectTQFT DefectTQFT.RTDefect StratifiedComplex FieldTheoryResults.RTDefect

section Example

/-- The signs of the slab with the lower wall reversed. -/
def reversedSign (s : Finset ℕ) : ℤˣ :=
  if s ∈ wallSimplices then -slabSign s else slabSign s

/-- The labelled sphere with the lower wall reversed. -/
def reversedComplex : StratifiedComplex ThreeLabel 0 :=
  { threeSlab true with
    orient := topOrient (threeShade true) 0 reversedSign
    orient_eq_one := topOrient_eq_one _ _ _ }

/-- Its signs. -/
theorem hasSigns_reversedComplex : HasSigns reversedComplex reversedSign :=
  fun _ ⟨x, hx, hc⟩ => if_pos ⟨x, hx, hc⟩

/-- The two points around the lower wall, exchanged. -/
abbrev swappedPair : StratifiedComplex ThreeLabel 3 :=
  twoPointSphere (threeRegion 1).2 (threeRegion 0).2

/-- The join at a point of the reversed wall. -/
abbrev swappedModel : StratifiedComplex ThreeLabel 1 :=
  joinSphere 1 (threeWall 0) (-1) swappedPair

/-- Its signs. -/
theorem hasSigns_swappedModel : HasSigns swappedModel fun u =>
    -1 * (-1) ^ ((range 3 \ evenPart u).sum id) *
      (if oddPart u = ∅ then 1 else -(if oddPart u = {0} then (-1 : ℤˣ) else 1)) *
      shuffleSign ((oddPart u).image (2 * · + 1)) ((evenPart u).image (2 * ·)) :=
  HasSigns.joinSphere (c := 1) (x := threeWall 0) (gS := fun s => if s = {0} then -1 else 1)
    (fun _ => rfl) (-1)

/-- Its vertices. -/
theorem liesIn_swappedModel : LiesIn swappedModel {0, 2, 4, 1, 3} := fun u hu => by
  refine (LiesIn.joinSphere (c := 1) (x := threeWall 0) (S := swappedPair) (V := {0, 1})
    (fun s hs => ?_) (-1) u hu).trans
    (show (range (2 + 1 - 1 + 1)).image (2 * ·) ∪ ({0, 1} : Finset ℕ).image (2 * · + 1) ⊆
      {0, 2, 4, 1, 3} by decide)
  have h : (swappedPair.label s).isSome := hs
  simp only [swappedPair, twoPointSphere] at h
  split_ifs at h with h0 h1
  · simp [h0]
  · simp [h1]
  · simp at h

/-- The link at a vertex of the reversed wall is the join of a circle with the two sides. -/
theorem equivalent_link_reversedComplex : ∀ a < 4,
    Equivalent (reversedComplex.link (2 * a)) swappedModel := by
  intro a ha
  refine equivalent_of_cuts (hasSigns_reversedComplex.link (2 * a))
    hasSigns_swappedModel ((liesIn_threeSlab true).link (2 * a)) liesIn_swappedModel
    (l := slabCuts (2 * a))
    (l' := (modelCuts (2 * a)).map fun e => (Equiv.swap 1 3 e.1, Equiv.swap 1 3 e.2.1, e.2.2)) ?_ ?_
    ((slabNames (2 * a)).map fun e => (e.1, Equiv.swap 1 3 e.2)) ?_ ?_ ?_
  all_goals revert ha; revert a; decide +kernel

/-- At an upper vertex no sign is changed. -/
theorem orient_reversedComplex {a : ℕ} {s : Finset ℕ} (h : 2 * a + 1 ∈ s) :
    reversedComplex.orient s = (threeSlab true).orient s := by
  have key : ∀ t ∈ wallSimplices, ∀ v ∈ t, Even v := by decide +kernel
  exact if_congr Iff.rfl (if_neg fun hs => absurd (key s hs _ h) (by simp [parity_simps])) rfl

/-- The link of an upper vertex is that in the slab with both walls in one direction. -/
theorem link_reversedComplex (a : ℕ) :
    reversedComplex.link (2 * a + 1) = (threeSlab true).link (2 * a + 1) :=
  StratifiedComplex.ext rfl (funext fun _ => if_congr Iff.rfl
    (congrArg (· * _) (orient_reversedComplex (mem_insert_self _ _))) rfl)

end Example

variable {D : DefectData.{u} 3} {x y z : D.Label 2} {r : D.Label 3}
  (hx : LeadsBetween x r r) (hy : LeadsBetween y r r) (hz : LeadsBetween z r r)

/-- The 3-sphere with parallel walls `x` and `y` in one region, both of which lead out of the slab
between them. -/
def reversedSlab : DefectBordism (emptyDefectObj D) (emptyDefectObj D) :=
  { slabBetween hx hy hz true with
    complex := reversedComplex.mapLabel (slabLabel x y z r r r)
    isModelled := fun v hv hin hout => by
      obtain ⟨a, rfl | rfl⟩ := v.even_or_odd'
      · have hv8 : 2 * a < 8 := mem_range.1 (liesIn_threeSlab true {2 * a}
          (by rwa [vertices, Set.mem_ofPred_eq, faces_mapLabel] at hv) (mem_singleton_self _))
        have ha : a < 4 := by omega
        have key : ∀ a < 4, threeShade true {2 * a} = some (threeWall 0) := by decide +kernel
        have h := (equivalent_link_reversedComplex a ha).mapLabel (slabLabel x y z r r r)
        rw [joinSphere_mapLabel, ← link_mapLabel] at h
        have hpair : swappedPair.mapLabel (slabLabel x y z r r r) = twoPointSphere r r := by
          simp only [StratifiedComplex.mapLabel, twoPointSphere, StratifiedComplex.mk.injEq,
            and_true]
          funext s
          split_ifs <;> rfl
        exact ⟨⟨2, x⟩, -1, congrArg (Option.map _) (key a ha), Nat.zero_le _,
          Or.inr ⟨2, x, 1, _, rfl, hx.symm, fun h' => absurd h' (by decide), fun _ => rfl,
            fun h' => absurd h' (by decide),
            (congrArg (fun S : StratifiedComplex D.Label 3 => Equivalent _
              (joinSphere 1 (⟨2, x⟩ : Σ i, D.Label i) (-1) S)) hpair).mp h⟩⟩
      · refine ((slabBetween hx hy hz true).isModelled _ hv hin hout).of_equivalent rfl
          (fun _ => orient_reversedComplex (mem_singleton_self _)) ?_
        change Equivalent _ (((threeSlab true).mapLabel (slabLabel x y z r r r)).link _)
        rw [link_mapLabel, link_mapLabel, link_reversedComplex]
        exact equivalence_equivalent.refl _
    cone_in := fun v hv => by simp [emptyDefectObj, vertices, mem_faces, empty] at hv
    cone_out := fun v hv => by simp [emptyDefectObj, vertices, mem_faces, empty] at hv }

/-- It has the labels of the slab, the signs on the lower wall reversed and those of the regions. -/
theorem reversedSlab_spec :
    (reversedSlab hx hy hz).complex.label = (slabBetween hx hy hz true).complex.label ∧
    (∀ s ∈ wallSimplices, s.card = 3 → (reversedSlab hx hy hz).complex.orient s =
      -(slabBetween hx hy hz true).complex.orient s) ∧
    ∀ s, s.card = 4 → (reversedSlab hx hy hz).complex.orient s =
      (slabBetween hx hy hz true).complex.orient s := by
  refine ⟨rfl, fun s hs hc => ?_, fun s hc => ?_⟩
  · have h := (threeShade_mem s (subset_range_eight (by simp [hs]))).1.1 hs
    exact (hasSigns_reversedComplex s ⟨_, h, hc⟩).trans ((if_pos hs).trans
      (congrArg Neg.neg (hasSigns_threeSlab true s ⟨_, h, hc⟩).symm))
  · have key : ∀ s ∈ wallSimplices, s.card ≠ 4 := by decide +kernel
    exact if_congr Iff.rfl (if_neg fun hs => key s hs hc) rfl

section Front

/-- A function of simplices that takes one value on incident simplices of one label, read through an
isomorphism, takes one value on the points of such simplices of the other complex. -/
theorem apply_support_eq_of_subset {c : ℕ} {L : Fin 4 → Type u} {P Q : StratifiedComplex L c}
    {X : Type*} (e : Iso Q P) {l : Σ i, L i} {f : Finset ℕ → X}
    (hf : ∀ s t, s ⊆ t → P.label s = some l → P.label t = some l → f s = f t)
    {z w : Q.Space} (hz : Q.labelAt z = some l) (hw : Q.labelAt w = some l)
    (h : Q.support z.1 ⊆ Q.support w.1) :
    f (P.support (e.toHomeomorph z).1) = f (P.support (e.toHomeomorph w).1) := by
  obtain ⟨γ, hγ, rfl, rfl, hs⟩ := exists_segment_of_support_subset h
  have hl : ∀ τ, P.labelAt (e.toHomeomorph (γ τ)) = some l := fun τ => by
    rw [e.labelAt_eq]
    rcases eq_or_ne τ 0 with rfl | hτ
    · exact hz
    · rw [labelAt, hs τ hτ]
      exact hw
  have hloc : IsLocallyConstant fun τ => f (P.support (e.toHomeomorph (γ τ)).1) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun τ =>
      ((e.toHomeomorph.continuous.comp hγ).continuousAt.eventually
        (eventually_support_subset _)).mono fun σ hσ => (hf _ _ hσ (hl τ) (hl σ)).symm
  exact hloc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ 1)

/-- The wall simplices of the sphere. -/
theorem mem_of_threeShade_wall : ∀ s ∈ (range 8).powerset, ∀ b,
    threeShade true s = some (threeWall b) →
      b = 0 ∧ s ∈ wallSimplices ∨ b = 1 ∧ s ∈ upperWall := by
  decide +kernel

/-- Incident simplices of regions lie in one region. -/
theorem threeShade_region_eq : ∀ t ∈ (range 8).powerset, ∀ b,
    threeShade true t = some (threeRegion b) → ∀ s ∈ t.powerset, ∀ b',
      threeShade true s = some (threeRegion b') → b' = b := by
  decide +kernel

/-- The upper wall does not touch the region `0`. -/
theorem threeShade_ne_zero : ∀ t ∈ (range 8).powerset, threeShade true t = some (threeRegion 0) →
    ∀ s ∈ t.powerset, s ∉ upperWall := by
  decide +kernel

/-- The front side of the reversed wall is the region `0`. -/
theorem threeShade_of_sideSign : ∀ s ∈ wallSimplices, s.card = 3 → ∀ b ∈ range 8, b ∉ s →
    (threeShade true (insert b s)).isSome = true →
      -slabSign s * (slabSign (insert b s) * shuffleSign s {b}) = 1 →
        threeShade true (insert b s) = some (threeRegion 0) := by
  decide +kernel

end Front

section Reversed

variable {K : StratifiedComplex D.Label 0}
  (hK : K.label = (slabBetween hx hy hz true).complex.label)

include hK

/-- The labels are those of the walls and regions of the slab. -/
theorem label_of_threeShade {s : Finset ℕ} {t : Σ i, ThreeLabel i}
    (h : threeShade true s = some t) : K.label s = some ⟨t.1, slabLabel x y z r r r t.1 t.2⟩ :=
  (congrFun hK s).trans (label_slabBetween hx hy hz h)

/-- The wall with the label `x` is the lower one, that with the label `y` the upper one. -/
theorem mem_of_label_wall {s : Finset ℕ} {w : D.Label 2} (h : K.label s = some ⟨2, w⟩) :
    w = x ∧ s ∈ wallSimplices ∨ w = y ∧ s ∈ upperWall := by
  obtain ⟨⟨i, b⟩, hb, e⟩ := Option.map_eq_some_iff.1
    (show (threeShade true s).map _ = _ from (congrFun hK s).symm.trans h)
  obtain rfl : i = 2 := congrArg Sigma.fst e
  obtain rfl : ![x, y, z] b.1 = w := eq_of_heq (Sigma.mk.inj_iff.1 e).2
  rcases mem_of_threeShade_wall s (mem_powerset.2 (liesIn_threeSlab true s
    (show (threeShade true s).isSome by rw [hb]; rfl))) b.1 hb with ⟨h, hs⟩ | ⟨h, hs⟩ <;> rw [h]
  exacts [.inl ⟨rfl, hs⟩, .inr ⟨rfl, hs⟩]

/-- A simplex with the label `r` lies in one of the three regions. -/
theorem exists_threeShade_of_label {s : Finset ℕ} (h : K.label s = some ⟨3, r⟩) :
    s ∈ (range 8).powerset ∧ ∃ b, threeShade true s = some (threeRegion b) := by
  obtain ⟨⟨i, b⟩, hb, e⟩ := Option.map_eq_some_iff.1
    (show (threeShade true s).map _ = _ from (congrFun hK s).symm.trans h)
  obtain rfl : i = 3 := congrArg Sigma.fst e
  exact ⟨mem_powerset.2 (liesIn_threeSlab true s (show (threeShade true s).isSome by rw [hb]; rfl)),
    b.1, hb⟩

/-- The wall with the label `x` is connected, so a closed wall with this label is all of it. -/
theorem mem_of_isClosedWall (hxy : x ≠ y) {Q : DefectBordism (emptyDefectObj D) (emptyDefectObj D)}
    (e : Iso K Q.complex) {F : Finset (Finset ℕ)} (h : IsClosedWall Q F x) {s : Finset ℕ}
    (hs : Q.complex.label s = some ⟨2, x⟩) : s ∈ F := by
  obtain ⟨⟨s₀, hs₀⟩, hl, hdown, hmeet, -⟩ := h
  have key : ∀ t ∈ wallSimplices, ∀ v ∈ t, {v} ∈ wallSimplices ∧ {v, 0} ∈ wallSimplices := by
    decide +kernel
  have hpt : ∀ {t}, t ∈ wallSimplices → ∃ q : K.Space, K.support q.1 = t ∧
      K.labelAt q = some ⟨2, x⟩ := fun {t} ht => by
    have hlt : K.label t = some ⟨2, x⟩ := label_of_threeShade hx hy hz hK (t := threeWall 0)
      ((threeShade_mem t (subset_range_eight (by simp [ht]))).1.1 ht)
    obtain ⟨q, rfl⟩ := exists_support_eq (P := K) (mem_faces.2 (by rw [hlt]; rfl))
    exact ⟨q, rfl, hlt⟩
  have hf : ∀ t u, t ⊆ u → Q.complex.label t = some ⟨2, x⟩ → Q.complex.label u = some ⟨2, x⟩ →
      (t ∈ F) = (u ∈ F) := fun t u htu ht hu => by
    have hne : t.Nonempty := nonempty_of_mem_faces (mem_faces.2 (by rw [ht]; rfl))
    exact propext ⟨fun h => hmeet t h u hu (by rwa [inter_eq_left.2 htu]),
      fun h => hdown u h t htu hne⟩
  obtain ⟨p, hp, lp⟩ := hpt (t := {0}) (by decide)
  have hall : ∀ {t}, Q.complex.label t = some ⟨2, x⟩ →
      (t ∈ F) = (Q.complex.support (e.toHomeomorph p).1 ∈ F) := fun {t} ht => by
    obtain ⟨q', rfl⟩ := exists_support_eq (P := Q.complex) (mem_faces.2 (by rw [ht]; rfl))
    obtain ⟨q, rfl⟩ := e.toHomeomorph.surjective q'
    have hq : K.labelAt q = some ⟨2, x⟩ := (e.labelAt_eq q).symm.trans ht
    obtain ⟨v, hv⟩ := nonempty_of_mem_faces q.2.2.2.1
    obtain ⟨h1, h2⟩ := key _ ((mem_of_label_wall hx hy hz hK hq).resolve_right
      fun h => hxy h.1).2 v hv
    obtain ⟨q₁, hq₁, l₁⟩ := hpt h1
    obtain ⟨q₂, hq₂, l₂⟩ := hpt h2
    rw [← apply_support_eq_of_subset e hf l₁ hq (by rwa [hq₁, singleton_subset_iff]),
      apply_support_eq_of_subset e hf l₁ l₂ (by rw [hq₁, hq₂]; simp),
      apply_support_eq_of_subset e hf lp l₂ (by rw [hp, hq₂]; simp)]
  rw [hall hs, ← hall (hl s₀ hs₀)]
  exact hs₀

/-- When the lower wall is reversed, its front side is the region that `y` does not bound. -/
theorem threeShade_front (hxy : x ≠ y)
    (hw : ∀ s ∈ wallSimplices, s.card = 3 →
      K.orient s = -(slabBetween hx hy hz true).complex.orient s)
    (hr : ∀ s, s.card = 4 → K.orient s = (slabBetween hx hy hz true).complex.orient s)
    {s : Finset ℕ} {b : ℕ} (hs : K.label s = some ⟨2, x⟩) (hc : s.card = 3) (hb : b ∉ s)
    (ht : K.label (insert b s) = some ⟨3, r⟩) (h : sideSign K s b = 1) :
    threeShade true (insert b s) = some (threeRegion 0) := by
  have ho : ∀ {t l}, K.label t = some l → t.card = l.1 + 1 →
      (slabBetween hx hy hz true).complex.orient t = slabSign t := fun {t l} ht hc => by
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1
      (show (threeShade true t).map _ = _ from (congrFun hK t).symm.trans ht)
    exact hasSigns_threeSlab true t ⟨m, hm, hc⟩
  have hsw := ((mem_of_label_wall hx hy hz hK hs).resolve_right fun h => hxy h.1).2
  have hc4 : (insert b s).card = 4 := by rw [card_insert_of_notMem hb, hc]
  rw [sideSign_eq, hw s hsw hc, hr _ hc4, ho hs hc, ho ht hc4] at h
  obtain ⟨h8, c, hc'⟩ := exists_threeShade_of_label hx hy hz hK ht
  exact threeShade_of_sideSign s hsw hc b (mem_powerset.1 h8 (mem_insert_self _ _)) hb
    (by rw [hc']; rfl) h

end Reversed

/-- **Parallel walls have to lead one way**: when the lower wall of the slab is reversed, so that
both walls lead out of it, no wall replaces them. -/
theorem not_isSlabReplacement_of_reversed (hxy : x ≠ y)
    {P W : DefectBordism (emptyDefectObj D) (emptyDefectObj D)}
    (hK : P.complex.label = (slabBetween hx hy hz true).complex.label)
    (hw : ∀ s ∈ wallSimplices, s.card = 3 →
      P.complex.orient s = -(slabBetween hx hy hz true).complex.orient s)
    (hr : ∀ s, s.card = 4 → P.complex.orient s = (slabBetween hx hy hz true).complex.orient s)
    {z' : D.Label 2} {χ : ℤ} : ¬ IsSlabReplacement P W x y z' r r χ := by
  rintro ⟨Q, -, F₀, _, G, up, hQ, -, h₀, ⟨-, hl₁, -⟩, -, -, -, ⟨hinj, rfl⟩, hst, hG, -, hor, -⟩
  have e : Iso P.complex Q.complex := (DefectBordism.equivalent_iff_isoRelEnds.1 hQ).choose
  -- a triangle `s` of the wall `x`, with first vertex `a` and last vertex `c`
  obtain ⟨s, -, -, hls, hsc, -⟩ := exists_sideSign_of_iso e (r := {0, 2, 4}) (b := 6)
    (label_of_threeShade hx hy hz hK (show _ = some (threeWall 0) by decide +kernel)) rfl
    (by decide)
    (label_of_threeShade hx hy hz hK (show _ = some (threeRegion 0) by decide +kernel)) rfl
  have hs : s ∈ F₀ := mem_of_isClosedWall hx hy hz hK hxy e h₀ hls
  have hne : s.Nonempty := card_pos.1 (by rw [hsc]; decide)
  obtain ⟨a, ha, hac⟩ := s.exists_min_image id hne
  obtain ⟨c, hc, hcb⟩ := s.exists_max_image id hne
  have hdown : ∀ t ⊆ s, t.Nonempty → t ∈ F₀ := h₀.2.2.1 s hs
  -- the simplices `s ∪ {up c}` and `{a} ∪ up s` of the slab and the edge in which they meet
  have hT₁ : insert (up c) s ∈ G := (hst _).2 ⟨s, {c}, hne, singleton_nonempty c,
    by rwa [union_eq_left.2 (singleton_subset_iff.2 hc)],
    fun b hb d hd => (mem_singleton.1 hd).symm ▸ hcb b hb,
    by rw [image_singleton, Finset.union_comm]; rfl⟩
  have hT₂ : insert a (s.image up) ∈ G := (hst _).2 ⟨{a}, s, singleton_nonempty a, hne,
    by rwa [union_eq_right.2 (singleton_subset_iff.2 ha)],
    fun b hb d hd => (mem_singleton.1 hb).symm ▸ hac d hd, rfl⟩
  have hE : {a, up c} ∈ G := (hst _).2 ⟨{a}, {c}, singleton_nonempty a, singleton_nonempty c,
    hdown _ (union_subset (singleton_subset_iff.2 ha) (singleton_subset_iff.2 hc)) (by simp),
    fun b hb d hd => (mem_singleton.1 hb).symm ▸ (mem_singleton.1 hd).symm ▸ hac c hc,
    by rw [image_singleton]; rfl⟩
  have hi₁ := hl₁ _ (mem_image_of_mem _ hs)
  have hsc' : (s.image up).card = 3 := (card_image_of_injOn (hinj.mono fun v hv =>
    hdown {v} (singleton_subset_iff.2 hv) (singleton_nonempty v))).trans hsc
  have hnot : ∀ {t b w}, Q.complex.label t = some ⟨2, w⟩ → insert b t ∈ G → b ∉ t :=
    fun {t b w} ht hb h => by
      have h1 := hG _ hb
      rw [insert_eq_of_mem h, ht] at h1
      exact absurd (congrArg Sigma.fst (Option.some.inj h1)) (show (2 : Fin 4) ≠ 3 by decide)
  obtain ⟨s₁, b₁, p₁, hs₁, hc₁, hb₁, ht₁, hp₁, hq₁, hsign⟩ := exists_sideSign_of_iso e.symm
    hls (by rw [hsc]; rfl) (hnot hls hT₁) (hG _ hT₁) (by rw [hsc]; rfl)
  obtain ⟨s₂, b₂, p₂, hs₂, -, -, ht₂, hp₂, hq₂, -⟩ := exists_sideSign_of_iso e.symm
    hi₁ (by rw [hsc']; rfl) (hnot hi₁ hT₂) (hG _ hT₂) (by rw [hsc']; rfl)
  rw [sideSign_eq Q.complex, (hor s hs hsc).2 c hc hcb, Int.units_mul_self] at hsign
  -- both lie in one region of the sphere
  have hf : ∀ t u, t ⊆ u → P.complex.label t = some ⟨3, r⟩ → P.complex.label u = some ⟨3, r⟩ →
      threeShade true t = threeShade true u := fun t u htu ht hu => by
    obtain ⟨-, b, hb⟩ := exists_threeShade_of_label hx hy hz hK ht
    obtain ⟨hu8, b', hb'⟩ := exists_threeShade_of_label hx hy hz hK hu
    rw [hb, hb', threeShade_region_eq u hu8 b' hb' t (mem_powerset.2 htu) b hb]
  obtain ⟨w, hw'⟩ := exists_support_eq (P := Q.complex) (mem_faces.2 (by rw [hG _ hE]; rfl))
  have hlw : ∀ {t}, t ∈ G → ∀ {q : Q.complex.Space}, Q.complex.support q.1 = t →
      Q.complex.labelAt q = some ⟨3, r⟩ := fun ht _ hq => by rw [labelAt, hq, hG _ ht]
  have h₁ := apply_support_eq_of_subset e.symm hf (hlw hE hw') (hlw hT₁ hp₁) (by
    rw [hw', hp₁, Finset.pair_comm]
    exact insert_subset_insert _ (singleton_subset_iff.2 ha))
  have h₂ := apply_support_eq_of_subset e.symm hf (hlw hE hw') (hlw hT₂ hp₂) (by
    rw [hw', hp₂]
    exact insert_subset_insert _ (singleton_subset_iff.2 (mem_image_of_mem _ hc)))
  rw [h₁, hq₁, hq₂, threeShade_front hx hy hz hK hxy hw hr hs₁ (hc₁.trans hsc) hb₁ ht₁ hsign] at h₂
  exact threeShade_ne_zero _ (exists_threeShade_of_label hx hy hz hK ht₂).1 h₂.symm s₂
    (mem_powerset.2 (subset_insert _ _))
    ((mem_of_label_wall hx hy hz hK hs₂).resolve_left fun h => hxy h.1.symm).2

end FurtherNotions.RTDefect

end
