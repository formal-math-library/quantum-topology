/-
A thin collar on an end is absorbed.
-/
import Canon.Lemmas.DefectTQFT.Bord.Push
import Canon.Lemmas.DefectTQFT.Bord.Gluing

/-!
# Absorbing one layer of prisms

A complex with a marked end on `M` swallows one layer of prisms on `M` glued along that end.  The
end vertices move through the layer one after the other, the largest first when the end is
outgoing and the smallest first when it is incoming.

* `DefectTQFT.StratifiedComplex.stage M i U`: the layer without the inner vertices over `U`, the
  inner level being `i`.
* `DefectTQFT.StratifiedComplex.link_stage`: the link of the next inner vertex is an end cone.
* `DefectTQFT.StratifiedComplex.exists_iso_absorb_layer`: the absorption.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

open Prebordism

variable {n : ℕ} {D : DefectData.{u} n} {M : StratifiedComplex D.Label 1} {i v : ℕ}
  {U : Finset ℕ}

/-- The simplices of the two lower levels of the prism without a vertex of level `i` over `U`. -/
def stage (M : StratifiedComplex D.Label 1) (i : ℕ) (U : Finset ℕ) :
    StratifiedComplex D.Label 0 :=
  (prism M).restrict (fun s => ∀ p ∈ s, p % 3 ≠ 2 ∧ (p % 3 = i → p / 3 ∉ U))
    fun _ _ _ hs hts _ p hp => hs p (hts hp)

/-- The side of the vertex `w` when `v` is being pushed: above `v` at level one. -/
def stepMark (v w : ℕ) : ℕ := 3 * w + if v < w then 1 else 0

/-- The sign of the cone at an end, outgoing when the inner level of its collar is the lower. -/
def sideSign (i : ℕ) : ℤˣ := if i = 0 then 1 else -1

theorem mem_faces_stage {s : Finset ℕ} : s ∈ (stage M i U).faces ↔
    (s.image (· / 3) ∈ M.faces ∧ ∀ p ∈ s, ∀ q ∈ s, p % 3 < q % 3 → p / 3 ≤ q / 3) ∧
      ∀ p ∈ s, p % 3 ≠ 2 ∧ (p % 3 = i → p / 3 ∉ U) := by
  rw [stage, mem_faces_restrict]
  refine and_congr_left fun h => ?_
  show (prismLabel M s).isSome ↔ _
  rw [prismLabel]
  split_ifs with hc
  · exact ⟨fun hs => ⟨hs, hc.2⟩, fun hs => hs.1⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
    exact fun _ h2 => hc ⟨fun p hp q hq => by have := (h p hp).1; omega, h2⟩

theorem label_stage {s : Finset ℕ} (hs : s ∈ (stage M i U).faces) :
    (stage M i U).label s = M.label (s.image (· / 3)) := by
  obtain ⟨⟨-, h2⟩, h⟩ := mem_faces_stage.1 hs
  rw [← (show Sub (stage M i U) (prism M) from sub_restrict _ _ _).label_eq s hs]
  show prismLabel M s = _
  rw [prismLabel, if_pos ⟨fun p hp q hq => by have := (h p hp).1; omega, h2⟩]

theorem orient_stage {s : Finset ℕ} (hs : (stage M i U).IsTop s) :
    (stage M i U).orient s = M.orient (s.image (· / 3)) *
      (-1) ^ ((s.filter fun p => ∃ q ∈ s, q % 3 < p % 3).card + 1) := by
  have h : Sub (stage M i U) (prism M) := sub_restrict _ _ _
  rw [← h.orient_eq s hs]
  exact if_pos (h.isTop hs)

/-- The vertices of a stage lie over the vertices, at the two lower levels. -/
theorem mem_vertices_stage {p : ℕ} (hp : p ∈ (stage M i U).vertices) :
    p / 3 ∈ M.vertices ∧ p % 3 ≠ 2 := by
  obtain ⟨⟨h1, -⟩, h⟩ := mem_faces_stage.1 hp
  rw [image_singleton] at h1
  exact ⟨h1, (h p (mem_singleton_self p)).1⟩

theorem injOn_stepMark (s : Set ℕ) : Set.InjOn (stepMark v) s := fun a _ b _ h => by
  simp only [stepMark] at h
  split_ifs at h <;> omega

theorem stepMark_div (v w : ℕ) : stepMark v w / 3 = w := by
  simp only [stepMark]
  split_ifs <;> omega

/-- The link of the next inner vertex in a stage is an end cone, its apex the outer vertex. -/
theorem link_stage (hi : i ≤ 1) (hv : v ∈ M.vertices) (hvU : v ∉ U)
    (hU : ∀ w ∈ M.vertices, w ≠ v → (w ∈ U ↔ if i = 0 then v < w else w < v)) :
    (stage M i U).link (3 * v + i) =
      (M.endCone v (-sideSign i)).map (apexMap (3 * v + (1 - i)) (stepMark v)) := by
  set x := 3 * v + i with hx
  set u := 3 * v + (1 - i) with hu
  set m := stepMark v
  set C := (M.endCone v (-sideSign i)).map (apexMap u m)
  have ho : Set.InjOn m (M.link v).vertices := injOn_stepMark _
  have hdiv : ∀ p, p ≠ x → p ≠ u → p % 3 ≠ 2 → p / 3 ≠ v := fun p h1 h2 h3 => by omega
  have hmu : ∀ p, m p / 3 = p := stepMark_div v
  have hb : ∀ p ∈ (M.link v).vertices, m p ≠ u := fun p hp e => by
    refine (mem_faces_link.1 hp).1 (mem_singleton.2 ?_)
    have := hmu p
    rw [e] at this
    omega
  -- the simplices of the two sides and their projection
  have hmem : ∀ σ, σ ∈ ((stage M i U).link x).faces ↔ σ ∈ C.faces := by
    intro σ
    rw [mem_faces_link, mem_faces_apexCone ho hb, mem_faces_stage]
    constructor
    · rintro ⟨hxσ, hne, ⟨hproj, hmono⟩, hlev⟩
      refine ⟨hne, ((insert x σ).image (· / 3)).erase v, ⟨notMem_erase _ _, ?_⟩, ?_⟩
      · rw [insert_erase (mem_image.2 ⟨x, mem_insert_self _ _, by omega⟩)]
        exact hproj
      have hlevel : ∀ p ∈ σ, p ≠ u → p = m (p / 3) := fun p hp hpu => by
        have hp' : p ∈ insert x σ := mem_insert_of_mem hp
        have hpx : p ≠ x := fun e => hxσ (e ▸ hp)
        have h3 := (hlev p hp').1
        have hne' := hdiv p hpx hpu h3
        have hw : p / 3 ∈ M.vertices := mem_vertices_of_mem hproj (mem_image_of_mem _ hp')
        have h1 := hmono p hp' x (mem_insert_self _ _)
        have h2 := hmono x (mem_insert_self _ _) p hp'
        have hUp := hU _ hw hne'
        have hin := (hlev p hp').2
        simp only [m, stepMark]
        interval_cases i
        · simp only [if_pos] at hUp
          rcases (show p % 3 = 0 ∨ p % 3 = 1 by omega) with h0 | h0
          · rw [if_neg fun hlt => hin h0 (hUp.2 hlt)]; omega
          · rw [if_pos (lt_of_le_of_ne (by omega) (Ne.symm hne'))]; omega
        · simp only [one_ne_zero, if_false] at hUp
          rcases (show p % 3 = 0 ∨ p % 3 = 1 by omega) with h0 | h0
          · rw [if_neg (by omega)]; omega
          · have : ¬ p / 3 < v := fun hlt => hin h0 (hUp.2 hlt)
            rw [if_pos (by omega)]; omega
      refine subset_antisymm (fun p hp => ?_) fun p hp => ?_
      · obtain ⟨hpu, hpσ⟩ := mem_erase.1 hp
        refine mem_image.2 ⟨p / 3, mem_erase.2 ⟨?_,
          mem_image_of_mem _ (mem_insert_of_mem hpσ)⟩, (hlevel p hpσ hpu).symm⟩
        exact hdiv p (fun e => hxσ (e ▸ hpσ)) hpu (hlev p (mem_insert_of_mem hpσ)).1
      · obtain ⟨w, hw, rfl⟩ := mem_image.1 hp
        obtain ⟨hwv, hw⟩ := mem_erase.1 hw
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hw
        rcases mem_insert.1 hq with rfl | hq
        · omega
        · have hqu : q ≠ u := fun e => hwv (by omega)
          rw [← hlevel q hq hqu]
          exact mem_erase.2 ⟨hqu, hq⟩
    · rintro ⟨hne, t, ⟨hvt, hins⟩, he⟩
      have hside : ∀ p ∈ σ, p ≠ u → ∃ w ∈ t, p = m w := fun p hp hpu => by
        obtain ⟨w, hw, hwp⟩ := mem_image.1 (he ▸ mem_erase.2 ⟨hpu, hp⟩)
        exact ⟨w, hw, hwp.symm⟩
      have hxσ : x ∉ σ := fun hxs => by
        obtain ⟨w, hw, hwx⟩ := hside x hxs (by omega)
        have := hmu w
        rw [← hwx] at this
        exact hvt (by rwa [show v = w by omega])
      have hproj : (insert x σ).image (· / 3) = insert v t := by
        ext w
        simp only [mem_image, mem_insert]
        constructor
        · rintro ⟨p, rfl | hp, rfl⟩
          · left; omega
          · by_cases hpu : p = u
            · left; omega
            · obtain ⟨w', hw', rfl⟩ := hside p hp hpu
              exact Or.inr (by rw [hmu]; exact hw')
        · rintro (rfl | hw)
          · exact ⟨x, Or.inl rfl, by omega⟩
          · exact ⟨m w, Or.inr (mem_of_mem_erase (he ▸ mem_image_of_mem m hw)), hmu w⟩
      have hpos : ∀ p ∈ insert x σ, p = x ∨ p = u ∨
          ∃ w ∈ M.vertices, w ≠ v ∧ p = 3 * w + if v < w then 1 else 0 := fun p hp => by
        rcases mem_insert.1 hp with rfl | hp
        · exact Or.inl rfl
        by_cases hpu : p = u
        · exact Or.inr (Or.inl hpu)
        obtain ⟨w, hw, rfl⟩ := hside p hp hpu
        exact Or.inr (Or.inr ⟨w, mem_vertices_of_mem hins (mem_insert_of_mem hw),
          fun e => hvt (e ▸ hw), rfl⟩)
      refine ⟨hxσ, hne, ⟨hproj ▸ hins, fun p hp q hq hlt => ?_⟩, fun p hp => ?_⟩
      · rcases hpos p hp with rfl | rfl | ⟨w, -, -, rfl⟩ <;>
          rcases hpos q hq with rfl | rfl | ⟨w', -, -, rfl⟩ <;>
          (try split_ifs at *) <;> omega
      · rcases hpos p hp with rfl | rfl | ⟨w, hw, hwv, rfl⟩
        · exact ⟨by omega, fun _ => by rwa [show (3 * v + i) / 3 = v by omega]⟩
        · exact ⟨by omega, fun h => by omega⟩
        · have hUw := hU w hw hwv
          refine ⟨by split_ifs <;> omega, fun h hwU => ?_⟩
          rw [show (3 * w + if v < w then 1 else 0) / 3 = w by split_ifs <;> omega] at hwU
          have := hUw.1 hwU
          interval_cases i <;> simp_all
          split_ifs at h
          omega
  have hproj : ∀ σ ∈ C.faces, ∀ t ∈ coneBase M v, σ.erase u = t.image m →
      (insert x σ).image (· / 3) = insert v t := fun σ hσ t ht he => by
    ext w
    simp only [mem_image, mem_insert]
    constructor
    · rintro ⟨p, rfl | hp, rfl⟩
      · left; omega
      · by_cases hpu : p = u
        · left; omega
        · obtain ⟨w', hw', rfl⟩ := mem_image.1 (he ▸ mem_erase.2 ⟨hpu, hp⟩)
          exact Or.inr (by rw [hmu]; exact hw')
    · rintro (rfl | hw)
      · exact ⟨x, Or.inl rfl, by omega⟩
      · exact ⟨m w, Or.inr (mem_of_mem_erase (he ▸ mem_image_of_mem m hw)), hmu w⟩
  have hlab : ∀ σ, ((stage M i U).link x).label σ = C.label σ := fun σ => by
    by_cases hσ : σ ∈ C.faces
    · obtain ⟨-, t, ht, he⟩ := (mem_faces_apexCone ho hb).1 hσ
      have hσ' := (hmem σ).2 hσ
      rw [label_link_of_mem hσ', label_stage (mem_faces_link.1 hσ').2.2, hproj σ hσ t ht he,
        label_apexCone ho hb hσ ht he]
    · rw [Option.not_isSome_iff_eq_none.1 hσ,
        Option.not_isSome_iff_eq_none.1 (show ¬(_ : Option _).isSome from
          fun h => hσ ((hmem σ).1 h))]
  refine ext_of_isTop hlab fun σ hσ => ?_
  obtain ⟨ρ, hρ, hρc⟩ := hσ
  have hσC : C.IsTop σ := ⟨ρ, (hlab σ).symm.trans hρ, hρc⟩
  have hσR : ((stage M i U).link x).IsTop σ := ⟨ρ, hρ, hρc⟩
  obtain ⟨-, t, ht, he⟩ := (mem_faces_apexCone ho hb).1 hσC.mem_faces
  have huσ : u ∈ σ := mem_of_isTop_apexCone ho hb hv hσC
  have hST : (stage M i U).IsTop (insert x σ) := (isTop_link hσR.mem_faces).1 hσR
  obtain ⟨hxσ, -, -⟩ := mem_faces_link.1 hσR.mem_faces
  have hσins : σ = insert u (t.image m) := by rw [← he, insert_erase huσ]
  have hxt : x ∉ t.image m := fun h => hxσ (hσins ▸ mem_insert_of_mem h)
  have hut : u ∉ t.image m := notMem_image_coneBase hb ht
  set k := (t.filter (v < ·)).card
  have hfil : ∀ (P : ℕ → Prop) [DecidablePred P] [DecidablePred fun w => P (m w)],
      ((t.image m).filter P).card = (t.filter fun w => P (m w)).card := fun P _ _ => by
    rw [filter_image, card_image_of_injOn (injOn_stepMark _)]
    convert rfl using 3
  have hwv : ∀ w ∈ t, w ≠ v := fun w hw e => ht.1 (e ▸ hw)
  -- the four counts
  have hhigh : ((insert x σ).filter fun p => ∃ q ∈ insert x σ, q % 3 < p % 3).card = k + 1 := by
    have hlow : ∃ q ∈ insert x σ, q % 3 = 0 := by
      by_cases h0 : i = 0
      · exact ⟨x, mem_insert_self _ _, by omega⟩
      · exact ⟨u, mem_insert_of_mem huσ, by omega⟩
    have hle : ∀ p ∈ insert x σ, p % 3 ≠ 2 := fun p hp =>
      ((mem_faces_stage.1 hST.mem_faces).2 p hp).1
    rw [filter_congr (q := fun p => p % 3 = 1) fun p hp => ⟨fun ⟨q, hq, hlt⟩ => by
      have := hle p hp; omega, fun h => ⟨hlow.choose, hlow.choose_spec.1, by
        have := hlow.choose_spec.2; omega⟩⟩,
      hσins, filter_insert, filter_insert]
    have hk : ((t.image m).filter fun p => p % 3 = 1).card = k := by
      rw [hfil]
      refine congrArg card (filter_congr fun w hw => ?_)
      simp only [m, stepMark]
      split_ifs with h <;> simp [h]
    interval_cases i
    · rw [if_neg (by omega), if_pos (by omega),
        card_insert_of_notMem fun h => hut (mem_of_mem_filter _ h), hk]
    · rw [if_pos (by omega), if_neg (by omega),
        card_insert_of_notMem fun h => hxt (mem_of_mem_filter _ h), hk]
  have hσx : shuffleSign σ {x} = (if i = 0 then -1 else 1) * (-1) ^ k := by
    rw [shuffleSign_singleton_right, hσins, filter_insert]
    have hk : ((t.image m).filter fun p => x < p).card = k := by
      rw [hfil]
      refine congrArg card (filter_congr fun w hw => ?_)
      have := hwv w hw
      simp only [m, stepMark]
      split_ifs with h <;> simp [h] <;> omega
    interval_cases i
    · rw [if_pos (by omega), card_insert_of_notMem fun h => hut (mem_of_mem_filter _ h), hk]
      simp [pow_succ]
    · rw [if_neg (by omega), hk]
      simp
  have htu : shuffleSign (t.image m) {u} = (-1) ^ k := by
    rw [shuffleSign_singleton_right, hfil]
    refine congrArg _ (congrArg card (filter_congr fun w hw => ?_))
    have := hwv w hw
    simp only [m, stepMark]
    split_ifs with h <;> simp [h] <;> omega
  have htv : shuffleSign t {v} = (-1) ^ k := shuffleSign_singleton_right t v
  have hrel : relabelSign m t = 1 := by
    rw [relabelSign, filter_eq_empty_iff.2 fun p _ h => ?_]
    · simp
    · have := hmu p.1
      have := hmu p.2
      omega
  rw [orient_link hσR, orient_stage hST, hhigh, hproj σ hσC.mem_faces t ht he, hσx,
    orient_apexCone ho hb hv hσC ht he, htu, htv, hrel]
  have hsq : ((-1 : ℤˣ) ^ k) * (-1) ^ k = 1 := Int.units_mul_self _
  rw [pow_succ, pow_succ, sideSign]
  generalize M.orient (insert v t) = A
  rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ k) with h | h <;> rw [h] <;>
    interval_cases i <;> simp

theorem avoid_map {L : Fin (n + 1) → Type u} {Q : StratifiedComplex L 0} {r : ℕ → ℕ}
    (hr : Set.InjOn r Q.vertices) {p : ℕ} (hp : p ∈ Q.vertices) :
    (Q.map r).avoid (r p) = (Q.avoid p).map r := by
  classical
  have hiff : ∀ s ∈ Q.faces, (r p ∈ s.image r ↔ p ∈ s) := fun s hs =>
    ⟨fun h => by
      obtain ⟨q, hq, e⟩ := mem_image.1 h
      exact hr (mem_vertices_of_mem hs hq) hp e ▸ hq, mem_image_of_mem r⟩
  have hsub : Sub (Q.avoid p) Q := sub_restrict _ _ _
  have hr' : Set.InjOn r (Q.avoid p).vertices := hr.mono fun q hq => hsub.mem_faces hq
  have hsub' : Sub ((Q.map r).avoid (r p)) (Q.map r) := sub_restrict _ _ _
  refine eq_map hr' (fun s hs => ?_) (fun s hs => ?_) fun s hs => ?_
  · obtain ⟨hsQ, hps⟩ := mem_faces_restrict.1 hs
    have hs' : s.image r ∈ ((Q.map r).avoid (r p)).faces := mem_faces_restrict.2
      ⟨(mem_faces_map hr).2 ⟨s, hsQ, rfl⟩, fun h => hps ((hiff s hsQ).1 h)⟩
    rw [← hsub'.label_eq _ hs', label_map_image hr (subset_vertexFinset hsQ), hsub.label_eq s hs]
  · obtain ⟨hsM, hps⟩ := mem_faces_restrict.1 hs
    obtain ⟨t, ht, rfl⟩ := exists_of_mem_faces_map hsM
    exact ⟨t, mem_faces_restrict.2 ⟨ht, fun h => hps (mem_image_of_mem r h)⟩, rfl⟩
  · obtain ⟨hsQ, hps⟩ := mem_faces_restrict.1 hs.mem_faces
    obtain ⟨hT, ho⟩ := orient_map_image hr (hsub.isTop hs)
    have hs' : s.image r ∈ ((Q.map r).avoid (r p)).faces := mem_faces_restrict.2
      ⟨(mem_faces_map hr).2 ⟨s, hsQ, rfl⟩, fun h => hps ((hiff s hsQ).1 h)⟩
    rw [← hsub'.orient_eq _ ((hsub'.isTop_iff hs').1 hT), ho, hsub.orient_eq s hs]

theorem avoid_stage (hi : i ≤ 1) : (stage M i U).avoid (3 * v + i) = stage M i (insert v U) := by
  classical
  have hmem : ∀ s, s ∈ ((stage M i U).avoid (3 * v + i)).faces ↔
      s ∈ (stage M i (insert v U)).faces := fun s => by
    rw [avoid, mem_faces_restrict, mem_faces_stage, mem_faces_stage]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun p hp => ⟨(h2 p hp).1, fun hpi hpU => ?_⟩⟩
      rcases mem_insert.1 hpU with h | h
      · exact h3 (by rwa [show 3 * v + i = p by omega])
      · exact (h2 p hp).2 hpi h
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun p hp => ⟨(h2 p hp).1, fun hpi hpU => (h2 p hp).2 hpi
        (mem_insert_of_mem hpU)⟩⟩, fun hx => (h2 _ hx).2 (by omega) (mem_insert.2 (by omega))⟩
  have ha : Sub ((stage M i U).avoid (3 * v + i)) (prism M) :=
    (sub_restrict _ _ _).trans (sub_restrict _ _ _)
  have hb : Sub (stage M i (insert v U)) (prism M) := sub_restrict _ _ _
  have hl : ∀ s, ((stage M i U).avoid (3 * v + i)).label s =
      (stage M i (insert v U)).label s := fun s => by
    by_cases hs : s ∈ (stage M i (insert v U)).faces
    · rw [← hb.label_eq s hs, ← ha.label_eq s ((hmem s).2 hs)]
    · rw [Option.not_isSome_iff_eq_none.1 hs,
        Option.not_isSome_iff_eq_none.1 (show ¬(_ : Option _).isSome from
          fun h => hs ((hmem s).1 h))]
  refine ext_of_isTop hl fun s hs => ?_
  obtain ⟨ρ, hρ, hc⟩ := hs
  rw [← ha.orient_eq s ⟨ρ, hρ, hc⟩, ← hb.orient_eq s ⟨ρ, (hl s).symm.trans hρ, hc⟩]

/-- A union with a complex all of whose simplices are already there. -/
theorem union_eq_left {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L 0}
    (h : Q.faces ⊆ P.faces) : P.union Q = P := by
  have hl : ∀ s, (P.union Q).label s = P.label s := fun s => by
    show (P.label s).or (Q.label s) = _
    by_cases hP : (P.label s).isSome
    · exact Option.or_of_isSome hP
    · rw [Option.not_isSome_iff_eq_none.1 hP, Option.none_or,
        Option.not_isSome_iff_eq_none.1 fun hQ => hP (h hQ)]
  refine ext_of_isTop hl fun s hs => ?_
  obtain ⟨ρ, hρ, -⟩ := hs
  exact if_pos (by rw [← hl, hρ]; rfl)

/-- A complex with marked simplices carrying the labels of `M` meets a layer of prisms glued along
them only there, when the other level is new to it. -/
theorem meetAlong_layer (hi : i ≤ 1) {P : StratifiedComplex D.Label 0} {o r : ℕ → ℕ}
    (ho : Set.InjOn o M.vertices) (hlab : ∀ t ∈ M.faces, P.label (t.image o) = M.label t)
    (hr : Set.InjOn r {p | p / 3 ∈ M.vertices ∧ p % 3 ≠ 2})
    (hro : ∀ v ∈ M.vertices, r (3 * v + i) = o v)
    (hnew : ∀ v ∈ M.vertices, r (3 * v + (1 - i)) ∉ P.vertices) :
    MeetAlong P ((stage M i ∅).map r) M.faces o := by
  have hstage : Set.InjOn r (stage M i ∅).vertices := hr.mono fun p hp => mem_vertices_stage hp
  have key : ∀ s ∈ P.faces, s ∈ ((stage M i ∅).map r).faces →
      ∃ t ∈ M.faces, t.image o = s ∧ ((stage M i ∅).map r).label s = M.label t := by
    intro s hsP hsΛ
    obtain ⟨σ, hσ, rfl⟩ := exists_of_mem_faces_map hsΛ
    refine ⟨σ.image (· / 3), (mem_faces_stage.1 hσ).1.1, ?_, ?_⟩
    · rw [image_image]
      refine image_congr fun p hp => ?_
      obtain ⟨h1, h2⟩ := mem_vertices_stage (mem_vertices_of_mem hσ hp)
      show o (p / 3) = r p
      by_cases h : p % 3 = i
      · rw [← hro _ h1, show 3 * (p / 3) + i = p by omega]
      · refine absurd (mem_vertices_of_mem hsP (mem_image_of_mem r (mem_coe.1 hp))) ?_
        have := hnew _ h1
        rwa [show 3 * (p / 3) + (1 - i) = p by omega] at this
    · rw [label_map_image hstage (subset_vertexFinset hσ), label_stage hσ]
  refine ⟨fun s h1 h2 => ?_, fun s h1 h2 => ?_, fun s h1 h2 => ?_⟩
  · obtain ⟨t, ht, hts, -⟩ := key s h1 h2
    exact ⟨t, ht, hts, ho.mono (coe_subset_vertices ht)⟩
  · obtain ⟨t, ht, hts, hl⟩ := key s h1 h2
    rw [hl, ← hts, hlab t ht]
  · obtain ⟨t, ht, hts, hl⟩ := key s h1.mem_faces h2.mem_faces
    obtain ⟨σ, hσ, hc⟩ := h2
    have := M.card_le (hl.symm.trans hσ)
    rw [← hts, card_image_of_injOn (ho.mono (coe_subset_vertices ht))] at hc
    omega

/-- A complex with an end on `M` absorbs a layer of prisms glued along it: the end moves to the
other level and the simplices away from it are fixed. -/
theorem exists_iso_absorb_layer (hi : i ≤ 1) {P : StratifiedComplex D.Label 0} {o r : ℕ → ℕ}
    (ho : Set.InjOn o M.vertices) (hlab : ∀ t ∈ M.faces, P.label (t.image o) = M.label t)
    (hcone : ∀ v ∈ M.vertices, EquivalentRel (M.link v).faces (P.link (o v), o)
      (M.endCone v (sideSign i), (· + 1)))
    (hr : Set.InjOn r {p | p / 3 ∈ M.vertices ∧ p % 3 ≠ 2})
    (hro : ∀ v ∈ M.vertices, r (3 * v + i) = o v)
    (hnew : ∀ v ∈ M.vertices, r (3 * v + (1 - i)) ∉ P.vertices) :
    ∃ φ : ℕ → ℕ, Set.InjOn φ P.vertices ∧
      (∀ v ∈ M.vertices, φ (o v) = r (3 * v + (1 - i))) ∧
      (∀ p ∈ P.vertices, p ∉ o '' M.vertices → φ p = p) ∧
      ∃ e : Iso (P.union ((stage M i ∅).map r)) (P.map φ),
        e.Fixes {s | s ∈ (P.union ((stage M i ∅).map r)).faces ∧
          ∀ w ∈ M.vertices, o w ∉ s} id id := by
  classical
  set q : ℕ → ℕ := fun v => r (3 * v + (1 - i))
  set S₀ := P.union ((stage M i ∅).map r)
  have hstage : ∀ U : Finset ℕ, Set.InjOn r (stage M i U).vertices :=
    fun U => hr.mono fun p hp => mem_vertices_stage hp
  have hoP : ∀ v ∈ M.vertices, o v ∈ P.vertices := fun v hv => by
    show (P.label {o v}).isSome
    rw [← image_singleton, hlab {v} hv]
    exact hv
  have hrlev : ∀ p, p / 3 ∈ M.vertices → p % 3 ≠ 2 →
      (p % 3 = i ∧ r p = o (p / 3)) ∨ (p % 3 ≠ i ∧ r p = q (p / 3)) := fun p hp h2 => by
    by_cases h : p % 3 = i
    · refine Or.inl ⟨h, ?_⟩
      rw [← hro _ hp, show 3 * (p / 3) + i = p by omega]
    · refine Or.inr ⟨h, ?_⟩
      show r p = r (3 * (p / 3) + (1 - i))
      rw [show 3 * (p / 3) + (1 - i) = p by omega]
  have hmeet₀ := meetAlong_layer hi ho hlab hr hro hnew
  -- pushing the vertices over a closed set
  suffices hind : ∀ U : Finset ℕ, U ⊆ M.vertexFinset →
      (∀ w ∈ U, ∀ w' ∈ M.vertices, (if i = 0 then w < w' else w' < w) → w' ∈ U) →
      ∃ φ : ℕ → ℕ, Set.InjOn φ P.vertices ∧ (∀ w ∈ U, φ (o w) = q w) ∧
        (∀ p ∈ P.vertices, p ∉ U.image o → φ p = p) ∧
        MeetAlong (P.map φ) ((stage M i U).map r) M.faces (φ ∘ o) ∧
        ∃ e : Iso S₀ ((P.map φ).union ((stage M i U).map r)),
          e.Fixes {s | s ∈ S₀.faces ∧ ∀ w ∈ M.vertices, o w ∉ s} id id by
    obtain ⟨φ, hφ, hq, hid, -, hex⟩ := hind M.vertexFinset subset_rfl
      fun w _ w' hw' _ => mem_vertexFinset.2 hw'
    refine ⟨φ, hφ, fun v hv => hq v (mem_vertexFinset.2 hv),
      fun p hp hpo => hid p hp fun h => ?_, ?_⟩
    · obtain ⟨w, hw, hwp⟩ := mem_image.1 h
      exact hpo ⟨w, mem_vertexFinset.1 hw, hwp⟩
    rw [union_eq_left] at hex
    · exact hex
    intro s hs
    obtain ⟨σ, hσ, rfl⟩ := exists_of_mem_faces_map hs
    obtain ⟨⟨hproj, -⟩, hlev⟩ := mem_faces_stage.1 hσ
    refine (mem_faces_map hφ).2 ⟨(σ.image (· / 3)).image o, ?_, ?_⟩
    · rw [mem_faces, hlab _ hproj]
      exact hproj
    rw [image_image, image_image]
    refine image_congr fun p hp => ?_
    have hw : p / 3 ∈ M.vertices := mem_vertices_of_mem hproj (mem_image_of_mem _ hp)
    rcases hrlev p hw (hlev p hp).1 with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd (mem_vertexFinset.2 hw) ((hlev p hp).2 h)
    · exact (hq _ (mem_vertexFinset.2 hw)).trans h.symm
  intro U
  induction U using Finset.strongInduction with
  | H U IH =>
    intro hUV hUcl
    rcases U.eq_empty_or_nonempty with rfl | hne
    · refine ⟨id, Set.injOn_id _, fun w hw => absurd hw (notMem_empty w), fun _ _ _ => rfl, ?_, ?_⟩
      · rw [map_id]; exact hmeet₀
      · rw [map_id]
        refine ⟨Iso.refl _, Iso.fixes_refl _ _ _ fun s hs w h0 h1 => markPoint_mem_points
          (by rw [image_id]; exact hs.1) (Set.injOn_id _) h0 h1⟩
    obtain ⟨v, hvU, hvext⟩ : ∃ v ∈ U, ∀ w ∈ U, w ≠ v → if i = 0 then v < w else w < v := by
      by_cases h0 : i = 0
      · exact ⟨U.min' hne, U.min'_mem hne, fun w hw hwv => by
          rw [if_pos h0]; exact lt_of_le_of_ne (U.min'_le w hw) (Ne.symm hwv)⟩
      · exact ⟨U.max' hne, U.max'_mem hne, fun w hw hwv => by
          rw [if_neg h0]; exact lt_of_le_of_ne (U.le_max' w hw) hwv⟩
    set U' := U.erase v
    have hins : insert v U' = U := insert_erase hvU
    have hvV : v ∈ M.vertices := mem_vertexFinset.1 (hUV hvU)
    have hU' : ∀ w ∈ M.vertices, w ≠ v → (w ∈ U' ↔ if i = 0 then v < w else w < v) :=
      fun w hw hwv => ⟨fun h => hvext w (mem_of_mem_erase h) hwv,
        fun h => mem_erase.2 ⟨hwv, hUcl v hvU w hw h⟩⟩
    obtain ⟨φ, hφ, hq, hid, hmeet, hexU⟩ := IH U' (erase_ssubset hvU)
      ((erase_subset _ _).trans hUV) fun w hw w' hw' hlt => by
        obtain ⟨hwv, hwU⟩ := mem_erase.1 hw
        refine mem_erase.2 ⟨fun e' => ?_, hUcl w hwU w' hw' hlt⟩
        subst e'
        have := hvext w hwU hwv
        split_ifs at this hlt <;> omega
    set P' := P.map φ
    set Λ := (stage M i U').map r
    obtain ⟨eU, heU⟩ := hexU
    have hxv : φ (o v) = o v := hid _ (hoP v hvV) fun h => by
      obtain ⟨w, hw, hwv⟩ := mem_image.1 h
      exact (mem_erase.1 hw).1 (ho (mem_vertexFinset.1 (hUV (mem_of_mem_erase hw))) hvV hwv)
    have hqinj : ∀ a ∈ M.vertices, ∀ b ∈ M.vertices, q a = q b → a = b := fun a ha b hb h => by
      have := hr (show _ ∧ _ from ⟨by rwa [show (3 * a + (1 - i)) / 3 = a by omega], by omega⟩)
        (show _ ∧ _ from ⟨by rwa [show (3 * b + (1 - i)) / 3 = b by omega], by omega⟩) h
      omega
    have hqmem : ∀ w ∈ M.vertices, q w ∈ P'.vertices → w ∈ U' := fun w hw hmem => by
      rw [vertices_map hφ] at hmem
      obtain ⟨y, hy, hye⟩ := hmem
      by_cases hyU : y ∈ U'.image o
      · obtain ⟨w', hw', rfl⟩ := mem_image.1 hyU
        rw [hq w' hw'] at hye
        exact hqinj w' (mem_vertexFinset.1 (hUV (mem_of_mem_erase hw'))) w hw hye ▸ hw'
      · rw [hid y hy hyU] at hye
        exact absurd hy (hye ▸ hnew w hw)
    have hmark : ∀ w ∈ M.vertices, w ≠ v → r (stepMark v w) = φ (o w) := fun w hw hwv => by
      have h3 : stepMark v w / 3 = w := stepMark_div v w
      have hUw := hU' w hw hwv
      by_cases hwU : w ∈ U'
      · rw [hq w hwU]
        have := hUw.1 hwU
        show r (stepMark v w) = r (3 * w + (1 - i))
        simp only [stepMark]
        interval_cases i <;> simp at this ⊢ <;> simp [this, not_lt.2 (le_of_lt this)]
      · have hnU : ¬ _ := fun h => hwU (hUw.2 h)
        rw [hid _ (hoP w hw) fun h => hwU (by
          obtain ⟨w', hw', e'⟩ := mem_image.1 h
          rwa [← ho (mem_vertexFinset.1 (hUV (mem_of_mem_erase hw'))) hw e']), ← hro w hw]
        simp only [stepMark]
        interval_cases i <;> simp at hnU ⊢ <;>
          first
          | simp [not_lt.2 hnU]
          | simp [show v < w by omega]
    have hr_x : r (3 * v + i) = (φ ∘ o) v := (hro v hvV).trans hxv.symm
    have hdata : PushData M P' Λ (φ ∘ o) v (q v) (sideSign i) := by
      refine ⟨hvV, hφ.comp ho fun w hw => hoP w hw, fun t ht => ?_, ?_, ?_, hmeet, ?_, ?_⟩
      · rw [← image_image, label_map_image hφ (subset_vertexFinset (by
          rw [mem_faces, hlab t ht]; exact ht)), hlab t ht]
      · have h := (hcone v hvV).map (f := φ) (hφ.mono vertices_link_subset)
        rwa [← link_map hφ (hoP v hvV)] at h
      · exact fun h => (mem_erase.1 (hqmem v hvV h)).1 rfl
      · rw [← hr_x, link_map (hstage U') ?_, link_stage hi hvV (notMem_erase v U) hU',
          map_map (injOn_apexMap (injOn_stepMark _) fun p hp e => (mem_faces_link.1 hp).1
            (mem_singleton.2 (by have := stepMark_div v p; rw [e] at this; omega))) ?_]
        · refine map_congr (fun p hp => ?_) ?_
          · show r (apexMap _ _ p) = apexMap (q v) (φ ∘ o) p
            simp only [apexMap]
            split_ifs with h0
            · rfl
            · have hp' : p - 1 ∈ (M.link v).vertices := mem_vertices_link_of_mem_coneBase
                (mem_faces_endCone.1 hp).2
                (mem_image.2 ⟨p, mem_erase.2 ⟨h0, mem_singleton_self p⟩, rfl⟩)
              exact hmark _ (vertices_link_subset hp') fun e => (mem_faces_link.1 hp').1
                (mem_singleton.2 e.symm)
          · refine Set.InjOn.comp ?_ (injOn_apexMap (injOn_stepMark _) fun p hp e =>
              (mem_faces_link.1 hp).1
                (mem_singleton.2 (by have := stepMark_div v p; rw [e] at this; omega)))
              (Set.mapsTo_image _ _)
            rw [← vertices_map (injOn_apexMap (injOn_stepMark _) fun p hp e =>
              (mem_faces_link.1 hp).1
                (mem_singleton.2 (by have := stepMark_div v p; rw [e] at this; omega))),
              ← link_stage hi hvV (notMem_erase v U) hU']
            exact (hstage U').mono vertices_link_subset
        · rw [← vertices_map (injOn_apexMap (injOn_stepMark _) fun p hp e =>
            (mem_faces_link.1 hp).1
              (mem_singleton.2 (by have := stepMark_div v p; rw [e] at this; omega))),
            ← link_stage hi hvV (notMem_erase v U) hU']
          exact (hstage U').mono vertices_link_subset
        · refine mem_faces_stage.2 ⟨⟨?_, fun a ha b hb h => ?_⟩, fun a ha => ?_⟩
          · rwa [image_singleton, show (3 * v + i) / 3 = v by omega]
          · rw [mem_singleton.1 ha, mem_singleton.1 hb]
          · rw [mem_singleton.1 ha]
            exact ⟨by omega, fun _ => by
              rw [show (3 * v + i) / 3 = v by omega]; exact notMem_erase v U⟩
      · intro s hs hus hverts
        obtain ⟨σ, hσ, rfl⟩ := exists_of_mem_faces_map hs
        obtain ⟨⟨hproj, hmono⟩, hlev⟩ := mem_faces_stage.1 hσ
        have huσ : 3 * v + (1 - i) ∈ σ := by
          obtain ⟨p, hp, hpe⟩ := mem_image.1 hus
          have hp' := mem_vertices_stage (mem_vertices_of_mem hσ hp)
          rwa [← hr hp' (show _ ∧ _ from
            ⟨by rwa [show (3 * v + (1 - i)) / 3 = v by omega], by omega⟩) hpe]
        -- every other vertex is on the side of `v` that its level shows
        have hside : ∀ p ∈ σ, p / 3 = v ∨ p = stepMark v (p / 3) := fun p hp => by
          by_cases hpv : p / 3 = v
          · exact Or.inl hpv
          refine Or.inr ?_
          have hw : p / 3 ∈ M.vertices := mem_vertices_of_mem hproj (mem_image_of_mem _ hp)
          have hUw := hU' _ hw hpv
          simp only [stepMark]
          rcases hrlev p hw (hlev p hp).1 with ⟨hl, -⟩ | ⟨hl, hrp⟩
          · have hnU : ¬ _ := fun h => (hlev p hp).2 hl (hUw.2 h)
            interval_cases i <;> simp at hnU
            · rw [if_neg (by omega)]; omega
            · rw [if_pos (by omega)]; omega
          · have hne : r p ≠ q v := fun e => hpv (hqinj _ hw v hvV (hrp.symm.trans e))
            have hmem := hverts (r p) (mem_image_of_mem r hp) hne
            rw [hrp] at hmem
            have := hUw.1 (hqmem _ hw hmem)
            have := (hlev p hp).1
            interval_cases i <;> simp at this
            · rw [if_pos this]; omega
            · rw [if_neg (by omega)]; omega
        have hpr : (insert (3 * v + i) σ).image (· / 3) = σ.image (· / 3) := by
          rw [image_insert, insert_eq_of_mem]
          exact mem_image.2 ⟨_, huσ, by omega⟩
        have hins' : insert (3 * v + i) σ ∈ (stage M i U').faces := by
          refine mem_faces_stage.2 ⟨⟨hpr ▸ hproj, fun a ha b hb hlt => ?_⟩, fun a ha => ?_⟩
          · have hpos : ∀ c ∈ insert (3 * v + i) σ, c % 3 ≠ 2 ∧ (c / 3 = v ∨
                (v < c / 3 ↔ c % 3 = 1)) := fun c hc => by
              rcases mem_insert.1 hc with rfl | hc
              · exact ⟨by omega, Or.inl (by omega)⟩
              · refine ⟨(hlev c hc).1, (hside c hc).imp id fun h => ?_⟩
                simp only [stepMark] at h
                split_ifs at h <;> omega
            obtain ⟨ha2, ha'⟩ := hpos a ha
            obtain ⟨hb2, hb'⟩ := hpos b hb
            omega
          · rcases mem_insert.1 ha with rfl | ha
            · exact ⟨by omega, fun _ => by
                rw [show (3 * v + i) / 3 = v by omega]; exact notMem_erase v U⟩
            · exact hlev a ha
        rw [← hr_x, ← image_insert, label_map_image (hstage U') (subset_vertexFinset hins'),
          label_map_image (hstage U') (subset_vertexFinset hσ), label_stage hins', label_stage hσ,
          hpr]
    have hex := hdata.exists_iso
    have hmeet' := hdata.meet_update
    set φ' := Function.update id ((φ ∘ o) v) (q v) ∘ φ
    have hupd : Set.InjOn (Function.update id ((φ ∘ o) v) (q v)) (φ '' P.vertices) :=
      vertices_map hφ ▸ hdata.injOn_update
    have hmap : P'.map (Function.update id ((φ ∘ o) v) (q v)) = P.map φ' := map_map hφ hupd
    have hΛ' : Λ.avoid ((φ ∘ o) v) = (stage M i U).map r := by
      rw [← hr_x, avoid_map (hstage U') ?_, avoid_stage hi, hins]
      refine mem_faces_stage.2 ⟨⟨?_, fun a ha b hb h => ?_⟩, fun a ha => ?_⟩
      · rwa [image_singleton, show (3 * v + i) / 3 = v by omega]
      · rw [mem_singleton.1 ha, mem_singleton.1 hb]
      · rw [mem_singleton.1 ha]
        exact ⟨by omega, fun _ => by
          rw [show (3 * v + i) / 3 = v by omega]; exact notMem_erase v U⟩
    rw [hmap, hΛ'] at hex hmeet'
    obtain ⟨e', he'⟩ := hex
    refine ⟨φ', hupd.comp hφ (Set.mapsTo_image _ _), fun w hw => ?_, fun p hp hpo => ?_, ?_,
      eU.trans e', ?_⟩
    · show Function.update id ((φ ∘ o) v) (q v) (φ (o w)) = q w
      by_cases hwv : w = v
      · subst hwv; exact Function.update_self _ _ _
      · rw [Function.update_of_ne, id]
        · exact hq w (mem_erase.2 ⟨hwv, hw⟩)
        · intro h
          exact hwv (ho (mem_vertexFinset.1 (hUV hw)) hvV
            (hφ (hoP w (mem_vertexFinset.1 (hUV hw))) (hoP v hvV) h))
    · show Function.update id ((φ ∘ o) v) (q v) (φ p) = p
      rw [hid p hp fun h => hpo (image_subset_image (erase_subset _ _) h), Function.update_of_ne]
      · rfl
      · exact fun h => hpo (mem_image.2 ⟨v, hvU, (h.trans hxv).symm⟩)
    · refine ⟨fun s h1 h2 => ?_, hmeet'.label_eq, hmeet'.orient_eq⟩
      obtain ⟨t, ht, hts, hinj⟩ := hmeet'.exists_image s h1 h2
      have heq : Set.EqOn (Function.update (φ ∘ o) v (q v)) (φ' ∘ o) t := fun w hw => by
        show Function.update (φ ∘ o) v (q v) w = Function.update id ((φ ∘ o) v) (q v) (φ (o w))
        have hwV := mem_vertices_of_mem ht (mem_coe.1 hw)
        by_cases hwv : w = v
        · subst hwv; simp
        · rw [Function.update_of_ne hwv, Function.update_of_ne]
          · rfl
          · exact fun h => hwv (ho hwV hvV (hφ (hoP w hwV) (hoP v hvV) h))
      exact ⟨t, ht, (image_congr heq).symm.trans hts, heq.injOn_iff.1 hinj⟩
    · refine Iso.Fixes.trans (e' := e') heU (fun s hs w h0 h1 => ?_)
      obtain ⟨hsS, hso⟩ := hs
      have hd := (heU.symm.image_data (show s ∈ _ from ⟨hsS, hso⟩) (nonempty_of_mem_faces hsS)
        Function.injective_id.injOn).1
      rw [image_id] at hd
      exact he' s ⟨hd, fun h => hso v hvV (by rwa [← hxv])⟩ w h0 h1

end DefectTQFT.StratifiedComplex

end
