/-
Cylinders on the ends of decorated bordisms are absorbed.
-/
import Canon.Lemmas.DefectTQFT.Bord.ThinCollar

/-!
# Collars are absorbed

* `DefectTQFT.StratifiedComplex.exists_iso_absorb_prism`: a complex with a marked end swallows a
  cylinder glued along it.
* `DefectTQFT.Prebordism.exists_iso_absorb_two`: so it swallows two cylinders glued one after the
  other.
* `DefectTQFT.Prebordism.isoRelEnds_comp_cylinder`, `isoRelEnds_cylinder_comp`: gluing a cylinder
  to a prebordism with end cones at that end changes nothing relative to the ends.
* `DefectTQFT.DefectBordism.isoRelEnds_collared`: nor does collaring a decorated bordism, so
  equivalence of bordisms is isomorphism relative to the ends.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex Prebordism

variable {n : ℕ} {D : DefectData.{u} n}

namespace StratifiedComplex

variable {M : StratifiedComplex D.Label 1} {i : ℕ}

/-- An isomorphism fixing some simplices fixes them through any marking onto them. -/
theorem Iso.Fixes.marking {n' c : ℕ} {L : Fin (n' + 1) → Type u} {P Q : StratifiedComplex L c}
    {e : Iso P Q} {B B' : Set (Finset ℕ)} {f : ℕ → ℕ} (h : e.Fixes B id id)
    (hf : ∀ t ∈ B', t.image f ∈ B ∧ Set.InjOn f t) : e.Fixes B' f f := fun t ht w h0 h1 => by
  classical
  obtain ⟨hB, hinj⟩ := hf t ht
  have hsum : ∑ p ∈ t.image f, markPoint f t w p = 1 :=
    (sum_fiberwise_of_maps_to (fun v hv => mem_image_of_mem f hv) w).trans h1
  obtain ⟨x, hx, hx'⟩ := h _ hB _ (fun p => sum_nonneg fun v _ => h0 v) hsum
  have hm : markPoint id (t.image f) (markPoint f t w) = markPoint f t w := by
    funext p
    simp only [markPoint_id]
    split_ifs with hp
    · rfl
    · exact (sum_eq_zero fun v hv => (hp (mem_image.2
        ⟨v, (mem_filter.1 hv).1, (mem_filter.1 hv).2⟩)).elim).symm
  exact ⟨x, hx.trans hm, hx'.trans hm⟩

/-- Without removed vertices the stage does not depend on the inner level. -/
theorem stage_empty (M : StratifiedComplex D.Label 1) (i : ℕ) :
    stage M i ∅ = stage M 0 ∅ := by
  simp [stage]

/-- The prism consists of its lower layer and that layer moved up by one level. -/
theorem prism_eq_union (M : StratifiedComplex D.Label 1) :
    prism M = (stage M 0 ∅).union ((stage M 0 ∅).map (· + 1)) ∧
      Sub ((stage M 0 ∅).map (· + 1)) (prism M) := by
  classical
  set S := stage M 0 ∅
  have hinj : Set.InjOn (· + 1) S.vertices := fun a _ b _ h => by simpa using h
  have hS : Sub S (prism M) := sub_restrict _ _ _
  have hpr : ∀ σ ∈ S.faces, (σ.image (· + 1)).image (· / 3) = σ.image (· / 3) ∧
      ∀ p ∈ σ, (p + 1) % 3 = p % 3 + 1 ∧ (p + 1) / 3 = p / 3 := fun σ hσ => by
    have h : ∀ p ∈ σ, (p + 1) % 3 = p % 3 + 1 ∧ (p + 1) / 3 = p / 3 := fun p hp => by
      have := ((mem_faces_stage.1 hσ).2 p hp).1
      omega
    refine ⟨?_, h⟩
    rw [image_image]
    exact image_congr fun p hp => (h p hp).2
  have hlab : ∀ σ ∈ S.faces, (prism M).label (σ.image (· + 1)) = M.label (σ.image (· / 3)) :=
    fun σ hσ => by
    obtain ⟨h1, h2⟩ := hpr σ hσ
    obtain ⟨⟨-, hmono⟩, hlev⟩ := mem_faces_stage.1 hσ
    show prismLabel M _ = _
    rw [prismLabel, if_pos, h1]
    refine ⟨fun a ha b hb => ?_, fun a ha b hb => ?_⟩ <;>
      obtain ⟨p, hp, rfl⟩ := mem_image.1 ha <;> obtain ⟨q, hq, rfl⟩ := mem_image.1 hb <;>
      have := (hlev p hp).1 <;> have := h2 p hp <;> have := h2 q hq
    · omega
    · intro hlt
      have := hmono p hp q hq (by omega)
      omega
  have hU : Sub (S.map (· + 1)) (prism M) := by
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · obtain ⟨σ, hσ, rfl⟩ := exists_of_mem_faces_map hs
      rw [hlab σ hσ, label_map_image hinj (subset_vertexFinset hσ), label_stage hσ]
    · obtain ⟨σ, hσT, -, rfl, -, ho⟩ := exists_of_isTop_map hinj hs
      obtain ⟨h1, h2⟩ := hpr σ hσT.mem_faces
      obtain ⟨x, hx, hc⟩ := hσT
      have hxT : (prism M).IsTop (σ.image (· + 1)) := ⟨x, by
        rw [hlab σ (mem_faces.2 (by rw [hx]; rfl)),
          ← label_stage (i := 0) (U := ∅) (mem_faces.2 (by rw [hx]; rfl))]
        exact hx, by rwa [card_image_of_injective _ fun a b h => by simpa using h]⟩
      rw [ho, show relabelSign (· + 1) σ = 1 by
          rw [relabelSign, filter_eq_empty_iff.2 fun p _ h => absurd h.2 (by omega)]; simp, mul_one,
        orient_stage ⟨x, hx, hc⟩]
      refine (if_pos hxT).trans ?_
      rw [h1, filter_image, card_image_of_injective _ fun a b h => by simpa using h]
      congr 3
      refine congrArg card (filter_congr fun p hp => ?_)
      constructor
      · rintro ⟨q', hq', hlt⟩
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hq'
        have := h2 p hp; have := h2 q hq
        exact ⟨q, hq, by omega⟩
      · rintro ⟨q, hq, hlt⟩
        have := h2 p hp; have := h2 q hq
        exact ⟨q + 1, mem_image_of_mem _ hq, by omega⟩
  refine ⟨?_, hU⟩
  have hcov : ∀ s ∈ (prism M).faces, s ∈ S.faces ∨ s ∈ (S.map (· + 1)).faces := fun s hs => by
    have h : (prismLabel M s).isSome := hs
    simp only [prismLabel] at h
    split_ifs at h with hc
    · by_cases h2 : ∀ p ∈ s, p % 3 ≠ 2
      · exact Or.inl (mem_faces_restrict.2 ⟨hs, fun p hp => ⟨h2 p hp, fun _ => notMem_empty _⟩⟩)
      · push Not at h2
        obtain ⟨p₂, hp₂, hp₂'⟩ := h2
        have hpos : ∀ p ∈ s, p % 3 ≠ 0 := fun p hp h0 => by
          have := hc.1 p₂ hp₂ p hp
          omega
        refine Or.inr ((mem_faces_map hinj).2 ⟨s.image (· - 1), mem_faces_stage.2
          ⟨⟨?_, fun a ha b hb hlt => ?_⟩, fun a ha => ?_⟩, ?_⟩)
        · rw [image_image]
          convert show s.image (· / 3) ∈ M.faces from h using 1
          refine image_congr fun p hp => ?_
          show (p - 1) / 3 = p / 3
          have := hpos p hp
          omega
        · obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
          obtain ⟨q, hq, rfl⟩ := mem_image.1 hb
          have := hpos p hp; have := hpos q hq
          have := hc.2 p hp q hq (by omega)
          omega
        · obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
          have := hpos p hp
          exact ⟨by omega, fun _ => notMem_empty _⟩
        · rw [image_image]
          refine (image_congr fun p hp => ?_).trans image_id
          show p - 1 + 1 = p
          have := hpos p hp
          omega
    · simp at h
  have hmeetl : ∀ s ∈ S.faces, s ∈ (S.map (· + 1)).faces → S.label s = (S.map (· + 1)).label s :=
    fun s h1 h2 => (hS.label_eq s h1).symm.trans (hU.label_eq s h2)
  have hmeeto : ∀ s, S.IsTop s → (S.map (· + 1)).IsTop s →
      S.orient s = (S.map (· + 1)).orient s :=
    fun s h1 h2 => (hS.orient_eq s h1).symm.trans (hU.orient_eq s h2)
  have hU' := Sub.union_right hmeetl hmeeto
  have hlabel : ∀ s, (prism M).label s = (S.union (S.map (· + 1))).label s := fun s => by
    by_cases hs : s ∈ (prism M).faces
    · rcases hcov s hs with h | h
      · rw [(Sub.union_left S _).label_eq s h, hS.label_eq s h]
      · rw [hU'.label_eq s h, hU.label_eq s h]
    · rw [Option.not_isSome_iff_eq_none.1 hs, Option.not_isSome_iff_eq_none.1
        (show ¬(_ : Option _).isSome from fun h => hs
          (((faces_union S _).subset h).elim hS.mem_faces hU.mem_faces))]
  refine ext_of_isTop hlabel fun s hs => ?_
  rcases hcov s hs.mem_faces with h | h
  · have hT := (hS.isTop_iff h).1 hs
    rw [(Sub.union_left S _).orient_eq s hT, hS.orient_eq s hT]
  · have hT := (hU.isTop_iff h).1 hs
    rw [hU'.orient_eq s hT, hU.orient_eq s hT]

/-- A complex with an end on `M` absorbs a cylinder glued along it by its level `2 * i`: the end
moves to the far level and the simplices away from the two inner levels are fixed. -/
theorem exists_iso_absorb_prism (hi : i ≤ 1) {P : StratifiedComplex D.Label 0} {o r : ℕ → ℕ}
    (ho : Set.InjOn o M.vertices) (hlab : ∀ t ∈ M.faces, P.label (t.image o) = M.label t)
    (hcone : ∀ v ∈ M.vertices, EquivalentRel (M.link v).faces (P.link (o v), o)
      (M.endCone v (sideSign i), (· + 1)))
    (hr : Set.InjOn r {p | p / 3 ∈ M.vertices})
    (hro : ∀ v ∈ M.vertices, r (3 * v + 2 * i) = o v)
    (hmid : ∀ v ∈ M.vertices, r (3 * v + 1) ∉ P.vertices)
    (hfar : ∀ v ∈ M.vertices, r (3 * v + 2 * (1 - i)) ∉ P.vertices) :
    ∃ φ : ℕ → ℕ, Set.InjOn φ P.vertices ∧
      (∀ v ∈ M.vertices, φ (o v) = r (3 * v + 2 * (1 - i))) ∧
      (∀ p ∈ P.vertices, p ∉ o '' M.vertices → φ p = p) ∧
      MeetAlong P ((prism M).map r) M.faces o ∧
      ∃ e : Iso (P.union ((prism M).map r)) (P.map φ),
        e.Fixes {s | s ∈ (P.union ((prism M).map r)).faces ∧
          ∀ w ∈ M.vertices, o w ∉ s ∧ r (3 * w + 1) ∉ s} id id := by
  classical
  set r₁ : ℕ → ℕ := fun p => r (p + i)
  set r₂ : ℕ → ℕ := fun p => r (p + (1 - i))
  set Λ₁ := (stage M i ∅).map r₁
  set Λ₂ := (stage M i ∅).map r₂
  set q₁ : ℕ → ℕ := fun v => r (3 * v + 1)
  have hr₁ : Set.InjOn r₁ {p | p / 3 ∈ M.vertices ∧ p % 3 ≠ 2} :=
    fun a ⟨ha, ha'⟩ b ⟨hb, hb'⟩ h => by
    have := hr (show (a + i) / 3 ∈ M.vertices by rwa [show (a + i) / 3 = a / 3 by omega])
      (show (b + i) / 3 ∈ M.vertices by rwa [show (b + i) / 3 = b / 3 by omega]) h
    omega
  have hr₂ : Set.InjOn r₂ {p | p / 3 ∈ M.vertices ∧ p % 3 ≠ 2} :=
    fun a ⟨ha, ha'⟩ b ⟨hb, hb'⟩ h => by
    have := hr (show (a + (1 - i)) / 3 ∈ M.vertices by
        rwa [show (a + (1 - i)) / 3 = a / 3 by omega])
      (show (b + (1 - i)) / 3 ∈ M.vertices by
        rwa [show (b + (1 - i)) / 3 = b / 3 by omega]) h
    omega
  have hroot : ∀ v ∈ M.vertices, r₁ (3 * v + i) = o v ∧ r₁ (3 * v + (1 - i)) = q₁ v ∧
      r₂ (3 * v + i) = q₁ v ∧ r₂ (3 * v + (1 - i)) = r (3 * v + 2 * (1 - i)) := fun v hv =>
    ⟨(congrArg r (by omega)).trans (hro v hv), congrArg r (by omega), congrArg r (by omega),
      congrArg r (by omega)⟩
  have hreq : ∀ v ∈ M.vertices, ∀ w ∈ M.vertices, ∀ a ≤ 2, ∀ b ≤ 2,
      r (3 * v + a) = r (3 * w + b) → v = w ∧ a = b := fun v hv w hw a ha b hb h => by
    have := hr (show (3 * v + a) / 3 ∈ M.vertices by rwa [show (3 * v + a) / 3 = v by omega])
      (show (3 * w + b) / 3 ∈ M.vertices by rwa [show (3 * w + b) / 3 = w by omega]) h
    omega
  have hprism : (prism M).map r = Λ₁.union Λ₂ := by
    obtain ⟨heq, hU⟩ := prism_eq_union M
    set S := stage M 0 ∅
    have hS1 : Set.InjOn (· + 1) S.vertices := fun a _ b _ h => by simpa using h
    have hinj : Set.InjOn r (S.vertices ∪ (S.map (· + 1)).vertices) := by
      refine hr.mono (Set.union_subset (fun p hp => (mem_vertices_stage hp).1) fun p hp => ?_)
      rw [vertices_map hS1] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨h1, h2⟩ := mem_vertices_stage hq
      show (q + 1) / 3 ∈ M.vertices
      rwa [show (q + 1) / 3 = q / 3 by omega]
    have hup : (S.map (· + 1)).map r = S.map fun p => r (p + 1) :=
      map_map hS1 ((vertices_map hS1) ▸ hinj.mono Set.subset_union_right)
    simp only [Λ₁, Λ₂, stage_empty M i, r₁, r₂]
    rw [heq, map_union hinj, hup]
    interval_cases i
    · rfl
    · have hUS : Sub (S.map (· + 1)) (prism M) := hU
      have hSs : Sub S (prism M) := sub_restrict _ _ _
      show (S.map r).union _ = (S.map fun p => r (p + 1)).union (S.map r)
      rw [← hup, ← map_union hinj, ← map_union (Set.union_comm _ _ ▸ hinj),
        union_comm (fun s h1 h2 => (hSs.label_eq s h1).symm.trans (hUS.label_eq s h2))
          fun s h1 h2 => (hSs.orient_eq s h1).symm.trans (hUS.orient_eq s h2)]
  have hstage₁ : Set.InjOn r₁ (stage M i ∅).vertices := hr₁.mono fun p hp => mem_vertices_stage hp
  have hstage₂ : Set.InjOn r₂ (stage M i ∅).vertices := hr₂.mono fun p hp => mem_vertices_stage hp
  have hΛvert : ∀ {ρ : ℕ → ℕ}, Set.InjOn ρ (stage M i ∅).vertices →
    ∀ p ∈ ((stage M i ∅).map ρ).vertices,
      ∃ v ∈ M.vertices, p = ρ (3 * v + i) ∨ p = ρ (3 * v + (1 - i)) := fun {ρ} hρ p hp => by
    rw [vertices_map hρ] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨h1, h2⟩ := mem_vertices_stage hq
    refine ⟨q / 3, h1, ?_⟩
    rcases (show q = 3 * (q / 3) + i ∨ q = 3 * (q / 3) + (1 - i) by omega) with h | h
    · exact Or.inl (congrArg ρ h)
    · exact Or.inr (congrArg ρ h)
  have hm₁ : MeetAlong P Λ₁ M.faces o := meetAlong_layer hi ho hlab hr₁
    (fun v hv => (hroot v hv).1) fun v hv => (hroot v hv).2.1 ▸ hmid v hv
  -- the first layer carries the labels on its far level
  have hlab₁ : ∀ t ∈ M.faces, Λ₁.label (t.image q₁) = M.label t := fun t ht => by
    have hproj : (t.image fun v => 3 * v + (1 - i)).image (· / 3) = t := by
      rw [image_image]
      refine (image_congr fun v _ => ?_).trans image_id
      show (3 * v + (1 - i)) / 3 = v
      omega
    have hface : (t.image fun v => 3 * v + (1 - i)) ∈ (stage M i ∅).faces :=
      mem_faces_stage.2 ⟨⟨hproj.symm ▸ ht, fun a ha b hb hlt => by
        obtain ⟨v, -, rfl⟩ := mem_image.1 ha
        obtain ⟨w, -, rfl⟩ := mem_image.1 hb
        omega⟩, fun a ha => by
        obtain ⟨v, -, rfl⟩ := mem_image.1 ha
        exact ⟨by omega, fun _ => notMem_empty _⟩⟩
    have himg : t.image q₁ = (t.image fun v => 3 * v + (1 - i)).image r₁ := by
      rw [image_image]
      exact image_congr fun v hv => (hroot v (mem_vertices_of_mem ht hv)).2.1.symm
    rw [himg, label_map_image hstage₁ (subset_vertexFinset hface), label_stage hface, hproj]
  have hq₁ : Set.InjOn q₁ M.vertices := fun v hv w hw h =>
    (hreq v hv w hw 1 (by omega) 1 (by omega) h).1
  have hm₁₂ : MeetAlong (P.union Λ₁) Λ₂ M.faces q₁ := by
    refine (meetAlong_layer hi hq₁ hlab₁ hr₂ (fun v hv => (hroot v hv).2.2.1) fun v hv hmem =>
      ?_).union_left_of_disjoint ?_ hm₁.label_eq hm₁.orient_eq
    · obtain ⟨w, hw, h | h⟩ := hΛvert hstage₁ _ hmem
      · rw [(hroot v hv).2.2.2, (hroot w hw).1, ← hro w hw] at h
        have := hreq v hv w hw _ (by omega) _ (by omega) h
        omega
      · rw [(hroot v hv).2.2.2, (hroot w hw).2.1] at h
        have := hreq v hv w hw _ (by omega) _ (by omega) h
        omega
    · refine Set.disjoint_left.2 fun p hp hp₂ => ?_
      obtain ⟨v, hv, rfl | rfl⟩ := hΛvert hstage₂ p hp₂
      · exact hmid v hv (by rw [(hroot v hv).2.2.1] at hp; exact hp)
      · exact hfar v hv (by rw [(hroot v hv).2.2.2] at hp; exact hp)
  obtain ⟨φ₁, hφ₁, hφ₁o, hφ₁id, hex₁⟩ := exists_iso_absorb_layer hi ho hlab hcone hr₁
    (fun v hv => (hroot v hv).1) fun v hv => (hroot v hv).2.1 ▸ hmid v hv
  have hoP : ∀ v ∈ M.vertices, o v ∈ P.vertices := fun v hv => by
    show (P.label {o v}).isSome
    rw [← image_singleton, hlab {v} hv]
    exact hv
  have hφ₁q : ∀ v ∈ M.vertices, φ₁ (o v) = q₁ v := fun v hv =>
    (hφ₁o v hv).trans (hroot v hv).2.1
  set P₁ := P.map φ₁
  obtain ⟨e₁, he₁⟩ := hex₁
  have hlabP₁ : ∀ t ∈ M.faces, P₁.label (t.image q₁) = M.label t := fun t ht => by
    rw [show t.image q₁ = (t.image o).image φ₁ by
      rw [image_image]
      exact image_congr fun v hv => (hφ₁q v (mem_vertices_of_mem ht hv)).symm,
      label_map_image hφ₁ (subset_vertexFinset (by rw [mem_faces, hlab t ht]; exact ht)), hlab t ht]
  have hcone₁ : ∀ v ∈ M.vertices, EquivalentRel (M.link v).faces (P₁.link (q₁ v), q₁)
      (M.endCone v (sideSign i), (· + 1)) := fun v hv => by
    have h := (hcone v hv).map (f := φ₁) (hφ₁.mono vertices_link_subset)
    rw [← link_map hφ₁ (hoP v hv), hφ₁q v hv] at h
    obtain ⟨a, ha⟩ := h
    exact ⟨a, ha.congr (fun s hs w hw => hφ₁q w
      (vertices_link_subset (mem_vertices_of_mem hs hw))) fun _ _ _ _ => rfl⟩
  have hfar₁ : ∀ v ∈ M.vertices, r₂ (3 * v + (1 - i)) ∉ P₁.vertices := fun v hv hmem => by
    rw [(hroot v hv).2.2.2, vertices_map hφ₁] at hmem
    obtain ⟨p, hp, hpe⟩ := hmem
    by_cases hpo : p ∈ o '' M.vertices
    · obtain ⟨w, hw, rfl⟩ := hpo
      rw [hφ₁q w hw] at hpe
      have := hreq w hw v hv 1 (by omega) _ (by omega) hpe
      omega
    · rw [hφ₁id p hp hpo] at hpe
      exact hfar v hv (hpe ▸ hp)
  have hm₂ : MeetAlong P₁ Λ₂ M.faces q₁ :=
    meetAlong_layer hi hq₁ hlabP₁ hr₂ (fun v hv => (hroot v hv).2.2.1) hfar₁
  obtain ⟨φ₂, hφ₂, hφ₂o, hφ₂id, e₂, he₂⟩ :=
    exists_iso_absorb_layer hi hq₁ hlabP₁ hcone₁ hr₂ (fun v hv => (hroot v hv).2.2.1) hfar₁
  have hoq : ∀ v ∈ M.vertices, ∀ w ∈ M.vertices, q₁ v ≠ o w := fun v hv w hw h =>
    hmid v hv (show q₁ v ∈ P.vertices from h ▸ hoP w hw)
  have hfix₁ : e₁.Fixes M.faces q₁ q₁ := he₁.marking fun t ht => by
    refine ⟨⟨?_, fun w hw h => ?_⟩, hq₁.mono (coe_subset_vertices ht)⟩
    · rw [faces_union]
      right
      rw [mem_faces, hlab₁ t ht]
      exact ht
    · obtain ⟨v, hv, hve⟩ := mem_image.1 h
      exact hoq v (mem_vertices_of_mem ht hv) w hw hve
  have hfix₂ : (Iso.refl Λ₂).Fixes M.faces q₁ q₁ :=
    Iso.fixes_refl _ _ _ fun t ht w h0 h1 => by
      refine markPoint_mem_points ?_ (hq₁.mono (coe_subset_vertices ht)) h0 h1
      have hproj : (t.image fun v => 3 * v + i).image (· / 3) = t := by
        rw [image_image]
        refine (image_congr fun v _ => ?_).trans image_id
        show (3 * v + i) / 3 = v
        omega
      refine (mem_faces_map hstage₂).2 ⟨t.image fun v => 3 * v + i, mem_faces_stage.2
        ⟨⟨hproj.symm ▸ ht, fun a ha b hb hlt => by
          obtain ⟨v, -, rfl⟩ := mem_image.1 ha
          obtain ⟨w, -, rfl⟩ := mem_image.1 hb
          omega⟩, fun a ha => by
          obtain ⟨v, -, rfl⟩ := mem_image.1 ha
          exact ⟨by omega, fun _ => notMem_empty _⟩⟩, ?_⟩
      rw [image_image]
      exact image_congr fun v hv => (hroot v (mem_vertices_of_mem ht hv)).2.2.1
  obtain ⟨u, hu⟩ := exists_fixes_union hm₁₂ hm₂ e₁ (Iso.refl Λ₂) hfix₁ hfix₂
  have hmp : P₁.map φ₂ = P.map (φ₂ ∘ φ₁) := map_map hφ₁ (vertices_map hφ₁ ▸ hφ₂)
  have hmeet : MeetAlong P ((prism M).map r) M.faces o := by
    rw [hprism]
    refine hm₁.union_right_of_disjoint (Set.disjoint_left.2 fun p hp hp₂ => ?_)
    obtain ⟨v, hv, rfl | rfl⟩ := hΛvert hstage₂ p hp₂
    · exact hmid v hv (by rw [(hroot v hv).2.2.1] at hp; exact hp)
    · exact hfar v hv (by rw [(hroot v hv).2.2.2] at hp; exact hp)
  refine ⟨φ₂ ∘ φ₁, hφ₂.comp hφ₁ (vertices_map hφ₁ ▸ Set.mapsTo_image _ _), fun v hv => ?_,
    fun p hp hpo => ?_, hmeet, ?_⟩
  · show φ₂ (φ₁ (o v)) = _
    rw [hφ₁q v hv, hφ₂o v hv, (hroot v hv).2.2.2]
  · show φ₂ (φ₁ p) = p
    rw [hφ₁id p hp hpo]
    refine hφ₂id p (by rw [vertices_map hφ₁]; exact ⟨p, hp, hφ₁id p hp hpo⟩) ?_
    rintro ⟨v, hv, rfl⟩
    exact hmid v hv hp
  rw [hprism, ← union_assoc, ← hmp]
  refine ⟨u.trans e₂, Iso.Fixes.trans (e' := e₂) (f' := id) ?_ ?_⟩
  · intro s hs
    obtain ⟨hsf, hav⟩ := hs
    rcases (faces_union _ _).subset hsf with h | h
    · exact hu {s} id id (Or.inl fun t ht => by
        rw [Set.mem_singleton_iff] at ht
        subst ht
        exact he₁ t ⟨h, fun w hw => (hav w hw).1⟩) s rfl
    · exact hu {s} id id (Or.inr (Iso.fixes_refl _ _ _ fun t ht w h0 h1 => by
        rw [Set.mem_singleton_iff] at ht
        subst ht
        exact markPoint_mem_points (by rwa [image_id]) (Set.injOn_id _) h0 h1)) s rfl
  · intro s hs w h0 h1
    obtain ⟨hsf, hav⟩ := hs
    refine he₂ s ⟨?_, fun v hv => (hav v hv).2⟩ w h0 h1
    have hux : u.Fixes {s} id id := by
      rcases (faces_union _ _).subset hsf with h | h
      · refine hu {s} id id (Or.inl fun t ht => ?_)
        rw [Set.mem_singleton_iff] at ht
        subst ht
        exact he₁ t ⟨h, fun w hw => (hav w hw).1⟩
      · refine hu {s} id id (Or.inr (Iso.fixes_refl _ _ _ fun t ht w' h0' h1' => ?_))
        rw [Set.mem_singleton_iff] at ht
        subst ht
        exact markPoint_mem_points (by rwa [image_id]) (Set.injOn_id _) h0' h1'
    have hd := (hux.symm.image_data (show s ∈ ({s} : Set _) from rfl) (nonempty_of_mem_faces hsf)
      Function.injective_id.injOn).1
    rwa [image_id] at hd

end StratifiedComplex

namespace Prebordism

variable {M N P : DefectObj D}

/-- The end at the level `2 * i` of a renamed cylinder. -/
theorem image_level_mem_faces {j : ℕ} (hj : j ≤ 1) {r : ℕ → ℕ}
    (hr : Set.InjOn r {p | p / 3 ∈ M.complex.vertices}) {t : Finset ℕ}
    (ht : t ∈ M.complex.faces) :
    t.image (fun v => r (3 * v + 2 * j)) ∈ ((prism M.complex).map r).faces := by
  refine (mem_faces_map (hr.mono fun p hp => mem_vertices_prism.1 hp)).2
    ⟨t.image fun v => 3 * v + 2 * j, ?_, image_image⟩
  interval_cases j
  · exact image_in_mem_faces (hasEnds_cylinder M) ht
  · exact image_out_mem_faces (hasEnds_cylinder M) ht

/-- Two cylinders glued one after the other along a marked end are absorbed. -/
theorem exists_iso_absorb_two {i : ℕ} (hi : i ≤ 1) {K : StratifiedComplex D.Label 0}
    {o r₁ r₂ : ℕ → ℕ} (ho : Set.InjOn o M.complex.vertices)
    (hlab : ∀ t ∈ M.complex.faces, K.label (t.image o) = M.complex.label t)
    (hcone : ∀ v ∈ M.complex.vertices, EquivalentRel (M.complex.link v).faces (K.link (o v), o)
      (M.complex.endCone v (sideSign i), (· + 1)))
    (hr₁ : Set.InjOn r₁ {p | p / 3 ∈ M.complex.vertices})
    (hr₁o : ∀ v ∈ M.complex.vertices, r₁ (3 * v + 2 * i) = o v)
    (hmid : ∀ v ∈ M.complex.vertices, r₁ (3 * v + 1) ∉ K.vertices)
    (hfar : ∀ v ∈ M.complex.vertices, r₁ (3 * v + 2 * (1 - i)) ∉ K.vertices)
    (hr₂ : Set.InjOn r₂ {p | p / 3 ∈ M.complex.vertices})
    (hr₂o : ∀ v ∈ M.complex.vertices, r₂ (3 * v + 2 * i) = r₁ (3 * v + 2 * (1 - i)))
    (hnew : ∀ v ∈ M.complex.vertices, ∀ a, a = 1 ∨ a = 2 * (1 - i) →
      r₂ (3 * v + a) ∉ K.vertices ∧
        ∀ w ∈ M.complex.vertices, r₂ (3 * v + a) ≠ r₁ (3 * w + 2 * (1 - i)))
    (hmeet : MeetAlong (K.union ((prism M.complex).map r₁)) ((prism M.complex).map r₂)
      M.complex.faces fun v => r₁ (3 * v + 2 * (1 - i))) :
    ∃ ψ : ℕ → ℕ, Set.InjOn ψ K.vertices ∧
      (∀ v ∈ M.complex.vertices, ψ (o v) = r₂ (3 * v + 2 * (1 - i))) ∧
      (∀ p ∈ K.vertices, p ∉ o '' M.complex.vertices → ψ p = p) ∧
      ∃ e : Iso ((K.union ((prism M.complex).map r₁)).union ((prism M.complex).map r₂)) (K.map ψ),
        e.Fixes {s | s ∈ ((K.union ((prism M.complex).map r₁)).union
            ((prism M.complex).map r₂)).faces ∧ ∀ w ∈ M.complex.vertices,
          o w ∉ s ∧ r₁ (3 * w + 1) ∉ s ∧ r₁ (3 * w + 2 * (1 - i)) ∉ s ∧ r₂ (3 * w + 1) ∉ s}
          id id := by
  classical
  obtain ⟨φ₁, hφ₁, hφ₁o, hφ₁id, -, hex₁⟩ :=
    exists_iso_absorb_prism hi ho hlab hcone hr₁ hr₁o hmid hfar
  set o' : ℕ → ℕ := fun v => r₁ (3 * v + 2 * (1 - i))
  have hoK : ∀ v ∈ M.complex.vertices, o v ∈ K.vertices := fun v hv => by
    show (K.label {o v}).isSome
    rw [← image_singleton, hlab {v} hv]
    exact hv
  have ho' : Set.InjOn o' M.complex.vertices := fun a ha b hb h => by
    have := hr₁ (show (3 * a + 2 * (1 - i)) / 3 ∈ M.complex.vertices by
        rwa [show (3 * a + 2 * (1 - i)) / 3 = a by omega])
      (show (3 * b + 2 * (1 - i)) / 3 ∈ M.complex.vertices by
        rwa [show (3 * b + 2 * (1 - i)) / 3 = b by omega]) h
    omega
  set K₁ := K.map φ₁
  have hlab₁ : ∀ t ∈ M.complex.faces, K₁.label (t.image o') = M.complex.label t := fun t ht => by
    rw [show t.image o' = (t.image o).image φ₁ by
      rw [image_image]
      exact image_congr fun v hv => (hφ₁o v (mem_vertices_of_mem ht hv)).symm,
      label_map_image hφ₁ (subset_vertexFinset (by rw [mem_faces, hlab t ht]; exact ht)),
      hlab t ht]
  have hcone₁ : ∀ v ∈ M.complex.vertices, EquivalentRel (M.complex.link v).faces
      (K₁.link (o' v), o') (M.complex.endCone v (sideSign i), (· + 1)) := fun v hv => by
    have h := (hcone v hv).map (f := φ₁) (hφ₁.mono vertices_link_subset)
    rw [← link_map hφ₁ (hoK v hv), hφ₁o v hv] at h
    obtain ⟨a, ha⟩ := h
    exact ⟨a, ha.congr (fun s hs w hw => hφ₁o w
      (vertices_link_subset (mem_vertices_of_mem hs hw))) fun _ _ _ _ => rfl⟩
  obtain ⟨e₁, he₁⟩ := hex₁
  have hK₁ : ∀ p ∈ K₁.vertices, p ∈ K.vertices ∨ ∃ w ∈ M.complex.vertices, p = o' w :=
    fun p hp => by
    rw [vertices_map hφ₁] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    by_cases hqo : q ∈ o '' M.complex.vertices
    · obtain ⟨w, hw, rfl⟩ := hqo
      exact Or.inr ⟨w, hw, hφ₁o w hw⟩
    · exact Or.inl (by rwa [hφ₁id q hq hqo])
  have hnew₁ : ∀ v ∈ M.complex.vertices, ∀ a, a = 1 ∨ a = 2 * (1 - i) →
      r₂ (3 * v + a) ∉ K₁.vertices := fun v hv a ha hmem =>
    (hK₁ _ hmem).elim (hnew v hv a ha).1 fun ⟨w, hw, h⟩ => (hnew v hv a ha).2 w hw h
  obtain ⟨φ₂, hφ₂, hφ₂o, hφ₂id, hm₂, e₂, he₂⟩ := exists_iso_absorb_prism hi ho' hlab₁ hcone₁ hr₂
    hr₂o (fun v hv => hnew₁ v hv _ (Or.inl rfl)) fun v hv => hnew₁ v hv _ (Or.inr rfl)
  have hmark : e₁.Fixes M.complex.faces o' o' := he₁.marking fun t ht => by
    refine ⟨⟨?_, fun w hw => ⟨fun h => ?_, fun h => ?_⟩⟩, ho'.mono (coe_subset_vertices ht)⟩
    · rw [faces_union]
      exact Or.inr (image_level_mem_faces (by omega) hr₁ ht)
    · obtain ⟨v, hv, hve⟩ := mem_image.1 h
      refine hfar v (mem_vertices_of_mem ht hv) ?_
      rw [show r₁ (3 * v + 2 * (1 - i)) = o w from hve]
      exact hoK w hw
    · obtain ⟨v, hv, hve⟩ := mem_image.1 h
      have := hr₁ (show (3 * v + 2 * (1 - i)) / 3 ∈ M.complex.vertices by
          rw [show (3 * v + 2 * (1 - i)) / 3 = v by omega]
          exact mem_vertices_of_mem ht hv)
        (show (3 * w + 1) / 3 ∈ M.complex.vertices by rwa [show (3 * w + 1) / 3 = w by omega]) hve
      omega
  have hrefl : (Iso.refl ((prism M.complex).map r₂)).Fixes M.complex.faces o' o' :=
    Iso.fixes_refl _ _ _ fun t ht w h0 h1 => by
      refine markPoint_mem_points ?_ (ho'.mono (coe_subset_vertices ht)) h0 h1
      rw [show t.image o' = t.image (fun v => r₂ (3 * v + 2 * i)) from
        image_congr fun v hv => (hr₂o v (mem_vertices_of_mem ht hv)).symm]
      exact image_level_mem_faces hi hr₂ ht
  obtain ⟨u, hu⟩ := exists_fixes_union hmeet hm₂ e₁ (Iso.refl _) hmark hrefl
  have hψ : Set.InjOn (φ₂ ∘ φ₁) K.vertices := hφ₂.comp hφ₁ (vertices_map hφ₁ ▸ Set.mapsTo_image _ _)
  refine ⟨φ₂ ∘ φ₁, hψ, fun v hv => ?_, fun p hp hpo => ?_, ?_⟩
  · show φ₂ (φ₁ (o v)) = _
    rw [hφ₁o v hv]
    exact hφ₂o v hv
  · show φ₂ (φ₁ p) = p
    rw [hφ₁id p hp hpo]
    refine hφ₂id p (by rw [vertices_map hφ₁]; exact ⟨p, hp, hφ₁id p hp hpo⟩) ?_
    rintro ⟨w, hw, rfl⟩
    exact hfar w hw hp
  rw [← map_map hφ₁ (vertices_map hφ₁ ▸ hφ₂)]
  refine ⟨u.trans e₂, fun s hs => ?_⟩
  obtain ⟨hsf, hav⟩ := hs
  have hu' : u.Fixes {s} id id := by
    rcases (faces_union _ _).subset hsf with h | h
    · refine hu {s} id id (Or.inl fun t ht => ?_)
      rw [Set.mem_singleton_iff] at ht
      subst ht
      exact he₁ t ⟨h, fun w hw => ⟨(hav w hw).1, (hav w hw).2.1⟩⟩
    · refine hu {s} id id (Or.inr (Iso.fixes_refl _ _ _ fun t ht w h0 h1 => ?_))
      rw [Set.mem_singleton_iff] at ht
      subst ht
      exact markPoint_mem_points (by rwa [image_id]) (Set.injOn_id _) h0 h1
  refine Iso.Fixes.trans (e' := e₂) (f' := id) hu' (fun t ht => ?_) s rfl
  rw [Set.mem_singleton_iff] at ht
  subst ht
  refine he₂ t ⟨?_, fun w hw => ⟨(hav w hw).2.2.1, (hav w hw).2.2.2⟩⟩
  have hd := (hu'.symm.image_data (show t ∈ ({t} : Set _) from rfl) (nonempty_of_mem_faces hsf)
    Function.injective_id.injOn).1
  rwa [image_id] at hd

/-- An isomorphism onto a renamed complex fixing both ends, which sends them where the renaming
does, gives an isomorphism relative to the ends. -/
theorem isoRelEnds_of_fixes {W X : Prebordism M N} (hW : W.HasEnds) (hX : X.HasEnds)
    {f ψ : ℕ → ℕ} (hf : Set.InjOn f W.complex.vertices)
    (hψ : Set.InjOn ψ (W.complex.map f).vertices)
    (hin : ∀ v ∈ M.complex.vertices, ψ (f (W.inMap v)) = X.inMap v)
    (hout : ∀ v ∈ N.complex.vertices, ψ (f (W.outMap v)) = X.outMap v) {S : Set (Finset ℕ)}
    {e : Iso X.complex ((W.complex.map f).map ψ)} (he : e.Fixes S id id)
    (hi : ∀ t ∈ M.complex.faces, t.image X.inMap ∈ S)
    (ho : ∀ t ∈ N.complex.faces, t.image X.outMap ∈ S) : X.IsoRelEnds W := by
  rw [vertices_map hf] at hψ
  refine IsoRelEnds.trans (W' := mk ((W.complex.map f).map ψ) X.inMap X.outMap) ⟨e, ?_, ?_⟩
    (isoRelEnds_of_map (W' := mk ((W.complex.map f).map ψ) X.inMap X.outMap) hW (r := ψ ∘ f)
      (hψ.comp hf (Set.mapsTo_image _ _)) (map_map hf hψ)
      (fun v hv => (hin v hv).symm) fun v hv => (hout v hv).symm).symm
  · exact he.marking fun t ht => ⟨hi t ht, hX.injOn_in.mono (coe_subset_vertices ht)⟩
  · exact he.marking fun t ht => ⟨ho t ht, hX.injOn_out.mono (coe_subset_vertices ht)⟩

/-- A cylinder glued to the outgoing end is absorbed. -/
theorem isoRelEnds_comp_cylinder {W : Prebordism M N} (hW : W.HasEnds)
    (hcone : ∀ v ∈ N.complex.vertices, EquivalentRel (N.complex.link v).faces
      (W.complex.link (W.outMap v), W.outMap) (N.complex.endCone v 1, (· + 1))) :
    (W.comp (cylinder N)).IsoRelEnds W := by
  have hc := hasEnds_cylinder N
  set r₁ := collarMap W (cylinder N)
  have hlow : ∀ v, r₁ (3 * v) = 3 * W.outMap v := fun v =>
    (collarMap_low W _ (by omega)).trans (by rw [show 3 * v / 3 = v by omega])
  have hmid : ∀ v, r₁ (3 * v + 1) = 3 * v + 1 := fun v => collarMap_mid W _ (by omega)
  have hhigh : ∀ v, r₁ (3 * v + 2) = 3 * (3 * v) + 2 := fun v =>
    (collarMap_high W _ (by omega)).trans (by rw [show (3 * v + 2) / 3 = v by omega]; rfl)
  have hmod : ∀ p ∈ (W.complex.map (3 * ·)).vertices, p % 3 = 0 := fun p hp =>
    mod_of_mem_map_three hp
  have hm := meet_right hW hc
  obtain ⟨ψ, hψ, hψo, hψid, e, he⟩ := exists_iso_absorb_two (i := 0) (r₁ := r₁)
    (r₂ := fun p => 3 * p + 2) (K := W.complex.map (3 * ·))
    (o := fun v => 3 * W.outMap v) (Nat.zero_le _)
    ((injOn_three Set.univ).comp hW.injOn_out (Set.mapsTo_univ _ _))
    (fun t ht => by
      rw [show t.image (fun v => 3 * W.outMap v) = (t.image W.outMap).image (3 * ·) from
          image_image.symm,
        label_map_image (injOn_three _) (subset_vertexFinset (image_out_mem_faces hW ht))]
      exact hW.label_out t ht)
    (fun v hv => by
      have h := (hcone v hv).map (f := (3 * ·)) (injOn_three _)
      rwa [← link_map (injOn_three _) (outMap_mem_vertices hW hv)] at h)
    ((injOn_collarMap hW hc).mono fun p hp => mem_vertices_prism.2 hp)
    (fun v _ => hlow v) (fun v _ h => by have := hmod _ h; rw [hmid] at this; omega)
    (fun v _ h => by
      have := hmod _ h
      rw [show 3 * v + 2 * (1 - 0) = 3 * v + 2 from rfl, hhigh] at this
      omega)
    (injOn_three_add_two _) (fun v _ => (hhigh v).symm)
    (fun v _ a ha => ⟨fun h => by have := hmod _ h; omega, fun w _ h => by
      rw [show 3 * w + 2 * (1 - 0) = 3 * w + 2 from rfl, hhigh] at h
      omega⟩)
    ⟨fun s h1 h2 => by
      obtain ⟨t, ht, hts, hinj⟩ := hm.exists_image s h1 h2
      exact ⟨t, ht, (image_congr fun v _ => hhigh v).trans hts,
        fun a ha b hb h => hinj ha hb ((hhigh a).symm.trans (h.trans (hhigh b)))⟩,
      hm.label_eq, hm.orient_eq⟩
  have hX := hW.comp hc
  refine isoRelEnds_of_fixes hW hX (injOn_three _) hψ (fun v hv => ?_) hψo he
    (fun t ht => ⟨image_in_mem_faces hX ht, fun w hw => ?_⟩)
    fun t ht => ⟨image_out_mem_faces hX ht, fun w hw => ?_⟩
  · refine hψid _ ((vertices_map (injOn_three _)).ge ⟨_, inMap_mem_vertices hW hv, rfl⟩) ?_
    rintro ⟨w, hw, hwe⟩
    exact Set.disjoint_left.1 hW.disjoint_ends ⟨v, hv, rfl⟩
      ⟨w, hw, Nat.eq_of_mul_eq_mul_left (by omega) hwe⟩
  all_goals
    simp only [Nat.sub_zero, Nat.mul_one, hmid, hhigh, mem_image, not_exists, not_and]
    refine ⟨fun v hv h => ?_, fun v hv h => ?_, fun v hv h => ?_, fun v hv h => ?_⟩ <;>
      simp only [Prebordism.comp, Prebordism.inMap_mk, Prebordism.outMap_mk, cylinder] at h
  · exact Set.disjoint_left.1 hW.disjoint_ends ⟨v, mem_vertices_of_mem ht hv, rfl⟩
      ⟨w, hw, by omega⟩
  all_goals omega

/-- A cylinder glued to the incoming end is absorbed. -/
theorem isoRelEnds_cylinder_comp {W : Prebordism M N} (hW : W.HasEnds)
    (hcone : ∀ v ∈ M.complex.vertices, EquivalentRel (M.complex.link v).faces
      (W.complex.link (W.inMap v), W.inMap) (M.complex.endCone v (-1), (· + 1))) :
    ((cylinder M).comp W).IsoRelEnds W := by
  have hc := hasEnds_cylinder M
  set r₁ := collarMap (cylinder M) W
  have hlow : ∀ v, r₁ (3 * v) = 3 * (3 * v + 2) := fun v =>
    (collarMap_low _ W (by omega)).trans (by rw [show 3 * v / 3 = v by omega]; rfl)
  have hmid : ∀ v, r₁ (3 * v + 1) = 3 * v + 1 := fun v => collarMap_mid _ W (by omega)
  have hhigh : ∀ v, r₁ (3 * v + 2) = 3 * W.inMap v + 2 := fun v =>
    (collarMap_high _ W (by omega)).trans (by rw [show (3 * v + 2) / 3 = v by omega])
  have hmod : ∀ p ∈ (W.complex.map (3 * · + 2)).vertices, p % 3 = 2 := fun p hp =>
    mod_of_mem_map_three_add_two hp
  have hm : MeetAlong ((W.complex.map (3 * · + 2)).union ((prism M.complex).map r₁))
      ((prism M.complex).map (3 * ·)) M.complex.faces fun v => 3 * (3 * v + 2) :=
    (meet_left hc hW).symm.union_left_of_disjoint (disjoint_map_three _ _).symm
      (meet_right' hc hW).symm.label_eq (meet_right' hc hW).symm.orient_eq
  obtain ⟨ψ, hψ, hψo, hψid, hex⟩ := exists_iso_absorb_two (i := 1) (r₁ := r₁)
    (r₂ := fun p => 3 * p) (K := W.complex.map (3 * · + 2))
    (o := fun v => 3 * W.inMap v + 2) le_rfl
    ((injOn_three_add_two Set.univ).comp hW.injOn_in (Set.mapsTo_univ _ _))
    (fun t ht => by
      rw [show t.image (fun v => 3 * W.inMap v + 2) = (t.image W.inMap).image (3 * · + 2) by
          rw [image_image]; rfl,
        label_map_image (injOn_three_add_two _) (subset_vertexFinset (image_in_mem_faces hW ht))]
      exact hW.label_in t ht)
    (fun v hv => by
      have h := (hcone v hv).map (f := (3 * · + 2)) (injOn_three_add_two _)
      rwa [← link_map (injOn_three_add_two _) (inMap_mem_vertices hW hv)] at h)
    ((injOn_collarMap hc hW).mono fun p hp => mem_vertices_prism.2 hp)
    (fun v _ => hhigh v) (fun v _ h => by have := hmod _ h; rw [hmid] at this; omega)
    (fun v _ h => by
      have := hmod _ h
      rw [show 3 * v + 2 * (1 - 1) = 3 * v from rfl, hlow] at this
      omega)
    (injOn_three _) (fun v _ => (hlow v).symm)
    (fun v _ a ha => ⟨fun h => by have := hmod _ h; omega, fun w _ h => by
      rw [show 3 * w + 2 * (1 - 1) = 3 * w from rfl, hlow] at h
      omega⟩)
    ⟨fun s h1 h2 => by
      obtain ⟨t, ht, hts, hinj⟩ := hm.exists_image s h1 h2
      exact ⟨t, ht, (image_congr fun v _ => hlow v).trans hts,
        fun a ha b hb h => hinj ha hb ((hlow a).symm.trans (h.trans (hlow b)))⟩,
      hm.label_eq, hm.orient_eq⟩
  have hX := hc.comp hW
  obtain ⟨e, he⟩ : ∃ e : Iso ((cylinder M).comp W).complex ((W.complex.map (3 * · + 2)).map ψ),
      e.Fixes {s | s ∈ ((cylinder M).comp W).complex.faces ∧ ∀ w ∈ M.complex.vertices,
        3 * W.inMap w + 2 ∉ s ∧ r₁ (3 * w + 1) ∉ s ∧ r₁ (3 * w + 2 * (1 - 1)) ∉ s ∧
          3 * (3 * w + 1) ∉ s} id id := by
    have heq : ((cylinder M).comp W).complex = ((W.complex.map (3 * · + 2)).union
        ((prism M.complex).map r₁)).union ((prism M.complex).map (3 * ·)) := by
      rw [comp_complex, StratifiedComplex.union_assoc,
        StratifiedComplex.union_comm (meet_right' hc hW).label_eq (meet_right' hc hW).orient_eq]
      exact StratifiedComplex.union_comm hm.symm.label_eq hm.symm.orient_eq
    rw [heq]
    exact hex
  refine isoRelEnds_of_fixes hW hX (injOn_three_add_two _) hψ hψo (fun v hv => ?_) he
    (fun t ht => ⟨image_in_mem_faces hX ht, fun w hw => ?_⟩)
    fun t ht => ⟨image_out_mem_faces hX ht, fun w hw => ?_⟩
  · refine hψid _ ((vertices_map (injOn_three_add_two _)).ge ⟨_, outMap_mem_vertices hW hv, rfl⟩) ?_
    rintro ⟨w, hw, hwe⟩
    exact Set.disjoint_left.1 hW.disjoint_ends ⟨w, hw, by simp only at hwe; omega⟩ ⟨v, hv, rfl⟩
  all_goals
    simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero, hmid, hlow, mem_image, not_exists,
      not_and]
    refine ⟨fun v hv h => ?_, fun v hv h => ?_, fun v hv h => ?_, fun v hv h => ?_⟩ <;>
      simp only [Prebordism.comp, Prebordism.inMap_mk, Prebordism.outMap_mk, cylinder] at h
  all_goals try omega
  exact Set.disjoint_left.1 hW.disjoint_ends ⟨w, hw, by omega⟩
    ⟨v, mem_vertices_of_mem ht hv, rfl⟩

end Prebordism

namespace DefectBordism

variable {M N : DefectObj D}

/-- Collaring a decorated bordism changes nothing relative to the ends. -/
theorem isoRelEnds_collared (W : DefectBordism M N) :
    W.toPrebordism.collared.IsoRelEnds W.toPrebordism := by
  have hW : W.toPrebordism.HasEnds :=
    ⟨W.injOn_in, W.injOn_out, W.label_in, W.label_out, W.disjoint_ends⟩
  have hM := hasEnds_cylinder M
  have hN := hasEnds_cylinder N
  exact (IsoRelEnds.comp (hM.comp hW) hW hN hN (isoRelEnds_cylinder_comp hW W.cone_in)
    (.refl hN)).trans (isoRelEnds_comp_cylinder hW W.cone_out)

/-- Equivalence of decorated bordisms is isomorphism relative to the ends. -/
theorem equivalent_iff_isoRelEnds {W W' : DefectBordism M N} :
    W.Equivalent W' ↔ W.toPrebordism.IsoRelEnds W'.toPrebordism :=
  ⟨fun h => (isoRelEnds_collared W).symm.trans (h.trans (isoRelEnds_collared W')),
    fun h => (isoRelEnds_collared W).trans (h.trans (isoRelEnds_collared W').symm)⟩

end DefectBordism

end DefectTQFT

end
