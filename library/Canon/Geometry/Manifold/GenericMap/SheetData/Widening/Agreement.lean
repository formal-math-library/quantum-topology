import Canon.Geometry.Manifold.GenericMap.SheetData

namespace GenericMap

open Set

/-- A two-point set that holds `p` is `{p, a}` for a point `a ≠ p`.
Catalogue: qt-def-cusp-sheet-data. -/
theorem exists_eq_pair_of_ncard_eq_two {X : Type} {T : Set X} {p : X} (hT : T.ncard = 2)
    (hp : p ∈ T) : ∃ a, a ≠ p ∧ T = {p, a} := by
  obtain ⟨x, y, hxy, rfl⟩ := Set.ncard_eq_two.mp hT
  rcases (by simpa using hp : p = x ∨ p = y) with rfl | rfl
  · exact ⟨y, hxy.symm, rfl⟩
  · exact ⟨x, hxy, Set.pair_comm _ _⟩

/-- For distinct `p, a, b`, the symmetric difference of `{p, a}` and `{p, b}` is `{a, b}`.
Catalogue: qt-def-cusp-sheet-data. -/
theorem symmDiff_pair_pair {X : Type} {p a b : X} (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b) :
    symmDiff ({p, a} : Set X) {p, b} = {a, b} := by
  ext x
  simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨h1 | h1, h2⟩ | ⟨h1 | h1, h2⟩)
    · exact absurd (Or.inl h1) h2
    · exact Or.inl h1
    · exact absurd (Or.inl h1) h2
    · exact Or.inr h1
  · rintro (rfl | rfl)
    · exact Or.inl ⟨Or.inr rfl, fun h => h.elim (fun e => hpa e.symm) (fun e => hab e)⟩
    · exact Or.inr ⟨Or.inr rfl, fun h => h.elim (fun e => hpb e.symm) (fun e => hab e.symm)⟩

/-- Two cusp sheet data with the same maps `i₀` and `i₁` are equal.
Catalogue: qt-def-cusp-sheet-data. -/
theorem CuspSheetData.ext_maps {S S'' : Type} {c d : CuspSheetData S S''} (h₀ : c.i₀ = d.i₀)
    (h₁ : c.i₁ = d.i₁) : c = d := by
  obtain ⟨i₀, i₁, _, _, _, _, _, _⟩ := c
  obtain ⟨j₀, j₁, _, _, _, _, _, _⟩ := d
  subst h₀ h₁
  rfl

/-- Cusp sheet data in the printed form: there are distinct points `p, a, b` of `S''` with
`T₀ = (range i₀)ᶜ = {p, a}` and `T₁ = (range i₁)ᶜ = {p, b}`, and `i₁` is `i₀` followed by the
swap of `a` and `b`.
Catalogue: qt-def-cusp-sheet-data. -/
theorem CuspSheetData.exists_swap {S S'' : Type} [DecidableEq S''] (c : CuspSheetData S S'') :
    ∃ p a b : S'', p ≠ a ∧ p ≠ b ∧ a ≠ b ∧ (range c.i₀)ᶜ = {p, a} ∧
      (range c.i₁)ᶜ = {p, b} ∧ c.i₁ = Equiv.swap a b ∘ c.i₀ := by
  obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp c.ncard_inter
  have hpI : p ∈ (range c.i₀)ᶜ ∩ (range c.i₁)ᶜ := by rw [hp]; exact Set.mem_singleton p
  obtain ⟨a, hap, ha⟩ := exists_eq_pair_of_ncard_eq_two c.ncard₀ hpI.1
  obtain ⟨b, hbp, hb⟩ := exists_eq_pair_of_ncard_eq_two c.ncard₁ hpI.2
  have hab : a ≠ b := by
    rintro rfl
    have h : a ∈ (range c.i₀)ᶜ ∩ (range c.i₁)ᶜ := by rw [ha, hb]; simp
    rw [hp] at h
    exact hap h
  refine ⟨p, a, b, hap.symm, hbp.symm, hab, ha, hb, ?_⟩
  have hmem₀ : ∀ x, x ∉ range c.i₀ ↔ x = p ∨ x = a := fun x => by
    rw [← Set.mem_compl_iff, ha]; simp
  have hmem₁ : ∀ x, x ∉ range c.i₁ ↔ x = p ∨ x = b := fun x => by
    rw [← Set.mem_compl_iff, hb]; simp
  funext s
  have n₀ : ¬(c.i₀ s = p ∨ c.i₀ s = a) := fun h => (hmem₀ _).mpr h ⟨s, rfl⟩
  have n₁ : ¬(c.i₁ s = p ∨ c.i₁ s = b) := fun h => (hmem₁ _).mpr h ⟨s, rfl⟩
  simp only [not_or] at n₀ n₁
  by_cases h : c.i₀ s ∈ range c.i₁
  · have hb' : c.i₀ s ≠ b := fun e => (hmem₁ _).mpr (Or.inr e) h
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne n₀.2 hb']
    exact (c.square s).1 h
  · have e : c.i₀ s = b := ((hmem₁ _).mp h).resolve_left n₀.1
    have e' : c.i₁ s = a := ((hmem₀ _).mp ((c.square s).2 h)).resolve_left n₁.1
    rw [Function.comp_apply, e, Equiv.swap_apply_right, e']

/-- Conversely, maps `i₀, i₁ : S → S''` with `(range i₀)ᶜ = {p, a}`, `(range i₁)ᶜ = {p, b}` and
`i₁` equal to `i₀` followed by the swap of `a` and `b` satisfy the square condition of cusp sheet
data (distinctness of `p, a, b` is not needed for it).
Catalogue: qt-def-cusp-sheet-data. -/
theorem CuspSheetData.square_of_swap {S S'' : Type} [DecidableEq S''] {i₀ i₁ : S → S''}
    {p a b : S''}
    (ha : (range i₀)ᶜ = {p, a}) (hb : (range i₁)ᶜ = {p, b}) (h : i₁ = Equiv.swap a b ∘ i₀) :
    ∀ s, (i₀ s ∈ range i₁ → i₁ s = i₀ s) ∧ (i₀ s ∉ range i₁ → i₁ s ∉ range i₀) := by
  have hmem₀ : ∀ x, x ∉ range i₀ ↔ x = p ∨ x = a := fun x => by
    rw [← Set.mem_compl_iff, ha]; simp
  have hmem₁ : ∀ x, x ∉ range i₁ ↔ x = p ∨ x = b := fun x => by
    rw [← Set.mem_compl_iff, hb]; simp
  intro s
  have n₀ : ¬(i₀ s = p ∨ i₀ s = a) := fun e => (hmem₀ _).mpr e ⟨s, rfl⟩
  simp only [not_or] at n₀
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · have hb' : i₀ s ≠ b := fun e => (hmem₁ _).mpr (Or.inr e) hs
    rw [h, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne n₀.2 hb']
  · have e : i₀ s = b := ((hmem₁ _).mp hs).resolve_left n₀.1
    rw [h, Function.comp_apply, e, Equiv.swap_apply_right]
    exact (hmem₀ a).mpr (Or.inr rfl)

/-- Conversely, an injective `i₀` with `(range i₀)ᶜ = {p, a}` and
`i₁ = Equiv.swap a b ∘ i₀` with `(range i₁)ᶜ = {p, b}`, for distinct `p, a, b`, are the maps of
cusp sheet data.
Catalogue: qt-def-cusp-sheet-data. -/
theorem CuspSheetData.exists_of_swap {S S'' : Type} [DecidableEq S'']
    {i₀ i₁ : S → S''} {p a b : S''}
    (hi₀ : Function.Injective i₀) (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b)
    (ha : (range i₀)ᶜ = {p, a}) (hb : (range i₁)ᶜ = {p, b}) (h : i₁ = Equiv.swap a b ∘ i₀) :
    ∃ c : CuspSheetData S S'', c.i₀ = i₀ ∧ c.i₁ = i₁ := by
  have hinter : (range i₀)ᶜ ∩ (range i₁)ᶜ = {p} := by
    rw [ha, hb]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · exact h1
      · exact h1
      · exact h2
      · exact absurd (h1.symm.trans h2) hab
    · rintro rfl
      exact ⟨Or.inl rfl, Or.inl rfl⟩
  refine ⟨⟨i₀, i₁, hi₀, ?_, ?_, ?_, ?_, square_of_swap ha hb h⟩, rfl, rfl⟩
  · rw [h]
    exact (Equiv.injective _).comp hi₀
  · rw [ha]
    exact Set.ncard_pair hpa
  · rw [hb]
    exact Set.ncard_pair hpb
  · rw [hinter]
    exact Set.ncard_singleton p

/-- The symmetric difference `T₂ = T₀ ∆ T₁` of the complements `T₀ = (range i₀)ᶜ` and
`T₁ = (range i₁)ᶜ` of cusp sheet data has two points.
Catalogue: qt-def-cusp-sheet-data. -/
theorem CuspSheetData.ncard_symmDiff {S S'' : Type} (c : CuspSheetData S S'') :
    (symmDiff (range c.i₀)ᶜ (range c.i₁)ᶜ).ncard = 2 := by
  classical
  obtain ⟨p, a, b, hpa, hpb, hab, ha, hb, -⟩ := c.exists_swap
  rw [ha, hb, symmDiff_pair_pair hpa hpb hab]
  exact Set.ncard_pair hab

/-- With `T₀ = (range i₀)ᶜ`, `T₁ = (range i₁)ᶜ` and `T₂ = T₀ ∆ T₁`, every permutation `σ` of `S''`
that is the identity off `T₂` and moves each point of `T₂` to another point of `T₂` (that is,
`id ⊔ σ` for the swap `σ` of the two points of `T₂`) carries `i₀` to `i₁`.
Catalogue: qt-def-cusp-sheet-data. -/
theorem CuspSheetData.comp_eq_of_symmDiff {S S'' : Type} (c : CuspSheetData S S'')
    (σ : Equiv.Perm S'') (hout : ∀ x ∉ symmDiff (range c.i₀)ᶜ (range c.i₁)ᶜ, σ x = x)
    (hin : ∀ x ∈ symmDiff (range c.i₀)ᶜ (range c.i₁)ᶜ,
      σ x ∈ symmDiff (range c.i₀)ᶜ (range c.i₁)ᶜ ∧ σ x ≠ x) :
    σ ∘ c.i₀ = c.i₁ := by
  classical
  obtain ⟨p, a, b, hpa, hpb, hab, ha, hb, h⟩ := c.exists_swap
  have hT : symmDiff (range c.i₀)ᶜ (range c.i₁)ᶜ = {a, b} := by
    rw [ha, hb]
    exact symmDiff_pair_pair hpa hpb hab
  rw [hT] at hout hin
  have ha₀ : a ∉ range c.i₀ := by
    rw [← Set.mem_compl_iff, ha]
    simp
  funext s
  rw [h, Function.comp_apply, Function.comp_apply]
  have hsa : c.i₀ s ≠ a := fun e => ha₀ ⟨s, e⟩
  by_cases hsb : c.i₀ s = b
  · rw [hsb, Equiv.swap_apply_right]
    have hσ := hin b (by simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
    exact hσ.1.resolve_right hσ.2
  · rw [Equiv.swap_apply_of_ne_of_ne hsa hsb]
    exact hout _ (by simp [hsa, hsb])

/-- Conversely, printed cusp sheet data give the fields: injective maps
`i₀, i₁` whose complements `T₀, T₁` have two points each and meet in one point, with `i₁ = σ ∘ i₀`
for a permutation `σ` that is the identity off `T₂ = T₀ ∆ T₁` and maps `T₂` into itself.
Catalogue: qt-def-cusp-sheet-data. -/
theorem CuspSheetData.exists_of_symmDiff {S S'' : Type} {i₀ i₁ : S → S''}
    (hi₀ : Function.Injective i₀) (hi₁ : Function.Injective i₁)
    (h₀ : (range i₀)ᶜ.ncard = 2) (h₁ : (range i₁)ᶜ.ncard = 2)
    (h₀₁ : ((range i₀)ᶜ ∩ (range i₁)ᶜ).ncard = 1) (σ : Equiv.Perm S'')
    (hout : ∀ x ∉ symmDiff (range i₀)ᶜ (range i₁)ᶜ, σ x = x)
    (hin : ∀ x ∈ symmDiff (range i₀)ᶜ (range i₁)ᶜ, σ x ∈ symmDiff (range i₀)ᶜ (range i₁)ᶜ)
    (h : i₁ = σ ∘ i₀) :
    ∃ c : CuspSheetData S S'', c.i₀ = i₀ ∧ c.i₁ = i₁ := by
  refine ⟨⟨i₀, i₁, hi₀, hi₁, h₀, h₁, h₀₁,
    fun s => ⟨fun hs => ?_, fun hs => ?_⟩⟩, rfl, rfl⟩
  · have hn : i₀ s ∉ symmDiff (range i₀)ᶜ (range i₁)ᶜ := by
      simp [Set.mem_symmDiff, hs]
    rw [h, Function.comp_apply, hout _ hn]
  · have hT : i₀ s ∈ symmDiff (range i₀)ᶜ (range i₁)ᶜ := by
      simp [Set.mem_symmDiff, hs]
    have h2 := hin _ hT
    rw [← Function.comp_apply (f := σ), ← h, Set.mem_symmDiff] at h2
    rcases h2 with ⟨h3, -⟩ | ⟨h3, -⟩
    · exact h3
    · exact absurd ⟨s, rfl⟩ h3

/-- Swallowtail sheet data are the triples of maps `(i₀, i₁, i₂) : S → S''` meeting the three
printed conditions: (1) `i₀(S) ∩ i₂(S) = i₀(S) ∩ i₁(S) ∩ i₂(S)`; (2) `(i₀, i₁)` is cusp sheet
data; (3) `(i₁, i₂)` is cusp sheet data. The map sends `w` to `(w.c₀₁.i₀, w.c₀₁.i₁, w.c₁₂.i₁)`;
the print's large set `S′` is `S''` here.
Catalogue: qt-def-swallowtail-sheet-data. -/
theorem SwallowtailSheetData.bijective_triple (S S'' : Type) :
    Function.Bijective (fun w : SwallowtailSheetData S S'' =>
      (⟨(w.c₀₁.i₀, w.c₀₁.i₁, w.c₁₂.i₁), w.inter, ⟨w.c₀₁, rfl, rfl⟩, ⟨w.c₁₂, w.shared.symm, rfl⟩⟩ :
        {t : (S → S'') × (S → S'') × (S → S'') //
          range t.1 ∩ range t.2.2 = range t.1 ∩ range t.2.1 ∩ range t.2.2 ∧
          (∃ c : CuspSheetData S S'', c.i₀ = t.1 ∧ c.i₁ = t.2.1) ∧
          ∃ c : CuspSheetData S S'', c.i₀ = t.2.1 ∧ c.i₁ = t.2.2})) := by
  constructor
  · rintro ⟨c, d, hs, hi⟩ ⟨c', d', hs', hi'⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    have hc : c = c' := CuspSheetData.ext_maps h0 h1
    have hd : d = d' := CuspSheetData.ext_maps (by rw [← hs, ← hs', h1]) h2
    subst hc hd
    rfl
  · rintro ⟨⟨j₀, j₁, j₂⟩, h1, ⟨c, hc₀, hc₁⟩, ⟨d, hd₀, hd₁⟩⟩
    refine ⟨⟨c, d, hc₁.trans hd₀.symm, ?_⟩, ?_⟩
    · rw [hc₀, hc₁, hd₁]
      exact h1
    · simp only [Subtype.mk.injEq, Prod.mk.injEq]
      exact ⟨hc₀, hc₁, hd₁⟩

end GenericMap
