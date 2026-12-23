import Canon.Coxeter.ArtinTypes
import Canon.Lemmas.Coxeter.ArtinKPiOne.Piece
import Canon.Lemmas.Coxeter.Deligne.Exhaustion

/-!
# Spherical and amalgamated covering spaces

For a finite Coxeter group the covering space over the interior of the Tits cone is the covering
space of Deligne's theorem. When `M s t` is infinite the covering space is covered by the
translates of the parts over the complements of `s` and of `t`, along a tree.

* `CoxeterMatrix.isCompactlyNull_tubeCover_of_finite`: the finite case.
* `CoxeterMatrix.entry_ne_zero_of_finite`: indices of a finite parabolic subgroup are joined by
  finite entries.
* `CoxeterMatrix.isCompactlyNull_tubeCover_of_tree`: the case of an infinite entry.
* `CoxeterMatrix.IsOfFCType.restrict`: subsystems of FC type.
-/

open Topology

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-- Subsystems of a matrix of FC type are of FC type. -/
theorem IsOfFCType.restrict (hM : M.IsOfFCType) (T : Set B) [Fintype B] [DecidableEq B] :
    (M.restrict T).IsOfFCType := by
  intro S hS
  have := hM (Subtype.val '' S) (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact hS a ha b hb)
  have hle := (M.map_parabolicSubgroup T S).le
  exact Finite.of_injective
    (fun v => (⟨_, hle ⟨v.1, v.2, rfl⟩⟩ : M.toCoxeterSystem.parabolicSubgroup (Subtype.val '' S)))
    fun v v' h => Subtype.ext (M.restrictHom_injective T (congrArg Subtype.val h))

variable [Fintype B] [DecidableEq B]

/-- Indices of a finite parabolic subgroup are joined by finite entries. -/
theorem entry_ne_zero_of_finite {J : Set B}
    (hJ : Finite (M.toCoxeterSystem.parabolicSubgroup J)) {s t : B} (hs : s ∈ J) (ht : t ∈ J) :
    M s t ≠ 0 := by
  classical
  let := Fintype.ofFinite J
  have := (M.finite_parabolicSubgroup_iff J).1 hJ
  by_cases hst : s = t
  · subst hst; simp
  exact ((M.restrict J).exists_braid_prefix (s := ⟨s, hs⟩) (t := ⟨t, ht⟩)
    (fun h => hst (congrArg Subtype.val h)) ((M.restrict J).isLeftDescent_longest _)
    ((M.restrict J).isLeftDescent_longest _)).1

/-- For a finite Coxeter group the covering space over the interior of the cone is compactly
null. -/
theorem isCompactlyNull_tubeCover_of_finite [Finite M.Group] :
    IsCompactlyNull (Set.univ : Set M.TubeCover) := by
  have hfin : ∀ J : Set B, Finite (M.toCoxeterSystem.parabolicSubgroup J) := fun J => inferInstance
  have htube : ∀ p, p ∈ M.arrangementComplementDual → p ∈ M.tubeComplement := fun p hp => by
    refine ⟨M.mem_interior_titsCone_iff.2 ?_, hp⟩
    obtain ⟨u, hu⟩ := M.exists_nonneg_of_finite p.1
    exact ⟨u, hu, hfin _⟩
  have hc : ∀ p, p ∈ M.arrangementComplementDual → M.chamberIndex p = M.chamberOf p := fun p hp =>
    M.chamberIndex_eq (htube p hp) (M.pairAct_chamberOf_mem hp)
  let ι : M.chamberStar → M.tubeStar := fun p =>
    ⟨p.1, htube _ (M.chamberStar_subset p.2), fun s hs => by
      rw [hc _ (M.chamberStar_subset p.2)] at hs ⊢
      exact M.not_isRightDescent_chamberOf p.2 hs⟩
  have hι : IsOpenEmbedding ι :=
    by
    refine ⟨IsEmbedding.of_comp (by fun_prop) continuous_subtype_val .subtypeVal, ?_⟩
    have h : Set.range ι = (Subtype.val : M.tubeStar → _) ⁻¹' M.chamberStar :=
      Set.ext fun p => ⟨fun ⟨q, hq⟩ => hq ▸ q.2, fun hp => ⟨⟨p.1, hp⟩, rfl⟩⟩
    exact h ▸ M.isOpen_chamberStar.preimage continuous_subtype_val
  let f : M.CoverSpace → M.TubeCover := fun e => ⟨e.deck, e.base.1, e.base.2, hfin _⟩
  have hf : ∀ a, f ∘ M.sheet a = M.tubeSheet a ∘ ι := fun a => funext fun p => by
    simp only [f, ι, sheet, tubeSheet, Function.comp_apply, hc _ (M.chamberStar_subset p.2)]
  have hcont : Continuous f := continuous_def.2 fun U hU => M.isOpen_coverSpace_iff.2 fun a => by
    rw [← Set.preimage_comp, hf]
    exact hU.preimage ((M.continuous_tubeSheet a).comp hι.continuous)
  have hopen : IsOpenMap f := fun U hU => by
    have h : f '' U = ⋃ a, (f ∘ M.sheet a) '' (M.sheet a ⁻¹' U) := by
      ext z
      simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage, Function.comp_apply]
      constructor
      · rintro ⟨e, he, rfl⟩
        exact ⟨e.deck, _, by rw [M.sheet_deck_base]; exact he, by rw [M.sheet_deck_base]⟩
      · rintro ⟨a, p, hp, rfl⟩
        exact ⟨_, hp, rfl⟩
    rw [h]
    exact isOpen_iUnion fun a => hf a ▸
      ((M.isOpenMap_tubeSheet a).comp hι.isOpenMap) _ (hU.preimage (M.continuous_sheet a))
  have hbij : Function.Bijective f := by
    refine ⟨fun e e' h => ?_, fun z => ⟨⟨z.deck, z.base.1, z.base.2.1⟩, rfl⟩⟩
    obtain ⟨a, q, hq⟩ := e
    obtain ⟨a', q', hq'⟩ := e'
    simp only [f, TubeCover.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain rfl : q = q' := congrArg (fun x : M.sphericalPairs => x.1) h
    rfl
  let φ := (Equiv.ofBijective f hbij).toHomeomorphOfContinuousOpen hcont hopen
  exact M.isCompactlyNull_coverSpace.of_homeomorph
    ((Homeomorph.Set.univ _).trans (φ.trans (Homeomorph.Set.univ _).symm))

/-- The part of the covering space over `T` in the coset of `g`. -/
theorem isCompactlyNull_smul_tubePiece (T : Set B) [Fintype T]
    (hinj : Function.Injective (M.restrictBraidHom T))
    (h : IsCompactlyNull (Set.univ : Set (M.restrict T).TubeCover)) (g : M.BraidGroup) :
    IsCompactlyNull {e : M.TubeCover |
      g⁻¹ * e.deck ∈ (M.restrictBraidHom T).range ∧ zeroSet e.base.1.1 ⊆ T} := by
  have he := (M.isCompactlyNull_tubePiece T hinj h).image
    (Homeomorph.smul g (α := M.TubeCover)).isEmbedding
  convert he using 1
  ext e
  constructor
  · intro he
    exact ⟨g⁻¹ • e, he, smul_inv_smul g e⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, hx.2⟩
    change g⁻¹ * (g * x.deck) ∈ _
    rw [inv_mul_cancel_left]
    exact hx.1

/-- **An infinite entry**: if the cosets of the Artin groups of the complements of `s` and `t`
form a tree, and these groups and their intersection have compactly null covering spaces, then so
has `M`. -/
theorem isCompactlyNull_tubeCover_of_tree {s t : B} (hst : M s t = 0)
    [Fintype ↥({s}ᶜ : Set B)] [Fintype ↥({t}ᶜ : Set B)] [Fintype ↥({s, t}ᶜ : Set B)]
    (hinj : ∀ T : Set B, Function.Injective (M.restrictBraidHom T))
    (h₁ : IsCompactlyNull (Set.univ : Set (M.restrict ({s}ᶜ : Set B)).TubeCover))
    (h₂ : IsCompactlyNull (Set.univ : Set (M.restrict ({t}ᶜ : Set B)).TubeCover))
    (h₁₂ : IsCompactlyNull (Set.univ : Set (M.restrict ({s, t}ᶜ : Set B)).TubeCover))
    (hinf : (M.restrictBraidHom {s}ᶜ).range ⊓ (M.restrictBraidHom {t}ᶜ).range =
      (M.restrictBraidHom {s, t}ᶜ).range)
    (r₁ : M.BraidGroup ⧸ (M.restrictBraidHom {s}ᶜ).range → ℕ)
    (r₂ : M.BraidGroup ⧸ (M.restrictBraidHom {t}ᶜ).range → ℕ)
    (hr₁ : ∀ c, r₁ c = 0 ↔ c = ((1 : M.BraidGroup) : M.BraidGroup ⧸ _)) (hr₂ : ∀ c, r₂ c ≠ 0)
    (hne : ∀ g : M.BraidGroup, r₁ g ≠ r₂ g)
    (hpar₁ : ∀ c, r₁ c ≠ 0 → ∃! c',
      (∃ g : M.BraidGroup, (g : M.BraidGroup ⧸ _) = c ∧ (g : M.BraidGroup ⧸ _) = c') ∧
        r₂ c' < r₁ c)
    (hpar₂ : ∀ c, ∃! c',
      (∃ g : M.BraidGroup, (g : M.BraidGroup ⧸ _) = c ∧ (g : M.BraidGroup ⧸ _) = c') ∧
        r₁ c' < r₂ c) :
    IsCompactlyNull (Set.univ : Set M.TubeCover) := by
  let V : (M.BraidGroup ⧸ (M.restrictBraidHom {s}ᶜ).range) ⊕ (M.BraidGroup ⧸ (M.restrictBraidHom {t}ᶜ).range) → Set M.TubeCover
    | .inl c => {e | (e.deck : M.BraidGroup ⧸ (M.restrictBraidHom {s}ᶜ).range) = c ∧ zeroSet e.base.1.1 ⊆ {s}ᶜ}
    | .inr c => {e | (e.deck : M.BraidGroup ⧸ (M.restrictBraidHom {t}ᶜ).range) = c ∧ zeroSet e.base.1.1 ⊆ {t}ᶜ}
  have hV₁ : ∀ g : M.BraidGroup, V (.inl g) =
      {e | g⁻¹ * e.deck ∈ (M.restrictBraidHom {s}ᶜ).range ∧ zeroSet e.base.1.1 ⊆ ({s}ᶜ : Set B)} := fun g => by
    ext e
    simp only [V, Set.mem_ofPred_eq, QuotientGroup.eq]
    exact and_congr_left fun _ =>
      ⟨fun h => by simpa using (M.restrictBraidHom {s}ᶜ).range.inv_mem h, fun h => by simpa using (M.restrictBraidHom {s}ᶜ).range.inv_mem h⟩
  have hV₂ : ∀ g : M.BraidGroup, V (.inr g) =
      {e | g⁻¹ * e.deck ∈ (M.restrictBraidHom {t}ᶜ).range ∧ zeroSet e.base.1.1 ⊆ ({t}ᶜ : Set B)} := fun g => by
    ext e
    simp only [V, Set.mem_ofPred_eq, QuotientGroup.eq]
    exact and_congr_left fun _ =>
      ⟨fun h => by simpa using (M.restrictBraidHom {t}ᶜ).range.inv_mem h, fun h => by simpa using (M.restrictBraidHom {t}ᶜ).range.inv_mem h⟩
  have hsplit : ∀ J : Set B, Finite (M.toCoxeterSystem.parabolicSubgroup J) →
      J ⊆ ({s}ᶜ : Set B) ∨ J ⊆ ({t}ᶜ : Set B) := fun J hJ => by
    by_contra h
    rw [not_or, Set.subset_compl_singleton_iff, Set.subset_compl_singleton_iff, not_not,
      not_not] at h
    exact M.entry_ne_zero_of_finite hJ h.1 h.2 hst
  have hcover : ⋃ i, V i = Set.univ := by
    refine Set.eq_univ_of_forall fun e => Set.mem_iUnion.2 ?_
    rcases hsplit _ e.base.2.2 with h | h
    · exact ⟨.inl e.deck, rfl, h⟩
    · exact ⟨.inr e.deck, rfl, h⟩
  have hmeet : ∀ g : M.BraidGroup, IsCompactlyNull (V (.inl g) ∩ V (.inr g)) := fun g => by
    convert M.isCompactlyNull_smul_tubePiece _ (hinj _) h₁₂ g using 1
    ext e
    rw [hV₁, hV₂, ← hinf]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Subgroup.mem_inf]
    constructor
    · rintro ⟨⟨ha, hz⟩, hb, hz'⟩
      exact ⟨⟨ha, hb⟩, fun x hx => by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hz hx, hz' hx⟩⟩
    · rintro ⟨⟨ha, hb⟩, hz⟩
      exact ⟨⟨ha, fun x hx h => hz hx (Or.inl h)⟩, hb, fun x hx h => hz hx (Or.inr h)⟩
  choose p₁ hp₁ hu₁ using hpar₁
  choose p₂ hp₂ hu₂ using hpar₂
  classical
  let r : (M.BraidGroup ⧸ (M.restrictBraidHom {s}ᶜ).range) ⊕ (M.BraidGroup ⧸ (M.restrictBraidHom {t}ᶜ).range) → ℕ
    | .inl c => r₁ c
    | .inr c => r₂ c
  let parent : (M.BraidGroup ⧸ (M.restrictBraidHom {s}ᶜ).range) ⊕ (M.BraidGroup ⧸ (M.restrictBraidHom {t}ᶜ).range) →
      (M.BraidGroup ⧸ (M.restrictBraidHom {s}ᶜ).range) ⊕ (M.BraidGroup ⧸ (M.restrictBraidHom {t}ᶜ).range)
    | .inl c => if h : r₁ c ≠ 0 then .inr (p₁ c h) else .inl c
    | .inr c => .inl (p₂ c)
  have hr₀ : ∀ j, r j = 0 ↔ j = .inl ((1 : M.BraidGroup) : _ ⧸ (M.restrictBraidHom {s}ᶜ).range) := by
    rintro (c | c)
    · simpa [r] using hr₁ c
    · simpa [r] using hr₂ c
  have hedge : ∀ j, r j ≠ 0 → r (parent j) < r j ∧ IsCompactlyNull (V j ∩ V (parent j)) ∧
      ∀ k, k ≠ j → r k ≤ r j → (V j ∩ V k).Nonempty → k = parent j := by
    rintro (c | c) hj
    · have hj' : r₁ c ≠ 0 := hj
      simp only [parent, dif_pos hj']
      obtain ⟨⟨g, hg, hg'⟩, hlt⟩ := hp₁ c hj'
      refine ⟨hlt, hg' ▸ (congrArg (fun x => IsCompactlyNull (V (.inl x) ∩ V (.inr _))) hg).mp
        (hmeet g), ?_⟩
      rintro (d | d) hne' hle ⟨e, ⟨he, -⟩, he', -⟩
      · exact absurd (congrArg Sum.inl (he'.symm.trans he)) hne'
      · exact congrArg Sum.inr (hu₁ c hj' d ⟨⟨e.deck, he, he'⟩, lt_of_le_of_ne hle fun h =>
          hne e.deck (by rw [he, he']; exact h.symm)⟩)
    · obtain ⟨⟨g, hg, hg'⟩, hlt⟩ := hp₂ c
      refine ⟨hlt, by
        have h := hmeet g
        rw [hg, hg', Set.inter_comm] at h
        exact h, ?_⟩
      rintro (d | d) hne' hle ⟨e, ⟨he, -⟩, he', -⟩
      · exact congrArg Sum.inl (hu₂ c d ⟨⟨e.deck, he, he'⟩, lt_of_le_of_ne hle fun h =>
          hne e.deck (by rw [he, he']; exact h)⟩)
      · exact absurd (congrArg Sum.inr (he'.symm.trans he)) hne'
  rw [← hcover]
  refine IsCompactlyNull.iUnion_of_tree (rank := r) (parent := parent)
    (root := .inl ((1 : M.BraidGroup) : _ ⧸ (M.restrictBraidHom {s}ᶜ).range)) ?_ ?_
    (fun j hj => (hedge j (mt (hr₀ j).1 hj)).1) (fun j hj => (hedge j (mt (hr₀ j).1 hj)).2.1) ?_
  · rintro (c | c) <;> induction c using QuotientGroup.induction_on with | _ g => ?_
    · rw [hV₁]
      exact (M.isOpen_tubePiece {s}ᶜ).preimage (continuous_const_smul g⁻¹)
    · rw [hV₂]
      exact (M.isOpen_tubePiece {t}ᶜ).preimage (continuous_const_smul g⁻¹)
  · rintro (c | c) <;> induction c using QuotientGroup.induction_on with | _ g => ?_
    · rw [hV₁]; exact M.isCompactlyNull_smul_tubePiece _ (hinj _) h₁ g
    · rw [hV₂]; exact M.isCompactlyNull_smul_tubePiece _ (hinj _) h₂ g
  · intro i j hij hle hmt
    by_cases hi : r i = 0
    · exact absurd ((hr₀ i).1 hi |>.trans ((hr₀ j).1 (by omega)).symm) hij
    · exact ⟨mt (hr₀ i).2 hi, (hedge i hi).2.2 j (Ne.symm hij) hle hmt⟩

end CoxeterMatrix
