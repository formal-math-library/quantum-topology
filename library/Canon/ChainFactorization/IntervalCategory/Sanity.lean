import Canon.ChainFactorization.IntervalCategory
import Canon.ChainFactorization.HomotopyColimit.Sanity
import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.Tactic.Linarith

/-!
# Tests for decompositions of an interval

* Refinement is inclusion of cut points; one cut is allowed, the end points are not cuts.
* With `k` cuts there are `k + 1` pieces, none meeting both marks; refinement says that each piece
  of the coarser decomposition is a union of pieces of the finer; cuts can be inserted linearly.
-/

noncomputable section

namespace ChainFactorization.IntervalCategorySanity

open CategoryTheory Limits MonoidalCategory

/-! ### Decompositions -/

/-- One cut. -/
abbrev single (t : Cut) : Decomposition := ⟨{t}, Finset.singleton_nonempty t⟩

/-- Two cuts. -/
abbrev double (r s : Cut) : Decomposition := ⟨{r, s}, Finset.insert_nonempty r {s}⟩

/-- The cut at `1/3`. -/
abbrev third : Cut := ⟨1 / 3, by norm_num, by norm_num⟩

/-- The cut at `2/3`. -/
abbrev twoThirds : Cut := ⟨2 / 3, by norm_num, by norm_num⟩

theorem third_lt : third < twoThirds := Subtype.mk_lt_mk.2 (by norm_num)

theorem exists_one_cut (t : Cut) : ∃ x : Decomposition, x.cuts = {t} := ⟨single t, rfl⟩

theorem ends_not_cuts (x : Decomposition) (t : Cut) (_ : t ∈ x.cuts) :
    (0 : ℝ) < t.1 ∧ t.1 < 1 := t.2

theorem cuts_inhabited (x : Decomposition) : ∃ t, t ∈ x.cuts := x.nonempty

theorem double_le_left (r s : Cut) : double r s ≤ single r :=
  Finset.singleton_subset_iff.2 (Finset.mem_insert_self r {s})

theorem double_le_right (r s : Cut) : double r s ≤ single s :=
  Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self s))

/-- A decomposition with fewer cuts is not finer. -/
theorem single_not_le : ¬single third ≤ double third twoThirds := fun h =>
  third_lt.ne' (Finset.mem_singleton.1 (h (Finset.mem_insert_of_mem
    (Finset.mem_singleton_self twoThirds))))

/-- Two different single cuts are incomparable. -/
theorem single_incomparable {r s : Cut} (h : r ≠ s) : ¬single r ≤ single s := fun hle =>
  h (Finset.mem_singleton.1 (hle (Finset.mem_singleton_self s))).symm

/-- Any two decompositions have a common refinement. -/
theorem common_refinement (x y : Decomposition) : ∃ z, z ≤ x ∧ z ≤ y := by
  classical
  exact ⟨⟨x.cuts ∪ y.cuts, x.nonempty.mono Finset.subset_union_left⟩,
    Finset.subset_union_left, Finset.subset_union_right⟩

/-! ### Pieces -/

open Set in
/-- The marked ends and the cut points. -/
def ends (x : Decomposition) : Finset ℝ := insert 0 (insert 1 (x.cuts.image Subtype.val))

/-- The interval from `a` to `b` is a piece of `x`. -/
def IsPiece (x : Decomposition) (a b : ℝ) : Prop :=
  a ∈ ends x ∧ b ∈ ends x ∧ a < b ∧ ∀ e ∈ ends x, e ≤ a ∨ b ≤ e

theorem mem_ends {x : Decomposition} {e : ℝ} :
    e ∈ ends x ↔ e = 0 ∨ e = 1 ∨ ∃ t ∈ x.cuts, t.1 = e := by
  simp [ends]

theorem ends_mem_Icc {x : Decomposition} {e : ℝ} (h : e ∈ ends x) : 0 ≤ e ∧ e ≤ 1 := by
  rcases mem_ends.1 h with rfl | rfl | ⟨t, -, rfl⟩
  exacts [⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, ⟨t.2.1.le, t.2.2.le⟩]

/-- No piece meets both marks: the uncut interval is not a decomposition. -/
theorem piece_not_both_marks (x : Decomposition) : ¬IsPiece x 0 1 := fun ⟨_, _, _, h⟩ => by
  obtain ⟨t, ht⟩ := x.nonempty
  rcases h t.1 (mem_ends.2 (Or.inr (Or.inr ⟨t, ht, rfl⟩))) with h | h
  exacts [absurd t.2.1 (not_lt.2 h), absurd t.2.2 (not_lt.2 h)]

/-- Between two ends every point lies in a piece that lies between them. -/
theorem exists_piece (x : Decomposition) {a b u : ℝ} (ha : a ∈ ends x) (hb : b ∈ ends x)
    (hab : a < b) (hu : u ∈ Set.Icc a b) :
    ∃ c d, IsPiece x c d ∧ a ≤ c ∧ d ≤ b ∧ u ∈ Set.Icc c d := by
  classical
  obtain ⟨c, hc, hcmax⟩ := Finset.exists_max_image ((ends x).filter fun e => a ≤ e ∧ e ≤ u ∧ e < b)
    id ⟨a, Finset.mem_filter.2 ⟨ha, le_rfl, hu.1, hab⟩⟩
  obtain ⟨hce, hac, hcu, hcb⟩ := Finset.mem_filter.1 hc
  obtain ⟨d, hd, hdmin⟩ := Finset.exists_min_image ((ends x).filter fun e => c < e)
    id ⟨b, Finset.mem_filter.2 ⟨hb, hcb⟩⟩
  obtain ⟨hde, hcd⟩ := Finset.mem_filter.1 hd
  have hdb : d ≤ b := hdmin b (Finset.mem_filter.2 ⟨hb, hcb⟩)
  refine ⟨c, d, ⟨hce, hde, hcd, fun e he => ?_⟩, hac, hdb, hcu, ?_⟩
  · exact (le_or_gt e c).imp id fun h => hdmin e (Finset.mem_filter.2 ⟨he, h⟩)
  · by_contra h
    push Not at h
    have : d ≤ c := hcmax d (Finset.mem_filter.2 ⟨hde, hac.trans hcd.le, h.le, h.trans_le hu.2⟩)
    exact absurd hcd (not_lt.2 this)

/-- The pieces cover the interval. -/
theorem exists_piece_mem (x : Decomposition) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ∃ a b, IsPiece x a b ∧ u ∈ Set.Icc a b := by
  obtain ⟨a, b, h, -, -, hu⟩ := exists_piece x (mem_ends.2 (Or.inl rfl))
    (mem_ends.2 (Or.inr (Or.inl rfl))) zero_lt_one hu
  exact ⟨a, b, h, hu⟩

/-- Two pieces that end at the same point are equal. -/
theorem piece_eq_of_end {x : Decomposition} {a a' b : ℝ} (h : IsPiece x a b)
    (h' : IsPiece x a' b) : a = a' :=
  le_antisymm ((h'.2.2.2 a h.1).resolve_right (not_le.2 h.2.2.1))
    ((h.2.2.2 a' h'.1).resolve_right (not_le.2 h'.2.2.1))

open Classical in
/-- The pieces of `x`. -/
def pieceSet (x : Decomposition) : Finset (ℝ × ℝ) :=
  (ends x ×ˢ ends x).filter fun p => IsPiece x p.1 p.2

/-- With `k` cuts there are `k + 1` pieces. -/
theorem card_pieceSet (x : Decomposition) : (pieceSet x).card = x.cuts.card + 1 := by
  classical
  have h0 : (0 : ℝ) ∈ ends x := mem_ends.2 (Or.inl rfl)
  have himg : (pieceSet x).image Prod.snd = (ends x).erase 0 := by
    ext d
    simp only [Finset.mem_image, Finset.mem_erase, pieceSet, Finset.mem_filter,
      Finset.mem_product]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, h⟩, rfl⟩
      exact ⟨((ends_mem_Icc ha).1.trans_lt h.2.2.1).ne', hb⟩
    · rintro ⟨hne, hd⟩
      obtain ⟨c, e, h, -, hed, hu⟩ := exists_piece x h0 hd
        ((ends_mem_Icc hd).1.lt_of_ne hne.symm) ⟨(ends_mem_Icc hd).1, le_rfl⟩
      obtain rfl : e = d := le_antisymm hed hu.2
      exact ⟨(c, e), ⟨⟨h.1, h.2.1⟩, h⟩, rfl⟩
  have hinj : Set.InjOn Prod.snd (pieceSet x : Set (ℝ × ℝ)) := by
    rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' (rfl : b = b')
    simp only [pieceSet, Finset.coe_filter, Set.mem_ofPred_eq] at hp hp'
    rw [piece_eq_of_end hp.2 hp'.2]
  rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_erase_of_mem h0, ends,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective _ Subtype.val_injective]
  · rfl
  · simp only [Finset.mem_image, not_exists, not_and]
    exact fun t _ h => t.2.2.ne h
  · simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
    exact ⟨zero_ne_one, fun t _ h => t.2.1.ne h.symm⟩

/-- `x` refines `y` exactly if each piece of `y` is a union of pieces of `x`. -/
theorem le_iff_union (x y : Decomposition) :
    x ≤ y ↔ ∀ a b, IsPiece y a b → Set.Icc a b =
      ⋃ (p : ℝ × ℝ) (_ : IsPiece x p.1 p.2 ∧ a ≤ p.1 ∧ p.2 ≤ b), Set.Icc p.1 p.2 := by
  constructor
  · intro h a b hab
    have he : ∀ e ∈ ends y, e ∈ ends x := fun e he => mem_ends.2
      ((mem_ends.1 he).imp id (Or.imp id fun ⟨t, ht, e⟩ => ⟨t, h ht, e⟩))
    refine Set.Subset.antisymm (fun u hu => ?_)
      (Set.iUnion₂_subset fun p hp => Set.Icc_subset_Icc hp.2.1 hp.2.2)
    obtain ⟨c, d, hp, hac, hdb, hu⟩ := exists_piece x (he a hab.1) (he b hab.2.1) hab.2.2.1 hu
    exact Set.mem_iUnion₂.2 ⟨(c, d), ⟨hp, hac, hdb⟩, hu⟩
  · intro h t ht
    have htm : t.1 ∈ ends y := mem_ends.2 (Or.inr (Or.inr ⟨t, ht, rfl⟩))
    obtain ⟨a, d, hp, -, hdt, htp⟩ := exists_piece y (mem_ends.2 (Or.inl rfl)) htm t.2.1
      ⟨t.2.1.le, le_rfl⟩
    obtain rfl : d = t.1 := le_antisymm hdt htp.2
    have hu := (h a t.1 hp).subset ⟨hp.2.2.1.le, le_rfl⟩
    obtain ⟨⟨c, e⟩, ⟨hq, -, het⟩, htq⟩ := Set.mem_iUnion₂.1 hu
    have hee : e = t.1 := le_antisymm het htq.2
    rcases mem_ends.1 hq.2.1 with h0 | h1 | ⟨s, hs, hse⟩
    · exact absurd (hee.symm.trans h0) t.2.1.ne'
    · exact absurd (hee.symm.trans h1) t.2.2.ne
    · rwa [Subtype.ext (hse.trans hee) ] at hs

/-- Cuts are inserted linearly into a piece: a refinement with as many more cuts as inserted. -/
theorem exists_insert_linear (x y : Decomposition) {a b : ℝ} (hab : IsPiece x a b) :
    ∃ z : Decomposition, z ≤ x ∧ z.cuts.card = x.cuts.card + y.cuts.card ∧
      ∀ s ∈ y.cuts, a + s.1 * (b - a) ∈ ends z := by
  classical
  obtain ⟨ha, hb, hlt, hgap⟩ := hab
  have hba : 0 < b - a := sub_pos.2 hlt
  let f : Cut → Cut := fun s => ⟨a + s.1 * (b - a),
    add_pos_of_nonneg_of_pos (ends_mem_Icc ha).1 (mul_pos s.2.1 hba),
    lt_of_lt_of_le (b := b) (by nlinarith [s.2.2]) (ends_mem_Icc hb).2⟩
  have hf : Function.Injective f := fun s s' h => Subtype.ext <|
    mul_right_cancel₀ hba.ne' (add_left_cancel (congrArg Subtype.val h))
  have hdisj : Disjoint x.cuts (y.cuts.image f) := Finset.disjoint_left.2 fun t ht hti => by
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hti
    rcases hgap _ (mem_ends.2 (Or.inr (Or.inr ⟨f s, ht, rfl⟩))) with h | h
    · exact absurd (mul_pos s.2.1 hba) (not_lt.2 (by simpa [f] using h))
    · have : a + s.1 * (b - a) < b := by nlinarith [s.2.2]
      exact absurd this (not_lt.2 h)
  refine ⟨⟨x.cuts ∪ y.cuts.image f, x.nonempty.mono Finset.subset_union_left⟩,
    Finset.subset_union_left, ?_, fun s hs => mem_ends.2 (Or.inr (Or.inr ⟨f s,
      Finset.mem_union_right _ (Finset.mem_image_of_mem f hs), rfl⟩))⟩
  show (x.cuts ∪ y.cuts.image f).card = _
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf]

/-! ### Examples of compositions and modules -/

variable {K : Type} [CommRing K]

/-- The unit of the line in degree `0`. -/
def unitElem : (𝟙_ (ChainComplex (ModuleCat.{0} K) ℕ)).X 0 :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (𝟙_ (ModuleCat.{0} K))).inv.hom 1

/-- The left unitor multiplies the line's unit away. -/
theorem leftUnitor_unitElem (X : ChainComplex (ModuleCat.{0} K) ℕ) (x : X.X 0) :
    ((λ_ X).hom.f 0).hom ((HomologicalComplex.ιTensorObj (𝟙_ _) X 0 0 0 rfl).hom
      (unitElem ⊗ₜ x)) = x := by
  have h : ((λ_ X).inv.f 0).hom x =
      (HomologicalComplex.ιTensorObj (𝟙_ _) X 0 0 0 rfl).hom (unitElem ⊗ₜ x) := by
    show ((HomologicalComplex.leftUnitor' X).inv 0).hom x = _
    rw [HomologicalComplex.leftUnitor'_inv]
    rfl
  rw [← h]
  exact congrArg (fun f : X ⟶ X => (f.f 0).hom x) (λ_ X).inv_hom_id

theorem tensor_zero {X Y X' Y' : ChainComplex (ModuleCat.{0} K) ℕ} (f : X ⟶ X') :
    (f ⊗ₘ (0 : Y ⟶ Y')) = 0 := by
  ext j : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun a b h => ?_
  erw [HomologicalComplex.ι_mapBifunctorMap]
  simp

theorem zero_tensor {X Y X' Y' : ChainComplex (ModuleCat.{0} K) ℕ} (g : Y ⟶ Y') :
    ((0 : X ⟶ X') ⊗ₘ g) = 0 := by
  ext j : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun a b h => ?_
  erw [HomologicalComplex.ι_mapBifunctorMap]
  simp

theorem unit_ne_zero :
    𝟙 (𝟙_ (ChainComplex (ModuleCat.{0} ℚ) ℕ)) ≠ 0 := fun h => by
  have h1 := congrArg (fun f : 𝟙_ (ChainComplex (ModuleCat.{0} ℚ) ℕ) ⟶ 𝟙_ _ => f.f 0) h
  have h3 : (𝟙 (ModuleCat.of ℚ ℚ)) = 0 := h1
  exact one_ne_zero (α := ℚ) (congrArg (fun f => f (1 : ℚ)) h3)

theorem unit_tensor_ne_zero :
    𝟙 (𝟙_ (ChainComplex (ModuleCat.{0} ℚ) ℕ) ⊗ 𝟙_ (ChainComplex (ModuleCat.{0} ℚ) ℕ)) ≠ 0 :=
  fun h => unit_ne_zero (by
    rw [← (λ_ (𝟙_ (ChainComplex (ModuleCat.{0} ℚ) ℕ))).inv_hom_id,
      ← Category.id_comp (λ_ (𝟙_ (ChainComplex (ModuleCat.{0} ℚ) ℕ))).hom, h, zero_comp, comp_zero])

/-! ### Categories enriched in chain complexes -/

section Enriched

variable (D : Type) [EnrichedCategory (ChainComplex (ModuleCat.{0} K) ℕ) D]

/-- The identity composed with itself is the identity. -/
theorem eComp_eId (x : D) :
    ((eComp (ChainComplex (ModuleCat.{0} K) ℕ) x x x).f 0).hom
      ((HomologicalComplex.ιTensorObj (x ⟶[ChainComplex (ModuleCat.{0} K) ℕ] x)
        (x ⟶[ChainComplex (ModuleCat.{0} K) ℕ] x) 0 0 0 rfl).hom
        (((eId (ChainComplex (ModuleCat.{0} K) ℕ) x).f 0).hom unitElem ⊗ₜ
          ((eId (ChainComplex (ModuleCat.{0} K) ℕ) x).f 0).hom unitElem)) =
      ((eId (ChainComplex (ModuleCat.{0} K) ℕ) x).f 0).hom unitElem := by
  let V := ChainComplex (ModuleCat.{0} K) ℕ
  let X : V := x ⟶[V] x
  have h := e_id_comp V x x
  rw [← cancel_epi (λ_ X).hom, Iso.hom_inv_id_assoc, Category.comp_id] at h
  have h' := congrArg (fun f : 𝟙_ V ⊗ X ⟶ X => (f.f 0).hom
    ((HomologicalComplex.ιTensorObj (𝟙_ V) X 0 0 0 rfl).hom
      (unitElem ⊗ₜ (((eId V x).f 0).hom unitElem)))) h
  rw [leftUnitor_unitElem] at h'
  refine Eq.trans ?_ h'
  refine congrArg ((eComp V x x x).f 0).hom ?_
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.ι_mapBifunctorMap
    (eId V x) (𝟙 X) (curriedTensor (ModuleCat.{0} K)) (ComplexShape.down ℕ) 0 0 0 rfl))
      (unitElem ⊗ₜ[K] ((eId V x).f 0).hom unitElem)).symm

variable {D}

end Enriched

/-! ### The diagram -/

end ChainFactorization.IntervalCategorySanity

end
