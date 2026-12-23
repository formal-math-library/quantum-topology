import Canon.Geometry.Manifold.Bordism.PlanarDiagram.Bicategory

/-!
# Tests of oriented sheet data

Oriented sheet data are sheet data whose sheets carry a sign, `1` for a sheet labelled by the
positive point and `-1` for a sheet labelled by the negative point.

* `GenericMap.OrientedFoldsSheetData n` signs the sheets `S` that cross the `n` fold arcs and
  signs the two sheets `T k` born at the `k`-th arc by a bijection with the two signs. The cases
  are a region (`n = 0`), a fold or a 2D Morse point (`n = 1`) and a fold crossing (`n = 2`).
* `GenericMap.OrientedCuspSheetData S S''` signs the sheets outside and inside a cusp so that
  both maps of the cusp keep the signs and each of the two fold arcs of the cusp adds a positive
  and a negative sheet.

The tests are on the region with two positive sheets and one negative sheet, the fold and the
fold crossing over one positive sheet, and the cusp at which one sheet becomes three.
-/

namespace GenericMap

open Set

namespace OrientedFoldsSheetDataSanity

/-- `true` is the positive sign and `false` the negative one. -/
def boolSign : Bool ≃ ℤˣ where
  toFun b := if b then 1 else -1
  invFun u := decide (u = 1)
  left_inv b := by cases b <;> decide
  right_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> decide

/-- A region without critical points under three sheets: two positive sheets and a negative
one. -/
def region : OrientedFoldsSheetData 0 where
  S := Fin 3
  T k := k.elim0
  card_T k := k.elim0
  sign := ![1, 1, -1]
  signT k := k.elim0

/-- A fold over one positive sheet: the two sheets born at the fold are `true` and `false`. -/
def fold : OrientedFoldsSheetData 1 where
  S := Fin 1
  T _ := Bool
  card_T _ := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  sign _ := 1
  signT _ := boolSign

/-- A fold crossing over one positive sheet. -/
def crossing : OrientedFoldsSheetData 2 where
  S := Fin 1
  T _ := Bool
  card_T _ := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  sign _ := 1
  signT _ := boolSign

/-- The positive part of the region has two sheets. -/
theorem ncard_region_pos : {s : Fin 3 | region.sign s = 1}.ncard = 2 := by
  have h : {s : Fin 3 | region.sign s = 1} = {0, 1} := by
    ext s
    fin_cases s <;> simp [region]
  rw [h, ncard_pair (by decide)]

/-- The negative part of the region has one sheet. -/
theorem ncard_region_neg : {s : Fin 3 | region.sign s = -1}.ncard = 1 := by
  have h : {s : Fin 3 | region.sign s = -1} = {2} := by
    ext s
    fin_cases s <;> simp [region]
  rw [h, ncard_singleton]

/-- The signed count of the sheets of the region is `1`. -/
theorem sum_region_sign : ∑ s : Fin 3, ((region.sign s : ℤˣ) : ℤ) = 1 := by
  simp [region, Fin.sum_univ_three]

/-- At the fold, the sheet `true` is positive and the sheet `false` is negative. -/
theorem fold_signT : fold.signT 0 true = 1 ∧ fold.signT 0 false = -1 :=
  ⟨rfl, rfl⟩

/-- At the fold crossing, each arc gives birth to a positive and a negative sheet. -/
theorem crossing_signT (k : Fin 2) : crossing.signT k true = 1 ∧ crossing.signT k false = -1 :=
  ⟨rfl, rfl⟩

/-- A region without critical points has no distinguished sheets: its data are its signed
sheets alone. -/
theorem isEmpty_sigma_T (F : OrientedFoldsSheetData 0) : IsEmpty (Σ k, F.T k) :=
  ⟨fun x => x.1.elim0⟩

/-- At `n` arcs there are `2 * n` distinguished sheets. -/
theorem card_sigma_T {n : ℕ} (F : OrientedFoldsSheetData n) : Nat.card (Σ k, F.T k) = 2 * n := by
  have : ∀ k, Finite (F.T k) := fun k =>
    Nat.finite_of_card_ne_zero (by rw [F.card_T k]; decide)
  rw [Nat.card_sigma, Finset.sum_congr rfl fun k _ => F.card_T k, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Every sheet is positive or negative. -/
theorem sign_eq_one_or {n : ℕ} (F : OrientedFoldsSheetData n) (s : F.S) :
    F.sign s = 1 ∨ F.sign s = -1 :=
  Int.units_eq_one_or _

/-- Of the two sheets born at an arc, exactly one has a given sign. -/
theorem existsUnique_signT_eq {n : ℕ} (F : OrientedFoldsSheetData n) (k : Fin n) (u : ℤˣ) :
    ∃! t, F.signT k t = u :=
  ⟨(F.signT k).symm u, (F.signT k).apply_symm_apply u,
    fun _ h => (F.signT k).eq_symm_apply.2 h⟩

/-- The positive and the negative sheet born at an arc are different sheets. -/
theorem signT_symm_ne {n : ℕ} (F : OrientedFoldsSheetData n) (k : Fin n) :
    (F.signT k).symm 1 ≠ (F.signT k).symm (-1) :=
  fun h => absurd ((F.signT k).symm.injective h) (by decide)

/-- The two sheets born at an arc have opposite signs. -/
theorem signT_ne {n : ℕ} (F : OrientedFoldsSheetData n) (k : Fin n) {t t' : F.T k}
    (h : t ≠ t') : F.signT k t = -F.signT k t' := by
  have h' : F.signT k t ≠ F.signT k t' := fun e => h ((F.signT k).injective e)
  rcases Int.units_eq_one_or (F.signT k t) with h₁ | h₁ <;>
    rcases Int.units_eq_one_or (F.signT k t') with h₂ | h₂ <;> simp_all

/-- The two sheets born at an arc cancel in the signed count of sheets, so that this count is
the same on both sides of the arc. -/
theorem finsum_signT {n : ℕ} (F : OrientedFoldsSheetData n) (k : Fin n) :
    ∑ᶠ t, ((F.signT k t : ℤˣ) : ℤ) = 0 := by
  rw [finsum_comp_equiv (F.signT k) (f := fun u : ℤˣ => (u : ℤ)), finsum_eq_sum_of_fintype]
  rfl

/-- No fold has two positive sheets born at it. -/
theorem not_forall_signT_eq_one : ¬ ∃ F : OrientedFoldsSheetData 1, ∀ t, F.signT 0 t = 1 := by
  rintro ⟨F, h⟩
  have h₁ := h ((F.signT 0).symm (-1))
  rw [Equiv.apply_symm_apply] at h₁
  exact absurd h₁ (by decide)

/-- The left summands are the positive elements of a sum signed `1` on the left and `-1` on the
right. -/
def posEquiv (P N : Type) :
    {s : P ⊕ N // Sum.elim (fun _ => (1 : ℤˣ)) (fun _ => -1) s = 1} ≃ P where
  toFun s := match s with
    | ⟨Sum.inl p, _⟩ => p
    | ⟨Sum.inr _, h⟩ => absurd (show (-1 : ℤˣ) = 1 from h) (by decide)
  invFun p := ⟨Sum.inl p, rfl⟩
  left_inv := by
    rintro ⟨p | q, h⟩
    · rfl
    · exact absurd (show (-1 : ℤˣ) = 1 from h) (by decide)
  right_inv _ := rfl

/-- The right summands are the negative elements of a sum signed `1` on the left and `-1` on the
right. -/
def negEquiv (P N : Type) :
    {s : P ⊕ N // Sum.elim (fun _ => (1 : ℤˣ)) (fun _ => -1) s = -1} ≃ N where
  toFun s := match s with
    | ⟨Sum.inl _, h⟩ => absurd (show (1 : ℤˣ) = -1 from h) (by decide)
    | ⟨Sum.inr q, _⟩ => q
  invFun q := ⟨Sum.inr q, rfl⟩
  left_inv := by
    rintro ⟨p | q, h⟩
    · exact absurd (show (1 : ℤˣ) = -1 from h) (by decide)
    · rfl
  right_inv _ := rfl

/-- Any two finite sets are the positive and the negative sheets of oriented sheet data, at any
number of arcs. -/
theorem exists_of_parts (n : ℕ) (P N : Type) [Finite P] [Finite N] :
    ∃ F : OrientedFoldsSheetData n,
      Nonempty ({s // F.sign s = 1} ≃ P) ∧ Nonempty ({s // F.sign s = -1} ≃ N) :=
  ⟨⟨⟨P ⊕ N, fun _ => Bool, fun _ => by rw [Nat.card_eq_fintype_card, Fintype.card_bool]⟩,
    Sum.elim (fun _ => 1) (fun _ => -1), fun _ => boolSign⟩, ⟨posEquiv P N⟩, ⟨negEquiv P N⟩⟩

end OrientedFoldsSheetDataSanity

namespace OrientedCuspSheetDataSanity

/-- The complement of a point of `Fin 3`. -/
theorem compl_range_const (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (range fun _ : Fin 1 => a)ᶜ = {b, c} := by
  ext x
  simp only [mem_compl_iff, mem_range, exists_const, mem_insert_iff, mem_singleton_iff]
  revert a b c x
  decide

/-- The complement of a point of `Fin 3`, counted. -/
theorem ncard_compl_range_const (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (range fun _ : Fin 1 => a)ᶜ.ncard = 2 := by
  rw [compl_range_const a b c hab hac hbc, ncard_pair hbc]

/-- The cusp at which one sheet becomes three: the first arc sends the sheet to the bottom sheet
`0` and the second arc sends it to the top sheet `2`; the middle sheet `1` is in neither image.
The outer sheet has sign `u` and the middle sheet has the other sign. -/
def cusp (u : ℤˣ) : OrientedCuspSheetData (Fin 1) (Fin 3) where
  i₀ _ := 0
  i₁ _ := 2
  injective₀ _ _ _ := Subsingleton.elim _ _
  injective₁ _ _ _ := Subsingleton.elim _ _
  ncard₀ := ncard_compl_range_const 0 1 2 (by decide) (by decide) (by decide)
  ncard₁ := ncard_compl_range_const 2 0 1 (by decide) (by decide) (by decide)
  ncard_inter := by
    have h : (range fun _ : Fin 1 => (0 : Fin 3))ᶜ ∩ (range fun _ : Fin 1 => (2 : Fin 3))ᶜ =
        {1} := by
      ext x
      simp only [mem_inter_iff, mem_compl_iff, mem_range, exists_const, mem_singleton_iff]
      revert x
      decide
    rw [h, ncard_singleton]
  square _ := by
    simp only [mem_range, exists_const]
    decide
  sign _ := u
  sign'' := ![u, -u, u]
  sign_i₀ _ := rfl
  sign_i₁ _ := rfl
  injOn_sign'' := by
    rw [compl_range_const 0 1 2 (by decide) (by decide) (by decide)]
    revert u
    simp only [InjOn, mem_insert_iff, mem_singleton_iff]
    decide

/-- At the standard cusp the bottom and the top sheet carry the sign of the outer sheet and the
middle sheet, over which the surface has turned, carries the other sign. -/
theorem cusp_sign'' (u : ℤˣ) :
    (cusp u).sign'' 0 = u ∧ (cusp u).sign'' 1 = -u ∧ (cusp u).sign'' 2 = u :=
  ⟨rfl, rfl, rfl⟩

/-- The two images of a sheet at a cusp have the same sign. -/
theorem sign''_i₀_eq_sign''_i₁ {S S'' : Type} (c : OrientedCuspSheetData S S'') (s : S) :
    c.sign'' (c.i₀ s) = c.sign'' (c.i₁ s) :=
  (c.sign_i₀ s).trans (c.sign_i₁ s).symm

/-- Both maps of a cusp send the sheets of sign `u` to sheets of sign `u`. -/
theorem image_subset {S S'' : Type} (c : OrientedCuspSheetData S S'') (u : ℤˣ) :
    c.i₀ '' {s | c.sign s = u} ⊆ {x | c.sign'' x = u} ∧
      c.i₁ '' {s | c.sign s = u} ⊆ {x | c.sign'' x = u} := by
  constructor
  · rintro _ ⟨s, hs, rfl⟩
    exact (c.sign_i₀ s).trans hs
  · rintro _ ⟨s, hs, rfl⟩
    exact (c.sign_i₁ s).trans hs

/-- A positive sheet does not enter a cusp all of whose sheets are negative. -/
theorem not_forall_sign''_eq_neg_one : ¬ ∃ c : OrientedCuspSheetData (Fin 1) (Fin 3),
    c.sign 0 = 1 ∧ ∀ x, c.sign'' x = -1 := by
  rintro ⟨c, h, h'⟩
  have h₀ := c.sign_i₀ 0
  rw [h, h'] at h₀
  exact absurd h₀ (by decide)

/-- The two sheets added by the second fold arc of a cusp have different signs. -/
theorem injOn_sign''₁ {S S'' : Type} (c : OrientedCuspSheetData S S'') :
    InjOn c.sign'' (range c.i₁)ᶜ := by
  obtain ⟨p, hp⟩ := ncard_eq_one.1 c.ncard_inter
  have key : ∀ x ∉ range c.i₁, x ∈ range c.i₀ → ∀ y ∉ range c.i₀, y ∉ range c.i₁ →
      c.sign'' x ≠ c.sign'' y := by
    rintro _ hx ⟨s, rfl⟩ y hy hy' h
    refine hy' ⟨s, c.injOn_sign'' ((c.square s).2 hx) hy ?_⟩
    rw [← h, sign''_i₀_eq_sign''_i₁]
  intro x hx y hy h
  by_cases hx' : x ∈ range c.i₀
  · by_cases hy' : y ∈ range c.i₀
    · by_contra hxy
      have hq : p ∈ (range c.i₀)ᶜ ∩ (range c.i₁)ᶜ := hp ▸ mem_singleton p
      have hT : ({x, y, p} : Set S'').ncard ≤ (range c.i₁)ᶜ.ncard :=
        ncard_le_ncard (by
          rintro z (rfl | rfl | rfl)
          exacts [hx, hy, hq.2]) (finite_of_ncard_ne_zero (by rw [c.ncard₁]; decide))
      rw [c.ncard₁, ncard_eq_three.2 ⟨x, y, p, hxy, fun e => hq.1 (e ▸ hx'),
        fun e => hq.1 (e ▸ hy'), rfl⟩] at hT
      exact absurd hT (by decide)
    · exact absurd h (key x hx hx' y hy' hy)
  · by_cases hy' : y ∈ range c.i₀
    · exact absurd h.symm (key y hy hy' x hx' hx)
    · exact (hp ▸ ⟨hx', hx⟩ : x ∈ ({p} : Set S'')).trans
        (hp ▸ ⟨hy', hy⟩ : y ∈ ({p} : Set S'')).symm

/-- No cusp has only sheets of one sign inside: in particular a cusp with three positive sheets
over a positive one is no oriented cusp. -/
theorem not_forall_sign''_eq {S S'' : Type} (c : OrientedCuspSheetData S S'') (u : ℤˣ) :
    ¬ ∀ x, c.sign'' x = u := by
  intro h
  obtain ⟨x, y, hxy, hT⟩ := ncard_eq_two.1 c.ncard₀
  exact hxy (c.injOn_sign'' (hT ▸ mem_insert x {y}) (hT ▸ mem_insert_of_mem x rfl)
    ((h x).trans (h y).symm))

/-- The sheets of a pair on which the signs differ, as the two signs. -/
theorem exists_equiv_units {X : Type} {T : Set X} (hT : T.ncard = 2) {σ : X → ℤˣ}
    (h : InjOn σ T) : ∃ e : T ≃ ℤˣ, ∀ x, e x = σ x := by
  have : Finite T := finite_of_ncard_ne_zero (by rw [hT]; decide)
  have hcard : Nat.card T = Nat.card ℤˣ := by
    rw [Nat.card_coe_set_eq, hT, Nat.card_eq_fintype_card, Fintype.card_units_int]
  exact ⟨Equiv.ofBijective (fun x : T => σ x) ((Nat.bijective_iff_injective_and_card _).2
    ⟨fun x y hxy => Subtype.ext (h x.2 y.2 hxy), hcard⟩), fun _ => rfl⟩

/-- **Both fold arcs of an oriented cusp carry oriented fold sheet data**: the sheets outside the
cusp and the two sheets that the arc adds, with their signs. -/
theorem exists_orientedFoldsSheetData {S S'' : Type} [Finite S] (c : OrientedCuspSheetData S S'')
    (i : S → S'') (hi : i = c.i₀ ∨ i = c.i₁) :
    ∃ (F : OrientedFoldsSheetData 1) (e : F.S ≃ S) (t : F.T 0 ≃ ↥(range i)ᶜ),
      (∀ s, F.sign s = c.sign (e s)) ∧ ∀ x, F.signT 0 x = c.sign'' (t x) := by
  have hT : (range i)ᶜ.ncard = 2 := by
    rcases hi with rfl | rfl
    exacts [c.ncard₀, c.ncard₁]
  have hσ : InjOn c.sign'' (range i)ᶜ := by
    rcases hi with rfl | rfl
    exacts [c.injOn_sign'', injOn_sign''₁ c]
  obtain ⟨e, he⟩ := exists_equiv_units hT hσ
  exact ⟨⟨⟨S, fun _ => ↥(range i)ᶜ, fun _ => (Nat.card_coe_set_eq _).trans hT⟩, c.sign,
    fun _ => e⟩, Equiv.refl _, Equiv.refl _, fun _ => rfl, he⟩

/-- Signs on the sheets outside and inside a cusp make it an oriented cusp exactly when both maps
keep the signs and each of the two fold arcs adds sheets of different signs. -/
theorem exists_toCuspSheetData_eq_iff {S S'' : Type} (c₀ : CuspSheetData S S'') (σ : S → ℤˣ)
    (σ'' : S'' → ℤˣ) :
    (∃ c : OrientedCuspSheetData S S'', c.toCuspSheetData = c₀ ∧ c.sign = σ ∧ c.sign'' = σ'') ↔
      ((∀ s, σ'' (c₀.i₀ s) = σ s) ∧ ∀ s, σ'' (c₀.i₁ s) = σ s) ∧
        InjOn σ'' (range c₀.i₀)ᶜ ∧ InjOn σ'' (range c₀.i₁)ᶜ :=
  ⟨by rintro ⟨c, rfl, rfl, rfl⟩; exact ⟨⟨c.sign_i₀, c.sign_i₁⟩, c.injOn_sign'', injOn_sign''₁ c⟩,
    fun h => ⟨⟨c₀, σ, σ'', h.1.1, h.1.2, h.2.1⟩, rfl, rfl, rfl⟩⟩

/-- The signs inside a cusp are determined by those outside. -/
theorem sign''_eq_of_sign_eq {S S'' : Type} {c c' : OrientedCuspSheetData S S''}
    (h : c.toCuspSheetData = c'.toCuspSheetData) (hs : c.sign = c'.sign) :
    c.sign'' = c'.sign'' := by
  have hi : ∀ x ∈ range c.i₀ ∪ range c.i₁, c.sign'' x = c'.sign'' x := by
    rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · rw [c.sign_i₀, hs, h, c'.sign_i₀]
    · rw [c.sign_i₁, hs, h, c'.sign_i₁]
  funext x
  by_cases hx : x ∈ range c.i₀ ∪ range c.i₁
  · exact hi x hx
  · obtain ⟨hx₀, hx₁⟩ := not_or.1 hx
    obtain ⟨a, ha, hax⟩ : ∃ a ∈ (range c.i₀)ᶜ, a ≠ x :=
      exists_ne_of_one_lt_ncard (by rw [c.ncard₀]; decide) x
    have ha₁ : a ∈ range c.i₁ := by
      by_contra ha₁
      obtain ⟨p, hp⟩ := ncard_eq_one.1 c.ncard_inter
      exact hax ((hp ▸ ⟨ha, ha₁⟩ : a ∈ ({p} : Set S'')).trans
        (hp ▸ ⟨hx₀, hx₁⟩ : x ∈ ({p} : Set S'')).symm)
    have h₁ : c.sign'' x ≠ c.sign'' a := fun e => hax (c.injOn_sign'' ha hx₀ e.symm)
    have h₂ : c'.sign'' x ≠ c'.sign'' a := fun e =>
      hax (c'.injOn_sign'' (h ▸ ha) (h ▸ hx₀) e.symm)
    rw [← hi a (Or.inr ha₁)] at h₂
    rcases Int.units_eq_one_or (c.sign'' x) with h₃ | h₃ <;>
      rcases Int.units_eq_one_or (c'.sign'' x) with h₄ | h₄ <;>
      rcases Int.units_eq_one_or (c.sign'' a) with h₅ | h₅ <;> simp_all

/-- The signed count of the sheets is the same outside and inside a cusp. -/
theorem sum_sign'' {S S'' : Type} [Fintype S] [Fintype S''] (c : OrientedCuspSheetData S S'') :
    ∑ x, ((c.sign'' x : ℤˣ) : ℤ) = ∑ s, ((c.sign s : ℤˣ) : ℤ) := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_units c.ncard₀ c.injOn_sign''
  refine (Fintype.sum_subtype_add_sum_subtype (· ∈ range c.i₀) _).symm.trans
    ((congrArg₂ (· + ·) ?_ ?_).trans (add_zero _))
  · convert (Fintype.sum_equiv (Equiv.ofInjective c.i₀ c.injective₀)
      (fun s => ((c.sign s : ℤˣ) : ℤ)) (fun x => ((c.sign'' x : ℤˣ) : ℤ))
      fun s => congrArg Units.val (c.sign_i₀ s).symm).symm
  · exact (Fintype.sum_equiv e _ (fun u : ℤˣ => (u : ℤ)) fun x => by rw [he]).trans (by decide)

end OrientedCuspSheetDataSanity

end GenericMap
