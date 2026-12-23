import Canon.Algebra.TwoElementSet
import Canon.AlgebraicTopology.InstantonFloer.ChainComplex
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Logic.Equiv.Bool
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the infinite cyclic group of a two-element set
-/

namespace TwoElementSet

universe u v w

variable {S : Type u} {T : Type v} {U : Type w}

/-- In a two-element set, any member is one of two given distinct members. -/
theorem eq_or_eq_of_card (hS : Nat.card S = 2) {s t : S} (h : s ≠ t) (x : S) : x = s ∨ x = t := by
  obtain ⟨a, b, -, hab⟩ := Nat.card_eq_two_iff.1 hS
  have mem : ∀ y : S, y = a ∨ y = b := fun y => by
    have : y ∈ ({a, b} : Set S) := hab ▸ Set.mem_univ y
    simpa using this
  rcases mem s with rfl | rfl <;> rcases mem t with rfl | rfl <;> rcases mem x with rfl | rfl <;>
    simp_all

namespace cyclicGroup

/-- The generators of two distinct members add up to zero. -/
theorem of_add_of {s t : S} (h : s ≠ t) : of s + of t = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨s, t, h, rfl⟩)

/-- Each of the two generators is the negative of the other. -/
theorem of_eq_neg_of {s t : S} (h : s ≠ t) : of t = -of s :=
  (neg_eq_of_add_eq_zero_right (of_add_of h)).symm

/-- The homomorphism from `ℤS` to an abelian group `A` with prescribed values `g s` on the
generators `[s]`, for values with `g s + g t = 0` whenever `s ≠ t`. -/
noncomputable def lift {A : Type*} [AddCommGroup A] (g : S → A)
    (hg : ∀ s t, s ≠ t → g s + g t = 0) : cyclicGroup S →+ A :=
  QuotientAddGroup.lift (relations S) (Finsupp.liftAddHom fun s => zmultiplesHom A (g s)) <| by
    rw [relations, AddSubgroup.closure_le]
    rintro x ⟨s, t, h, rfl⟩
    simpa using hg s t h

/-- The homomorphism with prescribed values on the generators takes these values. -/
@[simp]
theorem lift_of {A : Type*} [AddCommGroup A] (g : S → A)
    (hg : ∀ s t, s ≠ t → g s + g t = 0) (s : S) : lift g hg (of s) = g s := by
  change Finsupp.liftAddHom (fun s => zmultiplesHom A (g s)) (Finsupp.single s 1) = g s
  simp

open Classical in
/-- The homomorphism to the integers which sends the generator of a chosen member `s` of a
two-element set to `1` and the generator of the other member to `-1`. -/
noncomputable def toInt (hS : Nat.card S = 2) (s : S) : cyclicGroup S →+ ℤ :=
  lift (fun x => if x = s then 1 else -1) fun x y hxy => by
    rcases eq_or_eq_of_card hS hxy s with rfl | rfl
    · simp [Ne.symm hxy]
    · simp [hxy]

theorem toInt_of_self (hS : Nat.card S = 2) (s : S) : toInt hS s (of s) = 1 := by
  simp [toInt]

theorem toInt_of_ne (hS : Nat.card S = 2) {s t : S} (h : t ≠ s) : toInt hS s (of t) = -1 := by
  simp [toInt, h]

/-- For a two-element set `S` and a member `s`, the group `ℤS` is identified with the integers,
the generator `[s]` going to `1`. -/
noncomputable def equivInt (hS : Nat.card S = 2) (s : S) : cyclicGroup S ≃+ ℤ :=
  AddMonoidHom.toAddEquiv (toInt hS s) (zmultiplesHom _ (of s))
    (hom_ext fun t => by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, zmultiplesHom_apply]
      by_cases h : t = s
      · rw [h, toInt_of_self, one_zsmul]
      · rw [toInt_of_ne hS h, neg_one_zsmul, of_eq_neg_of (Ne.symm h)])
    (AddMonoidHom.ext_int (by simp [toInt_of_self]))

/-- The identification with the integers sends the generator of the chosen member to `1`. -/
theorem equivInt_of_self (hS : Nat.card S = 2) (s : S) : equivInt hS s (of s) = 1 :=
  toInt_of_self hS s

/-- The identification with the integers sends the generator of the other member to `-1`. -/
theorem equivInt_of_ne (hS : Nat.card S = 2) {s t : S} (h : t ≠ s) :
    equivInt hS s (of t) = -1 :=
  toInt_of_ne hS h

/-- Every element of `ℤS` is an integer multiple of the generator of any member. -/
theorem eq_zsmul_of (hS : Nat.card S = 2) (s : S) (x : cyclicGroup S) :
    x = equivInt hS s x • of s :=
  ((equivInt hS s).symm_apply_apply x).symm

/-- The group of a two-element set is cyclic. -/
theorem isAddCyclic (hS : Nat.card S = 2) : IsAddCyclic (cyclicGroup S) := by
  obtain ⟨s, -, -, -⟩ := Nat.card_eq_two_iff.1 hS
  exact isAddCyclic_of_surjective (equivInt hS s).symm (equivInt hS s).symm.surjective

/-- The group of a two-element set is infinite. -/
theorem infinite (hS : Nat.card S = 2) : Infinite (cyclicGroup S) := by
  obtain ⟨s, -, -, -⟩ := Nat.card_eq_two_iff.1 hS
  exact Infinite.of_injective (equivInt hS s).symm (equivInt hS s).symm.injective

/-- The generator of a member of a two-element set has infinite order. -/
theorem zsmul_of_eq_zero_iff (hS : Nat.card S = 2) (s : S) (n : ℤ) : n • of s = 0 ↔ n = 0 := by
  constructor
  · intro h
    have := congrArg (equivInt hS s) h
    simpa [equivInt_of_self] using this
  · rintro rfl
    simp

/-- The generator of a member of a two-element set is not zero. -/
theorem of_ne_zero (hS : Nat.card S = 2) (s : S) : of s ≠ 0 := fun h => by
  have := (zsmul_of_eq_zero_iff hS s 1).1 (by simpa using h)
  exact one_ne_zero this

/-- The two members of a two-element set give two different generators. -/
theorem of_injective (hS : Nat.card S = 2) : Function.Injective (of : S → cyclicGroup S) := by
  intro s t h
  by_contra hst
  have h2 : (2 : ℤ) • of s = 0 := by
    rw [two_zsmul]
    nth_rewrite 2 [h]
    exact of_add_of hst
  exact two_ne_zero ((zsmul_of_eq_zero_iff hS s 2).1 h2)

/-- Each member of a two-element set generates the whole group. -/
theorem zmultiples_of (hS : Nat.card S = 2) (s : S) : AddSubgroup.zmultiples (of s) = ⊤ :=
  (AddSubgroup.eq_top_iff' _).2 fun x =>
    AddSubgroup.mem_zmultiples_iff.2 ⟨_, (eq_zsmul_of hS s x).symm⟩

/-- Zero does not generate the group of a two-element set. -/
theorem zmultiples_zero_ne_top (hS : Nat.card S = 2) :
    AddSubgroup.zmultiples (0 : cyclicGroup S) ≠ ⊤ := fun h => by
  obtain ⟨s, -, -, -⟩ := Nat.card_eq_two_iff.1 hS
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (h ▸ AddSubgroup.mem_top (of s))
  exact of_ne_zero hS s (by rw [← hn, zsmul_zero])

/-- Twice the generator of a member does not generate the group of a two-element set. -/
theorem zmultiples_two_zsmul_ne_top (hS : Nat.card S = 2) (s : S) :
    AddSubgroup.zmultiples ((2 : ℤ) • of s) ≠ ⊤ := fun h => by
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (h ▸ AddSubgroup.mem_top (of s))
  have h1 := congrArg (equivInt hS s) hn
  rw [map_zsmul, map_zsmul, equivInt_of_self] at h1
  simp only [smul_eq_mul, mul_one] at h1
  omega

/-- The generators of `ℤS` are exactly the generators given by the two members of `S`. -/
theorem zmultiples_eq_top_iff (hS : Nat.card S = 2) (x : cyclicGroup S) :
    AddSubgroup.zmultiples x = ⊤ ↔ ∃ s, x = of s := by
  constructor
  · intro hx
    obtain ⟨s, t, hst, -⟩ := Nat.card_eq_two_iff.1 hS
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (hx ▸ AddSubgroup.mem_top (of s))
    have h1 : n * equivInt hS s x = 1 := by
      have := congrArg (equivInt hS s) hn
      simpa [equivInt_of_self] using this
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h1 with ⟨-, h⟩ | ⟨-, h⟩
    · exact ⟨s, by rw [eq_zsmul_of hS s x, h, one_zsmul]⟩
    · exact ⟨t, by rw [eq_zsmul_of hS s x, h, neg_one_zsmul, of_eq_neg_of hst]⟩
  · rintro ⟨s, rfl⟩
    exact zmultiples_of hS s

/-- Two isomorphisms out of `ℤS` that agree on the generators are equal. -/
theorem addEquiv_ext {A : Type*} [AddCommGroup A] {f g : cyclicGroup S ≃+ A}
    (h : ∀ s, f (of s) = g (of s)) : f = g :=
  AddEquiv.toAddMonoidHom_injective (hom_ext h)

/-- The identity bijection induces the identity isomorphism. -/
theorem map_refl : map (Equiv.refl S) = AddEquiv.refl (cyclicGroup S) :=
  addEquiv_ext fun s => by simp

/-- The isomorphism induced by a composite bijection is the composite of the induced
isomorphisms. -/
theorem map_trans (b : S ≃ T) (c : T ≃ U) : map (b.trans c) = (map b).trans (map c) :=
  addEquiv_ext fun s => by simp

/-- The inverse bijection induces the inverse isomorphism. -/
theorem map_symm (b : S ≃ T) : map b.symm = (map b).symm :=
  addEquiv_ext fun t => by
    rw [AddEquiv.eq_symm_apply, map_of, map_of, Equiv.apply_symm_apply]

/-- The bijection of a two-element set that exchanges its two members induces the inversion
`x ↦ -x` of its group. -/
theorem map_swap [DecidableEq S] (hS : Nat.card S = 2) {s t : S} (h : s ≠ t)
    (x : cyclicGroup S) : map (Equiv.swap s t) x = -x := by
  have key : (map (Equiv.swap s t)).toAddMonoidHom = -AddMonoidHom.id (cyclicGroup S) :=
    hom_ext fun u => by
      rcases eq_or_eq_of_card hS h u with rfl | rfl
      · simpa using of_eq_neg_of h
      · simpa using of_eq_neg_of h.symm
  exact DFunLike.congr_fun key x

/-- Two different bijections between two-element sets take different values at every member. -/
theorem apply_ne_of_ne (hS : Nat.card S = 2) {b b' : S ≃ T} (h : b ≠ b') (s : S) :
    b s ≠ b' s := fun hs => h <| Equiv.ext fun u => by
  have hT : Nat.card T = 2 := (Nat.card_congr b).symm.trans hS
  by_cases hu : u = s
  · rw [hu, hs]
  · rcases eq_or_eq_of_card hT (b.injective.ne hu) (b' u) with h' | h'
    · exact h'.symm
    · exact absurd (b'.injective (h'.trans hs)) hu

/-- The two bijections between two-element sets induce isomorphisms that differ by the sign. -/
theorem map_eq_neg_map (hS : Nat.card S = 2) {b b' : S ≃ T} (h : b ≠ b') (x : cyclicGroup S) :
    map b' x = -map b x := by
  have key : (map b').toAddMonoidHom = -(map b).toAddMonoidHom :=
    hom_ext fun s => by simpa using of_eq_neg_of (apply_ne_of_ne hS h s)
  exact DFunLike.congr_fun key x

/-- Different bijections between two-element sets induce different isomorphisms. -/
theorem map_injective (hS : Nat.card S = 2) :
    Function.Injective (map : S ≃ T → cyclicGroup S ≃+ cyclicGroup T) := by
  intro b b' hbb'
  by_contra h
  obtain ⟨s, -, -, -⟩ := Nat.card_eq_two_iff.1 hS
  have hT : Nat.card T = 2 := (Nat.card_congr b).symm.trans hS
  have h1 := map_eq_neg_map hS h (of s)
  rw [← hbb', map_of] at h1
  have h2 : (2 : ℤ) • of (b s) = 0 := by
    rw [two_zsmul]
    nth_rewrite 1 [h1]
    exact neg_add_cancel _
  exact two_ne_zero ((zsmul_of_eq_zero_iff hT (b s) 2).1 h2)

/-- An automorphism of the group of a two-element set is the identity or the inversion. -/
theorem addEquiv_eq_refl_or_neg (hS : Nat.card S = 2) (ψ : cyclicGroup S ≃+ cyclicGroup S) :
    (∀ x, ψ x = x) ∨ ∀ x, ψ x = -x := by
  obtain ⟨s, t, hst, -⟩ := Nat.card_eq_two_iff.1 hS
  have hgen : AddSubgroup.zmultiples (ψ (of s)) = ⊤ :=
    (AddSubgroup.eq_top_iff' _).2 fun y => AddSubgroup.mem_zmultiples_iff.2
      ⟨equivInt hS s (ψ.symm y), by
        rw [← map_zsmul, ← eq_zsmul_of hS s, AddEquiv.apply_symm_apply]⟩
  obtain ⟨u, hu⟩ := (zmultiples_eq_top_iff hS _).1 hgen
  rcases eq_or_eq_of_card hS hst u with rfl | rfl
  · exact Or.inl fun x => by
      rw [eq_zsmul_of hS u x, map_zsmul, hu]
  · exact Or.inr fun x => by
      rw [eq_zsmul_of hS s x, map_zsmul, hu, of_eq_neg_of hst, zsmul_neg]

/-- The bijections between two two-element sets form a two-element set, the product set. -/
theorem card_equiv (hS : Nat.card S = 2) (hT : Nat.card T = 2) : Nat.card (S ≃ T) = 2 := by
  have : Finite S := Nat.finite_of_card_ne_zero (by omega)
  have : Finite T := Nat.finite_of_card_ne_zero (by omega)
  rw [Nat.card_congr (Equiv.equivCongr (Finite.equivFinOfCardEq hS) (Finite.equivFinOfCardEq hT)),
    Nat.card_eq_fintype_card]
  decide

/-- Every isomorphism between the groups of two two-element sets is induced by exactly one
bijection: the two isomorphisms correspond to the two members of the product set. -/
theorem existsUnique_map_eq (hS : Nat.card S = 2) (hT : Nat.card T = 2)
    (φ : cyclicGroup S ≃+ cyclicGroup T) : ∃! b : S ≃ T, map b = φ := by
  classical
  have : Finite S := Nat.finite_of_card_ne_zero (by omega)
  have : Finite T := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨s, t, hst, -⟩ := Nat.card_eq_two_iff.1 hS
  let c : S ≃ T := (Finite.equivFinOfCardEq hS).trans (Finite.equivFinOfCardEq hT).symm
  refine existsUnique_of_exists_of_unique ?_ fun b b' hb hb' => map_injective hS (hb.trans hb'.symm)
  rcases addEquiv_eq_refl_or_neg hS (φ.trans (map c).symm) with h | h
  · refine ⟨c, AddEquiv.ext fun x => ?_⟩
    have := h x
    rw [AddEquiv.trans_apply, AddEquiv.symm_apply_eq] at this
    exact this.symm
  · refine ⟨(Equiv.swap s t).trans c, AddEquiv.ext fun x => ?_⟩
    have := h x
    rw [AddEquiv.trans_apply, AddEquiv.symm_apply_eq] at this
    rw [map_trans, AddEquiv.trans_apply, map_swap hS hst, this, map_neg]

/-- There are exactly two isomorphisms between the groups of two two-element sets. -/
theorem card_addEquiv (hS : Nat.card S = 2) (hT : Nat.card T = 2) :
    Nat.card (cyclicGroup S ≃+ cyclicGroup T) = 2 := by
  rw [← card_equiv hS hT]
  exact (Nat.card_congr (Equiv.ofBijective map
    ⟨map_injective hS, fun φ => (existsUnique_map_eq hS hT φ).exists⟩)).symm

/-! ### The two truth values -/

/-- In the group of the two truth values the generator of `true` is the negative of the
generator of `false`. -/
theorem of_true : (of true : cyclicGroup Bool) = -of false :=
  of_eq_neg_of (by decide)

/-- The generators of the two truth values are different. -/
theorem of_true_ne_of_false : (of true : cyclicGroup Bool) ≠ of false := fun h =>
  absurd (of_injective (by simp) h) (by decide)

/-- The group of the two truth values is identified with the integers, with `true` going to
`1` and `false` to `-1`. -/
theorem exists_equiv_int_bool :
    ∃ φ : cyclicGroup Bool ≃+ ℤ, φ (of true) = 1 ∧ φ (of false) = -1 :=
  ⟨equivInt (by simp) true, equivInt_of_self _ _, equivInt_of_ne _ (by decide)⟩

/-- Negation of truth values induces the inversion of the group. -/
theorem map_boolNot (x : cyclicGroup Bool) : map Equiv.boolNot x = -x := by
  have key : (map Equiv.boolNot).toAddMonoidHom = -AddMonoidHom.id (cyclicGroup Bool) :=
    hom_ext fun b => by
      cases b
      · simpa using of_true
      · simpa using (of_eq_neg_of (show true ≠ false by decide))
  exact DFunLike.congr_fun key x

/-! ### The two units of the integers -/

/-- The group of the set of the two units `1`, `-1` of the integers is identified with the
integers by sending the generator of a unit to that unit. -/
theorem exists_equiv_int_units : ∃ φ : cyclicGroup ℤˣ ≃+ ℤ, ∀ u : ℤˣ, φ (of u) = u := by
  have h2 : Nat.card ℤˣ = 2 := by simp
  refine ⟨equivInt h2 1, fun u => ?_⟩
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using equivInt_of_self h2 (1 : ℤˣ)
  · simpa using equivInt_of_ne h2 (show (-1 : ℤˣ) ≠ 1 by decide)

/-! ### Orientation sets -/

section Orientation

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]

/-- The set of orientations of a real vector space with a basis is a two-element set. -/
theorem card_orientation [DecidableEq ι] (e : Module.Basis ι ℝ V) :
    Nat.card (Orientation ℝ V ι) = 2 := by
  have : FiniteDimensional ℝ V := Module.Finite.of_basis e
  rw [Nat.card_eq_two_iff]
  refine ⟨e.orientation, -e.orientation, Module.Ray.ne_neg_self _,
    Set.eq_univ_of_forall fun x => ?_⟩
  simpa using Orientation.eq_or_eq_neg x e.orientation (Module.finrank_eq_card_basis e).symm

/-- The group of the orientation set of a real vector space with a basis is infinite, and the
generator of either orientation generates it. -/
theorem zmultiples_of_orientation [DecidableEq ι] (e : Module.Basis ι ℝ V)
    (o : Orientation ℝ V ι) :
    AddSubgroup.zmultiples (of o) = ⊤ ∧ Infinite (cyclicGroup (Orientation ℝ V ι)) :=
  ⟨zmultiples_of (card_orientation e) o, infinite (card_orientation e)⟩

/-- A linear automorphism of negative determinant exchanges the two orientations, and the
isomorphism it induces on the group of the orientation set is the inversion. -/
theorem map_orientation_of_det_neg (e : Module.Basis ι ℝ V) (f : V ≃ₗ[ℝ] V)
    (hf : LinearMap.det (f : V →ₗ[ℝ] V) < 0) (x : cyclicGroup (Orientation ℝ V ι)) :
    map (Orientation.map ι f) x = -x := by
  have key : (map (Orientation.map ι f)).toAddMonoidHom = -AddMonoidHom.id _ :=
    hom_ext fun o => by
      have ho : Orientation.map ι f o = -o :=
        (Orientation.map_eq_neg_iff_det_neg o f (Module.finrank_eq_card_basis e).symm).2 hf
      simpa [ho] using of_eq_neg_of (Module.Ray.ne_neg_self o)
  exact DFunLike.congr_fun key x

/-- A linear automorphism of positive determinant fixes the two orientations, and the
isomorphism it induces on the group of the orientation set is the identity. -/
theorem map_orientation_of_det_pos (e : Module.Basis ι ℝ V) (f : V ≃ₗ[ℝ] V)
    (hf : 0 < LinearMap.det (f : V →ₗ[ℝ] V)) (x : cyclicGroup (Orientation ℝ V ι)) :
    map (Orientation.map ι f) x = x := by
  have : FiniteDimensional ℝ V := Module.Finite.of_basis e
  have key : (map (Orientation.map ι f)).toAddMonoidHom = AddMonoidHom.id _ :=
    hom_ext fun o => by
      have ho : Orientation.map ι f o = o :=
        (Orientation.map_eq_iff_det_pos o f (Module.finrank_eq_card_basis e).symm).2 hf
      simp [ho]
  exact DFunLike.congr_fun key x

end Orientation

/-! ### Outside two-element sets -/

/-- The group of the empty set is zero. -/
theorem subsingleton_of_isEmpty [IsEmpty S] : Subsingleton (cyclicGroup S) := by
  have key : AddMonoidHom.id (cyclicGroup S) = 0 := hom_ext fun s => isEmptyElim s
  exact ⟨fun x y => by
    rw [← AddMonoidHom.id_apply _ x, ← AddMonoidHom.id_apply _ y, key, AddMonoidHom.zero_apply,
      AddMonoidHom.zero_apply]⟩

/-- The group of a one-element set is identified with the integers, its generator going
to `1`. -/
theorem exists_equiv_int_of_unique [Unique S] :
    ∃ φ : cyclicGroup S ≃+ ℤ, φ (of default) = 1 :=
  ⟨AddMonoidHom.toAddEquiv
      (lift (fun _ => (1 : ℤ)) fun s t h => absurd (Subsingleton.elim s t) h)
      (zmultiplesHom _ (of default))
      (hom_ext fun s => by simp [Unique.eq_default s])
      (AddMonoidHom.ext_int (by simp)), by simp⟩

/-- With three different members the generators have order at most two. -/
theorem two_nsmul_of {a b c : S} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    2 • (of a : cyclicGroup S) = 0 := by
  have h : 2 • (of a : cyclicGroup S) = (of a + of b) + (of a + of c) - (of b + of c) := by
    abel
  rw [h, of_add_of hab, of_add_of hac, of_add_of hbc]
  simp

/-- With three or more members every element of the group is killed by `2`: this is not the
infinite cyclic group. -/
theorem two_nsmul_eq_zero {a b c : S} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x : cyclicGroup S) : 2 • x = 0 := by
  have key : (2 : ℕ) • AddMonoidHom.id (cyclicGroup S) = 0 := hom_ext fun u => by
    rw [AddMonoidHom.smul_apply, AddMonoidHom.id_apply, AddMonoidHom.zero_apply]
    by_cases hua : u = a
    · rw [hua]
      exact two_nsmul_of hab hac hbc
    · by_cases hub : u = b
      · rw [hub]
        exact two_nsmul_of (Ne.symm hab) hbc hac
      · exact two_nsmul_of hua hub hab
  exact DFunLike.congr_fun key x

/-! ### The group of odd functions on an orientation set -/

section OddFunctions

open InstantonFloer

/-- For a two-element set `Λ` whose negation exchanges the two members, the group
`InstantonFloer.oddFunctions Λ` of odd integer functions on `Λ` is identified with `ℤΛ`: a
function `f` goes to `f o • [o]`, for either member `o`. -/
theorem exists_oddFunctions_equiv {Λ : Type} [InvolutiveNeg Λ] (hΛ : Nat.card Λ = 2)
    (hneg : ∀ o : Λ, -o ≠ o) :
    ∃ φ : oddFunctions Λ ≃+ cyclicGroup Λ,
      ∀ (f : oddFunctions Λ) (o : Λ), φ f = (f : Λ → ℤ) o • of o := by
  classical
  obtain ⟨o₀, -, -, -⟩ := Nat.card_eq_two_iff.1 hΛ
  have hmem : ∀ x : Λ, x = o₀ ∨ x = -o₀ := eq_or_eq_of_card hΛ (hneg o₀).symm
  have hodd : ∀ (f : oddFunctions Λ) (x : Λ), (f : Λ → ℤ) (-x) = -(f : Λ → ℤ) x :=
    fun f x => f.2 x
  let ev : oddFunctions Λ →+ ℤ :=
    (Pi.evalAddMonoidHom (fun _ : Λ => ℤ) o₀).comp (oddFunctions Λ).subtype
  have hinj : Function.Injective ev := (injective_iff_map_eq_zero ev).2 fun f hf =>
    Subtype.ext (funext fun x => by
      have h0 : (f : Λ → ℤ) o₀ = 0 := hf
      rcases hmem x with rfl | rfl
      · exact h0
      · rw [hodd, h0]
        rfl)
  have hsurj : Function.Surjective ev := fun n =>
    ⟨⟨fun x => if x = o₀ then n else -n, fun x => by
      rcases hmem x with rfl | rfl
      · simp [hneg x]
      · simp [hneg o₀]⟩, by simp [ev]⟩
  refine ⟨(AddEquiv.ofBijective ev ⟨hinj, hsurj⟩).trans (equivInt hΛ o₀).symm, fun f o => ?_⟩
  have hφ : ((AddEquiv.ofBijective ev ⟨hinj, hsurj⟩).trans (equivInt hΛ o₀).symm) f =
      (f : Λ → ℤ) o₀ • of o₀ := rfl
  rcases hmem o with rfl | rfl
  · exact hφ
  · rw [hφ, hodd, of_eq_neg_of (hneg o₀).symm, neg_zsmul, zsmul_neg, neg_neg]

/-- Under the identification `f ↦ f o • [o]`, the isomorphism
`InstantonFloer.oddFunctions.map e` of the groups of odd functions is the isomorphism
induced by the bijection `e` on generators. -/
theorem oddFunctions_map_apply {Λ₁ Λ₂ : Type} [InvolutiveNeg Λ₁] [InvolutiveNeg Λ₂]
    (e : Λ₁ ≃ Λ₂) (he : ∀ o, e (-o) = -e o) (f : oddFunctions Λ₁) (o : Λ₁) :
    ((oddFunctions.map e he f : oddFunctions Λ₂) : Λ₂ → ℤ) (e o) • of (e o) =
      map e ((f : Λ₁ → ℤ) o • of o) := by
  rw [map_zsmul, map_of]
  change (f : Λ₁ → ℤ) (e.symm (e o)) • of (e o) = _
  rw [Equiv.symm_apply_apply]

end OddFunctions

end cyclicGroup

end TwoElementSet
