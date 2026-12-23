import Canon.CharacterVariety.PeripheralIdeal
import Canon.CharacterVariety.Character
import Canon.CharacterVariety.InvariantRing
import Canon.CharacterVariety.CharRing.Sanity
import Canon.Lemmas.CharacterVariety.CharRingRestriction
import Canon.Knot.PeripheralPair.Sanity
import Canon.Lemmas.CharacterVariety.CharRingTraces
import Canon.Lemmas.CharacterVariety.CommutatorTrace
import Canon.Lemmas.CharacterVariety.CoordinateRings
import Canon.Lemmas.CharacterVariety.SL2

/-!
# Tests for the map of character rings induced by restriction and its kernel

The induced homomorphism of affine character rings carries the trace of `γ` to the trace of
`i γ` and is the only homomorphism of algebras doing so; the value at a representation `ρ` of
the image of an element is the value of the element at the restricted representation `ρ ∘ i`;
for the homomorphism `n ↦ 2n` of the infinite cyclic group it sends the indeterminate `x` to
`x² - 2`.  The kernel contains the differences of the traces of two elements with the same
image, it is a proper ideal, it is zero when the homomorphism has a retraction, and its elements
vanish at the restricted representations; for a finitely generated group with a reduced
character ring it consists exactly of the elements vanishing at the restricted representations.

Two knots of the 3-sphere are computed, with the homomorphism from the group `ℤ × ℤ` of the
boundary torus that sends the two generators to the meridian `μ` and the longitude `ℓ` of a
peripheral pair.  For the unknot, whose longitude is trivial in the knot group, the trace of
the longitude minus `2` is a nonzero element of the ideal, and the ideal consists of the
elements vanishing at the pairs of a matrix and the identity.  For the trefoil knot the
homomorphism is injective, so that no two elements of the torus group have the same image, and
still the ideal is not zero: it contains the nonzero element `((tr μ⁶ℓ)² - 4) (tr ℓ - 2)`, since
`μ⁶ℓ` is central in the knot group and `ℓ` is a commutator; it does not contain the trace of the
longitude minus `2`, which therefore tells the trefoil from the unknot.
-/

namespace CharacterVariety.PeripheralIdealSanity

open Matrix
open peripheralIdeal (restrictionHom)

/-! ### The induced homomorphism of character rings -/

/-- The induced homomorphism carries the trace of `γ` to the trace of `i γ`. -/
theorem restrictionHom_tr {P G : Type*} [Group P] [Group G] (i : P →* G) (γ : P) :
    restrictionHom i (CharRing.tr ℂ P γ) = CharRing.tr ℂ G (i γ) :=
  CharRing.map_tr ℂ i γ

/-- The induced homomorphism is the only homomorphism of algebras carrying the trace of `γ` to
the trace of `i γ` for every `γ`. -/
theorem eq_restrictionHom_of_tr {P G : Type*} [Group P] [Group G] (i : P →* G)
    (φ : CharRing ℂ P →ₐ[ℂ] CharRing ℂ G)
    (h : ∀ γ, φ (CharRing.tr ℂ P γ) = CharRing.tr ℂ G (i γ)) : φ = restrictionHom i := by
  refine AlgHom.ext_of_adjoin_eq_top (CharRing.adjoin_range_tr ℂ P) ?_
  rintro _ ⟨γ, rfl⟩
  exact (h γ).trans (restrictionHom_tr i γ).symm

/-- The homomorphism is induced by the restriction map: the value at a representation `ρ` of
the image of `t` is the value of `t` at the restriction of `ρ`. -/
theorem liftHom_restrictionHom {P G : Type*} [Group P] [Group G] (i : P →* G)
    (ρ : G →* SpecialLinearGroup (Fin 2) ℂ) (t : CharRing ℂ P) :
    RepRing.liftHom ρ (restrictionHom i t : RepRing ℂ G) =
      RepRing.liftHom (ρ.comp i) (t : RepRing ℂ P) :=
  RepRing.liftHom_map_apply ℂ i ρ t

/-- On the invariant regular functions defined by the elements of the character rings, the
induced homomorphism is the composition with the restriction map. -/
theorem charRingToInvariantRing_restrictionHom {P G : Type*} [Group P] [Group G] (i : P →* G)
    (t : CharRing ℂ P) (ρ : G →* SpecialLinearGroup (Fin 2) ℂ) :
    (charRingToInvariantRing G (restrictionHom i t) :
        (G →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) ρ =
      (charRingToInvariantRing P t : (P →* SpecialLinearGroup (Fin 2) ℂ) → ℂ)
        (ρ.comp i) :=
  liftHom_restrictionHom i ρ t

/-- The homomorphism induced by the identity is the identity. -/
theorem restrictionHom_id (G : Type*) [Group G] :
    restrictionHom (MonoidHom.id G) = AlgHom.id ℂ (CharRing ℂ G) :=
  CharRing.map_id ℂ

/-- The homomorphism induced by a composite is the composite of the induced homomorphisms. -/
theorem restrictionHom_comp {P G H : Type*} [Group P] [Group G] [Group H] (j : G →* H)
    (i : P →* G) : restrictionHom (j.comp i) = (restrictionHom j).comp (restrictionHom i) :=
  CharRing.map_comp ℂ j i

/-- A value: for the homomorphism `n ↦ 2n` of the infinite cyclic group, whose character ring
is the polynomial ring in the trace `x` of a generator, the induced homomorphism sends `x` to
`x² - 2`. -/
theorem equivPolynomial_restrictionHom_two :
    CharRing.equivPolynomial ℂ
        (restrictionHom (zpowersHom (Multiplicative ℤ) (Multiplicative.ofAdd 2))
          (CharRing.tr ℂ (Multiplicative ℤ) (Multiplicative.ofAdd 1))) =
      Polynomial.X ^ 2 - 2 := by
  rw [restrictionHom_tr, CharRing.equivPolynomial_tr, zpowersHom_apply, toAdd_ofAdd, zpow_one,
    toAdd_ofAdd, Polynomial.Chebyshev.C_two]

/-! ### The kernel -/

/-- The traces of two elements with the same image differ by an element of the ideal. -/
theorem tr_sub_tr_mem {P G : Type*} [Group P] [Group G] (i : P →* G) {γ δ : P}
    (h : i γ = i δ) : CharRing.tr ℂ P γ - CharRing.tr ℂ P δ ∈ peripheralIdeal i := by
  show restrictionHom i (CharRing.tr ℂ P γ - CharRing.tr ℂ P δ) = 0
  rw [map_sub, restrictionHom_tr, restrictionHom_tr, h, sub_self]

/-- For an element with trivial image, its trace minus `2` lies in the ideal. -/
theorem tr_sub_two_mem {P G : Type*} [Group P] [Group G] (i : P →* G) {γ : P}
    (h : i γ = 1) : CharRing.tr ℂ P γ - 2 ∈ peripheralIdeal i := by
  have h1 := tr_sub_tr_mem i (γ := γ) (δ := 1) (h.trans (MonoidHom.map_one i).symm)
  rwa [CharRing.tr_one] at h1

/-- If the image of `a` commutes with `g` and with `h`, and the image of `b` is the commutator
`g h g⁻¹ h⁻¹`, then `((tr a)² - 4) (tr b - 2)` lies in the ideal, although `a` and `b` need not
have the same image as any other element. -/
theorem tr_sq_sub_four_mul_tr_sub_two_mem {P G : Type*} [Group P] [Group G] (i : P →* G)
    {a b : P} {g h : G} (hg : Commute (i a) g) (hh : Commute (i a) h)
    (hb : i b = g * h * g⁻¹ * h⁻¹) :
    (CharRing.tr ℂ P a ^ 2 - 4) * (CharRing.tr ℂ P b - 2) ∈ peripheralIdeal i := by
  show restrictionHom i _ = 0
  rw [map_mul, map_sub, map_sub, map_pow, restrictionHom_tr, restrictionHom_tr, map_ofNat,
    map_ofNat, hb]
  exact CharRing.tr_sq_sub_four_mul_tr_commutator_sub_two ℂ G hg hh

/-- The ideal is proper: it does not contain `1`. -/
theorem one_notMem {P G : Type*} [Group P] [Group G] (i : P →* G) :
    (1 : CharRing ℂ P) ∉ peripheralIdeal i := by
  intro h
  have h1 : restrictionHom i 1 = 0 := h
  rw [map_one] at h1
  have h2 := congrArg (fun x : CharRing ℂ G =>
    ((RepRing.liftHom (1 : G →* SpecialLinearGroup (Fin 2) ℂ)).comp (CharRing ℂ G).val) x) h1
  simp only [map_one, map_zero] at h2
  exact one_ne_zero h2

/-- The ideal is zero when the homomorphism has a retraction. -/
theorem peripheralIdeal_eq_bot_of_comp_eq_id {P G : Type*} [Group P] [Group G] (i : P →* G)
    (p : G →* P) (h : p.comp i = MonoidHom.id P) : peripheralIdeal i = ⊥ := by
  refine (RingHom.injective_iff_ker_eq_bot (restrictionHom i)).1 ?_
  have h1 : Function.LeftInverse (restrictionHom p) (restrictionHom i) := fun x => by
    rw [← AlgHom.comp_apply, ← restrictionHom_comp, h, restrictionHom_id]
    rfl
  exact h1.injective

/-- The ideal of the identity is zero. -/
theorem peripheralIdeal_id (G : Type*) [Group G] : peripheralIdeal (MonoidHom.id G) = ⊥ :=
  peripheralIdeal_eq_bot_of_comp_eq_id _ (MonoidHom.id G) rfl

/-- The ideal grows when the homomorphism is followed by another one. -/
theorem peripheralIdeal_le_comp {P G H : Type*} [Group P] [Group G] [Group H] (j : G →* H)
    (i : P →* G) : peripheralIdeal i ≤ peripheralIdeal (j.comp i) := by
  intro t ht
  show restrictionHom (j.comp i) t = 0
  rw [restrictionHom_comp, AlgHom.comp_apply, show restrictionHom i t = 0 from ht, map_zero]

/-- The elements of the ideal vanish on the image of the restriction map. -/
theorem liftHom_comp_eq_zero_of_mem {P G : Type*} [Group P] [Group G] (i : P →* G)
    {t : CharRing ℂ P} (ht : t ∈ peripheralIdeal i) (ρ : G →* SpecialLinearGroup (Fin 2) ℂ) :
    RepRing.liftHom (ρ.comp i) (t : RepRing ℂ P) = 0 := by
  rw [← liftHom_restrictionHom, show restrictionHom i t = 0 from ht]
  exact map_zero _

/-- If some representation `ρ` of `G` has `tr ρ(i γ) ≠ 2`, then the trace of `γ` minus `2` does
not lie in the ideal. -/
theorem tr_sub_two_notMem {P G : Type*} [Group P] [Group G] (i : P →* G) {γ : P}
    (ρ : G →* SpecialLinearGroup (Fin 2) ℂ) (hρ : (ρ (i γ)).1.trace ≠ 2) :
    CharRing.tr ℂ P γ - 2 ∉ peripheralIdeal i := by
  intro hmem
  have h1 := liftHom_comp_eq_zero_of_mem i hmem ρ
  rw [Subalgebra.coe_sub, map_sub, CharRing.Sanity.liftHom_tr] at h1
  have h2 : ((2 : CharRing ℂ P) : RepRing ℂ P) = 2 := rfl
  rw [h2, map_ofNat, sub_eq_zero] at h1
  exact hρ h1

/-- For a finitely generated group `G`, an element of the character ring of `P` vanishes on the
image of the restriction map exactly when its image in the character ring of `G` is
nilpotent. -/
theorem forall_liftHom_comp_eq_zero_iff {P G : Type*} [Group P] [Group G] [Group.FG G]
    (i : P →* G) (t : CharRing ℂ P) :
    (∀ ρ : G →* SpecialLinearGroup (Fin 2) ℂ,
        RepRing.liftHom (ρ.comp i) (t : RepRing ℂ P) = 0) ↔
      IsNilpotent (restrictionHom i t) := by
  rw [← mem_nilradical, ← ker_charRingToInvariantRing, RingHom.mem_ker]
  constructor
  · intro h
    apply Subtype.ext
    funext ρ
    exact (liftHom_restrictionHom i ρ t).trans (h ρ)
  · intro h ρ
    rw [← liftHom_restrictionHom]
    exact congrFun (congrArg Subtype.val h) ρ

/-- For a finitely generated group `G` whose character ring is reduced, the ideal consists
exactly of the elements that vanish on the image of the restriction map. -/
theorem mem_peripheralIdeal_iff_of_isReduced {P G : Type*} [Group P] [Group G] [Group.FG G]
    [IsReduced (CharRing ℂ G)] (i : P →* G) (t : CharRing ℂ P) :
    t ∈ peripheralIdeal i ↔ ∀ ρ : G →* SpecialLinearGroup (Fin 2) ℂ,
      RepRing.liftHom (ρ.comp i) (t : RepRing ℂ P) = 0 := by
  rw [forall_liftHom_comp_eq_zero_iff, isNilpotent_iff_eq_zero]
  rfl

/-! ### The unknot -/

/-- The unknot: its group is infinite cyclic, generated by the meridian, and the longitude is
trivial in it, so the homomorphism from the group `ℤ × ℤ` of the boundary torus, with the
meridian as first generator and the longitude as second, is the first projection.  The trace
of the longitude minus `2` lies in the ideal. -/
theorem tr_longitude_sub_two_mem_fst :
    CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ) (1, Multiplicative.ofAdd 1) - 2 ∈
      peripheralIdeal (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ)) :=
  tr_sub_two_mem _ rfl

/-- The trace of the longitude minus `2` is not zero in the character ring of the torus: its
value at the representation sending the meridian to the identity and the longitude to
`diag(2, 1/2)` is `1/2`. -/
theorem tr_longitude_sub_two_ne_zero :
    CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ) (1, Multiplicative.ofAdd 1) - 2 ≠ 0 := by
  intro h
  have h2 := congrArg (fun x : CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ) =>
    ((RepRing.liftHom ((zpowersHom (SpecialLinearGroup (Fin 2) ℂ)
      (sl2Diag (2 : ℂ) 2⁻¹ (by norm_num))).comp
        (MonoidHom.snd (Multiplicative ℤ) (Multiplicative ℤ)))).comp
      (CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ)).val) x) h
  simp only [map_sub, map_zero, map_ofNat, AlgHom.comp_apply, Subalgebra.coe_val] at h2
  rw [CharRing.Sanity.liftHom_tr] at h2
  simp only [MonoidHom.comp_apply, MonoidHom.coe_snd, zpowersHom_apply, toAdd_ofAdd, zpow_one,
    trace_sl2Diag] at h2
  norm_num at h2

/-- The ideal of the unknot is not zero. -/
theorem peripheralIdeal_fst_ne_bot :
    peripheralIdeal (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ)) ≠ ⊥ := by
  intro h
  have h1 := tr_longitude_sub_two_mem_fst
  rw [h] at h1
  exact tr_longitude_sub_two_ne_zero h1

/-- The ideal of the unknot consists exactly of the elements of the character ring of the torus
that vanish at the representations sending the meridian to any matrix `A` and the longitude to
the identity, the restrictions of the representations of the knot group. -/
theorem mem_peripheralIdeal_fst_iff (t : CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ)) :
    t ∈ peripheralIdeal (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ)) ↔
      ∀ A : SpecialLinearGroup (Fin 2) ℂ,
        RepRing.liftHom ((zpowersHom (SpecialLinearGroup (Fin 2) ℂ) A).comp
          (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ)))
            (t : RepRing ℂ (Multiplicative ℤ × Multiplicative ℤ)) = 0 := by
  have : IsReduced (CharRing ℂ (Multiplicative ℤ)) :=
    isReduced_of_injective (CharRing.equivPolynomial ℂ) (CharRing.equivPolynomial ℂ).injective
  rw [mem_peripheralIdeal_iff_of_isReduced]
  constructor
  · intro h A
    exact h (zpowersHom (SpecialLinearGroup (Fin 2) ℂ) A)
  · intro h ρ
    have h1 := h (ρ (Multiplicative.ofAdd 1))
    have h2 : zpowersHom (SpecialLinearGroup (Fin 2) ℂ) (ρ (Multiplicative.ofAdd 1)) = ρ :=
      (zpowersHom (SpecialLinearGroup (Fin 2) ℂ)).apply_symm_apply ρ
    rw [h2] at h1
    exact h1

/-- The unknot as a knot of the 3-sphere: for every peripheral pair `(μ, ℓ)` of the great
circle, the trace of the longitude minus `2` lies in the ideal of the homomorphism from the
group `ℤ × ℤ` of the boundary torus that sends the two generators to `μ` and `ℓ`. -/
theorem tr_longitude_sub_two_mem_of_isPeripheralPair_greatCircle
    {x₀ : Knot.SphereTube.greatCircle.complement}
    {μ ℓ : FundamentalGroup Knot.SphereTube.greatCircle.complement x₀}
    (h : Knot.IsPeripheralPair Knot.SphereTube.greatCircle μ ℓ) :
    CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ) (1, Multiplicative.ofAdd 1) - 2 ∈
      peripheralIdeal ((zpowersHom (FundamentalGroup Knot.SphereTube.greatCircle.complement x₀)
        μ).noncommCoprod (zpowersHom (FundamentalGroup Knot.SphereTube.greatCircle.complement x₀) ℓ)
        fun m n => h.commute.zpow_zpow (Multiplicative.toAdd m) (Multiplicative.toAdd n)) := by
  have e : μ ^ (0 : ℤ) * ℓ ^ (1 : ℤ) = 1 := by
    rw [((Knot.SphereTube.isPeripheralPair_greatCircle_iff μ ℓ).1 h).2, zpow_zero, _root_.one_zpow,
      one_mul]
  exact tr_sub_two_mem _ e

/-! ### The trefoil knot -/

section Trefoil

open Knot Knot.TorusKnotTube

/-- The trefoil knot `T(2, 3)`: for every peripheral pair `(μ, ℓ)`, the homomorphism from the
group `ℤ × ℤ` of the boundary torus that sends the two generators to `μ` and `ℓ` is injective,
so that no two distinct elements of the torus group have the same image in the knot group. -/
theorem injective_noncommCoprod_of_isPeripheralPair_trefoil
    {x₀ : (torusKnot 2 3 (by decide)).complement}
    {μ ℓ : FundamentalGroup (torusKnot 2 3 _).complement x₀}
    (h : IsPeripheralPair (torusKnot 2 3 _) μ ℓ) :
    Function.Injective ((zpowersHom (FundamentalGroup (torusKnot 2 3 _).complement x₀)
      μ).noncommCoprod (zpowersHom (FundamentalGroup (torusKnot 2 3 _).complement x₀) ℓ)
      fun m n => h.commute.zpow_zpow (Multiplicative.toAdd m) (Multiplicative.toAdd n)) := by
  rw [injective_iff_map_eq_one]
  rintro ⟨m, n⟩ hmn
  have hmn' : μ ^ (Multiplicative.toAdd m) * ℓ ^ (Multiplicative.toAdd n) = 1 := hmn
  rw [zpow_mul_zpow_eq_one_iff_of_isPeripheralPair_trefoil h] at hmn'
  exact Prod.ext hmn'.1 hmn'.2

/-- The trefoil knot `T(2, 3)`: for every peripheral pair `(μ, ℓ)`, the element
`((tr μ⁶ℓ)² - 4) (tr ℓ - 2)` of the character ring of the torus lies in the ideal.  In the
knot group `⟨x, y | x y x = y x y⟩` the element `μ⁶ℓ = (x y x)²` is central and the longitude
`ℓ = x⁻³ y x y⁻¹ x y` is the commutator of `x⁻¹ y` and `x y⁻¹`. -/
theorem tr_sq_sub_four_mul_tr_longitude_sub_two_mem_of_isPeripheralPair_trefoil
    {x₀ : (torusKnot 2 3 (by decide)).complement}
    {μ ℓ : FundamentalGroup (torusKnot 2 3 _).complement x₀}
    (h : IsPeripheralPair (torusKnot 2 3 _) μ ℓ) :
    (CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ)
          (Multiplicative.ofAdd 6, Multiplicative.ofAdd 1) ^ 2 - 4) *
        (CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ) (1, Multiplicative.ofAdd 1) - 2) ∈
      peripheralIdeal ((zpowersHom (FundamentalGroup (torusKnot 2 3 _).complement x₀)
        μ).noncommCoprod (zpowersHom (FundamentalGroup (torusKnot 2 3 _).complement x₀) ℓ)
        fun m n => h.commute.zpow_zpow (Multiplicative.toAdd m) (Multiplicative.toAdd n)) := by
  obtain ⟨x, y, hxy, -, hμ, hℓ⟩ := exists_braid_presentation_of_isPeripheralPair_trefoil h
  have e1 : μ ^ (6 : ℤ) * ℓ ^ (1 : ℤ) = (x * y * x) ^ 2 := by
    rw [← pow_six_mul_word_of_braid hxy, zpow_one, zpow_ofNat, hμ, hℓ]
  have e2 : μ ^ (0 : ℤ) * ℓ ^ (1 : ℤ) = x⁻¹ * y * (x * y⁻¹) * (x⁻¹ * y)⁻¹ * (x * y⁻¹)⁻¹ := by
    rw [← word_eq_commutator_of_braid hxy, zpow_one, zpow_zero, one_mul, hℓ]
  have hg : Commute (μ ^ (6 : ℤ) * ℓ ^ (1 : ℤ)) (x⁻¹ * y) := by
    rw [e1]
    exact (commute_sq_left_of_braid hxy).inv_right.mul_right (commute_sq_right_of_braid hxy)
  have hh : Commute (μ ^ (6 : ℤ) * ℓ ^ (1 : ℤ)) (x * y⁻¹) := by
    rw [e1]
    exact (commute_sq_left_of_braid hxy).mul_right (commute_sq_right_of_braid hxy).inv_right
  exact tr_sq_sub_four_mul_tr_sub_two_mem _ hg hh e2

/-- The element `((tr μ⁶ℓ)² - 4) (tr ℓ - 2)` is not zero in the character ring of the torus: its
value at the representation sending the meridian to the identity and the longitude to
`diag(2, 1/2)` is `9/8`. -/
theorem tr_sq_sub_four_mul_tr_longitude_sub_two_ne_zero :
    (CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ)
          (Multiplicative.ofAdd 6, Multiplicative.ofAdd 1) ^ 2 - 4) *
        (CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ) (1, Multiplicative.ofAdd 1) - 2) ≠
      0 := by
  intro h
  have h2 := congrArg (fun x : CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ) =>
    ((RepRing.liftHom ((zpowersHom (SpecialLinearGroup (Fin 2) ℂ)
      (sl2Diag (2 : ℂ) 2⁻¹ (by norm_num))).comp
        (MonoidHom.snd (Multiplicative ℤ) (Multiplicative ℤ)))).comp
      (CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ)).val) x) h
  simp only [map_sub, map_mul, map_pow, map_zero, map_ofNat, AlgHom.comp_apply,
    Subalgebra.coe_val] at h2
  rw [CharRing.Sanity.liftHom_tr, CharRing.Sanity.liftHom_tr] at h2
  simp only [MonoidHom.comp_apply, MonoidHom.coe_snd, zpowersHom_apply, toAdd_ofAdd, zpow_one,
    trace_sl2Diag] at h2
  norm_num at h2

/-- The ideal of the trefoil knot is not zero, although the homomorphism from the torus group is
injective: the ideal is not generated by the differences of the traces of elements with the
same image. -/
theorem peripheralIdeal_ne_bot_of_isPeripheralPair_trefoil
    {x₀ : (torusKnot 2 3 (by decide)).complement}
    {μ ℓ : FundamentalGroup (torusKnot 2 3 _).complement x₀}
    (h : IsPeripheralPair (torusKnot 2 3 _) μ ℓ) :
    peripheralIdeal ((zpowersHom (FundamentalGroup (torusKnot 2 3 _).complement x₀)
      μ).noncommCoprod (zpowersHom (FundamentalGroup (torusKnot 2 3 _).complement x₀) ℓ)
      fun m n => h.commute.zpow_zpow (Multiplicative.toAdd m) (Multiplicative.toAdd n)) ≠ ⊥ := by
  intro hbot
  have h1 := tr_sq_sub_four_mul_tr_longitude_sub_two_mem_of_isPeripheralPair_trefoil h
  rw [hbot] at h1
  exact tr_sq_sub_four_mul_tr_longitude_sub_two_ne_zero h1

/-- The trefoil knot `T(2, 3)`, against the unknot: for every peripheral pair `(μ, ℓ)`, the trace
of the longitude minus `2` does not lie in the ideal.  The representation of the knot group
`⟨x, y | x y x = y x y⟩` with `x ↦ [[2, 1], [0, 1/2]]` and `y ↦ [[2, 0], [-13/4, 1/2]]` sends the
longitude `x⁻³ y x y⁻¹ x y` to a matrix of trace `-4097/64`. -/
theorem tr_longitude_sub_two_notMem_of_isPeripheralPair_trefoil
    {x₀ : (torusKnot 2 3 (by decide)).complement}
    {μ ℓ : FundamentalGroup (torusKnot 2 3 _).complement x₀}
    (h : IsPeripheralPair (torusKnot 2 3 _) μ ℓ) :
    CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ) (1, Multiplicative.ofAdd 1) - 2 ∉
      peripheralIdeal ((zpowersHom (FundamentalGroup (torusKnot 2 3 _).complement x₀)
        μ).noncommCoprod (zpowersHom (FundamentalGroup (torusKnot 2 3 _).complement x₀) ℓ)
        fun m n => h.commute.zpow_zpow (Multiplicative.toAdd m) (Multiplicative.toAdd n)) := by
  obtain ⟨x, y, hxy, huniv, hμ, hℓ⟩ := exists_braid_presentation_of_isPeripheralPair_trefoil h
  obtain ⟨X, Y, hXY, htr⟩ := exists_braid_pair_trace
  obtain ⟨ρ, ⟨hρx, hρy⟩, -⟩ := huniv (SpecialLinearGroup (Fin 2) ℂ) X Y hXY
  refine tr_sub_two_notMem _ ρ ?_
  have e : μ ^ (0 : ℤ) * ℓ ^ (1 : ℤ) = x ^ (-3 : ℤ) * y * x * y⁻¹ * x * y := by
    rw [zpow_one, zpow_zero, one_mul, hℓ]
  have e' : ρ (μ ^ (0 : ℤ) * ℓ ^ (1 : ℤ)) = X ^ (-3 : ℤ) * Y * X * Y⁻¹ * X * Y := by
    rw [e, map_mul, map_mul, map_mul, map_mul, map_mul, map_zpow, map_inv, hρx, hρy]
  show (ρ (μ ^ (0 : ℤ) * ℓ ^ (1 : ℤ))).1.trace ≠ 2
  rw [e', htr]
  norm_num

/-- The trefoil knot has a peripheral pair at every base point of its complement
(`Knot.exists_isPeripheralPair`), so the two statements above are not empty: for some peripheral
pair the ideal is not zero and does not contain the trace of the longitude minus `2`. -/
theorem exists_isPeripheralPair_peripheralIdeal_trefoil
    (x₀ : (torusKnot 2 3 (by decide)).complement) :
    ∃ (μ ℓ : FundamentalGroup (torusKnot 2 3 (by decide)).complement x₀)
      (h : IsPeripheralPair (torusKnot 2 3 (by decide)) μ ℓ),
      peripheralIdeal ((zpowersHom (FundamentalGroup (torusKnot 2 3 (by decide)).complement x₀)
        μ).noncommCoprod
        (zpowersHom (FundamentalGroup (torusKnot 2 3 (by decide)).complement x₀) ℓ)
        fun m n => h.commute.zpow_zpow (Multiplicative.toAdd m) (Multiplicative.toAdd n)) ≠ ⊥ ∧
      CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ) (1, Multiplicative.ofAdd 1) - 2 ∉
        peripheralIdeal ((zpowersHom
          (FundamentalGroup (torusKnot 2 3 (by decide)).complement x₀) μ).noncommCoprod
          (zpowersHom (FundamentalGroup (torusKnot 2 3 (by decide)).complement x₀) ℓ)
          fun m n => h.commute.zpow_zpow (Multiplicative.toAdd m) (Multiplicative.toAdd n)) := by
  obtain ⟨μ, ℓ, h⟩ := Knot.exists_isPeripheralPair (torusKnot 2 3 (by decide)) x₀
  exact ⟨μ, ℓ, h, peripheralIdeal_ne_bot_of_isPeripheralPair_trefoil h,
    tr_longitude_sub_two_notMem_of_isPeripheralPair_trefoil h⟩

end Trefoil

end CharacterVariety.PeripheralIdealSanity
