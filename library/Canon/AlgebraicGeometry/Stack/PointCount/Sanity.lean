import Canon.AlgebraicGeometry.Stack.PointCount
import Canon.AlgebraicTopology.TQFT.FiniteGauge
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Module.PUnit
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace PointCountSanity

open CategoryTheory MulAction MulAction.FrobeniusData

section ActionGroupoid

variable {G : Type*} {X : Type*} [Group G] [MulAction G X]

/-- Two points are isomorphic in the action groupoid iff they lie in the same orbit. -/
theorem isIsomorphic_objEquiv_iff (a b : X) :
    IsIsomorphic (ActionCategory.objEquiv G X a) (ActionCategory.objEquiv G X b) ↔
      orbitRel G X a b := by
  rw [orbitRel_apply, mem_orbit_iff]
  constructor
  · rintro ⟨e⟩
    exact ⟨e.inv.val, e.inv.2⟩
  · rintro ⟨g, hg⟩
    let f : ActionCategory.objEquiv G X b ⟶ ActionCategory.objEquiv G X a := ⟨g, hg⟩
    exact ⟨((Groupoid.isoEquivHom _ _).symm f).symm⟩

/-- The automorphism group of a point of the action groupoid is its stabiliser. -/
theorem natCard_end_objEquiv (a : X) :
    Nat.card (ActionCategory.objEquiv G X a ⟶ ActionCategory.objEquiv G X a) =
      Nat.card (stabilizer G a) :=
  Nat.card_congr
    { toFun := fun f => ⟨f.val, mem_stabilizer_iff.2 f.2⟩
      invFun := fun g => ⟨g.1, (mem_stabilizer_iff.1 g.2 : g.1 • a = a)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The orbit-stabiliser computation of a weighted sum over the isomorphism classes of a
finite action groupoid, `Σ_{[x]} w x / |Stab x| = (Σ_x w x) / |G|`. -/
theorem finsum_lift_actionCategory {K : Type*} [Field K] [CharZero K] [Finite G] [Finite X]
    (w : X → K) (hw : ∀ (g : G) (x : X), w (g • x) = w x) (f : ActionCategory G X → K)
    (hf : ∀ a : X, f (ActionCategory.objEquiv G X a) = w a / Nat.card (stabilizer G a))
    (hlift : ∀ a b, IsIsomorphic a b → f a = f b) :
    ∑ᶠ c : Quotient (isIsomorphicSetoid (ActionCategory G X)),
        Quotient.lift (s := isIsomorphicSetoid (ActionCategory G X)) f hlift c =
      (∑ᶠ x : X, w x) / Nat.card G := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite X
  have := Fintype.ofFinite (orbitRel.Quotient G X)
  let e : orbitRel.Quotient G X ≃ Quotient (isIsomorphicSetoid (ActionCategory G X)) :=
    Quotient.congr (ActionCategory.objEquiv G X) fun a b => (isIsomorphic_objEquiv_iff a b).symm
  rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Equiv.sum_comp (selfEquivSigmaOrbits G X).symm w, Fintype.sum_sigma, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hinner : ∀ t : orbit G ω.out, w ((selfEquivSigmaOrbits G X).symm ⟨ω, t⟩) = w ω.out := by
    rintro ⟨_, g, rfl⟩
    exact hw g _
  have hω : e ω = Quotient.mk _ (ActionCategory.objEquiv G X ω.out) := by
    rw [← Quotient.congr_mk (ActionCategory.objEquiv G X)
      (fun a b => (isIsomorphic_objEquiv_iff a b).symm), Quotient.out_eq]
  simp only [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
  rw [hω]
  refine (hf ω.out).trans ?_
  have : Nonempty (orbit G ω.out) := ⟨⟨ω.out, mem_orbit_self _⟩⟩
  have : Nonempty (stabilizer G ω.out) := ⟨1⟩
  have hcard : Nat.card (stabilizer G ω.out) * Nat.card (orbit G ω.out) = Nat.card G := by
    rw [Nat.card_coe_set_eq (orbit G ω.out), ← index_stabilizer, Subgroup.card_mul_index]
  have hS : (Nat.card (stabilizer G ω.out) : K) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hO : (Nat.card (orbit G ω.out) : K) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [← hcard, Nat.cast_mul, div_eq_div_iff hS (mul_ne_zero hS hO)]
  ring

/-- Characterisation of the groupoid cardinality: the action groupoid of a finite group acting on
a finite set has cardinality `|X| / |G|` (orbit counting).
Catalogue: nt-not-groupoid-cardinality. -/
theorem card_actionCategory [Finite G] [Finite X] :
    Groupoid.ratCard (ActionCategory G X) = Nat.card X / Nat.card G := by
  classical
  have := Fintype.ofFinite X
  have h1 : ∑ᶠ _ : X, (1 : ℚ) = Nat.card X := by
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
      nsmul_eq_mul, mul_one]
  have h := finsum_lift_actionCategory (K := ℚ) (G := G) (fun _ : X => (1 : ℚ)) (fun _ _ => rfl)
    (fun x : ActionCategory G X => ((Nat.card (x ⟶ x) : ℚ))⁻¹)
    (fun a => by simp only [one_div, natCard_end_objEquiv])
    (fun _ _ h => by obtain ⟨e⟩ := h; rw [Nat.card_congr (e.homCongr e)])
  rw [h1] at h
  exact h

/-- Degenerate case: the classifying groupoid `BG = [pt/G]` of a finite group has cardinality
`1 / |G|`, not `|G|`.
Catalogue: nt-not-groupoid-cardinality. -/
theorem card_classifying [Finite G] [Unique X] :
    Groupoid.ratCard (ActionCategory G X) = (Nat.card G : ℚ)⁻¹ := by
  rw [card_actionCategory, Nat.card_unique, Nat.cast_one, one_div]

/-- Degenerate case: the empty groupoid has cardinality `0`.
Catalogue: nt-not-groupoid-cardinality. -/
theorem card_empty [Finite G] [IsEmpty X] : Groupoid.ratCard (ActionCategory G X) = 0 := by
  rw [card_actionCategory, Nat.card_of_isEmpty, Nat.cast_zero, zero_div]

end ActionGroupoid

section Point

variable {P : Type*} {M : Type*} [Group P] [MulAction P M]

/-- For `X = [pt/P]` the fixed pairs are the elements of `P`. -/
def fixedPairPointEquiv [Unique M] (F : FrobeniusData P M) : F.FixedPair ≃ P where
  toFun x := x.p
  invFun p := ⟨default, p, Subsingleton.elim _ _⟩
  left_inv _ := FixedPair.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl

/-- Test of `nt-not-groupoid-cardinality` (Ngô, Ex. 8.1.7): for a finite group `P` acting on a
point, with any Frobenius, the fixed-point groupoid of `[pt/P]` has cardinality `1`, not `|P|`
and not `1/|P|`.
Catalogue: nt-not-groupoid-cardinality. -/
theorem card_fixedPointGroupoid_point [Finite P] [Unique M] (F : FrobeniusData P M) :
    Groupoid.ratCard F.FixedPointGroupoid = 1 := by
  have : Finite F.FixedPair := Finite.of_equiv P (fixedPairPointEquiv F).symm
  have : Nonempty P := ⟨1⟩
  rw [card_actionCategory, Nat.card_congr (fixedPairPointEquiv F), div_self]
  exact Nat.cast_ne_zero.2 Nat.card_pos.ne'

/-- Degenerate case: for the trivial group, the objects of `X(k)` are the `σ`-fixed points of `M`.
Catalogue: nt-def-frobenius-fixed-point-groupoid-x-k. -/
theorem fixedPair_trivialGroup [Subsingleton P] (F : FrobeniusData P M) :
    Nonempty (F.FixedPair ≃ {m : M // F.onSet m = m}) :=
  ⟨{ toFun x := ⟨x.m, by
      simpa only [Subsingleton.elim x.p 1, one_smul] using x.fixed⟩
     invFun m := ⟨m.1, 1, by simpa only [one_smul] using m.2⟩
     left_inv x := FixedPair.ext rfl (Subsingleton.elim _ _)
     right_inv _ := rfl }⟩

/-- The cast `ℚ → K` commutes with `finsum`. -/
theorem ratCast_finsum {α K : Type*} [Field K] [CharZero K] (g : α → ℚ) :
    ((∑ᶠ a, g a : ℚ) : K) = ∑ᶠ a, (g a : K) :=
  (Rat.castHom K).toAddMonoidHom.map_finsum_of_injective (Rat.castHom K).injective g

/-- A `finsum` over the isomorphism classes of a groupoid, written as a sum of a lift. -/
theorem finsum_eq_finsum_lift {C : Type*} [Groupoid C] {K : Type*} [AddCommMonoid K]
    (g : Quotient (isIsomorphicSetoid C) → K) :
    ∑ᶠ c, g c = ∑ᶠ c : Quotient (isIsomorphicSetoid C),
      Quotient.lift (s := isIsomorphicSetoid C) (fun x => g (Quotient.mk _ x))
        (fun _ _ h => congrArg g (Quotient.sound h)) c :=
  finsum_congr fun c => Quotient.inductionOn c fun _ => rfl

/-- For the trivial character, the
`κ`-weighted point count is the groupoid cardinality.
Catalogue: nt-def-weighted-point-count-of-a-groupoid. -/
theorem weightedPointCount_one {K : Type*} [Field K] [CharZero K] (F : FrobeniusData P M) :
    F.weightedPointCount (1 : P →* Kˣ) (MonoidHom.one_comp _) =
      ((Groupoid.ratCard F.FixedPointGroupoid : ℚ) : K) := by
  unfold weightedPointCount Groupoid.ratCard
  rw [ratCast_finsum]
  refine finsum_congr fun c => Quotient.inductionOn c fun x => ?_
  show ((((1 : P →* Kˣ) (ActionCategory.back x).p : Kˣ) : K) / (Nat.card (x ⟶ x) : K)) =
    ((((Nat.card (x ⟶ x) : ℚ))⁻¹ : ℚ) : K)
  simp only [MonoidHom.one_apply, Units.val_one, one_div, Rat.cast_inv, Rat.cast_natCast]

/-- Orthogonality: for `X = [pt/P]` with `P` finite and a nontrivial `σ`-invariant character
`κ`, the `κ`-weighted point count vanishes (while the plain count is `1`).
Catalogue: nt-def-weighted-point-count-of-a-groupoid. -/
theorem weightedPointCount_point_eq_zero {K : Type*} [Field K] [CharZero K] [Finite P] [Unique M]
    (F : FrobeniusData P M) (κ : P →* Kˣ) (hκ : κ.comp F.onGroup = κ) (hne : κ ≠ 1) :
    F.weightedPointCount κ hκ = 0 := by
  classical
  have := Fintype.ofFinite P
  have : Finite F.FixedPair := Finite.of_equiv P (fixedPairPointEquiv F).symm
  have hne' : (Units.coeHom K).comp κ ≠ 1 := fun h =>
    hne (MonoidHom.ext fun p => Units.ext (by
      simpa only [MonoidHom.one_apply, Units.val_one, Units.val_eq_one, MonoidHom.coe_comp,
        Function.comp_apply, Units.coeHom_apply] using DFunLike.congr_fun h p))
  have hsum : ∑ p : P, ((κ p : Kˣ) : K) = 0 := sum_hom_units_eq_zero _ hne'
  have hrep : ∀ p : P, ((κ ((fixedPairPointEquiv F).symm p).p : Kˣ) : K) = κ p := fun _ => rfl
  unfold weightedPointCount
  refine (finsum_eq_finsum_lift _).trans ((finsum_lift_actionCategory (G := P)
    (fun x : F.FixedPair => ((κ x.p : Kˣ) : K)) ?_ _ ?_ _).trans ?_)
  · intro g x
    show ((κ (g • x).p : Kˣ) : K) = κ x.p
    have hσ : κ (F.onGroup g) = κ g := DFunLike.congr_fun hκ g
    rw [smul_p, map_mul, map_mul, map_inv, hσ, mul_right_comm, mul_inv_cancel, one_mul]
  · intro a
    show ((κ a.p : Kˣ) : K) / (Nat.card (ActionCategory.objEquiv P F.FixedPair a ⟶
      ActionCategory.objEquiv P F.FixedPair a) : K) = _
    rw [natCard_end_objEquiv]
  · rw [← finsum_comp_equiv (fixedPairPointEquiv F).symm, finsum_eq_sum_of_fintype]
    simp only [hrep, hsum, zero_div]

/-- Characterisation of `cl`: it is constant on isomorphism classes in the strong sense that the
class of `x` is the `σ`-conjugacy class of `p'` for every object `(m', p')` isomorphic to `x`
(isomorphic objects have `σ`-conjugate `p`, through `p' = h p σ(h)⁻¹`).
Catalogue: nt-def-weighted-point-count-of-a-groupoid. -/
theorem cl_eq_of_iso (F : FrobeniusData P M) {x y : F.FixedPointGroupoid} (e : x ≅ y) :
    F.cl (Quotient.mk _ x) =
      Quotient.mk (orbitRel P _) (TwistedConj.of F.onGroup (ActionCategory.back y).p) :=
  Quotient.sound (orbitRel_apply.2 (mem_orbit_iff.2 ⟨e.inv.val, congrArg FixedPair.p e.inv.2⟩))

/-- Characterisation of the pairing: `⟨cl x, κ⟩ = κ p'` for every object `(m', p')` isomorphic
to `x`, so the pairing is constant on isomorphism classes.
Catalogue: nt-def-weighted-point-count-of-a-groupoid. -/
theorem pairing_cl_eq_of_iso {A : Type*} [CommGroup A] (F : FrobeniusData P M) (κ : P →* A)
    (hκ : κ.comp F.onGroup = κ) {x y : F.FixedPointGroupoid} (e : x ≅ y) :
    TwistedConjClasses.pairing κ hκ (F.cl (Quotient.mk _ x)) = κ (ActionCategory.back y).p := by
  rw [cl_eq_of_iso F e]
  rfl

/-- For `X = [pt/P]`, `cl` is a bijection from the isomorphism classes of `X(k)` onto the
`σ`-conjugacy classes of `P`.
Catalogue: nt-def-weighted-point-count-of-a-groupoid. -/
theorem cl_point_bijective [Unique M] (F : FrobeniusData P M) : Function.Bijective F.cl := by
  constructor
  · intro c d hcd
    induction c using Quotient.inductionOn with | h x => ?_
    induction d using Quotient.inductionOn with | h y => ?_
    obtain ⟨h, hh⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact hcd))
    let f : y ⟶ x := ⟨h, FixedPair.ext (Subsingleton.elim _ _) hh⟩
    exact Quotient.sound ⟨((Groupoid.isoEquivHom _ _).symm f).symm⟩
  · intro c
    induction c using Quotient.inductionOn with | h p => ?_
    exact ⟨Quotient.mk _ (ActionCategory.objEquiv P _
      ((fixedPairPointEquiv F).symm ((TwistedConj.of F.onGroup).symm p))), rfl⟩

end Point

section Agreement

open scoped ENNReal

/-- `1 / |T|` in `ℚ` and `1 / |T|` in `ℝ≥0∞` (with `ENat.card`) agree for nonempty `T`,
also when `T` is infinite (both are `0`). -/
theorem ofReal_natCard_inv (T : Type*) [Nonempty T] :
    ENNReal.ofReal (((Nat.card T : ℚ)⁻¹ : ℚ) : ℝ) = ((ENat.card T : ℕ∞) : ℝ≥0∞)⁻¹ := by
  rcases finite_or_infinite T with hT | hT
  · have hpos : (0 : ℝ) < Nat.card T := Nat.cast_pos.2 Nat.card_pos
    rw [ENat.card_eq_coe_natCard, ENat.toENNReal_coe, Rat.cast_inv, Rat.cast_natCast,
      ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_natCast]
  · rw [ENat.card_eq_top_of_infinite, ENat.toENNReal_top, ENNReal.inv_top,
      Nat.card_eq_zero_of_infinite, Nat.cast_zero, inv_zero, Rat.cast_zero, ENNReal.ofReal_zero]

/-- Agreement of `Groupoid.ratCard` with the `ℝ≥0∞`-valued groupoid cardinality
`CategoryTheory.Groupoid.card` of `Canon.AlgebraicTopology.TQFT.FiniteGauge`: for a groupoid with
finitely many isomorphism classes, `ENNReal.ofReal |C| = Groupoid.card C`. Finite automorphism
groups are not needed: a class with infinite automorphism group contributes `0` to both.
Catalogue: nt-not-groupoid-cardinality. -/
theorem ofReal_ratCard_eq_card (C : Type*) [Groupoid C]
    [Finite (Quotient (isIsomorphicSetoid C))] :
    ENNReal.ofReal (Groupoid.ratCard C : ℝ) = Groupoid.card C := by
  classical
  have := Fintype.ofFinite (Quotient (isIsomorphicSetoid C))
  have hterm : ∀ c : Quotient (isIsomorphicSetoid C),
      Quotient.lift (s := isIsomorphicSetoid C) (fun x : C => ((Nat.card (x ⟶ x) : ℚ))⁻¹)
        (fun _ _ h => by obtain ⟨e⟩ := h; rw [Nat.card_congr (e.homCongr e)]) c =
        ((Nat.card (c.out ⟶ c.out) : ℚ))⁻¹ := fun c => by
    conv_lhs => rw [← Quotient.out_eq c]
    rfl
  unfold Groupoid.ratCard Groupoid.card
  rw [finsum_eq_sum_of_fintype, tsum_fintype, Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun c _ => ?_
    have : Nonempty (c.out ⟶ c.out) := ⟨𝟙 _⟩
    rw [hterm]
    exact ofReal_natCard_inv _
  · intro c _
    rw [hterm]
    positivity

end Agreement

section Examples

/-- The cyclic group of order 3, written multiplicatively. -/
abbrev C3 := Multiplicative (ZMod 3)

/-- A generator of `C3`. -/
def gen : C3 := Multiplicative.ofAdd 1

/-- The Frobenius on `[pt/C3]` acting on `C3` by inversion. -/
def invFrobenius : FrobeniusData C3 Unit where
  onGroup := invMonoidHom
  onSet := id
  map_smul _ _ := Subsingleton.elim _ _

/-- The object `(pt, p)` of the fixed-point groupoid of `[pt/C3]`. -/
def pt (p : C3) : invFrobenius.FixedPair := ⟨(), p, Subsingleton.elim _ _⟩

/-- The morphisms of `X(k)` act by twisted conjugation `p ↦ h p σ(h)⁻¹`. For `σ` the inversion on
`ℤ/3`, the element `h = gen` is a morphism `(pt, 1) ⟶ (pt, gen²)`. Plain conjugation would
give `(pt, 1)`, and the other side `σ(h) p h⁻¹` would give `(pt, gen⁻²)`.
Catalogue: nt-def-frobenius-fixed-point-groupoid-x-k. -/
theorem exists_hom_twisted :
    ∃ f : (ActionCategory.objEquiv C3 _ (pt 1) : invFrobenius.FixedPointGroupoid) ⟶
        ActionCategory.objEquiv C3 _ (pt (gen * gen)), f.val = gen := by
  have h : gen • pt 1 = pt (gen * gen) :=
    FixedPair.ext (Subsingleton.elim _ _)
      (show gen * 1 * (invMonoidHom gen)⁻¹ = gen * gen by
        simp only [mul_one, invMonoidHom_apply, inv_inv])
  exact ⟨⟨gen, h⟩, rfl⟩

/-- `C3` acting on itself by left translation, with `σ = id` on the group and `σ` the right
translation by `gen` on the set. -/
def translFrobenius : FrobeniusData C3 C3 where
  onGroup := MonoidHom.id C3
  onSet m := m * gen
  map_smul p m := by simp only [smul_eq_mul, mul_assoc, MonoidHom.id_apply]

/-- The fixed-point condition is `p • σ m = m`. For `σ m = m * gen` this forces `p = gen⁻¹` on
every object. The other side, `σ m = p • m`, would force `p = gen`.
Catalogue: nt-def-frobenius-fixed-point-groupoid-x-k. -/
theorem fixedPair_transl_p (x : translFrobenius.FixedPair) : x.p = gen⁻¹ := by
  have h := x.fixed
  simp only [translFrobenius, smul_eq_mul] at h
  have h2 : x.m * (x.p * gen) = x.m * 1 := by
    rw [mul_one, mul_left_comm]
    exact h
  exact eq_inv_of_mul_eq_one_left (mul_left_cancel h2)

end Examples

section GmA1Witness

namespace GmA1

/-- An algebraic closure `𝔽̄₃` of `𝔽₃`. -/
abbrev Fbar3 := AlgebraicClosure (ZMod 3)

/-- The Frobenius `x ↦ x³` of `𝔽̄₃` acting on `𝔾_m(𝔽̄₃)` and `𝔸¹(𝔽̄₃)`, compatibly with
the action of `𝔾_m` on `𝔸¹` by multiplication.
Catalogue: nt-def-frobenius-fixed-point-groupoid-x-k. -/
noncomputable def frobGmA1 : FrobeniusData Fbar3ˣ Fbar3 where
  onGroup := Units.map (frobenius Fbar3 3).toMonoidHom
  onSet := frobenius Fbar3 3
  map_smul p m := by
    simp only [Units.smul_def, smul_eq_mul, map_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_coe]

end GmA1

/-- The `𝔽₃`-point `(1, 1)` of `[𝔸¹/𝔾_m]` over `𝔽₃`: the point `1 ∈ 𝔸¹(𝔽₃)` with the trivial
twist, an object of the Frobenius-fixed-point groupoid `X(𝔽₃)` of the action of the infinite
group `𝔽̄₃ˣ` on `𝔽̄₃` with the genuine Frobenius `x ↦ x³`.
Catalogue: nt-def-frobenius-fixed-point-groupoid-x-k. -/
noncomputable def onePtGmA1_prepWitness : GmA1.frobGmA1.FixedPair where
  m := 1
  p := 1
  fixed := by simp [GmA1.frobGmA1]

end GmA1Witness

section QuotientGroupoid

variable {G : Type*} {X : Type*} [Group G] [MulAction G X]

/-- Agreement of Mathlib's `CategoryTheory.ActionCategory G X` with the quotient groupoid
`[X/G]` of Ngô §8.1.2: its objects are the points of `X` (through `ActionCategory.objEquiv`),
`Hom(m₁, m₂)` is the transporter `{p ∈ G | p • m₁ = m₂}`, the identity is `1`, and composition
is multiplication in `G` (`(f ≫ g) = g * f`, as for a left action).
Catalogue: nt-def-quotient-groupoid-of-a-group-action. -/
theorem actionCategory_agreement (a b : X) :
    (ActionCategory.objEquiv G X a ⟶ ActionCategory.objEquiv G X b) =
        {p : G // p • a = b} ∧
      Subtype.val (𝟙 (ActionCategory.objEquiv G X a)) = (1 : G) ∧
      ∀ (c : X) (f : ActionCategory.objEquiv G X a ⟶ ActionCategory.objEquiv G X b)
        (g : ActionCategory.objEquiv G X b ⟶ ActionCategory.objEquiv G X c),
        (f ≫ g).val = g.val * f.val :=
  ⟨ActionCategory.hom_as_subtype (M := G) (X := X) _ _, ActionCategory.id_val _,
    fun _ f g => ActionCategory.comp_val f g⟩

end QuotientGroupoid

end PointCountSanity
