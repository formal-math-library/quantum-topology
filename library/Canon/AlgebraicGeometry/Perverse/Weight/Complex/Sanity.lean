import Canon.AlgebraicGeometry.Perverse.Weight.Complex
import Canon.AlgebraicGeometry.Perverse.Weight.Pure.Sanity
import Canon.AlgebraicGeometry.Perverse.IntersectionCohomology.Sanity
import Mathlib.Algebra.Homology.SingleHomology

namespace WeightComplexSanity

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme Triangulated
open WeightBasicSanity WeightPureSanity

/-- A zero representation has a subsingleton underlying space. -/
theorem subsingleton_of_isZero {k G : Type} [Field k] [Monoid G] {A : Rep.{0} k G}
    (h : IsZero A) : Subsingleton A := by
  refine ⟨fun a b => ?_⟩
  have e := h.eq_of_src (𝟙 A) 0
  have ha : a = 0 := by simpa using congrArg (fun f : A ⟶ A => f.hom a) e
  have hb : b = 0 := by simpa using congrArg (fun f : A ⟶ A => f.hom b) e
  rw [ha, hb]

/-- Eigenvalues of `ρ g` are transported along isomorphisms of representations. -/
theorem hasEigenvalue_of_iso {k G : Type} [Field k] [Monoid G] {A B : Rep.{0} k G} (e : A ≅ B)
    (g : G) {α : k} (h : Module.End.HasEigenvalue (A.ρ g) α) :
    Module.End.HasEigenvalue (B.ρ g) α := by
  obtain ⟨x, hx⟩ := h.exists_hasEigenvector
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := e.hom.hom x)
    ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h0 => hx.2 ?_⟩
  · rw [← Rep.hom_comm_apply, hx.apply_eq_smul, map_smul]
  · have h1 := congrArg (fun y => e.inv.hom y) h0
    simpa using h1

/-- An endomorphism of the zero space has no eigenvalue. -/
theorem not_hasEigenvalue_of_subsingleton {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [Subsingleton V] (f : Module.End k V) (α : k) : ¬ f.HasEigenvalue α := fun h => by
  obtain ⟨x, hx⟩ := h.exists_hasEigenvector
  exact hx.2 (Subsingleton.elim _ _)

/-- The only eigenvalue of `c · id` on a nonzero space is `c`. -/
theorem hasEigenvalue_smul_id_iff {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [Nontrivial V] (c α : k) :
    Module.End.HasEigenvalue (c • LinearMap.id : Module.End k V) α ↔ α = c := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    have h1 : c • x = α • x := by simpa using hx.apply_eq_smul
    exact (smul_left_injective k hx.2 h1).symm
  · rintro rfl
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 (by simp), hx⟩

/-- `q = |𝔽₃| = 3` is a unit of `ℂ`. -/
theorem isUnit_card_zmod_three : IsUnit ((Fintype.card (ZMod 3) : ℕ) : ℂ) := by
  rw [ZMod.card]
  exact isUnit_iff_ne_zero.2 (by norm_num)

/-- The Frobenius of the constant sheaf `ℂ` on a point is the identity. -/
theorem trivial_ρ (g : Multiplicative ℤ) :
    (Rep.trivial ℂ (Multiplicative ℤ) ℂ).ρ g = (1 : ℂ) • LinearMap.id :=
  LinearMap.ext fun v => by simp

/-- The Frobenius of the Tate sheaf `L = ℂ(-1)` over `𝔽₃` is `3`. -/
theorem tateSheaf_ρ_ofAdd_one :
    (Rep.tateSheaf (ZMod 3) isUnit_card_zmod_three 1).ρ (Multiplicative.ofAdd 1) =
      (3 : ℂ) • LinearMap.id := by
  have h := Rep.tateTwist_ρ (ZMod 3) isUnit_card_zmod_three (Rep.trivial ℂ (Multiplicative ℤ) ℂ)
    (-1) (Multiplicative.ofAdd 1)
  unfold Rep.tateSheaf
  rw [neg_neg] at h
  rw [h, trivial_ρ, one_smul]
  congr 1
  simp [ZMod.card]

/-- `ℤ[1/n] ⊆ ℤ[1/nm]` inside `ℚ`. -/
theorem exists_eq_div_pow_mul (n m : ℕ+) (x : ℚ)
    (h : ∃ (a : ℤ) (k : ℕ), x = a / ((n : ℕ) : ℚ) ^ k) :
    ∃ (a : ℤ) (k : ℕ), x = a / (((n * m : ℕ+) : ℕ) : ℚ) ^ k := by
  obtain ⟨a, k, rfl⟩ := h
  refine ⟨a * (m : ℕ) ^ k, k, ?_⟩
  have hm : ((m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast m.ne_zero
  rw [PNat.mul_coe, Nat.cast_mul, mul_pow]
  push_cast
  rw [mul_div_mul_right _ _ (pow_ne_zero k hm)]

/-- On a complex concentrated in degree `d`, the weight bound `w ≤ l` is the bound
`|ι α|² ≤ q^{l+d}` on the eigenvalues of `Fr` on the object in degree `d`.
Catalogue: rt-def-weight-mixed-complex. -/
theorem isWeightLE_single_iff {Λ : Type} [Field Λ] [IsAlgClosed Λ] (ι : Λ →+* ℂ) (q : ℕ)
    (l d : ℤ) (V : Rep.{0} Λ (Multiplicative ℤ)) :
    Rep.IsWeightLE ι q l ((HomologicalComplex.single _ (ComplexShape.up ℤ) d).obj V) ↔
      ∀ α, Module.End.HasEigenvalue (V.ρ (Multiplicative.ofAdd 1)) α →
        ‖ι α‖ ^ 2 ≤ (q : ℝ) ^ (l + d) := by
  constructor
  · intro h α hα
    exact h d α (hasEigenvalue_of_iso
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) d V).symm _ hα)
  · intro h i α hα
    by_cases hi : i = d
    · subst hi
      exact h α (hasEigenvalue_of_iso
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) i V) _ hα)
    · have := subsingleton_of_isZero
        (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) d V i hi)
      exact absurd hα (not_hasEigenvalue_of_subsingleton _ _)

/-- Test (shifts): the constant sheaf `ℂ` placed in degree `d` (i.e. `ℂ[-d]`) on a point over
`𝔽₃` has weight `≤ l` iff `0 ≤ l + d` (Frobenius eigenvalue `1 = 3^{0/2}` in degree `d`).
Catalogue: rt-def-weight-mixed-complex. -/
theorem isWeightLE_single_trivial_iff (l d : ℤ) :
    Rep.IsWeightLE (RingHom.id ℂ) 3 l ((HomologicalComplex.single _ (ComplexShape.up ℤ) d).obj
      (Rep.trivial ℂ (Multiplicative ℤ) ℂ)) ↔ 0 ≤ l + d := by
  rw [isWeightLE_single_iff, trivial_ρ]
  simp only [hasEigenvalue_smul_id_iff, forall_eq, RingHom.id_apply, norm_one, one_pow,
    Nat.cast_ofNat]
  exact one_le_zpow_iff_right₀ (by norm_num)

/-- Test: the constant sheaf on a point has weight `≤ 0` (Frobenius `1` on `H⁰`).
Catalogue: rt-def-weight-mixed-complex. -/
theorem isWeightLE_constant_zero :
    Rep.IsWeightLE (RingHom.id ℂ) 3 0 ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
      (Rep.trivial ℂ (Multiplicative ℤ) ℂ)) :=
  (isWeightLE_single_trivial_iff 0 0).2 le_rfl

/-- Test (normalisation): the Tate sheaf `L` (`Fr = q = 3`) in degree `0` has weight `≤ l` iff
`2 ≤ l`: `|3| = 3^{2/2}`; so it is not of weight `≤ 1`.
Catalogue: rt-def-weight-mixed-complex. -/
theorem isWeightLE_tateSheaf_iff (l : ℤ) :
    Rep.IsWeightLE (RingHom.id ℂ) 3 l ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
      (Rep.tateSheaf (ZMod 3) isUnit_card_zmod_three 1)) ↔ 2 ≤ l := by
  have : Nontrivial (Rep.tateSheaf (ZMod 3) isUnit_card_zmod_three 1) :=
    inferInstanceAs (Nontrivial ℂ)
  rw [isWeightLE_single_iff, tateSheaf_ρ_ofAdd_one]
  simp only [hasEigenvalue_smul_id_iff, forall_eq, RingHom.id_apply, Nat.cast_ofNat, add_zero]
  rw [show ‖(3 : ℂ)‖ ^ 2 = (3 : ℝ) ^ (2 : ℤ) by rw [Complex.norm_ofNat]; norm_num]
  exact zpow_le_zpow_iff_right₀ (by norm_num)

/-- Degenerate: a zero complex (no eigenvalues of `Fr` on any `Hⁱ`) has weight `≤ l` for every
algebraically closed `Λ`, `ι`, `q` and `l`.
Catalogue: rt-def-weight-mixed-complex. -/
theorem isWeightLE_of_isZero {Λ : Type} [Field Λ] [IsAlgClosed Λ] (ι : Λ →+* ℂ) (q : ℕ)
    (l : ℤ) {K : CochainComplex (Rep.{0} Λ (Multiplicative ℤ)) ℤ} (hK : IsZero K) :
    Rep.IsWeightLE ι q l K := fun i α hα => by
  have : Subsingleton (K.homology i) := subsingleton_of_isZero
    ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) i).map_isZero hK)
  exact absurd hα (not_hasEigenvalue_of_subsingleton _ _)

/-- `none ↦ 0`, `some u ↦` the sheaf `ℚ_5` on `Spec 𝔽₃` with Frobenius `u`. -/
noncomputable def sheafOf : Option ℤ_[5]ˣ →
    StrictWeilSheaf (𝟙 specFbarThree) (IsLocalRing.maximalIdeal ℤ_[5]) 5
  | none => zeroSheaf specFbarThree 5
  | some u => pointSheaf u

/-- `Hⁱ` of a graded Weil sheaf (zero differential). -/
noncomputable def pointCohomology (i : ℤ) : Discrete (ℤ → Option ℤ_[5]ˣ) ⥤
    StrictWeilSheaf (𝟙 specFbarThree) (IsLocalRing.maximalIdeal ℤ_[5]) 5 :=
  Discrete.functor fun K => sheafOf (K i)

/-- Verdier duality on a point: `(𝔻K)ⁱ = (K^{-i})^∨`, the Frobenius `u` becoming `u⁻¹`. -/
noncomputable def pointDual : (Discrete (ℤ → Option ℤ_[5]ˣ))ᵒᵖ ⥤ Discrete (ℤ → Option ℤ_[5]ˣ) :=
  (Discrete.opposite _).functor ⋙ Discrete.functor fun K => ⟨fun i => (K (-i)).map (·⁻¹)⟩

/-- The sheaf with Frobenius `u` placed in degree `d`. -/
def concentrated (d : ℤ) (u : ℤ_[5]ˣ) : Discrete (ℤ → Option ℤ_[5]ˣ) :=
  ⟨fun i => if i = d then some u else none⟩

/-- The Tate twist `ℚ_5(-k)` placed in degree `d`. -/
noncomputable abbrev tateComplex (d k : ℤ) : Discrete (ℤ → Option ℤ_[5]ˣ) :=
  concentrated d (natUnit 3 (by norm_num) ^ k)

/-- `Hⁱ` of the sheaf with Frobenius `u` in degree `d`. -/
theorem pointCohomology_concentrated (i d : ℤ) (u : ℤ_[5]ˣ) :
    (pointCohomology i).obj (concentrated d u) =
      if i = d then pointSheaf u else zeroSheaf specFbarThree 5 := by
  show sheafOf (if i = d then some u else none) = _
  split_ifs <;> rfl

/-- The dual of the sheaf with Frobenius `u` in degree `d` is that with `u⁻¹` in degree `-d`. -/
theorem pointDual_concentrated (d : ℤ) (u : ℤ_[5]ˣ) :
    pointDual.obj (op (concentrated d u)) = concentrated (-d) u⁻¹ := by
  apply Discrete.ext
  funext i
  show ((concentrated d u).as (-i)).map (·⁻¹) = (concentrated (-d) u⁻¹).as i
  by_cases h : i = -d
  · subst h
    simp [concentrated]
  · have h' : -i ≠ d := by omega
    simp [concentrated, h, h']

/-- `ℚ_5(-k)[-d]` on `Spec 𝔽₃` is a mixed complex.
Catalogue: rt-def-pure-complex. -/
theorem isMixedComplex_tateComplex (d k : ℤ) :
    IsMixedComplex pointCohomology ℚ_[5] 3 (tateComplex d k) := by
  intro i
  rw [pointCohomology_concentrated]
  split_ifs
  · exact .of_isPunctuallyPure _ (isPunctuallyPure_tateSheaf_iff.2 rfl)
  · exact isMixed_of_subsingleton (subsingleton_stalk_zeroSheaf specFbarThree 5 ℚ_[5]) 3

/-- Non-instance: the sheaf with Frobenius `2` (no integer weight for `q = 3`), placed in ANY
degree `d`, is not a mixed complex.
Catalogue: rt-def-pure-complex. -/
theorem not_isMixedComplex_concentrated_two (d : ℤ) :
    ¬ IsMixedComplex pointCohomology ℚ_[5] 3 (concentrated d (natUnit 2 (by norm_num))) := by
  intro h
  have h2 := h d
  rw [pointCohomology_concentrated, if_pos rfl] at h2
  exact not_isMixed_pointSheaf_two h2

/-- Test (shifts and twists): `ℚ_5(-k)[-d]` (weight `2k` in degree `d`) is mixed of weight `≤ n`
iff `2k ≤ d + n`.
Catalogue: rt-def-mixed-complex-weight-n. -/
theorem isMixedOfWeightLE_tateComplex_iff (d k n : ℤ) :
    IsMixedOfWeightLE pointCohomology ℚ_[5] 3 n (tateComplex d k) ↔ 2 * k ≤ d + n := by
  constructor
  · intro h
    refine (h d).2 (2 * k) ?_
    rw [pointCohomology_concentrated, if_pos rfl, weights_tateSheaf]
    rfl
  · intro h i
    refine ⟨isMixedComplex_tateComplex d k i, ?_⟩
    rw [pointCohomology_concentrated]
    split_ifs with hi
    · rw [weights_tateSheaf]
      rintro w rfl
      omega
    · rw [weights_eq_empty_of_subsingleton (subsingleton_stalk_zeroSheaf specFbarThree 5 ℚ_[5])]
      simp

/-- Non-instance: the sheaf with Frobenius `2` (weightless, not mixed) in degree `0` is mixed of
no weight `≤ n`, although it has no weight `> n`.
Catalogue: rt-def-mixed-complex-weight-n. -/
theorem not_isMixedOfWeightLE_concentrated_two (n : ℤ) :
    ¬ IsMixedOfWeightLE pointCohomology ℚ_[5] 3 n (concentrated 0 (natUnit 2 (by norm_num))) :=
  fun h => not_isMixedComplex_concentrated_two 0 fun i => (h i).1

/-- Degenerate: the zero complex is mixed of every weight `≤ n`.
Catalogue: rt-def-mixed-complex-weight-n. -/
theorem isMixedOfWeightLE_zero (n : ℤ) :
    IsMixedOfWeightLE pointCohomology ℚ_[5] 3 n ⟨fun _ => none⟩ := fun i => by
  show (zeroSheaf specFbarThree 5).IsMixed ℚ_[5] 3 ∧
    ∀ w ∈ (zeroSheaf specFbarThree 5).weights ℚ_[5] 3, w ≤ i + n
  rw [weights_eq_empty_of_subsingleton (subsingleton_stalk_zeroSheaf specFbarThree 5 ℚ_[5])]
  exact ⟨isMixed_of_subsingleton (subsingleton_stalk_zeroSheaf specFbarThree 5 ℚ_[5]) 3, by simp⟩

/-- Degenerate: the zero complex on `Spec 𝔽₃` is pure of every weight.
Catalogue: rt-def-pure-complex. -/
theorem isPureOfWeight_zero (w : ℤ) :
    IsPureOfWeight pointCohomology ℚ_[5] pointDual 3 w ⟨fun _ => none⟩ :=
  ⟨isMixedOfWeightLE_zero w, isMixedOfWeightLE_zero (-w)⟩

/-- `ℚ_5(-k)[-d]` on `Spec 𝔽₃` is pure of weight `w` iff `w = 2k - d`.
Catalogue: rt-def-pure-complex. -/
theorem isPureOfWeight_tateComplex_iff (d k w : ℤ) :
    IsPureOfWeight pointCohomology ℚ_[5] pointDual 3 w (tateComplex d k) ↔ w = 2 * k - d := by
  rw [IsPureOfWeight, pointDual_concentrated, ← zpow_neg, isMixedOfWeightLE_tateComplex_iff,
    isMixedOfWeightLE_tateComplex_iff]
  omega

/-- `ℤ[1/n]`, as a subset of `ℚ`. -/
def awayRat (n : ℕ+) : Type := {x : ℚ // ∃ (a : ℤ) (k : ℕ), x = a / ((n : ℕ) : ℚ) ^ k}

/-- The spreading-out system of `Spec ℚ ⊆ Spec ℤ`: ⸢sheaves⸣ on `Spec ℤ[1/n]` are the elements
of `ℤ[1/n]` (global sections of the structure sheaf), restriction and generic fibre the
inclusions `ℤ[1/n] ⊆ ℤ[1/nm] ⊆ ℚ`. -/
def ratSpreadingOut : SpreadingOutSystem.{0, 0, 0} (Discrete ℚ) where
  Sh n := Discrete (awayRat n)
  res n m := Discrete.functor fun x => ⟨⟨x.1, exists_eq_div_pow_mul n m x.1 x.2⟩⟩
  gen _ := Discrete.functor fun x => ⟨x.1⟩
  resGen _ _ := Discrete.natIso fun _ => Iso.refl _

/-- The property that `x` is a unit in `awayRat n`, i.e. has a multiplicative inverse there. -/
def isUnitAt (n : ℕ+) (x : Discrete (awayRat n)) : Prop :=
  ∃ y : awayRat n, x.as.1 * y.1 = 1

/-- `2 ∈ ℚ` is generically a unit: it comes from `ℤ`, and is a unit of `ℤ[1/2]`.
Catalogue: rt-def-mixed-pure-sheaves-equal-characteristic-zero-via-x-1-n. -/
theorem genericallySatisfies_two :
    ratSpreadingOut.GenericallySatisfies isUnitAt (⟨2⟩ : Discrete ℚ) := by
  refine ⟨1, ⟨⟨2, 2, 0, by norm_num⟩⟩, ⟨Iso.refl _⟩, 2, ⟨⟨1 / 2, 1, 1, ?_⟩, ?_⟩⟩
  · rw [PNat.mul_coe]
    norm_num
  · show (2 : ℚ) * (1 / 2) = 1
    norm_num

/-- Non-instance: `0 ∈ ℚ` is not generically a unit, although other elements are (the sheaf
must be deduced from one on some `X[1/n]`).
Catalogue: rt-def-mixed-pure-sheaves-equal-characteristic-zero-via-x-1-n. -/
theorem not_genericallySatisfies_zero :
    ¬ ratSpreadingOut.GenericallySatisfies isUnitAt (⟨0⟩ : Discrete ℚ) := by
  rintro ⟨n, G, ⟨e⟩, m, y, hy⟩
  have h0 : G.as.1 = 0 := Discrete.eq_of_hom e.hom
  change G.as.1 * y.1 = 1 at hy
  rw [h0, zero_mul] at hy
  exact zero_ne_one hy

/-- The restriction `ℤ[1/n] → ℤ[1/nm]` (`n` is a unit of `ℤ[1/nm]`). -/
noncomputable def awayRestrict (n m : ℕ+) :
    Localization.Away ((n : ℕ) : ℤ) →+* Localization.Away (((n * m : ℕ+) : ℕ) : ℤ) :=
  Localization.awayLift (algebraMap ℤ _) _ (by
    have h := IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (((n * m : ℕ+) : ℕ) : ℤ)) (((n * m : ℕ+) : ℕ) : ℤ)
    rw [PNat.mul_coe, Nat.cast_mul, map_mul] at h
    exact isUnit_of_mul_isUnit_left h)

/-- The generic point `ℤ[1/n] → ℚ`. -/
noncomputable def awayToRat (n : ℕ+) : Localization.Away ((n : ℕ) : ℤ) →+* ℚ :=
  Localization.awayLift (Int.castRingHom ℚ) _ (isUnit_iff_ne_zero.2 (by simp))

/-- The spreading-out system of quasi-coherent sheaves on `X = Spec ℤ`: `Sh(X[1/n])` is the
category of `ℤ[1/n]`-modules, restriction to `X[1/nm]` and base change to `X_ℚ = Spec ℚ` are
the extensions of scalars along `ℤ[1/n] → ℤ[1/nm]` and `ℤ[1/n] → ℚ`, and their compatibility is
Mathlib's `ModuleCat.extendScalarsComp`.
See Deligne, Weil II, (6.1.1). -/
noncomputable def moduleSpreadingOut : SpreadingOutSystem.{1, 0, 1} (ModuleCat.{0} ℚ) where
  Sh n := ModuleCat.{0} (Localization.Away ((n : ℕ) : ℤ))
  res n m := ModuleCat.extendScalars (awayRestrict n m)
  gen n := ModuleCat.extendScalars (awayToRat n)
  resGen n m := (ModuleCat.extendScalarsComp (awayRestrict n m) (awayToRat (n * m))).symm ≪≫
    eqToIso (congrArg ModuleCat.extendScalars
      (IsLocalization.ringHom_ext (Submonoid.powers ((n : ℕ) : ℤ)) (RingHom.ext_int _ _)))

/-- Degenerate (`U = X` smooth, `F = ∅`): on the trivial recollement `IHⁱ(X) ≃ Hom(Λ, Λ[i])`,
the ordinary cohomology `Hⁱ(X, Λ)`.
Catalogue: rt-def-adic-intersection-cohomology. -/
theorem nonempty_intersectionCohomology_trivialOpen_equiv (C : Type*) [Category* C]
    [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [IsTriangulated C] (t : TStructure C)
    (t' : TStructure (RecollementExample.Z C))
    (g : (RecollementExample.trivialOpen C).GluedTStructure t t')
    [HasImages g.t.heart.FullSubcategory] [HasImageMaps g.t.heart.FullSubcategory]
    (Λ : C) (d : ℤ) (hL : t.heart (Λ⟦d⟧)) (i : ℤ) :
    Nonempty ((RecollementExample.trivialOpen C).intersectionCohomology g Λ d hL i ≃
      (Λ ⟶ Λ⟦i⟧)) := by
  obtain ⟨e⟩ := IntersectionCohomologySanity.nonempty_intersectionComplex_trivialOpen_iso C t t'
    g Λ d hL
  exact ⟨(Iso.refl Λ).homCongr ((shiftFunctor C i).mapIso e)⟩

/-- Normalisation: `IHⁱ(X) = Hⁱ(X, I_X) ≃ Hom(Λ_X, IC_X[i - d])`, `IC_X = I_X[d]` the perverse
intersection complex (so `IHⁱ` lives in degrees `0, …, 2d`, not `-d, …, d`).
Catalogue: rt-def-adic-intersection-cohomology. -/
theorem nonempty_intersectionCohomology_equiv_perverse {DF D DU : Type*} [Category* DF]
    [Category* D] [Category* DU] [Preadditive DF] [Preadditive D] [Preadditive DU]
    [HasZeroObject DF] [HasZeroObject D] [HasZeroObject DU] [HasShift DF ℤ] [HasShift D ℤ]
    [HasShift DU ℤ] [∀ n : ℤ, (shiftFunctor DF n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [∀ n : ℤ, (shiftFunctor DU n).Additive] [Pretriangulated DF] [Pretriangulated D]
    [Pretriangulated DU] [IsTriangulated D] (R : Recollement DF D DU) {tU : TStructure DU}
    {tF : TStructure DF} (g : R.GluedTStructure tU tF)
    [HasImages g.t.heart.FullSubcategory] [HasImageMaps g.t.heart.FullSubcategory]
    (Λ : D) (d : ℤ) (hL : tU.heart ((R.jUpperStar.obj Λ)⟦d⟧)) (i : ℤ) :
    Nonempty (R.intersectionCohomology g Λ d hL i ≃
      (Λ ⟶ (g.t.heart.ι.obj
        (R.perverseIntersectionComplex g (R.jUpperStar.obj Λ) d hL))⟦i - d⟧)) := by
  obtain ⟨e⟩ := IntersectionCohomologySanity.nonempty_shift_intersectionComplex_iso R g
    (R.jUpperStar.obj Λ) d hL
  exact ⟨(Iso.refl Λ).homCongr ((shiftFunctorAdd' D d (i - d) i (by omega)).app _ ≪≫
    (shiftFunctor D (i - d)).mapIso e)⟩

end WeightComplexSanity

