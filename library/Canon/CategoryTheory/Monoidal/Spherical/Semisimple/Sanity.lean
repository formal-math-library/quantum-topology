import Canon.CategoryTheory.Monoidal.Spherical.Semisimple
import Canon.Lemmas.CategoryTheory.GradedMatVec
import Canon.Models.MatVec
import Canon.ModifiedTrace
import Canon.Lemmas.CategoryTheory.SphericalSimples
import Canon.CategoryTheory.Monoidal.Spherical.Basic.Sanity
import Canon.TensorCat.FiniteSemisimpleSpherical.Sanity
import Canon.TensorCat.SemisimpleSphericalCategory.Sanity
import Canon.TensorCat.SphericalFusion.Sanity
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Int.Order.Units
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.TensorProduct.Finite

noncomputable section

namespace CategoryTheory.SemisimpleSphericalSanity

open MonoidalCategory PivotalCategory Limits

section General

variable {C : Type*} [Category C] [Preadditive C] (k : Type*) [Field k] [Linear k C]

/-- Degenerate case: a zero object is not simple, `End(0) = 0 ≠ k`. -/
theorem not_isScalarSimple_of_isZero {X : C} (hX : IsZero X) : ¬ IsScalarSimple k X := fun h =>
  one_ne_zero (h.1 (hX.eq_of_src ((1 : k) • 𝟙 X) ((0 : k) • 𝟙 X)))

variable {k} in
/-- Consequence (`End(a) ≅ F` read as an abstract isomorphism): any `k`-linear isomorphism
`End(a) ≅ k` makes `c ↦ c • 1_a` bijective. -/
theorem isScalarSimple_of_linearEquiv {X : C} (e : (X ⟶ X) ≃ₗ[k] k) : IsScalarSimple k X := by
  have h0 : e (𝟙 X) ≠ 0 := fun h => by
    have h1 : 𝟙 X = 0 := e.injective (h.trans (map_zero e).symm)
    have h2 : e.symm 1 = 0 := by
      rw [← Category.id_comp (e.symm 1), h1, Limits.zero_comp]
    exact one_ne_zero (e.symm.injective (h2.trans (map_zero e.symm).symm))
  refine ⟨fun c d hcd => ?_, fun f => ⟨e f / e (𝟙 X), e.injective ?_⟩⟩
  · have h3 := congrArg e (show c • 𝟙 X = d • 𝟙 X from hcd)
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h3
    exact mul_right_cancel₀ h0 h3
  · show e ((e f / e (𝟙 X)) • 𝟙 X) = e f
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h0]

variable {k} in
/-- Characterisation: `IsScalarSimple k a` holds exactly when `End(a) ≅ k` as `k`-modules. -/
theorem isScalarSimple_iff_nonempty_linearEquiv (X : C) :
    IsScalarSimple k X ↔ Nonempty ((X ⟶ X) ≃ₗ[k] k) :=
  ⟨fun h => ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 X)) h).symm⟩,
    fun ⟨e⟩ => isScalarSimple_of_linearEquiv e⟩

/-- Link with `ModifiedTrace.IsSimple`: the simple objects of the theory of modified traces are the
same ones, those whose endomorphisms are the scalars. -/
theorem isScalarSimple_iff_modifiedTrace_isSimple (X : C) :
    IsScalarSimple k X ↔ ModifiedTrace.IsSimple k X :=
  Iff.rfl

section OverUnit

variable [MonoidalCategory C]

/-- Characterisation (Definition 2.10 with `F = End(𝟙)`): `a` is simple over the unit exactly
when `c ↦ c • 1_𝟙` identifies `k` with `End(𝟙)` and `End(a) ≅ k` as `k`-modules. -/
theorem isScalarSimpleOverUnit_iff (X : C) :
    IsScalarSimpleOverUnit k X ↔
      (Function.Bijective fun c : k => c • 𝟙 (𝟙_ C)) ∧ Nonempty ((X ⟶ X) ≃ₗ[k] k) := by
  unfold IsScalarSimpleOverUnit
  exact Iff.rfl.and (isScalarSimple_iff_nonempty_linearEquiv X)

/-- Degenerate case: a zero object is not simple over the unit, `End(0) = 0 ≠ k`. -/
theorem not_isScalarSimpleOverUnit_of_isZero {X : C} (hX : IsZero X) :
    ¬ IsScalarSimpleOverUnit k X := fun h => not_isScalarSimple_of_isZero k hX h.2

end OverUnit

open scoped Classical in
/-- Characterisation: every member of BW's set `J` is simple, `End(a) = k`: `End(a) ⊗ End(a)`
embeds into `End(a)` through the composition map and `End(a) ≠ 0`. -/
theorem isScalarSimple_of_mem [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] {J : Set C}
    (hJ : IsSimpleRepresentatives k J) {a : C} (ha : a ∈ J) : IsScalarSimple k a := by
  have hne : 𝟙 a ≠ 0 := fun h => hJ.1 a ha ((IsZero.iff_id_eq_zero a).2 h)
  let g := compSum k J a a ∘ₗ
    DirectSum.lof k J (fun b : J => TensorProduct k (a ⟶ b.1) (b.1 ⟶ a)) ⟨a, ha⟩
  have hg : Function.Injective g := by
    rw [LinearMap.coe_comp]
    refine (hJ.2.2 a a).1.comp fun x y h => ?_
    rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of] at h
    exact DirectSum.of_injective (β := fun b : J => TensorProduct k (a ⟶ b.1) (b.1 ⟶ a)) _ h
  have hle := LinearMap.finrank_le_finrank_of_injective hg
  rw [Module.finrank_tensorProduct] at hle
  have hpos : 0 < Module.finrank k (a ⟶ a) :=
    (Module.finrank_pos_iff_of_free k (a ⟶ a)).2 (nontrivial_of_ne _ _ hne)
  have h1 : Module.finrank k (a ⟶ a) = 1 := by nlinarith
  refine ⟨fun c c' h => ?_, (finrank_eq_one_iff_of_nonzero' (𝟙 a) hne).1 h1⟩
  have h' : (c - c') • 𝟙 a = 0 := by rw [sub_smul]; exact sub_eq_zero.2 h
  by_contra hcc
  have key : 𝟙 a = (c - c')⁻¹ • ((c - c') • 𝟙 a) := by
    rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hcc), one_smul]
  exact hne (by rw [key, h', smul_zero])

open scoped Classical in
/-- The composition map sends the summand `f ⊗ g` at `a ∈ J` to `f ≫ g`. -/
theorem compSum_lof {J : Set C} {X Y : C} (a : J) (f : X ⟶ a.1) (g : a.1 ⟶ Y) :
    compSum k J X Y (DirectSum.lof k J (fun b : J => TensorProduct k (X ⟶ b.1) (b.1 ⟶ Y)) a
      (TensorProduct.tmul k f g)) = f ≫ g := by
  rw [compSum, DirectSum.toModule_lof, TensorProduct.lift.tmul, Linear.comp_apply]
  rfl

/-- If `f ≫ g = c • 𝟙` with `c ≠ 0` for `f : x → a`, `g : a → x`, `x` non-zero and `a`
simple, then `f` is an isomorphism, with inverse `c⁻¹ • g`. -/
def isoOfCompEqSmul {X A : C} (hX : 𝟙 X ≠ 0) (hA : IsScalarSimple k A) (f : X ⟶ A) (g : A ⟶ X)
    (c : k) (hc : c ≠ 0) (hfg : f ≫ g = c • 𝟙 X) : X ≅ A :=
  have hd : g ≫ f = c • 𝟙 A := by
    obtain ⟨d, hd⟩ := hA.2 (g ≫ f)
    have hd' : g ≫ f = d • 𝟙 A := hd.symm
    have h2 : (c * c) • 𝟙 X = (d * c) • 𝟙 X := by
      calc (c * c) • 𝟙 X = (f ≫ g) ≫ (f ≫ g) := by
            rw [hfg, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
        _ = f ≫ (g ≫ f) ≫ g := by simp only [Category.assoc]
        _ = (d * c) • 𝟙 X := by
            rw [hd', Linear.smul_comp, Linear.comp_smul, Category.id_comp, hfg, smul_smul]
    have h0 : (c * c - d * c) • 𝟙 X = 0 := by rw [sub_smul]; exact sub_eq_zero.2 h2
    have hcd : c * c = d * c := sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hX)
    rw [hd', mul_right_cancel₀ hc hcd]
  { hom := f
    inv := c⁻¹ • g
    hom_inv_id := by rw [Linear.comp_smul, hfg, smul_smul, inv_mul_cancel₀ hc, one_smul]
    inv_hom_id := by rw [Linear.smul_comp, hd, smul_smul, inv_mul_cancel₀ hc, one_smul] }

/-- A simple object is non-zero, `𝟙 ≠ 0`. -/
theorem id_ne_zero_of_isScalarSimple {X : C} (hX : IsScalarSimple k X) : 𝟙 X ≠ 0 := fun h =>
  one_ne_zero (hX.1 (show (1 : k) • 𝟙 X = (0 : k) • 𝟙 X by rw [one_smul, zero_smul, h]))

open scoped Classical in
/-- Lemma 2.11 of Barrett–Westbury: for every set `J` of simple representatives, every simple
object is isomorphic to exactly one member of `J`, and every member of `J` is simple. -/
theorem lemma211 [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] {J : Set C}
    (hJ : IsSimpleRepresentatives k J) :
    (∀ X : C, IsScalarSimple k X → ∃! a : J, Nonempty (X ≅ a.1)) ∧
      ∀ a ∈ J, IsScalarSimple k a := by
  refine ⟨fun X hX => ?_, fun a ha => isScalarSimple_of_mem k hJ ha⟩
  have hX0 := id_ne_zero_of_isScalarSimple k hX
  refine (existsUnique_of_exists_of_unique ?_ fun a b ⟨ea⟩ ⟨eb⟩ => ?_)
  · by_contra hno
    have hzero : ∀ (a : J) (f : X ⟶ a.1) (g : a.1 ⟶ X), f ≫ g = 0 := fun a f g => by
      obtain ⟨c, hc⟩ := hX.2 (f ≫ g)
      by_cases hc0 : c = 0
      · rw [← hc, hc0]; exact zero_smul k (𝟙 X)
      · exact absurd ⟨a, ⟨isoOfCompEqSmul k hX0 (isScalarSimple_of_mem k hJ a.2) f g c hc0
          hc.symm⟩⟩ hno
    have h0 : compSum k J X X = 0 := by
      refine DirectSum.linearMap_ext k fun a => TensorProduct.ext' fun f g => ?_
      rw [LinearMap.comp_apply, compSum_lof, hzero, LinearMap.zero_comp, LinearMap.zero_apply]
    obtain ⟨x, hx⟩ := (hJ.2.2 X X).2 (𝟙 X)
    rw [h0, LinearMap.zero_apply] at hx
    exact hX0 hx.symm
  · by_contra hab
    exact (hJ.2.1 a.2 b.2 fun h => hab (Subtype.ext h)).false (ea.symm ≪≫ eb)

open scoped Classical in
/-- Consequence of Lemma 2.11: a set `J` of simple representatives is finite as soon as a finite
set of objects meets every isomorphism class of simple objects (the members of `J` are simple and
pairwise non-isomorphic). -/
theorem finite_of_isSimpleRepresentatives [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] {J : Set C}
    (hJ : IsSimpleRepresentatives k J) {S : Set C} (hS : S.Finite)
    (hcov : ∀ X : C, IsScalarSimple k X → ∃ a ∈ S, Nonempty (X ≅ a)) : J.Finite := by
  choose s hs e using fun a : J => hcov a.1 ((lemma211 k hJ).2 a.1 a.2)
  have hinj : Function.Injective fun a : J => (⟨s a, hs a⟩ : S) := fun a b h => by
    by_contra hab
    have h' : s a = s b := congrArg Subtype.val h
    exact (hJ.2.1 a.2 b.2 fun h => hab (Subtype.ext h)).false
      ((e a).some ≪≫ eqToIso h' ≪≫ (e b).some.symm)
  haveI := hS.to_subtype
  exact Set.finite_coe_iff.1 (Finite.of_injective _ hinj)

/-- Consequence of Lemma 2.11: for a set `J` of simple representatives, a finite set of objects
meets every isomorphism class of simple objects exactly when `J` is finite. -/
theorem finite_simples_iff [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] {J : Set C}
    (hJ : IsSimpleRepresentatives k J) :
    (∃ S : Set C, S.Finite ∧ ∀ X : C, IsScalarSimple k X → ∃ a ∈ S, Nonempty (X ≅ a)) ↔
      J.Finite := by
  refine ⟨fun ⟨S, hS, hcov⟩ => finite_of_isSimpleRepresentatives k hJ hS hcov, fun hJf =>
    ⟨J, hJf, fun X hX => ?_⟩⟩
  obtain ⟨a, ha, -⟩ := (lemma211 k hJ).1 X hX
  exact ⟨a.1, a.2, ha⟩

/-- Over the empty set the composition map is zero. -/
theorem compSum_empty (X Y : C) : compSum k (∅ : Set C) X Y = 0 := by
  ext x
  exact False.elim x.2

/-- Degenerate case: the empty set is not a set of simple representatives as soon as some object
is non-zero (`𝟙 X` would have to be the image of `0`). -/
theorem not_isSimpleRepresentatives_empty {X : C} (hX : ¬ IsZero X) :
    ¬ IsSimpleRepresentatives k (∅ : Set C) := by
  intro h
  obtain ⟨x, hx⟩ := (h.2.2 X X).2 (𝟙 X)
  rw [compSum_empty] at hx
  exact hX ((IsZero.iff_id_eq_zero X).2 (by simpa using hx.symm))

variable [MonoidalCategory C] [LeftRigidCategory C] [PivotalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- Consequence (the printed notion is the case `k = End(𝟙)`): in an additive spherical category
`c ↦ c • 1_𝟙` identifies `k` with `End(𝟙)`, so simplicity over the unit is `IsScalarSimple k`. -/
theorem isScalarSimpleOverUnit_iff_isScalarSimple [PivotalCategory.IsAdditiveSpherical C k] (X :
    C) :
    IsScalarSimpleOverUnit k X ↔ IsScalarSimple k X :=
  ⟨fun h => h.2, fun h => ⟨PivotalCategory.IsAdditiveSpherical.bijective_smul_id (C := C) (k :=
      k), h⟩⟩

/-- `End(𝟙) = k` forces the unit object to be non-zero. -/
theorem not_isZero_tensorUnit [IsNondegenerateSpherical C k] : ¬ IsZero (𝟙_ C) := fun h =>
  one_ne_zero ((PivotalCategory.IsAdditiveSpherical.bijective_smul_id (C := C) (k := k)).1
    (show (1 : k) • 𝟙 (𝟙_ C) = (0 : k) • 𝟙 (𝟙_ C) from h.eq_of_src _ _))

/-- Consequence of the class's `J` clause: every semisimple spherical category has a non-empty set
of simple representatives (the unit is non-zero, so `J = ∅` cannot decompose `𝟙 (𝟙_ C)`). -/
theorem exists_nonempty_isSimpleRepresentatives [PivotalCategory.IsSemisimpleSpherical C k] :
    ∃ J : Set C, IsSimpleRepresentatives k J ∧ J.Nonempty := by
  obtain ⟨J, hJ⟩ := PivotalCategory.IsSemisimpleSpherical.exists_isSimpleRepresentatives (C := C)
      (k := k)
  refine ⟨J, hJ, Set.nonempty_iff_ne_empty.2 ?_⟩
  rintro rfl
  exact not_isSimpleRepresentatives_empty k (not_isZero_tensorUnit (C := C) k) hJ

/-- Consequence of Lemma 2.11: a semisimple spherical category is a spherical fusion category
exactly when some set `J` of simple representatives is finite. -/
theorem isSphericalFusion_iff [PivotalCategory.IsSemisimpleSpherical C k] :
    IsSphericalFusion C k ↔ ∃ J : Set C, IsSimpleRepresentatives k J ∧ J.Finite := by
  haveI := PivotalCategory.IsAdditiveSpherical.finiteDimensional_hom (C := C) (k := k)
  obtain ⟨J, hJ⟩ := PivotalCategory.IsSemisimpleSpherical.exists_isSimpleRepresentatives (C := C)
      (k := k)
  refine ⟨fun h => ⟨J, hJ, (finite_simples_iff k hJ).1 h.finite_simples⟩,
    fun ⟨J', hJ', hJ'f⟩ => ⟨(finite_simples_iff k hJ').2 hJ'f⟩⟩

variable [IsNondegenerateSpherical C k]

/-- Characterisation: `unitScalar` reads `c • 𝟙` as `c` (it is the inverse of `c ↦ c • 𝟙`, not an
arbitrary identification `End(𝟙) ≅ k`). -/
theorem unitScalar_smul_id (c : k) : unitScalar C k (c • 𝟙 (𝟙_ C)) = c := by
  rw [unitScalar, LinearEquiv.symm_apply_eq]
  rfl

/-- Characterisation: `homDualEquiv` is the trace pairing, `g ↦ (f ↦ tr_L(f ≫ g))` read in `k`. -/
theorem homDualEquiv_apply (A B : C) (g : B ⟶ A) (f : A ⟶ B) :
    homDualEquiv k A B g f = unitScalar C k (leftTrace (f ≫ g)) := by
  simp [homDualEquiv, tracePairing]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The left trace is cyclic, `tr_L(f ≫ g) = tr_L(g ≫ f)` (Definition 2.7:
`Θ(f, g) = tr_L(f g) = tr_L(g f)`). -/
theorem leftTrace_comp_comm {A B : C} (f : A ⟶ B) (g : B ⟶ A) :
    leftTrace (f ≫ g) = leftTrace (g ≫ f) := by
  simp only [leftTrace]
  rw [Category.assoc, pivot_naturality g]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [leftAdjointMate_comp_evaluation, ← coevaluation_comp_leftAdjointMate_assoc f,
    whisker_exchange_assoc, ← comp_whiskerRight_assoc, ← comp_leftAdjointMate,
    coevaluation_comp_leftAdjointMate_assoc, MonoidalCategory.whiskerLeft_comp_assoc]

/-- Characterisation (p. 10, the pairing `α ↦ tr_L(α−)`): `homDualEquiv` sends `g : b → a` to
`f ↦ tr_L(g ≫ f)`, read in `k` through `End(𝟙) ≅ k`. -/
theorem homDualEquiv_apply_eq_leftTrace_comp (A B : C) (g : B ⟶ A) (f : A ⟶ B) :
    homDualEquiv k A B g f = unitScalar C k (leftTrace (g ≫ f)) := by
  rw [homDualEquiv_apply, leftTrace_comp_comm]

include k in
/-- Characterisation (Definition 2.5, in the class of `homDualEquiv`): in a non-degenerate
spherical category the left trace `tr_L` of Definition 2.4 equals the right trace `tr_R`. -/
theorem leftTrace_eq_rightTrace_of_nondegenerate {A : C} (f : A ⟶ A) :
    leftTrace f = rightTrace f :=
  PivotalCategory.IsSpherical.leftTrace_eq_rightTrace f

/-- Characterisation: in a spherical category the same pairing reads with the right trace,
`f ↦ tr_R(g ≫ f)`. -/
theorem homDualEquiv_apply_eq_rightTrace (A B : C) (g : B ⟶ A) (f : A ⟶ B) :
    homDualEquiv k A B g f = unitScalar C k (rightTrace (g ≫ f)) := by
  rw [homDualEquiv_apply_eq_leftTrace_comp, PivotalCategory.IsSpherical.leftTrace_eq_rightTrace]

/-- Degenerate case: a zero edge label `b` kills the 6j-symbol of `A`. -/
theorem sixjPlus_eq_zero_of_isZero (a b c d e f : C) (hb : IsZero b) :
    sixjPlus k a b c d e f = 0 := by
  refine TensorProduct.ext' fun x y => ?_
  rw [hb.eq_of_src y 0]
  simp

/-- Characterisation: the 6j-symbol of `A` is dual to the tetrahedral functional: pairing
`sixjPlus (β ⊗ δ)` with `α ⊗ γ` through the trace pairings gives `tr_L(β (1 ⊗ δ) (α ⊗ 1) γ)`. -/
theorem sixjPlus_pairing {a b c d e f : C} (β : f ⟶ d ⊗ b) (δ : b ⟶ c ⊗ a) (α : d ⊗ c ⟶ e)
    (γ : e ⊗ a ⟶ f) :
    TensorProduct.dualDistrib k _ _ (TensorProduct.map (homDualEquiv k (d ⊗ c) e).toLinearMap
      (homDualEquiv k (e ⊗ a) f).toLinearMap (sixjPlus k a b c d e f (TensorProduct.tmul k β δ)))
      (TensorProduct.tmul k α γ) =
      unitScalar C k (leftTrace (β ≫ d ◁ δ ≫ (α_ d c a).inv ≫ α ▷ a ≫ γ)) := by
  have := PivotalCategory.IsAdditiveSpherical.finiteDimensional_hom (C := C) (k := k) (d ⊗ c) e
  have := PivotalCategory.IsAdditiveSpherical.finiteDimensional_hom (C := C) (k := k) (e ⊗ a) f
  have hd : ∀ x, TensorProduct.dualDistrib k (d ⊗ c ⟶ e) (e ⊗ a ⟶ f) x =
      TensorProduct.dualDistribEquiv k (d ⊗ c ⟶ e) (e ⊗ a ⟶ f) x := fun _ => rfl
  simp only [sixjPlus, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.map_map, LinearEquiv.comp_symm, TensorProduct.map_id, LinearMap.id_apply]
  rw [hd, LinearEquiv.apply_symm_apply]
  simp

/-- Characterisation (the spherical regime of the trace pairings): the functional dual to the
6j-symbol of `A` reads the same with the right trace, `tr_R(β (1 ⊗ δ) (α ⊗ 1) γ)`. -/
theorem sixjPlus_pairing_rightTrace {a b c d e f : C} (β : f ⟶ d ⊗ b) (δ : b ⟶ c ⊗ a)
    (α : d ⊗ c ⟶ e) (γ : e ⊗ a ⟶ f) :
    TensorProduct.dualDistrib k _ _ (TensorProduct.map (homDualEquiv k (d ⊗ c) e).toLinearMap
      (homDualEquiv k (e ⊗ a) f).toLinearMap (sixjPlus k a b c d e f (TensorProduct.tmul k β δ)))
      (TensorProduct.tmul k α γ) =
      unitScalar C k (rightTrace (β ≫ d ◁ δ ≫ (α_ d c a).inv ≫ α ▷ a ≫ γ)) := by
  rw [sixjPlus_pairing, PivotalCategory.IsSpherical.leftTrace_eq_rightTrace]

/-- Characterisation: the 6j-symbol of `-A` is dual to the tetrahedral functional of `-A`:
pairing `sixjMinus (α ⊗ γ)` with `β ⊗ δ` gives `tr_L(γ (α ⊗ 1) (1 ⊗ δ) β)`. -/
theorem sixjMinus_pairing {a b c d e f : C} (α : e ⟶ d ⊗ c) (γ : f ⟶ e ⊗ a) (β : d ⊗ b ⟶ f)
    (δ : c ⊗ a ⟶ b) :
    TensorProduct.dualDistrib k _ _ (TensorProduct.map (homDualEquiv k (d ⊗ b) f).toLinearMap
      (homDualEquiv k (c ⊗ a) b).toLinearMap (sixjMinus k a b c d e f (TensorProduct.tmul k α γ)))
      (TensorProduct.tmul k β δ) =
      unitScalar C k (leftTrace (γ ≫ α ▷ a ≫ (α_ d c a).hom ≫ d ◁ δ ≫ β)) := by
  have := PivotalCategory.IsAdditiveSpherical.finiteDimensional_hom (C := C) (k := k) (d ⊗ b) f
  have := PivotalCategory.IsAdditiveSpherical.finiteDimensional_hom (C := C) (k := k) (c ⊗ a) b
  have hd : ∀ x, TensorProduct.dualDistrib k (d ⊗ b ⟶ f) (c ⊗ a ⟶ b) x =
      TensorProduct.dualDistribEquiv k (d ⊗ b ⟶ f) (c ⊗ a ⟶ b) x := fun _ => rfl
  simp only [sixjMinus, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.map_map, LinearEquiv.comp_symm, TensorProduct.map_id, LinearMap.id_apply]
  rw [hd, LinearEquiv.apply_symm_apply]
  simp

/-- Characterisation (the spherical regime of the trace pairings): the functional dual to the
6j-symbol of `-A` reads the same with the right trace, `tr_R(γ (α ⊗ 1) (1 ⊗ δ) β)`. -/
theorem sixjMinus_pairing_rightTrace {a b c d e f : C} (α : e ⟶ d ⊗ c) (γ : f ⟶ e ⊗ a)
    (β : d ⊗ b ⟶ f) (δ : c ⊗ a ⟶ b) :
    TensorProduct.dualDistrib k _ _ (TensorProduct.map (homDualEquiv k (d ⊗ b) f).toLinearMap
      (homDualEquiv k (c ⊗ a) b).toLinearMap (sixjMinus k a b c d e f (TensorProduct.tmul k α γ)))
      (TensorProduct.tmul k β δ) =
      unitScalar C k (rightTrace (γ ≫ α ▷ a ≫ (α_ d c a).hom ≫ d ◁ δ ≫ β)) := by
  rw [sixjMinus_pairing, PivotalCategory.IsSpherical.leftTrace_eq_rightTrace]

end General

section Plumbing

variable {C D : Type*} [Category C] [Category D]

/-- Componentwise sums of morphisms in a product. -/
instance prodPreadditive [Preadditive C] [Preadditive D] : Preadditive (C × D) where
  homGroup X Y := inferInstanceAs (AddCommGroup ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  add_comp _ _ _ f f' g := Prod.ext (Preadditive.add_comp _ _ _ f.1 f'.1 g.1)
    (Preadditive.add_comp _ _ _ f.2 f'.2 g.2)
  comp_add _ _ _ f g g' := Prod.ext (Preadditive.comp_add _ _ _ f.1 g.1 g'.1)
    (Preadditive.comp_add _ _ _ f.2 g.2 g'.2)

/-- Componentwise scalars in a product. -/
instance prodLinear (R : Type*) [Semiring R] [Preadditive C] [Preadditive D] [Linear R C]
    [Linear R D] : Linear R (C × D) where
  homModule X Y := inferInstanceAs (Module R ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  smul_comp _ _ _ r f g := Prod.ext (Linear.smul_comp _ _ _ r f.1 g.1)
    (Linear.smul_comp _ _ _ r f.2 g.2)
  comp_smul _ _ _ f r g := Prod.ext (Linear.comp_smul _ _ _ f.1 r g.1)
    (Linear.comp_smul _ _ _ f.2 r g.2)

variable [MonoidalCategory C] [MonoidalCategory D]

/-- Whiskering is additive componentwise. -/
instance prodMonoidalPreadditive [Preadditive C] [Preadditive D] [MonoidalPreadditive C]
    [MonoidalPreadditive D] : MonoidalPreadditive (C × D) where
  whiskerLeft_zero := Prod.ext MonoidalPreadditive.whiskerLeft_zero
    MonoidalPreadditive.whiskerLeft_zero
  zero_whiskerRight := Prod.ext MonoidalPreadditive.zero_whiskerRight
    MonoidalPreadditive.zero_whiskerRight
  whiskerLeft_add f g := Prod.ext (MonoidalPreadditive.whiskerLeft_add f.1 g.1)
    (MonoidalPreadditive.whiskerLeft_add f.2 g.2)
  add_whiskerRight f g := Prod.ext (MonoidalPreadditive.add_whiskerRight f.1 g.1)
    (MonoidalPreadditive.add_whiskerRight f.2 g.2)

/-- Whiskering is linear componentwise. -/
instance prodMonoidalLinear (R : Type*) [Semiring R] [Preadditive C] [Preadditive D] [Linear R C]
    [Linear R D] [MonoidalPreadditive C] [MonoidalPreadditive D] [MonoidalLinear R C]
    [MonoidalLinear R D] : MonoidalLinear R (C × D) where
  whiskerLeft_smul X _ _ r f := Prod.ext (MonoidalLinear.whiskerLeft_smul X.1 r f.1)
    (MonoidalLinear.whiskerLeft_smul X.2 r f.2)
  smul_whiskerRight r _ _ f X := Prod.ext (MonoidalLinear.smul_whiskerRight r f.1 X.1)
    (MonoidalLinear.smul_whiskerRight r f.2 X.2)

variable [LeftRigidCategory C] [LeftRigidCategory D]

/-- Componentwise left duals in a product. -/
instance prodExactPairing (X : C × D) : ExactPairing (ᘁX.1, ᘁX.2) X where
  coevaluation' := (η_ (ᘁX.1) X.1, η_ (ᘁX.2) X.2)
  evaluation' := (ε_ (ᘁX.1) X.1, ε_ (ᘁX.2) X.2)
  coevaluation_evaluation' := Prod.ext (ExactPairing.coevaluation_evaluation' (X := ᘁX.1))
    (ExactPairing.coevaluation_evaluation' (X := ᘁX.2))
  evaluation_coevaluation' := Prod.ext (ExactPairing.evaluation_coevaluation' (X := ᘁX.1))
    (ExactPairing.evaluation_coevaluation' (X := ᘁX.2))

/-- A product of left rigid categories is left rigid. -/
instance prodLeftRigid : LeftRigidCategory (C × D) where
  leftDual X := ⟨(ᘁX.1, ᘁX.2)⟩

/-- The componentwise pivotal structure on a product. -/
instance prodPivotal [PivotalCategory C] [PivotalCategory D] : PivotalCategory (C × D) where
  pivot X := Iso.prod (pivot X.1) (pivot X.2)
  pivot_naturality f := Prod.ext (pivot_naturality f.1) (pivot_naturality f.2)
  pivot_tensor A B := Prod.ext (pivot_tensor A.1 B.1) (pivot_tensor A.2 B.2)

end Plumbing

/-- The objects of `Tw k G χ`. -/
structure Tw (k : Type) [Field k] (G : Type) [Group G] (χ : G →* kˣ) : Type where
  /-- The degree. -/ as : G

variable {k : Type} [Field k] {G : Type} [Group G] {χ : G →* kˣ}

/-- The scalars allowed from degree `g` to degree `h`. -/
def diag (k : Type) [Field k] {G : Type} (g h : G) : Submodule k k where
  carrier := {x | g ≠ h → x = 0}
  add_mem' {a b} ha hb hne := by rw [ha hne, hb hne, add_zero]
  zero_mem' _ := rfl
  smul_mem' c x hx hne := by rw [hx hne, smul_zero]

/-- The category structure. -/
instance : Category (Tw k G χ) where
  Hom X Y := ↥(diag k X.as Y.as)
  id _ := ⟨1, fun h => (h rfl).elim⟩
  comp {X Y Z} f g := ⟨f.1 * g.1, fun h => by
    by_cases hXY : X.as = Y.as
    · rw [g.2 (fun hYZ => h (hXY.trans hYZ)), mul_zero]
    · rw [f.2 hXY, zero_mul]⟩
  id_comp f := Subtype.ext (one_mul f.1)
  comp_id f := Subtype.ext (mul_one f.1)
  assoc f g h := Subtype.ext (mul_assoc f.1 g.1 h.1)

/-- The scalar of a morphism. -/
def v {X Y : Tw k G χ} (f : X ⟶ Y) : k := f.1

lemma hom_ext {X Y : Tw k G χ} {f g : X ⟶ Y} (h : v f = v g) : f = g := Subtype.ext h

lemma v_eq_zero {X Y : Tw k G χ} (f : X ⟶ Y) (h : X.as ≠ Y.as) : v f = 0 := f.2 h

/-- The morphism with scalar `x` between objects of equal degree. -/
def ofEq {A B : Tw k G χ} (h : A.as = B.as) (x : k) : A ⟶ B := ⟨x, fun h' => (h' h).elim⟩

/-- The isomorphism with scalar `u` between objects of equal degree. -/
def isoOfEq {A B : Tw k G χ} (h : A.as = B.as) (u : kˣ) : A ≅ B where
  hom := ofEq h u
  inv := ofEq h.symm ↑u⁻¹
  hom_inv_id := Subtype.ext (u.mul_inv)
  inv_hom_id := Subtype.ext (u.inv_mul)

@[simp] lemma v_comp {X Y Z : Tw k G χ} (f : X ⟶ Y) (g : Y ⟶ Z) : v (f ≫ g) = v f * v g := rfl
@[simp] lemma v_id (X : Tw k G χ) : v (𝟙 X) = 1 := rfl
@[simp] lemma v_ofEq {A B : Tw k G χ} (h : A.as = B.as) (x : k) : v (ofEq h x) = x := rfl
@[simp] lemma v_isoOfEq_hom {A B : Tw k G χ} (h : A.as = B.as) (u : kˣ) :
    v (isoOfEq h u).hom = u := rfl
@[simp] lemma v_isoOfEq_inv {A B : Tw k G χ} (h : A.as = B.as) (u : kˣ) :
    v (isoOfEq h u).inv = ↑u⁻¹ := rfl
@[simp] lemma v_eqToHom {X Y : Tw k G χ} (h : X = Y) : v (eqToHom h) = 1 := by subst h; rfl

/-- The monoidal structure `g ⊗ h = g h` with identity coherence maps. -/
instance twMonoidalStruct : MonoidalCategoryStruct (Tw k G χ) where
  tensorObj X Y := ⟨X.as * Y.as⟩
  whiskerLeft X _ _ f := ⟨f.1, fun h => f.2 fun e => h (congrArg (X.as * ·) e)⟩
  whiskerRight f Y := ⟨f.1, fun h => f.2 fun e => h (congrArg (· * Y.as) e)⟩
  tensorHom {X₁ Y₁ X₂ Y₂} f g := ⟨f.1 * g.1, fun h => by
    by_cases e : X₁.as = Y₁.as
    · rw [g.2 (fun e' => h (congrArg₂ (· * ·) e e')), mul_zero]
    · rw [f.2 e, zero_mul]⟩
  tensorUnit := ⟨1⟩
  associator X Y Z := isoOfEq (mul_assoc X.as Y.as Z.as) 1
  leftUnitor X := isoOfEq (one_mul X.as) 1
  rightUnitor X := isoOfEq (mul_one X.as) 1

@[simp] lemma tensor_as (X Y : Tw k G χ) : (X ⊗ Y).as = X.as * Y.as := rfl
@[simp] lemma unit_as : (𝟙_ (Tw k G χ)).as = 1 := rfl
@[simp] lemma v_whiskerLeft (X : Tw k G χ) {Y Z : Tw k G χ} (f : Y ⟶ Z) : v (X ◁ f) = v f := rfl
@[simp] lemma v_whiskerRight {X Y : Tw k G χ} (f : X ⟶ Y) (Z : Tw k G χ) : v (f ▷ Z) = v f := rfl
@[simp] lemma v_tensorHom {X₁ Y₁ X₂ Y₂ : Tw k G χ} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    v (f ⊗ₘ g) = v f * v g := rfl
@[simp] lemma v_associator_hom (X Y Z : Tw k G χ) : v (α_ X Y Z).hom = 1 := rfl
@[simp] lemma v_associator_inv (X Y Z : Tw k G χ) : v (α_ X Y Z).inv = 1 := by simp [v]; rfl
@[simp] lemma v_leftUnitor_hom (X : Tw k G χ) : v (λ_ X).hom = 1 := rfl
@[simp] lemma v_leftUnitor_inv (X : Tw k G χ) : v (λ_ X).inv = 1 := by simp [v]; rfl
@[simp] lemma v_rightUnitor_hom (X : Tw k G χ) : v (ρ_ X).hom = 1 := rfl
@[simp] lemma v_rightUnitor_inv (X : Tw k G χ) : v (ρ_ X).inv = 1 := by simp [v]; rfl

/-- The monoidal category `Tw k G χ`. -/
instance : MonoidalCategory (Tw k G χ) where
  tensorHom_def _ _ := hom_ext (by simp)
  id_tensorHom_id _ _ := hom_ext (by simp)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (by simp; ring)
  whiskerLeft_id _ _ := hom_ext (by simp)
  id_whiskerRight _ _ := hom_ext (by simp)
  associator_naturality _ _ _ := hom_ext (by simp; ring)
  leftUnitor_naturality _ := hom_ext (by simp)
  rightUnitor_naturality _ := hom_ext (by simp)
  pentagon _ _ _ _ := hom_ext (by simp)
  triangle _ _ := hom_ext (by simp)

/-- `ᘁg = g⁻¹`, with unit and counit `1`. -/
instance : LeftRigidCategory (Tw k G χ) where
  leftDual X :=
    { leftDual := ⟨X.as⁻¹⟩
      exact :=
        { coevaluation' := ofEq (by exact (inv_mul_cancel X.as).symm) 1
          evaluation' := ofEq (by exact mul_inv_cancel X.as) 1
          coevaluation_evaluation' := hom_ext (by simp)
          evaluation_coevaluation' := hom_ext (by simp) } }

@[simp] lemma leftDual_as (X : Tw k G χ) : (ᘁX).as = X.as⁻¹ := rfl
@[simp] lemma v_coevaluation (X : Tw k G χ) : v (η_ (ᘁX) X) = 1 := rfl
@[simp] lemma v_evaluation (X : Tw k G χ) : v (ε_ (ᘁX) X) = 1 := rfl
@[simp] lemma v_coevaluation' (X : Tw k G χ) :
    v (@ExactPairing.coevaluation' _ _ _ (ᘁX) X _) = 1 := rfl
@[simp] lemma v_evaluation' (X : Tw k G χ) : v (@ExactPairing.evaluation' _ _ _ (ᘁX) X _) = 1 :=
  rfl

/-- The pivotal structure `i_g = χ(g)`. -/
instance : PivotalCategory (Tw k G χ) where
  pivot X := isoOfEq (by exact (inv_inv X.as).symm) (χ X.as)
  pivot_naturality {X Y} f := by
    apply hom_ext
    simp only [leftAdjointMate, v_comp, v_isoOfEq_hom, v_whiskerLeft, v_whiskerRight,
      v_leftUnitor_inv, v_rightUnitor_hom, v_associator_hom, v_coevaluation, v_evaluation]
    by_cases h : X.as = Y.as
    · rw [h]; ring
    · rw [v_eq_zero f h]; ring
  pivot_tensor X Y := by
    apply hom_ext
    simp [leftAdjointMate, leftDualTensorIso, leftDualIso, ExactPairing.tensor_coevaluation,
      ExactPairing.tensor_evaluation, monoidalComp]

@[simp] lemma v_pivot_hom (X : Tw k G χ) : v (pivot X).hom = χ X.as := rfl
@[simp] lemma v_pivot_inv (X : Tw k G χ) : v (pivot X).inv = ↑(χ X.as)⁻¹ := rfl

/-- Hom spaces are `k`-modules, composition is bilinear. -/
instance : Preadditive (Tw k G χ) where
  homGroup X Y := inferInstanceAs (AddCommGroup ↥(diag k X.as Y.as))
  add_comp _ _ _ f f' g := Subtype.ext (add_mul f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (mul_add f.1 g.1 g'.1)

/-- `R`-linear structure for any `R` over which `k` is an algebra. -/
instance (R : Type) [CommSemiring R] [Algebra R k] : Linear R (Tw k G χ) where
  homModule X Y := inferInstanceAs (Module R ↥(diag k X.as Y.as))
  smul_comp _ _ _ r f g := Subtype.ext (smul_mul_assoc r f.1 g.1)
  comp_smul _ _ _ f r g := Subtype.ext (mul_smul_comm r f.1 g.1)

instance : MonoidalPreadditive (Tw k G χ) where
  whiskerLeft_zero := rfl
  zero_whiskerRight := rfl
  whiskerLeft_add _ _ := rfl
  add_whiskerRight _ _ := rfl

instance (R : Type) [CommSemiring R] [Algebra R k] : MonoidalLinear R (Tw k G χ) where
  whiskerLeft_smul _ _ _ _ _ := rfl
  smul_whiskerRight _ _ _ _ _ := rfl

@[simp] lemma v_smul (R : Type) [CommSemiring R] [Algebra R k] {X Y : Tw k G χ} (r : R)
    (f : X ⟶ Y) : v (r • f) = r • v f := rfl
@[simp] lemma v_zero {X Y : Tw k G χ} : v (0 : X ⟶ Y) = 0 := rfl

lemma v_leftTrace {X : Tw k G χ} (f : X ⟶ X) : v (leftTrace f) = v f * χ X.as := by
  simp [leftTrace]

lemma v_rightTrace {X : Tw k G χ} (f : X ⟶ X) : v (rightTrace f) = ↑(χ X.as)⁻¹ * v f := by
  simp [rightTrace]

/-- A twist with `χ² = 1` is spherical. -/
theorem isSpherical_tw (hχ : ∀ g, χ g * χ g = 1) : PivotalCategory.IsSpherical (Tw k G χ) :=
  { leftTrace_eq_rightTrace := fun {X} f => by
      apply hom_ext
      rw [v_leftTrace, v_rightTrace, inv_eq_of_mul_eq_one_right (hχ X.as), mul_comm] }

/-- Hom spaces of `Tw k G χ` are at most one-dimensional. -/
theorem finiteDimensional_hom_tw (X Y : Tw k G χ) : FiniteDimensional k (X ⟶ Y) :=
  inferInstanceAs (FiniteDimensional k ↥(diag k X.as Y.as))

/-- A twist with `χ² = 1` is an additive spherical category over `k`. -/
theorem isAdditiveSpherical_tw (hχ : ∀ g, χ g * χ g = 1) : PivotalCategory.IsAdditiveSpherical (Tw
    k G χ) k :=
  { toIsSpherical := isSpherical_tw hχ
    bijective_smul_id := ⟨fun a b h => by simpa using congrArg v h,
      fun f => ⟨v f, hom_ext (by simp)⟩⟩
    finiteDimensional_hom := finiteDimensional_hom_tw }

/-- A twist with `χ² = 1` is non-degenerate: `Θ(f, g) = χ(a) f g`. -/
theorem isNondegenerateSpherical_tw (hχ : ∀ g, χ g * χ g = 1) :
    IsNondegenerateSpherical (Tw k G χ) k :=
  { toIsAdditiveSpherical := isAdditiveSpherical_tw hχ
    nondegenerate := fun A B => by
      constructor
      · intro f hf
        by_cases h : A.as = B.as
        · have h1 : leftTrace (f ≫ ofEq h.symm 1) = 0 := hf _
          have h2 := congrArg v h1
          rw [v_leftTrace, v_comp, v_ofEq, mul_one, v_zero] at h2
          exact hom_ext ((mul_eq_zero.1 h2).resolve_right (Units.ne_zero _))
        · exact hom_ext (v_eq_zero f h)
      · intro g hg
        by_cases h : B.as = A.as
        · have h1 : leftTrace (ofEq h.symm 1 ≫ g) = 0 := hg _
          have h2 := congrArg v h1
          rw [v_leftTrace, v_comp, v_ofEq, one_mul, v_zero] at h2
          exact hom_ext ((mul_eq_zero.1 h2).resolve_right (Units.ne_zero _))
        · exact hom_ext (v_eq_zero g h) }

lemma tw_ext {X Y : Tw k G χ} (h : X.as = Y.as) : X = Y := by
  cases X; cases Y; cases h; rfl

/-- Isomorphic objects of `Tw k G χ` have the same degree. -/
lemma as_eq_of_iso {X Y : Tw k G χ} (e : X ≅ Y) : X.as = Y.as := by
  by_contra h
  have := congrArg v e.hom_inv_id
  rw [v_comp, v_eq_zero e.hom h, zero_mul, v_id] at this
  exact zero_ne_one this

/-- Every object of `Tw k G χ` is simple, `End(g) = k`. -/
theorem isScalarSimple_tw (X : Tw k G χ) : IsScalarSimple k X :=
  ⟨fun a b h => by simpa using congrArg v h, fun f => ⟨v f, hom_ext (by simp)⟩⟩

instance (X Y : Tw k G χ) : FiniteDimensional k (X ⟶ Y) := finiteDimensional_hom_tw X Y

/-- `End(g) ≅ k`. -/
def endEquiv (X : Tw k G χ) : (X ⟶ X) ≃ₗ[k] k where
  toFun := v
  invFun := ofEq rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

open scoped Classical in
lemma finrank_hom_tw (X Y : Tw k G χ) :
    Module.finrank k (X ⟶ Y) = if X = Y then 1 else 0 := by
  split_ifs with h
  · subst h; exact (endEquiv X).finrank_eq.trans (Module.finrank_self k)
  · have : Subsingleton (X ⟶ Y) := ⟨fun f g => hom_ext (by
      rw [v_eq_zero f fun e => h (tw_ext e), v_eq_zero g fun e => h (tw_ext e)])⟩
    exact Module.finrank_zero_of_subsingleton

section Finite

variable [Fintype G]

instance : Fintype (Tw k G χ) := Fintype.ofEquiv G ⟨Tw.mk, Tw.as, fun _ => rfl, fun _ => rfl⟩

open scoped Classical in
/-- All objects of `Tw k G χ` (one per degree) form BW's set `J`, for finite `G`. -/
theorem isSimpleRepresentatives_univ_tw :
    IsSimpleRepresentatives k (Set.univ : Set (Tw k G χ)) := by
  refine ⟨fun a _ h => by simpa using congrArg v ((IsZero.iff_id_eq_zero a).1 h),
    fun a _ b _ hab => ⟨fun e => hab (tw_ext (as_eq_of_iso e))⟩, fun X Y => ?_⟩
  have hs : Function.Surjective (compSum k Set.univ X Y) := fun f =>
    ⟨DirectSum.lof k _ (fun b : (Set.univ : Set (Tw k G χ)) => TensorProduct k (X ⟶ b.1) (b.1 ⟶ Y))
      ⟨X, trivial⟩ (TensorProduct.tmul k (𝟙 X) f), by simp [compSum, DirectSum.toModule_lof]⟩
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hs, hs⟩
  rw [Module.finrank_directSum, finrank_hom_tw]
  simp only [Module.finrank_tensorProduct, finrank_hom_tw]
  rw [Finset.sum_eq_single ⟨X, trivial⟩]
  · simp
  · intro b _ hb
    rw [if_neg (fun h => hb (Subtype.ext h.symm)), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- For finite `G` and `χ² = 1`, `Tw k G χ` is a semisimple spherical category. -/
theorem isSemisimpleSpherical_tw (hχ : ∀ g, χ g * χ g = 1) :
    PivotalCategory.IsSemisimpleSpherical (Tw k G χ) k :=
  { toIsNondegenerateSpherical := isNondegenerateSpherical_tw hχ
    exists_isSimpleRepresentatives := ⟨Set.univ, isSimpleRepresentatives_univ_tw⟩ }

/-- For finite `G` and `χ² = 1`, `Tw k G χ` (the graded lines, the simple objects of `Vec_G`, with
a spherical structure) is a spherical fusion category. -/
theorem isSphericalFusion_tw (hχ : ∀ g, χ g * χ g = 1) : IsSphericalFusion (Tw k G χ) k :=
  { toIsSemisimpleSpherical := isSemisimpleSpherical_tw hχ
    finite_simples := ⟨Set.univ, Set.finite_univ, fun X _ => ⟨X, trivial, ⟨Iso.refl X⟩⟩⟩ }

end Finite

/-- Non-instance: the ℤ-graded lines `Tw ℚ (Multiplicative ℤ) 1` are not a spherical fusion
category: its simple objects, one per degree, form infinitely many isomorphism classes. -/
theorem not_isSphericalFusion_multiplicativeInt :
    ¬ IsSphericalFusion (Tw ℚ (Multiplicative ℤ) 1) ℚ := by
  intro h
  obtain ⟨S, hS, hcov⟩ := h.finite_simples
  obtain ⟨g, hg⟩ := (hS.image Tw.as).exists_notMem
  obtain ⟨a, ha, ⟨e⟩⟩ := hcov ⟨g⟩ (isScalarSimple_tw _)
  exact hg ⟨a, ha, (as_eq_of_iso e).symm⟩

/-- The character `n ↦ 2^n` of `Multiplicative ℤ`. -/
def twoPow : Multiplicative ℤ →* ℚˣ := zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)

/-- Non-instance: the ℤ-graded lines with pivotal structure `n ↦ 2^n` are not a semisimple
spherical category: already the parent's trace clause fails, the generator having left trace `2`
and right trace `1/2`. -/
theorem not_isSemisimpleSpherical_twoPow :
    ¬ PivotalCategory.IsSemisimpleSpherical (Tw ℚ (Multiplicative ℤ) twoPow) ℚ := fun h => by
  have e := congrArg v (h.toIsNondegenerateSpherical.toIsAdditiveSpherical.toIsSpherical
    |>.leftTrace_eq_rightTrace (𝟙 (⟨Multiplicative.ofAdd 1⟩ : Tw ℚ (Multiplicative ℤ) twoPow)))
  rw [v_leftTrace, v_rightTrace, v_id] at e
  simp [twoPow] at e
  norm_num at e

/-- The sign character `ℤˣ → ℚˣ`. -/
def sgn : ℤˣ →* ℚˣ := Units.map (Int.castRingHom ℚ).toMonoidHom

/-- The generator `-1` of `ℤˣ`, a self-dual object (`(-1)⁻¹ = -1`). -/
def gen (χ : ℤˣ →* ℚˣ) : Tw ℚ ℤˣ χ := ⟨-1⟩

/-- The two graded lines `Tw ℚ ℤˣ sgn` form a spherical fusion category. -/
theorem isSphericalFusion_sgn : IsSphericalFusion (Tw ℚ ℤˣ sgn) ℚ :=
  isSphericalFusion_tw fun g => by
    rcases Int.units_eq_one_or g with rfl | rfl <;> ext <;> simp [sgn]

/-- The trivial character squares to `1`. -/
theorem one_mul_self_eq_one (g : ℤˣ) : (1 : ℤˣ →* ℚˣ) g * (1 : ℤˣ →* ℚˣ) g = 1 := by simp

/-- The sign character squares to `1` (`(-1)² = 1`). -/
theorem sgn_mul_self_eq_one (g : ℤˣ) : sgn g * sgn g = 1 := by
  rcases Int.units_eq_one_or g with rfl | rfl <;> ext <;> simp [sgn]

/-- Value (Definitions 2.4 and 2.5 at the sign model): the generator has left and right
trace both `-1`, so its quantum dimension `dim_q = tr_L(1)` is `-1`, read through `End(𝟙) = ℚ`. -/
theorem leftTrace_eq_rightTrace_gen_sgn :
    leftTrace (𝟙 (gen sgn)) = (-1 : ℚ) • 𝟙 (𝟙_ (Tw ℚ ℤˣ sgn)) ∧
      rightTrace (𝟙 (gen sgn)) = (-1 : ℚ) • 𝟙 (𝟙_ (Tw ℚ ℤˣ sgn)) := by
  constructor <;> apply hom_ext
  · rw [v_leftTrace, v_smul, v_id, v_id]
    simp [gen, sgn]
  · rw [v_rightTrace, v_smul, v_id, v_id]
    simp [gen, sgn]

/-- The two graded lines `Tw ℚ ℤˣ sgn` (pivot `-1` on the generator) form a semisimple spherical
category. -/
theorem isSemisimpleSpherical_sgn : PivotalCategory.IsSemisimpleSpherical (Tw ℚ ℤˣ sgn) ℚ :=
  isSemisimpleSpherical_tw sgn_mul_self_eq_one

/-- The two graded lines `Tw ℚ ℤˣ 1` form a semisimple spherical category. -/
theorem isSemisimpleSpherical_one : PivotalCategory.IsSemisimpleSpherical (Tw ℚ ℤˣ 1) ℚ :=
  isSemisimpleSpherical_tw one_mul_self_eq_one

/-- The two lines with trivial pivot, the representations of `ℚ[ℤ/2]`: the unit and the generator
are not isomorphic, their set `J` represents the simple objects, and both have dimension `1` on
either side. -/
theorem twoLines_one_dims :
    IsSimpleRepresentatives ℚ (Set.univ : Set (Tw ℚ ℤˣ 1)) ∧
      IsEmpty (gen 1 ≅ 𝟙_ (Tw ℚ ℤˣ 1)) ∧
      (∀ X : Tw ℚ ℤˣ 1, leftTrace (𝟙 X) = 𝟙 (𝟙_ (Tw ℚ ℤˣ 1)) ∧
        rightTrace (𝟙 X) = 𝟙 (𝟙_ (Tw ℚ ℤˣ 1))) :=
  ⟨isSimpleRepresentatives_univ_tw,
    ⟨fun e => by
      have h := congrArg Units.val (as_eq_of_iso e)
      norm_num [gen] at h⟩,
    fun X => ⟨hom_ext (by simp [v_leftTrace]), hom_ext (by simp [v_rightTrace])⟩⟩

/-- The two graded lines `Tw ℚ ℤˣ 1` form a spherical fusion category. -/
theorem isSphericalFusion_one : IsSphericalFusion (Tw ℚ ℤˣ 1) ℚ :=
  isSphericalFusion_tw one_mul_self_eq_one

/-- The generator `-1` of the two graded lines `Tw ℚ ℤˣ χ` is not isomorphic to the unit, so these
categories have at least two isomorphism classes of simple objects. -/
theorem isEmpty_gen_iso_unit (χ : ℤˣ →* ℚˣ) : IsEmpty (gen χ ≅ 𝟙_ (Tw ℚ ℤˣ χ)) :=
  ⟨fun e => by
    have h := congrArg Units.val (as_eq_of_iso e)
    norm_num [gen] at h⟩

/-- Value: the two graded lines with trivial pivot have exactly two simple objects, every object
being simple and none isomorphic to the other, and both have dimension `1`. -/
theorem card_simples_twoLines_one :
    (∀ X : Tw ℚ ℤˣ 1, IsScalarSimple ℚ X) ∧
      (∀ X Y : Tw ℚ ℤˣ 1, Nonempty (X ≅ Y) → X = Y) ∧ Nat.card (Tw ℚ ℤˣ 1) = 2 ∧
      ∀ X : Tw ℚ ℤˣ 1, leftDim X = (1 : ℚ) • 𝟙 (𝟙_ (Tw ℚ ℤˣ 1)) :=
  ⟨fun _ => isScalarSimple_tw _, fun _ _ ⟨e⟩ => tw_ext (as_eq_of_iso e),
    by rw [Nat.card_congr ⟨Tw.as, Tw.mk, fun _ => rfl, fun _ => rfl⟩, Nat.card_eq_fintype_card,
      Fintype.card_units_int],
    fun X => by rw [one_smul]; exact (twoLines_one_dims.2.2 X).1⟩

/-- The generator `-1` of the two graded lines `Tw ℚ ℤˣ χ` is non-zero. -/
theorem not_isZero_gen (χ : ℤˣ →* ℚˣ) : ¬ IsZero (gen χ) := fun h => by
  simpa using congrArg v ((IsZero.iff_id_eq_zero (gen χ)).1 h)

section MatVec

open scoped Canon.Models.MatVec

/-- BW's set `J = {𝟙}` (the line `ℚ`) in finite-dimensional rational vector spaces: `ℚ` is
non-zero, the pairwise clause is empty on a singleton, and the composition map
`Hom(x, ℚ) ⊗ Hom(ℚ, y) → Hom(x, y)` is bijective (rank-one matrices span; dimensions agree). -/
theorem isSimpleRepresentatives_matVec :
    IsSimpleRepresentatives ℚ ({𝟙_ Canon.Models.MatVec.Obj} : Set Canon.Models.MatVec.Obj) :=
  ⟨fun a ha => by rw [Set.mem_singleton_iff.1 ha]; exact Canon.Models.MatVec.not_isZero_unit,
    Set.pairwise_singleton _ _, Canon.Models.MatVec.bijective_compSum_unit⟩

/-- Example 6.2(1) of Barrett–Westbury for the Hopf algebra `ℚ`: finite-dimensional rational vector
spaces, as matrices, form a semisimple spherical category, with `J = {ℚ}`. -/
theorem isSemisimpleSpherical_matVec : PivotalCategory.IsSemisimpleSpherical
    Canon.Models.MatVec.Obj ℚ :=
  { toIsNondegenerateSpherical := Canon.Models.MatVec.isNondegenerateSpherical
    exists_isSimpleRepresentatives := ⟨_, isSimpleRepresentatives_matVec⟩ }

/-- Finite-dimensional rational vector spaces, as matrices, form a spherical fusion category with
one class of simple objects, the line `ℚ`. -/
theorem isSphericalFusion_matVec : IsSphericalFusion Canon.Models.MatVec.Obj ℚ :=
  { toIsSemisimpleSpherical := isSemisimpleSpherical_matVec
    finite_simples :=
      ⟨{𝟙_ _}, Set.finite_singleton _, Canon.Models.MatVec.exists_iso_unit_of_bijective⟩ }

/-- A morphism of the matrix category is a matrix. -/
theorem matVec_hom_eq (X Y : Canon.Models.MatVec.Obj) : (X ⟶ Y) = Matrix X.I Y.I ℚ := rfl

/-- Identification: the quantum dimension of `ℚ^n` is its dimension `n` (`w = 1`). -/
theorem matVec_leftDim (n : ℕ) :
    leftDim (⟨Fin n⟩ : Canon.Models.MatVec.Obj) = (n : ℚ) • 𝟙 (𝟙_ Canon.Models.MatVec.Obj) :=
  Canon.Models.MatVec.leftDim_fin n

/-- In rational vector spaces `ℚ` is simple and every simple object is isomorphic to it. -/
theorem lemma211_matVec :
    IsScalarSimple ℚ (𝟙_ Canon.Models.MatVec.Obj) ∧
      ∀ X : Canon.Models.MatVec.Obj, IsScalarSimple ℚ X → Nonempty (X ≅ 𝟙_ _) :=
  ⟨isScalarSimple_of_mem ℚ isSimpleRepresentatives_matVec (Set.mem_singleton _), fun X hX => by
    obtain ⟨a, ha, e⟩ := Canon.Models.MatVec.exists_iso_unit_of_bijective X hX
    rw [Set.mem_singleton_iff.1 ha] at e
    exact e⟩

/-- Unlike in the two graded lines `Tw ℚ ℤˣ 1`, where every object is simple, the plane `ℚ²` is not
simple: it has a four-dimensional endomorphism space, and its endomorphisms decompose uniquely
through the line `ℚ`. -/
theorem separation_matVec :
    (∀ X : Tw ℚ ℤˣ 1, IsScalarSimple ℚ X) ∧
      ¬ IsScalarSimple ℚ Canon.Models.MatVec.plane ∧
      Module.finrank ℚ (Canon.Models.MatVec.plane ⟶ Canon.Models.MatVec.plane) = 4 ∧
      Function.Bijective (compSum ℚ {𝟙_ Canon.Models.MatVec.Obj} Canon.Models.MatVec.plane
        Canon.Models.MatVec.plane) :=
  ⟨isScalarSimple_tw, Canon.Models.MatVec.not_bijective_plane,
    Canon.Models.MatVec.finrank_end_plane, Canon.Models.MatVec.bijective_compSum_unit _ _⟩

/-- Non-example: the plane `ℚ²` alone is not a set `J` of simple representatives, since members
of `J` must be simple. -/
theorem not_isSimpleRepresentatives_plane :
    ¬ IsSimpleRepresentatives ℚ ({Canon.Models.MatVec.plane} : Set Canon.Models.MatVec.Obj) :=
  fun h => Canon.Models.MatVec.not_bijective_plane (isScalarSimple_of_mem ℚ h (Set.mem_singleton _))

/-- Lemma 2.11 read at the matrix model: an instance of the general `lemma211` at `J = {ℚ}`. -/
theorem lemma211_matVec_general :
    (∀ X : Canon.Models.MatVec.Obj, IsScalarSimple ℚ X →
        ∃! a : ({𝟙_ Canon.Models.MatVec.Obj} : Set Canon.Models.MatVec.Obj), Nonempty (X ≅ a.1)) ∧
      ∀ a ∈ ({𝟙_ Canon.Models.MatVec.Obj} : Set Canon.Models.MatVec.Obj), IsScalarSimple ℚ a :=
  lemma211 ℚ isSimpleRepresentatives_matVec

/-- In pairs of rational vector spaces `End(𝟙) = ℚ × ℚ`: the object `(ℚ, 0)` has endomorphisms `ℚ`
through `c ↦ c • 1`, yet it is not simple over the unit, as `(1, 0) ∈ End(𝟙)` is no scalar. -/
theorem exists_isScalarSimple_not_isScalarSimpleOverUnit :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : MonoidalCategory C)
      (_ : Linear ℚ C) (X : C), IsScalarSimple ℚ X ∧ ¬ IsScalarSimpleOverUnit ℚ X := by
  refine ⟨Canon.Models.MatVec.Obj × Canon.Models.MatVec.Obj, inferInstance, inferInstance,
    inferInstance, inferInstance, (⟨PUnit⟩, ⟨Empty⟩), ⟨fun c d h => ?_, fun f => ?_⟩, ?_⟩
  · have h1 : c • 𝟙 (⟨PUnit⟩ : Canon.Models.MatVec.Obj) = d • 𝟙 _ :=
      congrArg (fun g : ((⟨PUnit⟩, ⟨Empty⟩) : Canon.Models.MatVec.Obj × Canon.Models.MatVec.Obj) ⟶
        (⟨PUnit⟩, ⟨Empty⟩) => g.1) h
    have h2 := congrArg (fun m => Canon.Models.MatVec.mat m PUnit.unit PUnit.unit) h1
    simpa only [Canon.Models.MatVec.mat_smul, Canon.Models.MatVec.mat_id, ↓reduceIte, mul_one]
      using h2
  · refine ⟨Canon.Models.MatVec.mat f.1 PUnit.unit PUnit.unit, Prod.ext ?_ ?_⟩
    · refine Canon.Models.MatVec.hom_ext fun i j => ?_
      cases i; cases j
      simp only [prod_Hom, prod_id, Prod.smul_mk, Canon.Models.MatVec.mat_smul,
        Canon.Models.MatVec.mat_id, ↓reduceIte, mul_one]
    · exact Canon.Models.MatVec.hom_ext fun i => i.elim
  · rintro ⟨⟨-, hs⟩, -⟩
    obtain ⟨c, hc⟩ := hs ((𝟙 _, 0) : 𝟙_ (Canon.Models.MatVec.Obj × Canon.Models.MatVec.Obj) ⟶ 𝟙_ _)
    have h1 : c • 𝟙 (𝟙_ Canon.Models.MatVec.Obj) = 𝟙 _ :=
      congrArg (fun g : 𝟙_ (Canon.Models.MatVec.Obj × Canon.Models.MatVec.Obj) ⟶ 𝟙_ _ => g.1) hc
    have h2 : c • 𝟙 (𝟙_ Canon.Models.MatVec.Obj) = 0 :=
      congrArg (fun g : 𝟙_ (Canon.Models.MatVec.Obj × Canon.Models.MatVec.Obj) ⟶ 𝟙_ _ => g.2) hc
    rw [h1] at h2
    exact Canon.Models.MatVec.not_isZero_unit ((IsZero.iff_id_eq_zero _).2 h2)

end MatVec

section GradedMatVec

open scoped Canon.Models.GradedMatVec

open Canon.Models.GradedMatVec (line lines both)

/-- The two graded lines form BW's set `J`: non-zero, not isomorphic, and every graded matrix
decomposes uniquely through them. -/
theorem isSimpleRepresentatives_gradedMatVec : IsSimpleRepresentatives ℚ lines :=
  ⟨by rintro _ ⟨d, rfl⟩; exact Canon.Models.GradedMatVec.not_isZero_line d,
    by
      rintro _ ⟨d, rfl⟩ _ ⟨e, rfl⟩ hde
      exact Canon.Models.GradedMatVec.isEmpty_line_iso fun h => hde (congrArg line h),
    Canon.Models.GradedMatVec.bijective_compSum_lines⟩

/-- `ℤ/2`-graded finite-dimensional rational vector spaces, as parity-preserving matrices, with the
sign pivotal structure form a semisimple spherical category, with `J` the two graded lines. -/
theorem isSemisimpleSpherical_gradedMatVec :
    PivotalCategory.IsSemisimpleSpherical Canon.Models.GradedMatVec.Obj ℚ :=
  { toIsNondegenerateSpherical := Canon.Models.GradedMatVec.isNondegenerateSpherical
    exists_isSimpleRepresentatives := ⟨lines, isSimpleRepresentatives_gradedMatVec⟩ }

/-- `ℤ/2`-graded finite-dimensional rational vector spaces, as parity-preserving matrices, with the
sign pivotal structure form a spherical fusion category; its simple objects fall into two
classes, the even and the odd line (`lemma211_gradedMatVec`). -/
theorem isSphericalFusion_gradedMatVec : IsSphericalFusion Canon.Models.GradedMatVec.Obj ℚ :=
  haveI := isSemisimpleSpherical_gradedMatVec
  (isSphericalFusion_iff (C := Canon.Models.GradedMatVec.Obj) ℚ).2
    ⟨lines, isSimpleRepresentatives_gradedMatVec, Set.finite_range line⟩

/-- Lemma 2.11 read at the graded model: an instance of the general `lemma211` at `J` = the two
graded lines. Every simple object is isomorphic to exactly one of them, and both are simple. -/
theorem lemma211_gradedMatVec :
    (∀ X : Canon.Models.GradedMatVec.Obj, IsScalarSimple ℚ X →
        ∃! a : lines, Nonempty (X ≅ a.1)) ∧ ∀ a ∈ lines, IsScalarSimple ℚ a :=
  lemma211 ℚ isSimpleRepresentatives_gradedMatVec

/-- The two members of `J`: the even line has quantum dimension `1`, the odd line `-1`; both are
simple and they are not isomorphic. -/
theorem lines_gradedMatVec :
    leftDim (line 0) = (1 : ℚ) • 𝟙 (𝟙_ Canon.Models.GradedMatVec.Obj) ∧
      leftDim (line 1) = (-1 : ℚ) • 𝟙 (𝟙_ Canon.Models.GradedMatVec.Obj) ∧
      IsScalarSimple ℚ (line 0) ∧ IsScalarSimple ℚ (line 1) ∧ IsEmpty (line 0 ≅ line 1) :=
  ⟨Canon.Models.GradedMatVec.leftDim_line_zero, Canon.Models.GradedMatVec.leftDim_line_one,
    Canon.Models.GradedMatVec.bijective_line 0,
    Canon.Models.GradedMatVec.bijective_line 1,
    Canon.Models.GradedMatVec.isEmpty_line_iso Canon.Models.GradedMatVec.one_ne_zero'.symm⟩

/-- The decomposition at a non-simple object with both parities: `ℚ^{1|1}` is not simple, its
endomorphisms form a two-dimensional space, and the composition map through the two lines is
bijective there. -/
theorem decomposition_both_gradedMatVec :
    ¬ IsScalarSimple ℚ both ∧ Module.finrank ℚ (both ⟶ both) = 2 ∧
      Function.Bijective (compSum ℚ lines both both) :=
  ⟨Canon.Models.GradedMatVec.not_bijective_both,
    Canon.Models.GradedMatVec.finrank_end_both,
    Canon.Models.GradedMatVec.bijective_compSum_lines both both⟩

/-- Non-example: neither line alone is a set `J` (the empty set:
`not_isSimpleRepresentatives_empty`). The other line is simple, so by Lemma 2.11 it would be
isomorphic to the one member left, of the other parity. -/
theorem not_isSimpleRepresentatives_line (d : ZMod 2) :
    ¬ IsSimpleRepresentatives ℚ ({line d} : Set Canon.Models.GradedMatVec.Obj) := fun h => by
  obtain ⟨⟨a, ha⟩, ⟨e⟩, -⟩ :=
    (lemma211 ℚ h).1 (line (d + 1)) (Canon.Models.GradedMatVec.bijective_line _)
  rw [Set.mem_singleton_iff] at ha
  subst ha
  refine (Canon.Models.GradedMatVec.isEmpty_line_iso fun hd => ?_).false e
  apply Canon.Models.GradedMatVec.one_ne_zero'
  calc (1 : ZMod 2) = d + 1 - d := by ring
    _ = 0 := by rw [hd, sub_self]

end GradedMatVec

section Borderline

open scoped Canon.Models.GradedMatVec

open CategoryTheory.SphericalSimples

/-- Non-instance: graded spaces with an even number of odd lines form a non-degenerate spherical
category without simple representatives: only the even line is simple, and no map of the pair of
odd lines factors through it. -/
theorem not_isSemisimpleSpherical_evenOdd :
    ¬ PivotalCategory.IsSemisimpleSpherical evenOdd.FullSubcategory ℚ := by
  intro h
  obtain ⟨J, hJ⟩ := h.exists_isSimpleRepresentatives
  have : ∀ X Y : evenOdd.FullSubcategory, FiniteDimensional ℚ (X ⟶ Y) :=
    isNondegenerateSpherical_evenOdd.finiteDimensional_hom
  have h0 : compSum ℚ J oddPair oddPair = 0 := by
    classical
    refine DirectSum.linearMap_ext ℚ fun a => TensorProduct.ext' fun f g => ?_
    rw [LinearMap.comp_apply, compSum_lof, LinearMap.zero_comp, LinearMap.zero_apply]
    obtain ⟨a, ha⟩ := a
    have hs := isScalarSimple_of_mem ℚ hJ ha
    refine ObjectProperty.hom_ext _ (Canon.Models.GradedMatVec.hom_ext fun i j => ?_)
    show ∑ y, Canon.Models.GradedMatVec.mat f.hom i y * Canon.Models.GradedMatVec.mat g.hom y j = 0
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [Canon.Models.GradedMatVec.mat_eq_zero f.hom, zero_mul]
    intro e
    have hy : a.obj.deg y = 1 := e.symm
    have hone : ∀ z, z = y := fun z => by
      by_contra hz
      obtain ⟨c, hc⟩ := hs.2 (ObjectProperty.homMk (Canon.Models.GradedMatVec.elem y y rfl))
      have h1 := congrArg (fun m : a ⟶ a => Canon.Models.GradedMatVec.mat m.hom y y) hc
      have h2 := congrArg (fun m : a ⟶ a => Canon.Models.GradedMatVec.mat m.hom z z) hc
      change c * (if y = y then (1 : ℚ) else 0) = if y = y ∧ y = y then 1 else 0 at h1
      change c * (if z = z then (1 : ℚ) else 0) = if z = y ∧ z = y then 1 else 0 at h2
      simp [hz] at h1 h2
      exact one_ne_zero (h1.symm.trans h2)
    have hp : ∑ i, a.obj.deg i = 0 := a.property
    rw [Fintype.sum_eq_single y fun z hz => absurd (hone z) hz, hy] at hp
    exact Canon.Models.GradedMatVec.one_ne_zero' hp
  obtain ⟨x, hx⟩ := (hJ.2.2 oddPair oddPair).2 (𝟙 _)
  rw [h0, LinearMap.zero_apply] at hx
  have := congrArg (fun m : oddPair ⟶ oddPair =>
    Canon.Models.GradedMatVec.mat m.hom (0 : Fin 2) (0 : Fin 2)) hx
  change (0 : ℚ) = if (0 : Fin 2) = 0 then 1 else 0 at this
  simp at this

/-- Example: the lines graded by `ℤ` are semisimple spherical, every line being simple and every
morphism passing through exactly one of them. -/
theorem isSemisimpleSpherical_twistedLine_int :
    PivotalCategory.IsSemisimpleSpherical (TwistedLine ℚ (Multiplicative ℤ) 1) ℚ :=
  { toIsNondegenerateSpherical := isNondegenerateSpherical_twistedLine
    exists_isSimpleRepresentatives := ⟨Set.univ,
      fun a _ h => by
        simpa using congrArg TwistedLine.scalar ((IsZero.iff_id_eq_zero a).1 h),
      fun a _ b _ hab => ⟨fun e => hab (by
        by_contra hne
        have hd : a.deg ≠ b.deg := fun hd => hne (by cases a; cases b; simp_all)
        have h1 := congrArg TwistedLine.scalar e.hom_inv_id
        rw [TwistedLine.scalar_comp, TwistedLine.scalar_eq_zero e.hom hd, zero_mul,
          TwistedLine.scalar_id] at h1
        exact zero_ne_one h1)⟩,
      bijective_compSum_twistedLine⟩ }

/-- Non-instance: the lines graded by `ℤ` are not a spherical fusion category, having a simple
line in each of infinitely many degrees. -/
theorem not_isSphericalFusion_twistedLine_int :
    ¬ IsSphericalFusion (TwistedLine ℚ (Multiplicative ℤ) 1) ℚ := by
  intro h
  obtain ⟨S, hS, hcov⟩ := h.finite_simples
  obtain ⟨g, hg⟩ := (hS.image TwistedLine.deg).exists_notMem
  obtain ⟨a, ha, ⟨e⟩⟩ := hcov ⟨g⟩
    ⟨fun x y hxy => by simpa using congrArg TwistedLine.scalar hxy,
      fun f => ⟨TwistedLine.scalar f, TwistedLine.hom_ext (by simp)⟩⟩
  refine hg ⟨a, ha, ?_⟩
  by_contra hne
  have h1 := congrArg TwistedLine.scalar e.hom_inv_id
  rw [TwistedLine.scalar_comp, TwistedLine.scalar_eq_zero e.hom fun hd => hne hd.symm, zero_mul,
    TwistedLine.scalar_id] at h1
  exact zero_ne_one h1

end Borderline

section Exclusions

variable {C : Type*} [Category C] [Preadditive C] (k : Type*) [Field k] [Linear k C]

/-- Degenerate case: a zero object is no representative, even in a category where it would
decompose every morphism. -/
theorem not_isSimpleRepresentatives_of_isZero {a : C} (ha : IsZero a) :
    ¬ IsSimpleRepresentatives k ({a} : Set C) := fun h => h.1 a rfl ha

end Exclusions

open scoped Canon.Models.GradedMatVec in
/-- Non-example: the two lines together with their sum are too many: morphisms factor through
them, but not uniquely, and the sum is not simple. -/
theorem not_isSimpleRepresentatives_lines_both :
    ¬ IsSimpleRepresentatives ℚ
      (insert Canon.Models.GradedMatVec.both Canon.Models.GradedMatVec.lines) := fun h =>
  Canon.Models.GradedMatVec.not_bijective_both (isScalarSimple_of_mem ℚ h (Or.inl rfl))

end CategoryTheory.SemisimpleSphericalSanity

namespace AliasAgreement.NonZero

/-- An object is non-zero exactly when its endomorphism ring is not the zero ring, in any
preadditive category. -/
theorem not_isZero_iff_nontrivial_end {C : Type*} [CategoryTheory.Category C]
    [CategoryTheory.Preadditive C] (a : C) :
    ¬ CategoryTheory.Limits.IsZero a ↔ Nontrivial (CategoryTheory.End a) := by
  rw [CategoryTheory.Limits.IsZero.iff_id_eq_zero, ← not_subsingleton_iff_nontrivial,
    ← subsingleton_iff_zero_eq_one]
  exact not_congr eq_comm

end AliasAgreement.NonZero

namespace CategoryTheory.SemisimpleSphericalSanity

open MonoidalCategory PivotalCategory Limits

open scoped Canon.Models.MatVec

/-- The generator `-1` of the two graded lines `Tw ℚ ℤˣ 1` is simple, its endomorphisms being the
scalars `ℚ`, while the plane `ℚ²` is not: the matrix unit `E₀₀` is no multiple of the identity. -/
theorem test_isScalarSimple_gen_not_plane :
    IsScalarSimple ℚ (gen 1) ∧ ¬ IsScalarSimple ℚ Canon.Models.MatVec.plane := by
  refine ⟨⟨fun a b h => by simpa using congrArg v h, fun f => ⟨v f, hom_ext (by simp)⟩⟩,
    Canon.Models.MatVec.not_bijective_plane⟩

open scoped Classical in
/-- On the two graded lines `Tw ℚ ℤˣ 1`, with `J` all objects and `x = y` the generator `-1`, the
composition map sends `2 ⊗ 3 + 4 ⊗ 5` in the summand at `-1` to `2 · 3 + 4 · 5 = 26` times the
identity. -/
theorem test_compSum_gen :
    compSum ℚ (Set.univ : Set (Tw ℚ ℤˣ 1)) (gen 1) (gen 1)
        (DirectSum.lof ℚ (Set.univ : Set (Tw ℚ ℤˣ 1))
            (fun b : (Set.univ : Set (Tw ℚ ℤˣ 1)) => TensorProduct ℚ (gen 1 ⟶ b.1) (b.1 ⟶ gen 1))
            ⟨gen 1, trivial⟩
          (TensorProduct.tmul ℚ ((2 : ℚ) • 𝟙 (gen 1)) ((3 : ℚ) • 𝟙 (gen 1)) +
            TensorProduct.tmul ℚ ((4 : ℚ) • 𝟙 (gen 1)) ((5 : ℚ) • 𝟙 (gen 1)))) =
      (26 : ℚ) • 𝟙 (gen 1) := by
  rw [map_add, map_add, compSum_lof, compSum_lof]
  have hadd : ∀ f g : gen 1 ⟶ gen 1, v (f + g) = v f + v g := fun _ _ => rfl
  apply hom_ext
  simp only [hadd, v_comp, v_smul ℚ, v_id, smul_eq_mul]
  norm_num

open scoped Classical in
/-- On the two graded lines `Tw ℚ ℤˣ 1` both objects together are a set `J`, but the generator
`-1` alone is not, as no non-zero morphism from the unit factors through it; in rational vector
spaces `{ℚ, ℚ²}` is not a set `J` either, as factorisations through `ℚ²` are not unique. -/
theorem test_isSimpleRepresentatives_tw_matVec :
    IsSimpleRepresentatives ℚ (Set.univ : Set (Tw ℚ ℤˣ 1)) ∧
      ¬ IsSimpleRepresentatives ℚ ({gen 1} : Set (Tw ℚ ℤˣ 1)) ∧
      ¬ IsSimpleRepresentatives ℚ ({𝟙_ Canon.Models.MatVec.Obj, Canon.Models.MatVec.plane} :
        Set Canon.Models.MatVec.Obj) := by
  refine ⟨isSimpleRepresentatives_univ_tw, fun h => ?_, fun h =>
    Canon.Models.MatVec.not_bijective_plane (isScalarSimple_of_mem ℚ h (Or.inr rfl))⟩
  have h0 : compSum ℚ ({gen 1} : Set (Tw ℚ ℤˣ 1)) (𝟙_ _) (𝟙_ _) = 0 := by
    refine DirectSum.linearMap_ext ℚ fun a => TensorProduct.ext' fun f g => ?_
    rw [LinearMap.comp_apply, compSum_lof, LinearMap.zero_comp, LinearMap.zero_apply]
    rcases a with ⟨a, ha⟩
    rw [Set.mem_singleton_iff] at ha
    subst ha
    apply hom_ext
    rw [v_comp, v_zero, v_eq_zero f fun h => by
      have := congrArg Units.val h
      norm_num [gen] at this, zero_mul]
  obtain ⟨x, hx⟩ := (h.2.2 (𝟙_ _) (𝟙_ _)).2 (𝟙 _)
  rw [h0, LinearMap.zero_apply] at hx
  simpa using congrArg v hx

/-- On the two graded lines with the sign pivotal structure, a non-degenerate spherical category,
the left trace of `7 · 1` on the generator is `-7 · 1_𝟙`, and `unitScalar` reads it as `-7`. -/
theorem test_unitScalar_gen_sgn :
    (haveI := isNondegenerateSpherical_tw sgn_mul_self_eq_one;
      unitScalar (Tw ℚ ℤˣ sgn) ℚ (leftTrace ((7 : ℚ) • 𝟙 (gen sgn)))) = -7 := by
  have := isNondegenerateSpherical_tw sgn_mul_self_eq_one
  have h : leftTrace ((7 : ℚ) • 𝟙 (gen sgn)) = (-7 : ℚ) • 𝟙 (𝟙_ (Tw ℚ ℤˣ sgn)) := by
    apply hom_ext
    simp only [v_leftTrace, v_smul ℚ, v_id, smul_eq_mul]
    simp [gen, sgn]
  rw [h, unitScalar_smul_id]

/-- On the two graded lines with the sign pivotal structure, the pairing `homDualEquiv` sends
`g = 2 · 1` on the generator to the functional whose value at `f = 3 · 1` is `tr_L(f g) = -6`. -/
theorem test_homDualEquiv_gen_sgn :
    (haveI := isNondegenerateSpherical_tw sgn_mul_self_eq_one;
      homDualEquiv ℚ (gen sgn) (gen sgn) ((2 : ℚ) • 𝟙 (gen sgn)) ((3 : ℚ) • 𝟙 (gen sgn))) =
      -6 := by
  have := isNondegenerateSpherical_tw sgn_mul_self_eq_one
  rw [homDualEquiv_apply]
  have h : leftTrace (((3 : ℚ) • 𝟙 (gen sgn)) ≫ ((2 : ℚ) • 𝟙 (gen sgn))) =
      (-6 : ℚ) • 𝟙 (𝟙_ (Tw ℚ ℤˣ sgn)) := by
    apply hom_ext
    simp only [v_leftTrace, v_comp, v_smul ℚ, v_id, smul_eq_mul]
    simp [gen, sgn]
    norm_num
  rw [h, unitScalar_smul_id]

end CategoryTheory.SemisimpleSphericalSanity

namespace CategoryTheory.SemisimpleSphericalSanity

open MonoidalCategory PivotalCategory

/-- Law: where `⊗` is `k`-bilinear, the action of `c : k` on a morphism `f : X ⟶ Y` is tensoring
with `c • 1_𝟙 ∈ End(𝟙)`, conjugated by the left unitors, so the `k`-action is the `End(𝟙)`-action
through `c ↦ c • 1_𝟙`. -/
theorem smul_eq_unitor_conj {C : Type*} [Category C] [Preadditive C] (k : Type*) [Field k]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (c : k)
    {X Y : C} (f : X ⟶ Y) :
    c • f = (λ_ X).inv ≫ ((c • 𝟙 (𝟙_ C)) ⊗ₘ f) ≫ (λ_ Y).hom := by
  rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
    Linear.smul_comp,
    Category.id_comp, Linear.smul_comp, Linear.comp_smul, id_whiskerLeft, Category.assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

end CategoryTheory.SemisimpleSphericalSanity

namespace CategoryTheory.SemisimpleSphericalSanity

/-! ### The encoding with right duals

`CategoryTheory.IsFiniteSemisimpleSphericalCategory` is the same notion for a pivotal structure
`X ≅ Xᘁᘁ` over right duals, with its own traces, simple objects and splitting families. -/

section RightDuals

open MonoidalCategory PivotalCategory Limits SphericalSanity

variable {C : Type*} [Category C] [Preadditive C] (k : Type*) [Field k] [Linear k C]

/-- A scalar as an element of the endomorphism algebra is that multiple of the identity, so the
two encodings have the same simple objects. -/
theorem isScalarSimple_iff_isSimpleObject (X : C) :
    IsScalarSimple k X ↔ IsSimpleObject k X := by
  unfold IsScalarSimple IsSimpleObject
  rw [show (fun c : k => c • 𝟙 X) = (algebraMap k (End X) : k → End X) from
    funext fun c => (Algebra.algebraMap_eq_smul_one (A := End X) c).symm]

/-- A set of objects represents the simple objects exactly when the family of its members splits
the category, and composition is the same map in the two encodings. -/
theorem isSimpleRepresentatives_iff_isSplittingFamily (J : Set C) :
    IsSimpleRepresentatives k J ↔ IsSplittingFamily k fun a : J => (a : C) := by
  have hsum : ∀ X Y : C, compSum k J X Y = compositionSum k (fun a : J => (a : C)) X Y :=
    fun X Y => by
      unfold compSum compositionSum
      convert rfl using 2
  refine and_congr ⟨fun h a => ?_, fun h a ha => ?_⟩ (and_congr ⟨fun h i j hij => ?_,
    fun h a ha b hb hab => ?_⟩ (forall₂_congr fun X Y => by rw [hsum X Y]))
  · exact (AliasAgreement.NonZero.not_isZero_iff_nontrivial_end _).1 (h a.1 a.2)
  · exact (AliasAgreement.NonZero.not_isZero_iff_nontrivial_end _).2 (h ⟨a, ha⟩)
  · by_contra hne
    exact (h i.2 j.2 fun e => hne (Subtype.ext e)).false hij.some
  · exact ⟨fun e => hab (congrArg Subtype.val (h ⟨a, ha⟩ ⟨b, hb⟩ ⟨e⟩))⟩

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategory C] [PivotalCategoryB C]

/-- The two encodings of the duals: when the two pivots agree at every object, a category is
semisimple spherical over left duals exactly when it is semisimple spherical,
`CategoryTheory.IsSemisimpleSpherical`, over right duals. -/
theorem isSemisimpleSpherical_iff_isSemisimpleSpherical_pivotalCategoryB
    (h : ∀ A : C, PivotsAgree A) :
    PivotalCategory.IsSemisimpleSpherical C k ↔
      CategoryTheory.IsSemisimpleSpherical k C := by
  have hbij : Function.Bijective (fun c : k => c • 𝟙 (𝟙_ C)) ↔
      Function.Bijective (algebraMap k (End (𝟙_ C))) :=
    isScalarSimple_iff_isSimpleObject k (𝟙_ C)
  constructor
  · intro hs
    have hN : IsNonDegenerate C := fun X Y => by
      refine ⟨fun f hf => (IsNondegenerateSpherical.nondegenerate (C := C) (k := k) X Y).1 f
        fun g => ?_, fun g hg => (IsNondegenerateSpherical.nondegenerate (C := C) (k := k) X Y).2 g
        fun f => ?_⟩
      · exact (leftTrace_eq_pivotalCategoryB_leftTrace (h X) (f ≫ g)).trans (hf g)
      · exact (leftTrace_eq_pivotalCategoryB_leftTrace (h X) (f ≫ g)).trans (hg f)
    obtain ⟨J, hJ⟩ := hs.exists_isSimpleRepresentatives
    have := (isSpherical_iff_isSpherical_pivotalCategoryB h).1 inferInstance
    exact ⟨⟨hbij.1 PivotalCategory.IsAdditiveSpherical.bijective_smul_id,
      PivotalCategory.IsAdditiveSpherical.finiteDimensional_hom⟩, hN, J,
      (isSimpleRepresentatives_iff_isSplittingFamily k J).1 hJ⟩
  · rintro ⟨hA, hN, J, hJ⟩
    refine
      { leftTrace_eq_rightTrace := fun f =>
          ((isSpherical_iff_isSpherical_pivotalCategoryB h).2 hA.toIsSpherical).1 f
        bijective_smul_id := hbij.2 hA.algebraMap_bijective
        finiteDimensional_hom := hA.finite_hom
        nondegenerate := fun X Y => ⟨fun f hf => (hN X Y).1 f fun g => ?_,
          fun g hg => (hN X Y).2 g fun f => ?_⟩
        exists_isSimpleRepresentatives :=
          ⟨J, (isSimpleRepresentatives_iff_isSplittingFamily k J).2 hJ⟩ }
    · exact (leftTrace_eq_pivotalCategoryB_leftTrace (h X) (f ≫ g)).symm.trans (hf g)
    · exact (leftTrace_eq_pivotalCategoryB_leftTrace (h X) (f ≫ g)).symm.trans (hg f)

/-- Link with `CategoryTheory.IsSemisimpleSphericalCategory`, the same property over right duals:
when the two pivots agree at every object, the two properties are equivalent. -/
theorem isSemisimpleSpherical_iff_isSemisimpleSphericalCategory (h : ∀ A : C, PivotsAgree A) :
    PivotalCategory.IsSemisimpleSpherical C k ↔ IsSemisimpleSphericalCategory k C :=
  (isSemisimpleSpherical_iff_isSemisimpleSpherical_pivotalCategoryB k h).trans
    (SemisimpleSphericalCategorySanity.iff_isSemisimpleSpherical k C).symm

/-- Link with `CategoryTheory.IsFiniteSemisimpleSpherical`, the finite case over right duals: when
the two pivots agree at every object, it is the property here together with finitely many
isomorphism classes of simple objects. -/
theorem isFiniteSemisimpleSpherical_iff_isSemisimpleSpherical (h : ∀ A : C, PivotsAgree A) :
    IsFiniteSemisimpleSpherical k C ↔ PivotalCategory.IsSemisimpleSpherical C k ∧
      (_root_.Quotient.mk (isIsomorphicSetoid C) '' {X : C | IsScalarSimple k X}).Finite := by
  rw [isSemisimpleSpherical_iff_isSemisimpleSpherical_pivotalCategoryB k h]
  simp only [isScalarSimple_iff_isSimpleObject]
  exact Iff.rfl

/-- The two encodings of the duals: when the two pivots agree at every object, a category is a
finite semisimple spherical category over left duals exactly when it is one over right duals,
`CategoryTheory.IsFiniteSemisimpleSphericalCategory`. -/
theorem isSphericalFusion_iff_isFiniteSemisimpleSphericalCategory
    (h : ∀ A : C, PivotsAgree A) :
    IsSphericalFusion C k ↔ IsFiniteSemisimpleSphericalCategory k C := by
  constructor
  · intro hs
    obtain ⟨S, hS, hcov⟩ := hs.finite_simples
    refine ⟨(isSemisimpleSpherical_iff_isSemisimpleSpherical_pivotalCategoryB k h).1 inferInstance,
      hS.toFinset, fun X hX => ?_⟩
    simpa only [Set.Finite.mem_toFinset] using
      hcov X ((isScalarSimple_iff_isSimpleObject k X).2 hX)
  · rintro ⟨hss, s, hs⟩
    have := (isSemisimpleSpherical_iff_isSemisimpleSpherical_pivotalCategoryB k h).2 hss
    exact ⟨↑s, s.finite_toSet, fun X hX => hs X ((isScalarSimple_iff_isSimpleObject k X).1 hX)⟩

/-- Link with `TensorCat.IsSphericalFusion`: over an algebraically closed field, when the two
pivots agree at every object, a spherical fusion category in that sense is a finite semisimple
spherical category over left duals too. -/
theorem isSphericalFusion_of_tensorCat [IsAlgClosed k] (h : ∀ A : C, PivotsAgree A)
    [TensorCat.IsSphericalFusion k C] : IsSphericalFusion C k :=
  (isSphericalFusion_iff_isFiniteSemisimpleSphericalCategory k h).2
    ((FiniteSemisimpleSphericalSanity.isFiniteSemisimpleSphericalCategory_iff k C).2
      (TensorCat.SphericalFusionSanity.isFiniteSemisimpleSpherical k))

end RightDuals

end CategoryTheory.SemisimpleSphericalSanity
