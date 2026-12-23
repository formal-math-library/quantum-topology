import Canon.CategoryTheory.Monoidal.Fusion.Tannakian.Symmetric
import Canon.Lemmas.CategoryTheory.FibreFunctor.Semisimple
import Canon.Lemmas.FurtherProofs.EmergentFermions.Deligne.FibreRepresentation
import Canon.Lemmas.FurtherProofs.EmergentFermions.Supergroup.Exclusive
import Canon.Lemmas.TensorCat.FaithfulOfFusion
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.FunctorExamples
import Canon.Lemmas.TensorCat.LinearTwist
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.Models.GradedVec.Braided
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.ZMod.Basic
import Mathlib.RepresentationTheory.FinGroupCharZero

/-!
# Tests of Tannakian and super-Tannakian categories

The signed flip of representations, the representations of finite groups and super vector spaces,
and braided categories that are not Tannakian: super vector spaces, categories with twisted scalars,
the representations of a monoid and of the infinite cyclic group, and graded vector spaces in
characteristic two.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorProduct

namespace FDRep

variable {k : Type w} [Field k] {G : Type w} [Group G]

/-- If `u` acts trivially on `X` (`X` even), the super braiding on `X ⊗ Y` is the ordinary
swap. -/
theorem superBraiding_of_rho_eq_id [NeZero (2 : k)] (u : G) (hu : u ∈ Subgroup.center G)
    (X Y : FDRep k G) (hX : Action.ρ X u = 𝟙 X.V) :
    superBraiding u hu X Y = (β_ X Y).hom := by
  have hπ : parity u hu X = 𝟙 X := Action.Hom.ext (by rw [Action.id_hom]; exact hX)
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  rw [superBraiding, hπ]
  simp only [id_whiskerRight, Category.id_comp, add_sub_cancel_right, Preadditive.add_comp]
  rw [← two_smul k (β_ X Y).hom, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- For `u = 1` the super braiding is the symmetric braiding of `FDRep k G`
(`Rep(G, 1) = Rep(G)`). -/
theorem superBraiding_one [NeZero (2 : k)] (X Y : FDRep k G) :
    superBraiding 1 (Subgroup.one_mem _) X Y = (β_ X Y).hom :=
  superBraiding_of_rho_eq_id 1 _ X Y (by rw [map_one]; rfl)

/-- If `u` acts by `-1` on `X` and on `Y` (both odd), the super braiding is minus the swap: the
Koszul sign `(-1)^{1·1}`. -/
theorem superBraiding_of_rho_eq_neg_id [NeZero (2 : k)] (u : G) (hu : u ∈ Subgroup.center G)
    (X Y : FDRep k G) (hX : Action.ρ X u = -𝟙 X.V) (hY : Action.ρ Y u = -𝟙 Y.V) :
    superBraiding u hu X Y = -(β_ X Y).hom := by
  have hπX : parity u hu X = (-1 : k) • 𝟙 X :=
    Action.Hom.ext (by rw [Action.smul_hom, neg_one_smul, Action.id_hom]; exact hX)
  have hπY : parity u hu Y = (-1 : k) • 𝟙 Y :=
    Action.Hom.ext (by rw [Action.smul_hom, neg_one_smul, Action.id_hom]; exact hY)
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  rw [superBraiding, hπX, hπY]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, id_whiskerRight,
    whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Preadditive.add_comp,
    Preadditive.sub_comp, smul_smul]
  match_scalars
  field_simp
  ring

/-- The super braiding on a pure tensor: `x ⊗ y ↦ ½ (y ⊗ x + y ⊗ ux + uy ⊗ x - uy ⊗ ux)`, which is
`(-1)^{|x||y|} y ⊗ x` on homogeneous `x`, `y`. -/
theorem superBraiding_tmul (u : G) (hu : u ∈ Subgroup.center G) (X Y : FDRep k G) (x : X)
    (y : Y) : (superBraiding u hu X Y).hom.hom.hom (x ⊗ₜ[k] y) =
      (2 : k)⁻¹ • (y ⊗ₜ x + y ⊗ₜ X.ρ u x + Y.ρ u y ⊗ₜ x - Y.ρ u y ⊗ₜ X.ρ u x) := by
  change (2 : k)⁻¹ • (β_ X Y).hom.hom.hom
    (x ⊗ₜ y + X.ρ u x ⊗ₜ y + x ⊗ₜ Y.ρ u y - X.ρ u x ⊗ₜ Y.ρ u y) = _
  simp only [map_add, map_sub]
  rfl

/-- The braiding of `Rep(G, u) = FDRep.Super k G u` is the super braiding. -/
theorem Super.braiding_hom [NeZero (2 : k)] {u : G} [hu : Fact (u ∈ Subgroup.center G)]
    [Fact (u ^ 2 = 1)] (X Y : Super k G u) :
    (β_ X Y).hom = superBraiding (k := k) (G := G) u hu.out X Y :=
  rfl

/-- The first hexagon identity for the super braiding (for `2 ≠ 0`, `u` central and
`u ^ 2 = 1`), read off the symmetric category `FDRep.Super k G u`. -/
theorem superBraiding_hexagon_forward [NeZero (2 : k)] (u : G) (hu : u ∈ Subgroup.center G)
    (hu2 : u ^ 2 = 1) (X Y Z : FDRep k G) :
    (α_ X Y Z).hom ≫ superBraiding u hu X (Y ⊗ Z) ≫ (α_ Y Z X).hom =
      superBraiding u hu X Y ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ superBraiding u hu X Z := by
  have : Fact (u ∈ Subgroup.center G) := ⟨hu⟩
  have : Fact (u ^ 2 = 1) := ⟨hu2⟩
  exact BraidedCategory.hexagon_forward (C := Super k G u) X Y Z

/-- The second hexagon identity for the super braiding (for `2 ≠ 0`, `u` central and
`u ^ 2 = 1`), read off the symmetric category `FDRep.Super k G u`. -/
theorem superBraiding_hexagon_reverse [NeZero (2 : k)] (u : G) (hu : u ∈ Subgroup.center G)
    (hu2 : u ^ 2 = 1) (X Y Z : FDRep k G) :
    (α_ X Y Z).inv ≫ superBraiding u hu (X ⊗ Y) Z ≫ (α_ Z X Y).inv =
      X ◁ superBraiding u hu Y Z ≫ (α_ X Z Y).inv ≫ superBraiding u hu X Z ▷ Y := by
  have : Fact (u ∈ Subgroup.center G) := ⟨hu⟩
  have : Fact (u ^ 2 = 1) := ⟨hu2⟩
  exact BraidedCategory.hexagon_reverse (C := Super k G u) X Y Z

/-- The unit of `FDRep k G` (underlying space `k`) is not a zero object. -/
theorem not_isZero_tensorUnit : ¬ Limits.IsZero (𝟙_ (FDRep k G)) := by
  intro h
  have h' := (Action.forget (FGModuleCat k) G ⋙
    forget₂ (FGModuleCat k) (ModuleCat k)).map_isZero h
  have hs := ModuleCat.isZero_iff_subsingleton.mp h'
  change Subsingleton k at hs
  exact not_subsingleton k hs

end FDRep

namespace CategoryTheory

/-- A monoidal functor preserving zero morphisms into a category whose unit is not a zero object
has a source whose unit is not a zero object. -/
theorem not_isZero_tensorUnit_of_monoidal {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [Limits.HasZeroMorphisms C] {D : Type*} [Category D] [MonoidalCategory D]
    [Limits.HasZeroMorphisms D] (F : C ⥤ D) [F.Monoidal] [F.PreservesZeroMorphisms]
    (hD : ¬ Limits.IsZero (𝟙_ D)) : ¬ Limits.IsZero (𝟙_ C) :=
  fun h => hD ((F.map_isZero h).of_iso (Functor.Monoidal.εIso F))

section Tannakian

variable {k : Type w} [Field k]

/-- `Rep(G) = FDRep k G` is Tannakian for every finite group `G`. -/
theorem isTannakian_fdRep (G : Type w) [Group G] [Finite G] : IsTannakian k (FDRep k G) :=
  ⟨G, inferInstance, inferInstance, Equivalence.refl, inferInstanceAs (𝟭 (FDRep k G)).Braided,
    inferInstanceAs ((𝟭 (FDRep k G)).Linear k)⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]

/-- A Tannakian category is symmetric: `β_{Y,X} ∘ β_{X,Y} = id`. -/
theorem IsTannakian.braiding_hom_comp_braiding_hom (h : IsTannakian k C) (X Y : C) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  obtain ⟨G, _, _, e, _, _⟩ := h
  apply e.functor.map_injective
  simp only [Functor.map_comp, Functor.map_braiding, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    SymmetricCategory.symmetry_assoc, Functor.Monoidal.δ_μ, Functor.map_id]

/-- Being Tannakian is invariant under `k`-linear braided monoidal equivalence. -/
theorem IsTannakian.of_braidedEquivalence {D : Type*} [Category D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [BraidedCategory D] (h : IsTannakian k C) (e : D ≌ C)
    [e.functor.Braided] [e.functor.Linear k] : IsTannakian k D := by
  obtain ⟨G, _, _, e', _, _⟩ := h
  exact ⟨G, inferInstance, inferInstance, e.trans e',
    (inferInstance : (e.functor ⋙ e'.functor).Braided),
    (inferInstance : (e.functor ⋙ e'.functor).Linear k)⟩

/-- Degenerate case: a category whose unit is a zero object (e.g. the zero category) is not
Tannakian. -/
theorem IsTannakian.unit_not_isZero (h : IsTannakian k C) : ¬ Limits.IsZero (𝟙_ C) := by
  obtain ⟨G, _, _, e, _, _⟩ := h
  exact not_isZero_tensorUnit_of_monoidal e.functor FDRep.not_isZero_tensorUnit

/-- Degenerate case: when `2 = 0` in `k`, no category is super-Tannakian (the super braiding
is `0`). -/
theorem not_isSuperTannakian_of_two_eq_zero (h2 : (2 : k) = 0) : ¬ IsSuperTannakian k C := by
  rintro ⟨G, _, _, u, hu, -, e, _, _, hβ⟩
  have hsb : FDRep.superBraiding u hu (e.functor.obj (𝟙_ C)) (e.functor.obj (𝟙_ C)) = 0 := by
    unfold FDRep.superBraiding
    rw [h2, inv_zero, zero_smul]
  have h1 := hβ (𝟙_ C) (𝟙_ C)
  rw [hsb, Limits.zero_comp,
    ← Limits.comp_zero (f := Functor.LaxMonoidal.μ e.functor (𝟙_ C) (𝟙_ C)),
    cancel_epi, ← e.functor.map_zero] at h1
  have hb : (β_ (𝟙_ C) (𝟙_ C)).hom = 0 := e.functor.map_injective h1
  have hz : Limits.IsZero (𝟙_ C ⊗ 𝟙_ C) := by
    rw [Limits.IsZero.iff_id_eq_zero, ← (β_ (𝟙_ C) (𝟙_ C)).hom_inv_id, hb, Limits.zero_comp]
  exact not_isZero_tensorUnit_of_monoidal e.functor FDRep.not_isZero_tensorUnit
    (hz.of_iso (λ_ (𝟙_ C)).symm)

end Tannakian

section Super

variable {K : Type} [Field K]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear K C] [MonoidalCategory C]
  [BraidedCategory C]

/-- The nontrivial element of `ℤ/2` is central. -/
theorem ofAdd_one_mem_center : Multiplicative.ofAdd (1 : ZMod 2) ∈ Subgroup.center _ :=
  Subgroup.mem_center_iff.mpr fun g => mul_comm g _

/-- `SuperVec = Rep(ℤ/2, u)`, `u` the nontrivial element, is super-Tannakian: any `K`-linear
braided category `C` with a `K`-linear monoidal equivalence to `FDRep K (ℤ/2)` carrying its
braiding to the super braiding of `u` is super-Tannakian. -/
theorem isSuperTannakian_of_superVec (e : C ≌ FDRep K (Multiplicative (ZMod 2)))
    [e.functor.Monoidal] [e.functor.Linear K]
    (he : ∀ X Y : C, Functor.LaxMonoidal.μ e.functor X Y ≫ e.functor.map (β_ X Y).hom =
      FDRep.superBraiding (Multiplicative.ofAdd 1) ofAdd_one_mem_center (e.functor.obj X)
        (e.functor.obj Y) ≫ Functor.LaxMonoidal.μ e.functor Y X) :
    IsSuperTannakian K C :=
  ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, Multiplicative.ofAdd 1,
    ofAdd_one_mem_center, orderOf_eq_prime (by decide) (by decide), e, inferInstance,
    inferInstance, he⟩

/-- The nontrivial element of `ℤ/2` is central (instance form, for `FDRep.Super`). -/
instance fact_ofAdd_one_mem_center :
    Fact (Multiplicative.ofAdd (1 : ZMod 2) ∈ Subgroup.center _) :=
  ⟨ofAdd_one_mem_center⟩

/-- The nontrivial element of `ℤ/2` squares to `1` (instance form, for `FDRep.Super`). -/
instance fact_ofAdd_one_sq : Fact (Multiplicative.ofAdd (1 : ZMod 2) ^ 2 = 1) :=
  ⟨by decide⟩

/-- `SuperVec = Rep(ℤ/2, u)`, `u` the nontrivial element, is super-Tannakian: the
symmetric category `FDRep.Super K (ℤ/2) u` (braiding the super braiding) is super-Tannakian, via
the identity equivalence to `FDRep K (ℤ/2)`. -/
theorem isSuperTannakian_fdRepSuper [NeZero (2 : K)] :
    IsSuperTannakian K (FDRep.Super K (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1)) :=
  ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, Multiplicative.ofAdd 1,
    ofAdd_one_mem_center, orderOf_eq_prime (by decide) (by decide),
    Equivalence.refl (C := FDRep K (Multiplicative (ZMod 2))),
    inferInstanceAs (𝟭 (FDRep K (Multiplicative (ZMod 2)))).Monoidal,
    inferInstanceAs ((𝟭 (FDRep K (Multiplicative (ZMod 2)))).Linear K),
    fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm⟩

end Super

end CategoryTheory

open CategoryTheory MonoidalCategory

namespace TannakianSymmetricFallback

/-- For `2 ≠ 0` in `k`, the super braiding of `u = 1` on `𝟙_ ⊗ 𝟙_` is the ordinary swap, which is
an isomorphism of a nonzero object, hence differs from the fallback value `0`. -/
theorem superBraiding_one_unit_ne_zero {k : Type} [Field k] [NeZero (2 : k)] {G : Type}
    [Group G] :
    FDRep.superBraiding (k := k) (1 : G) (Subgroup.one_mem _) (𝟙_ (FDRep k G)) (𝟙_ _) ≠ 0 := by
  rw [FDRep.superBraiding_one]
  intro h
  have hz : Limits.IsZero (𝟙_ (FDRep k G) ⊗ 𝟙_ (FDRep k G)) := by
    rw [Limits.IsZero.iff_id_eq_zero, ← (β_ (𝟙_ (FDRep k G)) (𝟙_ _)).hom_inv_id, h,
      Limits.zero_comp]
  exact FDRep.not_isZero_tensorUnit (hz.of_iso (λ_ _).symm)

/-- Concrete instance over `ℚ` with `G = ℤ/2`: the super braiding is not the fallback `0`. -/
theorem superBraiding_rat_ne_zero :
    FDRep.superBraiding (k := ℚ) (1 : Multiplicative (ZMod 2)) (Subgroup.one_mem _)
      (𝟙_ (FDRep ℚ (Multiplicative (ZMod 2)))) (𝟙_ _) ≠ 0 :=
  superBraiding_one_unit_ne_zero

end TannakianSymmetricFallback

namespace CategoryTheory.TannakianSanity

open Limits TensorCat

/-- In a Tannakian category over a field with `2 ≠ 0` only zero objects braid with themselves
to minus the identity: there are no fermions. -/
theorem id_eq_zero_of_braiding_eq_neg {k : Type w} [Field k] [NeZero (2 : k)] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    (h : IsTannakian k C) (X : C) (hX : (β_ X X).hom = (-1 : k) • 𝟙 (X ⊗ X)) : 𝟙 X = 0 := by
  obtain ⟨G, _, _, e, _, _⟩ := h
  have hb : (β_ (e.functor.obj X) (e.functor.obj X)).hom =
      (-1 : k) • 𝟙 (e.functor.obj X ⊗ e.functor.obj X) := by
    have h1 := Functor.map_braiding e.functor X X
    rw [hX, Functor.map_smul, CategoryTheory.Functor.map_id] at h1
    have h2 := congrArg (fun f => Functor.LaxMonoidal.μ e.functor X X ≫ f ≫
      Functor.OplaxMonoidal.δ e.functor X X) h1
    simpa using h2.symm
  have hv : ∀ v : e.functor.obj X, v = 0 := fun v => by
    have h1 := congr($(hb).hom.hom.hom (v ⊗ₜ[k] v))
    have h2 : v ⊗ₜ[k] v = (-1 : k) • (v ⊗ₜ[k] v) := h1
    have h3 : (2 : k) • (v ⊗ₜ[k] v) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h2]
      simp
    have h4 := (smul_eq_zero.1 h3).resolve_left two_ne_zero
    by_contra hv
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hv
    have h5 := congrArg (TensorProduct.lift ((LinearMap.mul k k).compl₁₂ φ φ)) h4
    simp [hφ] at h5
  apply e.functor.map_injective
  rw [CategoryTheory.Functor.map_id, ← zero_smul k (0 : X ⟶ X), Functor.map_smul, zero_smul]
  apply Action.Hom.ext
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  rw [hv v]
  simp

/-- Super vector spaces with an action of `ℤˣ` by parity, `Rep(ℤˣ, -1)`, are super-Tannakian
and not Tannakian: the sign representation is a fermion. -/
theorem not_isTannakian_super [Fact ((-1 : ℤˣ) ∈ Subgroup.center ℤˣ)]
    [Fact ((-1 : ℤˣ) ^ 2 = 1)] : ¬ IsTannakian ℚ (FDRep.Super ℚ ℤˣ (-1)) := fun h => by
  let L : FDRep ℚ ℤˣ := FunctorExamples.charRep ℚ (FunctorExamples.signChar ℚ)
  have hL : L.ρ (-1) = (-1 : ℚ) • LinearMap.id :=
    (FunctorExamples.charRep_ρ ℚ _ _).trans (by rw [FunctorExamples.signChar_neg_one])
  have hV : Action.ρ L (-1) = -𝟙 L.V := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change L.ρ (-1) x = -x
    simp [hL]
  let S : FDRep.Super ℚ ℤˣ (-1) := L
  have hb : (β_ S S).hom = (-1 : ℚ) • 𝟙 (S ⊗ S) := by
    have h1 := FDRep.superBraiding_of_rho_eq_neg_id (-1) (Fact.out) L L hV hV
    refine h1.trans ?_
    rw [neg_one_smul]
    ext : 2
    refine TensorProduct.ext' fun x y => ?_
    change -(y ⊗ₜ[ℚ] x) = -(x ⊗ₜ[ℚ] y)
    have hc : ∀ a b : ℚ, (b ⊗ₜ[ℚ] a : ℚ ⊗[ℚ] ℚ) = a ⊗ₜ[ℚ] b := fun a b => by
      rw [← mul_one a, ← smul_eq_mul, TensorProduct.tmul_smul, TensorProduct.smul_tmul,
        ← mul_one b, ← smul_eq_mul, TensorProduct.tmul_smul, TensorProduct.smul_tmul]
    exact congrArg Neg.neg (hc x y)
  have h0 := id_eq_zero_of_braiding_eq_neg h S hb
  exact one_ne_zero (α := ℚ) congr($(h0).hom.hom.hom (1 : ℚ))

/-- Every category `Rep(G, u)` with `u` of order two is super-Tannakian. -/
theorem isSuperTannakian_super {k : Type w} [Field k] [NeZero (2 : k)] {G : Type w} [Group G]
    [Finite G] {u : G} [hu : Fact (u ∈ Subgroup.center G)] [Fact (u ^ 2 = 1)]
    (hu2 : orderOf u = 2) : IsSuperTannakian k (FDRep.Super k G u) :=
  ⟨G, inferInstance, inferInstance, u, hu.out, hu2, Equivalence.refl (C := FDRep k G),
    inferInstanceAs (𝟭 (FDRep k G)).Monoidal, inferInstanceAs ((𝟭 (FDRep k G)).Linear k),
    fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm⟩

/-- **No category is both Tannakian and super-Tannakian**, in characteristic zero. -/
theorem not_isSuperTannakian {k : Type w} [Field k] [CharZero k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] (h : IsTannakian k C) :
    ¬ IsSuperTannakian k C :=
  h.not_isSuperTannakian

/-- Linearity matters: the representations of the trivial group with scalars twisted by the
Frobenius endomorphism of `RatFunc (ZMod 2)` are not Tannakian. -/
theorem not_isTannakian_linearTwist :
    ¬ IsTannakian (RatFunc (ZMod 2)) (LinearTwist (frobenius (RatFunc (ZMod 2)) 2)
      (FDRep (RatFunc (ZMod 2)) PUnit.{1})) := by
  rintro ⟨G, _, _, e, _, _⟩
  let K := RatFunc (ZMod 2)
  let D := LinearTwist (frobenius K 2) (FDRep K PUnit.{1})
  let c : 𝟙_ D ⟶ 𝟙_ D := (LinearTwist.toTwist (frobenius K 2) (FDRep K PUnit.{1})).map
    ((RatFunc.X : K) • 𝟙 (𝟙_ (FDRep K PUnit.{1})))
  let i : e.functor.obj (𝟙_ D) ≅ 𝟙_ (FDRep K G) := (Functor.Monoidal.εIso e.functor).symm
  let f : 𝟙_ (FDRep K G) ⟶ 𝟙_ (FDRep K G) := i.inv ≫ e.functor.map c ≫ i.hom
  obtain ⟨a, hf⟩ : ∃ a : K, f = a • 𝟙 (𝟙_ (FDRep K G)) := by
    refine ⟨f.hom.hom.hom (1 : K), ?_⟩
    apply Action.Hom.ext
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro (x : K)
    change f.hom.hom.hom x = (f.hom.hom.hom (1 : K) : K) • x
    have hx : f.hom.hom.hom (x • (1 : K)) = x • f.hom.hom.hom (1 : K) := map_smul _ _ _
    rw [smul_eq_mul, mul_one] at hx
    rw [hx]
    exact mul_comm (G := K) _ _
  have hc : c = a • 𝟙 (𝟙_ D) := e.functor.map_injective (by
    rw [Functor.map_smul, CategoryTheory.Functor.map_id]
    calc e.functor.map c = i.hom ≫ f ≫ i.inv := by simp [f]
      _ = a • 𝟙 _ := by simp [hf])
  have h1 : (RatFunc.X : K) • 𝟙 (𝟙_ (FDRep K PUnit.{1})) =
      (frobenius K 2 a) • 𝟙 (𝟙_ (FDRep K PUnit.{1})) := hc
  have h2 : (RatFunc.X : K) * 1 = frobenius K 2 a * 1 := congr($(h1).hom.hom.hom (1 : K))
  exact LinearTwist.X_notMem_range_frobenius ⟨a, by simpa using h2.symm⟩

/-- The integers acting on the plane over `ℚ` by shears. -/
def shear : Representation ℚ (Multiplicative ℤ) (ℚ × ℚ) where
  toFun n :=
    { toFun := fun v => (v.1 + (n.toAdd : ℚ) * v.2, v.2)
      map_add' := fun v w => Prod.ext (by simp; ring) rfl
      map_smul' := fun c v => Prod.ext (by simp; ring) rfl }
  map_one' := LinearMap.ext fun v => Prod.ext (by simp) rfl
  map_mul' m n := LinearMap.ext fun v => Prod.ext (by simp; ring) rfl

/-- The group is finite: the representations of the integers over `ℚ` are not Tannakian, as the
line fixed by the shears has no invariant complement. -/
theorem not_isTannakian_int : ¬ IsTannakian ℚ (FDRep ℚ (Multiplicative ℤ)) := by
  rintro ⟨G, _, _, e, _, _⟩
  have : NeZero (Nat.card G : ℚ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let L : FDRep ℚ (Multiplicative ℤ) := FunctorExamples.charRep ℚ 1
  have : Injective L := (e.map_injective_iff L).mp inferInstance
  let i : L ⟶ FDRep.of shear :=
    { hom := FGModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ)
      comm := fun n => by
        apply FGModuleCat.hom_ext
        apply LinearMap.ext
        intro (x : ℚ)
        change ((1 : ℚ) • x, (0 : ℚ)) = (x + (n.toAdd : ℚ) * 0, 0)
        simp }
  have : Mono i := ConcreteCategory.mono_of_injective i
    fun (x y : ℚ) (h : ((x, 0) : ℚ × ℚ) = (y, 0)) => (Prod.mk.inj h).1
  let r : FDRep.of shear ⟶ L := Injective.factorThru (𝟙 L) i
  let f : ℚ × ℚ →ₗ[ℚ] ℚ := r.hom.hom.hom
  have h0 : f (1, 0) = 1 :=
    congr($(Injective.comp_factorThru (𝟙 L) i).hom.hom.hom (1 : ℚ))
  have h1 : f (0 + ((1 : ℤ) : ℚ) * 1, 1) = (1 : ℚ) • f (0, 1) :=
    FunctorExamples.hom_comm_apply ℚ r (Multiplicative.ofAdd 1) ((0, 1) : ℚ × ℚ)
  have h2 : f (1, 1) = f (1, 0) + f (0, 1) := by
    rw [← map_add]
    simp
  simp only [Int.cast_one, mul_one, zero_add, one_smul] at h1
  linarith

/-- Representations of a group, and so Tannakian categories, have duals; the representations of
the multiplicative monoid of `ZMod 2`, in which the character sending `0` to `0` has none, are
not Tannakian. -/
theorem not_isTannakian_monoid : ¬ IsTannakian ℚ (FDRep ℚ (ZMod 2)) := by
  rintro ⟨G, _, _, e, _, _⟩
  let χ : ZMod 2 →* ℚ :=
    { toFun := fun a => if a = 0 then 0 else 1
      map_one' := by decide
      map_mul' := fun a b => by
        have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
        rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;> simp }
  let L : FDRep ℚ (ZMod 2) := FunctorExamples.charRep ℚ χ
  let d : HasRightDual L := hasRightDualOfEquivalence e.toAdjunction L
  have hη : (η_ L Lᘁ) = 0 := by
    apply Action.Hom.ext
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx := FunctorExamples.hom_comm_apply ℚ (η_ L Lᘁ) 0 x
    refine hx.trans ?_
    have h0 : L.ρ 0 = 0 := (FunctorExamples.charRep_ρ ℚ χ 0).trans (by simp [χ])
    change TensorProduct.map (L.ρ 0) (Lᘁ.ρ 0) _ = 0
    rw [h0]
    simp
  have h1 := ExactPairing.evaluation_coevaluation L Lᘁ
  rw [hη, MonoidalPreadditive.zero_whiskerRight, zero_comp] at h1
  have h2 : 𝟙 L = 0 := by
    rw [← (λ_ L).inv_hom_id, ← cancel_mono (ρ_ L).inv]
    simp only [Category.assoc, zero_comp]
    rw [← h1, comp_zero]
  exact one_ne_zero (α := ℚ) congr($(h2).hom.hom.hom (1 : ℚ))

/-- The group is finite: in characteristic zero every non-zero morphism from an object of a
Tannakian category to the unit is non-zero on an invariant vector, the sum of the translates of a
vector. -/
theorem exists_unit_comp_ne_zero {k : Type w} [Field k] [CharZero k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] (h : IsTannakian k C)
    {X : C} (p : X ⟶ 𝟙_ C) (hp : p ≠ 0) : ∃ s : 𝟙_ C ⟶ X, s ≫ p ≠ 0 := by
  classical
  obtain ⟨G, _, _, e, _, _⟩ := h
  have := Fintype.ofFinite G
  let V := e.functor.obj X
  let q : V ⟶ 𝟙_ (FDRep k G) := e.functor.map p ≫ (Functor.Monoidal.εIso e.functor).inv
  let φ : V →ₗ[k] k := q.hom.hom.hom
  have hφ : ∀ g v, φ (V.ρ g v) = φ v := fun g v => congr($(q.comm g).hom.hom v)
  obtain ⟨v, hv⟩ : ∃ v, φ v ≠ 0 := by
    by_contra! h0
    have hq : q = 0 := Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext h0))
    refine hp (e.functor.map_injective ?_)
    rw [← cancel_mono (Functor.Monoidal.εIso e.functor).inv]
    refine hq.trans ?_
    rw [← zero_smul k p, Functor.map_smul, zero_smul, Limits.zero_comp]
  let w : V := ∑ g, V.ρ g v
  have hw : ∀ g, V.ρ g w = w := fun g => by
    simp only [w, map_sum]
    exact Fintype.sum_bijective (g * ·) (Group.mulLeft_bijective g) _ _ fun a => by
      rw [map_mul]; rfl
  let s : 𝟙_ (FDRep k G) ⟶ V :=
    { hom := FGModuleCat.ofHom (LinearMap.toSpanSingleton k V w)
      comm := fun g => by
        ext
        change (1 : k) • w = V.ρ g ((1 : k) • w)
        rw [one_smul, hw] }
  have hs : s ≫ q ≠ 0 := fun h0 => by
    have h1 : φ ((1 : k) • w) = 0 := congr($(h0).hom.hom.hom (1 : k))
    rw [one_smul, map_sum, Finset.sum_congr rfl fun g _ => hφ g v, Finset.sum_const, nsmul_eq_mul,
      mul_eq_zero, Nat.cast_eq_zero, Finset.card_univ] at h1
    exact h1.elim Fintype.card_ne_zero hv
  refine ⟨e.functor.preimage ((Functor.Monoidal.εIso e.functor).inv ≫ s), fun h0 => hs ?_⟩
  have h2 : (Functor.Monoidal.εIso e.functor).inv ≫ s ≫ q = 0 := by
    have h3 := congrArg e.functor.map h0
    rw [Functor.map_comp, e.functor.map_preimage] at h3
    simp only [q]
    rw [← Category.assoc, ← Category.assoc, h3, ← zero_smul k (0 : 𝟙_ C ⟶ 𝟙_ C), Functor.map_smul,
      zero_smul, Limits.zero_comp]
  rw [← cancel_epi (Functor.Monoidal.εIso e.functor).inv, h2, Limits.comp_zero]

open CategoryTheory.FibreFunctor FurtherProofs.EmergentFermions CategoryTheory.Semisimple in
/-- Over an algebraically closed field of characteristic zero, the setting of the source, a fusion
category is Tannakian exactly when it has a fibre functor that respects the braidings. -/
theorem isTannakian_iff_exists_fibreFunctor (k : Type v) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [IsFusion k C] :
    IsTannakian k C ↔ ∃ (F : C ⥤ FGModuleCat.{v} k) (_ : F.Braided), F.Additive ∧ F.Linear k := by
  constructor
  · rintro ⟨G, _, _, e, _, _⟩
    have : e.inverse.Additive := Functor.additive_of_preserves_binary_products _
    have : e.symm.functor.Additive := this
    have : e.functor.Additive := inferInstanceAs e.symm.inverse.Additive
    exact ⟨e.functor ⋙ Action.forget _ _, inferInstance, inferInstance, inferInstance⟩
  rintro ⟨F, _, _, _⟩
  obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  let _ : RightRigidCategory C := (IsMultitensor.rigidCategory k C).toRightRigidCategory
  let V : C ⥤ ModuleCat.{v} k := F ⋙ (ModuleCat.isFG k).ι
  have : V.Faithful := faithful_of_isFusion k V fun h => one_ne_zero congr($(h).hom (1 : k))
  have : ∀ X, Module.Finite k (V.obj X) := fun X => (F.obj X).property
  have hC := fun X : C => exists_bicone_simple k X
  have := preservesFiniteLimits_of_semisimple V hC
  have := preservesFiniteColimits_of_semisimple V hC
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let i := (Finite.equivFin (SimpleClass C)).symm
  have : Module.Finite k (CoendCoalgebra V) :=
    finite_coendCoalgebra V (fun j => (i j).out) fun X => by
      obtain ⟨D⟩ := nonempty_decomposition_out k X
      exact ⟨D.n, fun j => i.symm (D.idx j), fun j => D.π j ≫ eqToHom (by simp),
        fun j => eqToHom (by simp) ≫ D.ι j, by simpa using D.total⟩
  obtain ⟨G, _, _, _, _, E, _, _, _, _, _⟩ :=
    exists_braided_equivalence V (𝟙 (𝟭 C)) (Category.comp_id _)
  exact ⟨G, inferInstance, inferInstance, E.asEquivalence, ‹E.Braided›, ‹E.Linear k›⟩

/-- In characteristic two a Tannakian category has no object but the unit whose square is the unit:
a character of order two is trivial there. -/
theorem exists_unit_hom_ne_zero {k : Type w} [Field k] [CharP k 2] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] (h : IsTannakian k C)
    (L : C) (i : L ⊗ L ≅ 𝟙_ C) : ∃ f : 𝟙_ C ⟶ L, f ≠ 0 := by
  obtain ⟨G, _, _, e, _, _⟩ := h
  let V := e.functor.obj L
  let j : V ⊗ V ≅ 𝟙_ (FDRep k G) := Functor.Monoidal.μIso e.functor L L ≪≫ e.functor.mapIso i ≪≫
    (Functor.Monoidal.εIso e.functor).symm
  let φ : (V ⊗[k] V) ≃ₗ[k] k :=
    { toLinearMap := j.hom.hom.hom.hom
      invFun := j.inv.hom.hom.hom
      left_inv := fun x => congr($(j.hom_inv_id).hom.hom.hom x)
      right_inv := fun x => congr($(j.inv_hom_id).hom.hom.hom x) }
  have h1 : Module.finrank k V = 1 := by
    have h2 := φ.finrank_eq
    rw [Module.finrank_tensorProduct, Module.finrank_self] at h2
    exact Nat.eq_one_of_mul_eq_one_left h2
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.1 h1
  have hvv : φ (v ⊗ₜ v) ≠ 0 := fun h0 => by
    obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero k hv
    have h2 := congrArg (TensorProduct.lift ((LinearMap.mul k k).compl₁₂ ψ ψ))
      (φ.map_eq_zero_iff.1 h0)
    simp [hψ] at h2
  have hfix : ∀ g, V.ρ g v = v := fun g => by
    obtain ⟨c, hc⟩ := hspan (V.ρ g v)
    have h2 : φ (V.ρ g v ⊗ₜ V.ρ g v) = φ (v ⊗ₜ v) := congr($(j.hom.comm g).hom.hom (v ⊗ₜ[k] v))
    rw [← hc, smul_tmul_smul, map_smul, smul_eq_mul, mul_eq_right₀ hvv] at h2
    rw [← hc, frobenius_inj k 2 (a₁ := c) (a₂ := 1) (by simp [frobenius_def, pow_two, h2]),
      one_smul]
  let f : 𝟙_ (FDRep k G) ⟶ V :=
    { hom := FGModuleCat.ofHom (LinearMap.toSpanSingleton k V v)
      comm := fun g => by
        ext
        change (1 : k) • v = V.ρ g ((1 : k) • v)
        rw [one_smul, hfix] }
  refine ⟨e.functor.preimage ((Functor.Monoidal.εIso e.functor).inv ≫ f), fun h0 => hv ?_⟩
  have h2 : (Functor.Monoidal.εIso e.functor).inv ≫ f = 0 := by
    rw [← e.functor.map_preimage ((Functor.Monoidal.εIso e.functor).inv ≫ f), h0]
    rw [← zero_smul k (0 : 𝟙_ C ⟶ L), Functor.map_smul, zero_smul]
  have h3 : f = 0 := by
    rw [← cancel_epi (Functor.Monoidal.εIso e.functor).inv, h2, comp_zero]
  have h4 : (1 : k) • v = 0 := congr($(h3).hom.hom.hom (1 : k))
  rwa [one_smul] at h4

open GradedVec in
/-- In characteristic two the vector spaces graded by `ℤ/2`, with any bicharacter as braiding, are
not Tannakian. -/
theorem not_isTannakian_grVec {k : Type} [Field k] [CharP k 2] (b : Bichar k (ZMod 2)) :
    ¬ IsTannakian k (GrVec k (ZMod 2) b) := fun h => by
  have hp : ∀ (p : Prop) [Decidable p], Module.finrank k (PLift p → k) = if p then 1 else 0 := by
    intro p _
    rw [Module.finrank_fintype_fun_eq_card]
    split_ifs with hp
    · have : Unique (PLift p) := ⟨⟨⟨hp⟩⟩, fun _ => rfl⟩
      exact Fintype.card_unique
    · have : IsEmpty (PLift p) := ⟨fun x => hp x.down⟩
      exact Fintype.card_eq_zero
  let L : GrVec k (ZMod 2) b := simpleObj 1
  have h1 : ∀ g, Module.finrank k (fib (L ⊗ L) g) =
      Module.finrank k (fib (𝟙_ (GrVec k (ZMod 2) b)) g) := fun g => by
    refine ((Module.finrank_pi_fintype k).trans (Finset.sum_congr rfl fun a _ =>
      (Module.finrank_tensorProduct).trans (congrArg₂ _ (hp (a = 1)) (hp (g - a = 1))))).trans
        (Eq.trans ?_ (hp (g = 0)).symm)
    revert g
    decide
  obtain ⟨f, hf⟩ := exists_unit_hom_ne_zero h L
    (Pi.isoMk fun g => (LinearEquiv.ofFinrankEq _ _ (h1 g)).toFGModuleCatIso)
  refine hf (funext fun g => FGModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  rcases (by decide : ∀ g : ZMod 2, g ≠ 1 ∨ g ≠ 0) g with hg | hg
  · exact funext fun y => (hg y.down).elim
  · rw [show x = 0 from funext fun y => (hg y.down).elim, map_zero, map_zero]

end CategoryTheory.TannakianSanity
