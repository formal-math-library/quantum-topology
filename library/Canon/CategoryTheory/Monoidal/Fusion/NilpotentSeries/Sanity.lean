import Canon.CategoryTheory.Monoidal.Fusion.NilpotentSeries
import Canon.CategoryTheory.Monoidal.Fusion.CentralSeries.Sanity
import Canon.CategoryTheory.Monoidal.Fusion.NilpotentSeries.Witnesses.RepSubcategory
import Canon.Lemmas.Supplements.NilpotentTensor.AdjointSubcategory
import Canon.Lemmas.Supplements.NilpotentTensor.Inside
import Canon.Lemmas.Supplements.NilpotentTensor.Semisimple
import Canon.Lemmas.Links2.TensorCat.NonzeroTensor
import Canon.Lemmas.FurtherNotions.NilpotentTensor.BasedRing
import Canon.Lemmas.TensorCat.Subcategory
import Canon.Lemmas.TensorCat.VecG.Tensor
import Canon.Published.VecG.SupportedOn.Sanity

/-!
# Tests for nilpotent tensor categories and the nilpotency class

* The upper central series: its first term is the adjoint subcategory of `C`
  (`upperCentralTerm_one`), and each later term is the adjoint subcategory of the category before it
  (`upperCentralTerm_succ_iff_adjointSubcategory`).  The terms decrease, are tensor subcategories
  and have the same simple objects as those of the chain `adjointSeries` of tensor Serre
  subcategories, with which they agree when `C` is semisimple.
* Nilpotency can be seen on the simple objects (`isUpperCentralNilpotent_iff_forall_simple`).  For a
  fusion category the tensor subcategories are the fusion subcategories, and nilpotency is a
  property of the Grothendieck ring (`isUpperCentralNilpotent_iff_isNilpotent_basedRing`).
* The vector spaces are nilpotent of class `0`.
* For a finite group `G` and an algebraically closed field of characteristic zero, the terms for the
  representations of `G` are the representations of the quotients by the upper central series of
  `G` (`upperCentralTerm_rep`).  So the category is nilpotent exactly when `G` is, with the same
  nilpotency class: the dihedral group of order eight gives class `2`, and the symmetric group `S₃`
  gives a category that is not nilpotent.
* The graded vector spaces of a non-trivial group, nilpotent or not, form a nilpotent category of
  class `1` (`upperCentralNilpotencyClass_vecG`).
* In characteristic two the representations of the group with two elements, which are not
  semisimple, have class `1`.
* The tensor subcategories of the representations of a finite group belong to its normal subgroups
  (`isTensorSubcategory_rep_iff`), those of the graded vector spaces of a group to its subgroups
  (`isTensorSubcategory_vecG_iff`).
-/

namespace Supplements.NilpotentSeriesSanity

universe w v u

open CategoryTheory MonoidalCategory Limits NilpotentSeries

open scoped commutatorElement

attribute [local instance] Abelian.hasFiniteBiproducts

section General

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [RightRigidCategory C]
  [LeftRigidCategory C]

/-! ### Tensor subcategories -/

/-- The whole category is a tensor subcategory of itself. -/
theorem isTensorSubcategory_top : IsTensorSubcategory (⊤ : ObjectProperty C) :=
  NilpotentSeries.isTensorSubcategory_upperCentralTerm 0

/-- A tensor subcategory contains the finite direct sums of copies of the unit object: it contains
`Vec`. -/
theorem prop_of_iso_biproduct_unit {P : ObjectProperty C} (hP : IsTensorSubcategory P) {X : C}
    {m : ℕ} (e : X ≅ ⨁ fun _ : Fin m => 𝟙_ C) : P X :=
  hP.prop_of_iso_biproduct_unit e

/-- When the unit object is simple, its finite direct sums form a tensor subcategory, `Vec`. -/
theorem isTensorSubcategory_unit_sums [Simple (𝟙_ C)] : IsTensorSubcategory fun X : C =>
    ∃ m : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin m => 𝟙_ C) :=
  isTensorSubcategory_unit_copies

/-- The tensor Serre subcategories are the tensor subcategories that are closed under extensions. -/
theorem isSerreTensorSubcategory_iff (P : ObjectProperty C) :
    P.IsSerreTensorSubcategory ↔ IsTensorSubcategory P ∧ P.IsClosedUnderExtensions := by
  refine ⟨fun h => ⟨.of_isSerreTensorSubcategory h, h.1.toIsClosedUnderExtensions⟩,
    fun ⟨h, hE⟩ => ⟨?_, h.isMonoidal, h.prop_duals⟩⟩
  have := h.isClosedUnderFiniteProducts
  exact { h.isClosedUnderSubobjects, h.isClosedUnderQuotients, hE with
    exists_zero := ⟨_, isZero_zero C, P.prop_of_isTerminal _ (isZero_zero C).isTerminal⟩ }

/-- In a semisimple category every tensor subcategory is a tensor Serre subcategory. -/
theorem isSerreTensorSubcategory_iff_of_isSemisimple [TensorCat.IsSemisimple C]
    (P : ObjectProperty C) : P.IsSerreTensorSubcategory ↔ IsTensorSubcategory P :=
  ⟨.of_isSerreTensorSubcategory, fun h => h.isSerreTensorSubcategory⟩

/-! ### The terms of the upper central series -/

/-- Every term of the upper central series is a tensor subcategory. -/
theorem isTensorSubcategory_upperCentralTerm (n : ℕ) : IsTensorSubcategory (upperCentralTerm C n) :=
  NilpotentSeries.isTensorSubcategory_upperCentralTerm n

/-- The term `C⁽ⁿ⁺¹⁾` contains `X ⊗ Xᘁ` for every simple object `X` of `C⁽ⁿ⁾`. -/
theorem tensor_rightDual_mem_succ (n : ℕ) {X : C} (hX : Simple X) (hn : upperCentralTerm C n X) :
    upperCentralTerm C (n + 1) (X ⊗ Xᘁ) :=
  fun _ _ h => h X hX hn

/-- The term `C⁽ⁿ⁺¹⁾` is the least tensor subcategory that contains `X ⊗ Xᘁ` for every simple object
`X` of `C⁽ⁿ⁾`. -/
theorem upperCentralTerm_succ_le_of (n : ℕ) {P : ObjectProperty C} (hP : IsTensorSubcategory P)
    (h : ∀ X : C, Simple X → upperCentralTerm C n X → P (X ⊗ Xᘁ)) :
    upperCentralTerm C (n + 1) ≤ P :=
  fun _ hX => hX P hP h

/-- The upper central series is a non-increasing chain: `C⁽ᵐ⁾ ⊆ C⁽ⁿ⁾` for `n ≤ m`. -/
theorem upperCentralTerm_antitone : Antitone (upperCentralTerm C) :=
  antitone_nat_of_succ_le upperCentralTerm_succ_le

/-- The term `C⁽¹⁾` is the adjoint subcategory of `C`. -/
theorem upperCentralTerm_one : upperCentralTerm C 1 = adjointSubcategory C :=
  NilpotentSeries.upperCentralTerm_one

/-- The term `C⁽ⁿ⁺¹⁾` is the adjoint subcategory of the category `C⁽ⁿ⁾`, whatever right duals that
category is given. -/
theorem upperCentralTerm_succ_iff_adjointSubcategory (n : ℕ) [(upperCentralTerm C n).IsMonoidal]
    [RightRigidCategory (upperCentralTerm C n).FullSubcategory]
    [HasBinaryBiproducts (upperCentralTerm C n).FullSubcategory]
    (X : (upperCentralTerm C n).FullSubcategory) :
    upperCentralTerm C (n + 1) X.obj ↔
      adjointSubcategory (upperCentralTerm C n).FullSubcategory X :=
  NilpotentSeries.upperCentralTerm_succ_iff_adjointSubcategory n X

/-- The terms lie in those of the chain `adjointSeries` of tensor Serre subcategories. -/
theorem upperCentralTerm_le_adjointSeries (n : ℕ) : upperCentralTerm C n ≤ adjointSeries C n :=
  NilpotentSeries.upperCentralTerm_le_adjointSeries n

/-- For a semisimple category the terms are those of the chain `adjointSeries` of tensor Serre
subcategories. -/
theorem upperCentralTerm_eq_adjointSeries [TensorCat.IsSemisimple C] :
    upperCentralTerm C = adjointSeries C :=
  funext NilpotentSeries.upperCentralTerm_eq_adjointSeries

/-! ### Nilpotent categories and the nilpotency class -/

/-- Only one inclusion has to be checked, as every `C⁽ⁿ⁾` contains `Vec`: the category `C` is
nilpotent exactly when the objects of some `C⁽ⁿ⁾` are direct sums of copies of the unit object. -/
theorem isUpperCentralNilpotent_iff :
    IsUpperCentralNilpotent C ↔ ∃ n : ℕ, ∀ X : C, upperCentralTerm C n X →
      ∃ m : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin m => 𝟙_ C) :=
  isUpperCentralNilpotent_iff_exists_unit_copies

/-- The nilpotency class is at most `n` exactly when the objects of `C⁽ⁿ⁾` are direct sums of copies
of the unit object. -/
theorem upperCentralNilpotencyClass_le_iff (h : IsUpperCentralNilpotent C) (n : ℕ) :
    upperCentralNilpotencyClass C h ≤ n ↔ ∀ X : C, upperCentralTerm C n X →
      ∃ m : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin m => 𝟙_ C) := by
  classical
  exact ⟨fun hle X hX => (Nat.find_spec h X).1 (upperCentralTerm_antitone hle X hX),
    fun hn => Nat.find_min' h fun X => ⟨hn X, fun ⟨_, ⟨e⟩⟩ =>
      prop_of_iso_biproduct_unit (isTensorSubcategory_upperCentralTerm n) e⟩⟩

/-- The nilpotency class is `0` exactly when every object is a direct sum of copies of the unit
object. -/
theorem upperCentralNilpotencyClass_eq_zero_iff (h : IsUpperCentralNilpotent C) :
    upperCentralNilpotencyClass C h = 0 ↔
      ∀ X : C, ∃ m : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin m => 𝟙_ C) :=
  Nat.le_zero.symm.trans ((upperCentralNilpotencyClass_le_iff h 0).trans
    (forall_congr' fun _ => ⟨fun h => h trivial, fun h _ => h⟩))

/-! ### Tensor categories and fusion categories over a field -/

variable (k : Type w) [Field k] [Linear k C]

/-- For a tensor category the terms have the same simple objects as those of the chain
`adjointSeries` of tensor Serre subcategories. -/
theorem upperCentralTerm_iff_adjointSeries [TensorCat.IsTensor k C] (n : ℕ) {X : C}
    (hX : Simple X) : upperCentralTerm C n X ↔ adjointSeries C n X :=
  NilpotentSeries.upperCentralTerm_iff_adjointSeries
    (TensorCat.IsLocallyFinite.hasFiniteLength k) n hX

/-- A tensor category is nilpotent exactly when the unit object is the only simple object of some
term `C⁽ⁿ⁾`. -/
theorem isUpperCentralNilpotent_iff_forall_simple [TensorCat.IsTensor k C] :
    IsUpperCentralNilpotent C ↔
      ∃ n : ℕ, ∀ X : C, Simple X → upperCentralTerm C n X → Nonempty (X ≅ 𝟙_ C) :=
  have := Published2.simple_unit_of_isTensor k C
  NilpotentSeries.isUpperCentralNilpotent_iff_forall_simple

variable [IsAlgClosed k] [TensorCat.IsFusion k C]

/-- The tensor subcategories of a fusion category are its fusion subcategories. -/
theorem isTensorSubcategory_iff_isFusionSubcategory (P : ObjectProperty C) :
    IsTensorSubcategory P ↔ TensorCat.IsFusionSubcategory k P := by
  have := TensorCat.IsMultifusion.toIsSemisimple (k := k) (C := C)
  refine (isSerreTensorSubcategory_iff_of_isSemisimple P).symm.trans
    (.trans ?_ (TensorCat.isFusionSubcategory_iff_isThickMonoidal k P).symm)
  exact ⟨TensorCat.isThickMonoidal_of_isSerreTensorSubcategory,
    fun _ => TensorCat.IsThickMonoidal.isSerreTensorSubcategory k P⟩

include k in
/-- A fusion category is nilpotent exactly when its Grothendieck ring, with the basis of the classes
of the simple objects, is a nilpotent based ring. -/
theorem isUpperCentralNilpotent_iff_isNilpotent_basedRing {ι : Type*}
    (R : BasedRing ι (TensorCat.GrothendieckRing C))
    (hR : Set.range R.basis = TensorCat.GrothendieckRing.simpleClasses C) :
    IsUpperCentralNilpotent C ↔ R.IsNilpotent :=
  (TensorCat.isUpperCentralNilpotent_iff_exists_isCentralSeries k).trans
    (FurtherNotions.exists_isCentralSeries_iff_isNilpotent_basedRing k R hR)

end General

section Rep

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory

variable (k : Type) [Field k]

/-! ### Vector spaces -/

/-- The category of finite-dimensional vector spaces over a field is nilpotent. -/
theorem isUpperCentralNilpotent_fgModuleCat : IsUpperCentralNilpotent (FGModuleCat k) :=
  isUpperCentralNilpotent_iff.2
    ⟨0, fun X _ => RepSeries.exists_iso_biproduct_unit_fgModuleCat X⟩

/-- The category of finite-dimensional vector spaces over a field has nilpotency class `0`. -/
theorem upperCentralNilpotencyClass_fgModuleCat (h : IsUpperCentralNilpotent (FGModuleCat k)) :
    upperCentralNilpotencyClass (FGModuleCat k) h = 0 :=
  (upperCentralNilpotencyClass_eq_zero_iff h).2 RepSeries.exists_iso_biproduct_unit_fgModuleCat

/-! ### Representations of finite groups -/

variable {k} {G : Type} [Group G]

/-- The representations on which a subgroup acts trivially form a tensor subcategory. -/
theorem isTensorSubcategory_trivialOn (N : Subgroup G) :
    IsTensorSubcategory (RepSeries.trivialOn (k := k) N) :=
  ⟨RepSeries.trivialOn_isMonoidal N, RepSeries.trivialOn_isClosedUnderSubobjects N,
    RepSeries.trivialOn_isClosedUnderQuotients N,
    ⟨fun _ _ => ⟨fun X ⟨p⟩ n hn =>
      (isLimitOfPreserves (Action.forget (FGModuleCat k) G) p.isLimit).hom_ext fun j => by
        have h := (p.π.app j).comm n
        rw [p.prop_diag_obj j n hn, Category.comp_id] at h
        exact h.trans (Category.id_comp _).symm⟩⟩,
    fun _ hX => ⟨RepSeries.trivialOn_rightDual hX, RepSeries.trivialOn_leftDual hX⟩⟩

/-- The tensor subcategories of the representations of a finite group `G` are the classes of
representations of the quotients `G ⧸ N`, that is, of those on which a normal subgroup `N` acts
trivially. -/
theorem isTensorSubcategory_rep_iff [Finite G] (P : ObjectProperty (Action (FGModuleCat k) G)) :
    IsTensorSubcategory P ↔
      ∃ N : Subgroup G, N.Normal ∧ P = fun X => ∀ n ∈ N, X.ρ n = 𝟙 X.V := by
  refine ⟨fun hP => ⟨⨅ W : { W // P W }, W.1.ρ.ker,
    Subgroup.normal_iInf_normal fun _ => inferInstance, le_antisymm ?_ ?_⟩, ?_⟩
  · exact fun X hX g hg => Subgroup.mem_iInf.1 hg ⟨X, hX⟩
  · have := hP.isMonoidal
    have := hP.isClosedUnderSubobjects
    have := hP.isClosedUnderQuotients
    have := hP.isClosedUnderFiniteProducts
    exact fun X hX => prop_of_forall_ρ_eq_id fun g hg =>
      hX g (Subgroup.mem_iInf.2 fun W => hg W.1 W.2)
  · rintro ⟨N, -, rfl⟩
    exact isTensorSubcategory_trivialOn N

/-- A group element that acts trivially on `X ⊗ Xᘁ` acts on `X` by a scalar, so its commutators
act trivially on `X`. -/
theorem ρ_commutator_eq_id {X : Action (FGModuleCat k) G} {g : G}
    (hg : (X ⊗ Xᘁ).ρ g = 𝟙 (X ⊗ Xᘁ).V) (h : G) : X.ρ ⁅g, h⁆ = 𝟙 X.V := by
  obtain ⟨c, hc⟩ := RepSeries.exists_smul_ρ_eq_of_tensor_rightDual_ρ_eq_id X g hg
  have h₁ : X.ρ (g * h) = X.ρ (h * g) := by
    rw [map_mul, map_mul]
    refine FGModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    change (X.ρ g).hom.hom ((X.ρ h).hom.hom x) = (X.ρ h).hom.hom ((X.ρ g).hom.hom x)
    by_cases h0 : c = 0
    · have hs : ∀ y : X.V.obj, y = 0 := fun y => by rw [← hc y, h0, zero_smul]
      exact (hs _).trans (hs _).symm
    · refine smul_right_injective _ h0 ?_
      change c • _ = c • _
      rw [hc, ← map_smul, hc]
  rw [commutatorElement_def, mul_assoc, ← mul_inv_rev, map_mul, h₁, ← map_mul, mul_inv_cancel,
    map_one]
  rfl

variable (k G) [IsAlgClosed k] [CharZero k] [Finite G]

/-- The common kernel of the representations in `C⁽ⁿ⁾` is the term `Zₙ(G)` of the upper central
series of the group. -/
theorem mem_upperCentralSeries_iff (n : ℕ) (g : G) :
    g ∈ Subgroup.upperCentralSeries G n ↔ ∀ X : Action (FGModuleCat k) G,
      upperCentralTerm (Action (FGModuleCat k) G) n X → X.ρ g = 𝟙 X.V := by
  induction n generalizing g with
  | zero =>
    rw [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot]
    refine ⟨fun h X _ => by rw [h, map_one]; rfl, fun h => ?_⟩
    exact Checks.RepNilpotent.eq_of_functionRep_ρ_eq (k := k)
      ((congrArg (fun f => f.hom.hom) (h (Checks.RepNilpotent.functionRep k G) trivial)).trans
        (map_one (Checks.RepNilpotent.functionRep k G).ρ).symm)
  | succ n ih =>
    refine ⟨fun hg X hX => ?_, fun hg => Subgroup.mem_upperCentralSeries_succ_iff.2 fun h =>
      (ih _).2 fun X hX => ?_⟩
    · exact hX _ (isTensorSubcategory_trivialOn _) (fun Y hY hn g hg =>
        RepSeries.tensor_rightDual_ρ_eq_id_of_mem_upperCentralSeries_succ Y
          (fun z hz => (ih z).1 hz Y hn) hg) g hg
    · have := RepSeries.trivialOn_isSerreClass (k := k) (Subgroup.zpowers ⁅g, h⁆)
      have hP := isTensorSubcategory_upperCentralTerm (C := Action (FGModuleCat k) G) n
      have := hP.isClosedUnderSubobjects
      have := hP.isClosedUnderQuotients
      exact RepSeries.le_of_forall_simple (P := upperCentralTerm (Action (FGModuleCat k) G) n)
        (Q := RepSeries.trivialOn (Subgroup.zpowers ⁅g, h⁆)) (fun Y hY hn =>
          (Subgroup.zpowers_le (H := Y.ρ.ker)).2
            (ρ_commutator_eq_id (hg _ (tensor_rightDual_mem_succ n hY hn)) h)) X hX _
        (Subgroup.mem_zpowers _)

/-- For a finite group `G` and an algebraically closed field of characteristic zero, `C⁽ⁿ⁾` consists
of the representations of the quotient of `G` by the term `Zₙ(G)` of its upper central series, that
is, those on which `Zₙ(G)` acts trivially. -/
theorem upperCentralTerm_rep (n : ℕ) :
    upperCentralTerm (Action (FGModuleCat k) G) n =
      fun X => ∀ g ∈ Subgroup.upperCentralSeries G n, X.ρ g = 𝟙 X.V := by
  have hP := isTensorSubcategory_upperCentralTerm (C := Action (FGModuleCat k) G) n
  have := hP.isMonoidal
  have := hP.isClosedUnderSubobjects
  have := hP.isClosedUnderQuotients
  have := hP.isClosedUnderFiniteProducts
  exact le_antisymm (fun X hX g hg => (mem_upperCentralSeries_iff k G n g).1 hg X hX)
    fun X hX => prop_of_forall_ρ_eq_id fun g hg =>
      hX g ((mem_upperCentralSeries_iff k G n g).2 hg)

/-- The term `C⁽ⁿ⁾` for the representations of a finite group `G` is `Vec` exactly when `Zₙ(G)` is
the whole group. -/
theorem forall_upperCentralTerm_rep_iff (n : ℕ) :
    (∀ X : Action (FGModuleCat k) G, upperCentralTerm (Action (FGModuleCat k) G) n X →
      ∃ m : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin m => 𝟙_ (Action (FGModuleCat k) G))) ↔
      Subgroup.upperCentralSeries G n = ⊤ := by
  refine ⟨fun h => eq_top_iff.2 fun g _ => (mem_upperCentralSeries_iff k G n g).2 fun X hX =>
    (RepSeries.exists_iso_biproduct_unit_iff_forall_ρ_eq_id X).1 (h X hX) g, fun h X hX =>
    (RepSeries.exists_iso_biproduct_unit_iff_forall_ρ_eq_id X).2 fun g =>
      (mem_upperCentralSeries_iff k G n g).1 (h ▸ Subgroup.mem_top g) X hX⟩

/-- Over an algebraically closed field of characteristic zero, the representations of a finite group
`G` form a nilpotent category exactly when `G` is nilpotent. -/
theorem isUpperCentralNilpotent_rep_iff :
    IsUpperCentralNilpotent (Action (FGModuleCat k) G) ↔ Group.IsNilpotent G :=
  isUpperCentralNilpotent_iff.trans
    ((exists_congr (forall_upperCentralTerm_rep_iff k G)).trans ⟨fun h => ⟨h⟩, fun h => h.nilpotent⟩)

/-- Over an algebraically closed field of characteristic zero, the nilpotency class of the category
of representations of a finite nilpotent group `G` is the nilpotency class of `G`. -/
theorem upperCentralNilpotencyClass_rep [Group.IsNilpotent G]
    (h : IsUpperCentralNilpotent (Action (FGModuleCat k) G)) :
    upperCentralNilpotencyClass (Action (FGModuleCat k) G) h = Group.nilpotencyClass G :=
  eq_of_forall_ge_iff fun n => (upperCentralNilpotencyClass_le_iff h n).trans
    ((forall_upperCentralTerm_rep_iff k G n).trans
      Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le)

/-- Over an algebraically closed field of characteristic zero, the representations of the dihedral
group of order eight form a nilpotent category of nilpotency class `2`. -/
theorem upperCentralNilpotencyClass_rep_dihedral :
    ∃ h : IsUpperCentralNilpotent (Action (FGModuleCat k) (DihedralGroup 4)),
      upperCentralNilpotencyClass (Action (FGModuleCat k) (DihedralGroup 4)) h = 2 := by
  have h : Subgroup.upperCentralSeries (DihedralGroup 4) 2 = ⊤ :=
    (Subgroup.eq_top_iff' _).2 fun g => Subgroup.mem_upperCentralSeries_succ_iff.2 fun h => by
      rw [Subgroup.upperCentralSeries_one, Subgroup.mem_center_iff, commutatorElement_def]
      revert g h
      decide
  have : Group.IsNilpotent (DihedralGroup 4) := ⟨2, h⟩
  refine ⟨(isUpperCentralNilpotent_rep_iff k _).2 this, (upperCentralNilpotencyClass_rep k _ _).trans
    (le_antisymm (Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.1 h)
      (Nat.succ_le_of_lt (lt_of_not_ge fun h1 => ?_)))⟩
  have h := (Group.IsNilpotent.nilpotencyClass_le_one_iff.1 h1).is_comm.comm (DihedralGroup.r 1)
    (DihedralGroup.sr 0)
  revert h
  decide

/-- Over an algebraically closed field of characteristic zero, the representations of the symmetric
group `S₃` do not form a nilpotent category. -/
theorem not_isUpperCentralNilpotent_rep_perm_three :
    ¬ IsUpperCentralNilpotent (Action (FGModuleCat k) (Equiv.Perm (Fin 3))) := fun h =>
  have := (isUpperCentralNilpotent_rep_iff k _).1 h
  Group.IsNilpotent.center_ne_bot (Equiv.Perm (Fin 3)) <| (Subgroup.eq_bot_iff_forall _).2
    fun x hx => by
      have h := Subgroup.mem_center_iff.1 hx
      clear hx
      revert x
      decide

end Rep

section GradedVectorSpaces

/-! ### Graded vector spaces -/

open TensorCat TensorCat.VecG Published.VecG

universe x

variable {k : Type x} [Field k] {G : Type w} [Group G] {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The tensor subcategories of the category `Vec_G^ω` of graded vector spaces, for a group `G`,
finite or not, are the classes of the objects supported on a subgroup of `G`. -/
theorem isTensorSubcategory_vecG_iff (P : ObjectProperty (VecG k ω)) :
    IsTensorSubcategory P ↔ ∃ H : Subgroup G, P = fun X => ∀ i, X.deg i ∈ H := by
  constructor
  · intro h
    have := h.isClosedUnderSubobjects
    have := h.isClosedUnderQuotients
    have := h.isClosedUnderFiniteProducts
    exact (SupportedOnSanity.existsUnique_subgroup_eq_supportedOn
      { biproduct := fun b hb hY => P.prop_of_isLimit_fan hb.isLimit hY
        sub := fun m _ => P.prop_of_mono m
        quotient := fun p _ => P.prop_of_epi p
        unit := h.prop_unit
        tensor := h.prop_tensor _ _
        dual := fun {X Y} _ hX =>
          h.prop_of_iso (rightDualIso inferInstance ‹_›) (h.prop_duals X hX).1 }).exists
  · rintro ⟨H, rfl⟩
    refine ⟨SupportedOnSanity.isMonoidal_supportedOn H,
      ⟨fun m _ => SupportedOnSanity.supportedOn_of_mono m⟩,
      ⟨fun p _ => SupportedOnSanity.supportedOn_of_epi p⟩, ⟨fun _ _ => ⟨fun X ⟨p⟩ =>
        (SupportedOnSanity.supportedOn_iff_hom_single_eq_zero _ X).2 fun g hg f =>
          p.isLimit.hom_ext fun j => ?_⟩⟩,
      fun X hX => ⟨fun i => H.inv_mem (hX i), fun i => H.inv_mem (hX i)⟩⟩
    rw [(SupportedOnSanity.supportedOn_iff_hom_single_eq_zero _ _).1 (p.prop_diag_obj j) g hg
      (f ≫ p.π.app j), zero_comp]

attribute [local instance] VecG.isTensor

/-- For a group `G` with more than one element, nilpotent or not, the category `Vec_G^ω` of graded
vector spaces is nilpotent of class `1`: for a simple object `X`, a line of degree `g`, the line
`X ⊗ Xᘁ` has degree `1`. -/
theorem upperCentralNilpotencyClass_vecG [Nontrivial G] :
    letI := IsLocallyFinite.toAbelian k (VecG k ω)
    ∃ h : IsUpperCentralNilpotent (VecG k ω), upperCentralNilpotencyClass (VecG k ω) h = 1 := by
  let _ := IsLocallyFinite.toAbelian k (VecG k ω)
  have hT := (isTensorSubcategory_vecG_iff (k := k) (ω := ω) _).2 ⟨⊥, rfl⟩
  have h1 (X : VecG k ω) (hX : upperCentralTerm (VecG k ω) 1 X) :
      ∃ m : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin m => 𝟙_ (VecG k ω)) := by
    have hX : ∀ i, X.deg i = 1 := fun i => Subgroup.mem_bot.1 <| hX _ hT (fun Y hY _ => by
      obtain ⟨i, hi⟩ := exists_iso_single_of_simple Y
      have h : supportedOn {Y.deg i} Y :=
        SupportedOnSanity.supportedOn_of_epi (incl Y i) fun _ => rfl
      exact fun p => mul_inv_eq_one.2 ((h p.1).trans (h p.2).symm)) i
    let e := (Fintype.equivFin X.ι).symm
    have h (f : Fin (Fintype.card X.ι) → VecG k ω) (hf : f = fun _ => 𝟙_ (VecG k ω)) (b : Fan f)
        (hb : IsLimit b) : Nonempty (b.pt ≅ ⨁ fun _ : Fin (Fintype.card X.ι) => 𝟙_ (VecG k ω)) := by
      subst hf
      exact ⟨hb.conePointUniqueUpToIso (biproduct.isLimit _)⟩
    exact ⟨_, h _ (funext fun j => congrArg (single k ω) (hX (e j))) _
      ((Bicone.whiskerIsBilimitIff (decompBicone X) e).2 (decompIsBilimit X)).isLimit⟩
  refine ⟨isUpperCentralNilpotent_iff.2 ⟨1, h1⟩, le_antisymm
    ((upperCentralNilpotencyClass_le_iff _ 1).2 h1) (Nat.one_le_iff_ne_zero.2 fun h0 => ?_)⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨_, ⟨e⟩⟩ := (upperCentralNilpotencyClass_eq_zero_iff _).1 h0 (single k ω g)
  exact hg (Subgroup.mem_bot.1 (prop_of_iso_biproduct_unit hT e PUnit.unit))

end GradedVectorSpaces

section CharTwo

/-! ### A category that is not semisimple -/

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory

variable {k : Type} [Field k]

/-- In characteristic two the representations of the group with two elements form a nilpotent
category, as the group acts trivially on `X ⊗ Xᘁ` for every simple object `X`. -/
theorem isUpperCentralNilpotent_rep_of_two_eq_zero (h2 : (2 : k) = 0) :
    IsUpperCentralNilpotent (Action (FGModuleCat k) ℤˣ) :=
  isUpperCentralNilpotent_iff.2 ⟨1, fun X hX =>
    RepSeries.exists_iso_biproduct_unit_of_forall_ρ_eq_id X fun g =>
      hX _ (isTensorSubcategory_trivialOn ⊤) (fun Y _ _ =>
        RepSeries.trivialOn_tensor_rightDual_of_simple_of_two_eq_zero h2 Y) g (Subgroup.mem_top g)⟩

/-- In characteristic two the representations of the group with two elements have nilpotency class
`1`: the sheared plane, a non-split extension of the unit object by itself, is not a direct sum of
copies of the unit object. -/
theorem upperCentralNilpotencyClass_rep_of_two_eq_zero (h2 : (2 : k) = 0)
    (h : IsUpperCentralNilpotent (Action (FGModuleCat k) ℤˣ)) :
    upperCentralNilpotencyClass (Action (FGModuleCat k) ℤˣ) h = 1 := by
  refine le_antisymm ((upperCentralNilpotencyClass_le_iff h 1).2 fun X hX =>
    RepSeries.exists_iso_biproduct_unit_of_forall_ρ_eq_id X fun g =>
      hX _ (isTensorSubcategory_trivialOn ⊤) (fun Y _ _ =>
        RepSeries.trivialOn_tensor_rightDual_of_simple_of_two_eq_zero h2 Y) g (Subgroup.mem_top g))
    (Nat.one_le_iff_ne_zero.2 fun h0 => ?_)
  exact RepSeries.not_exists_iso_biproduct_unit_shearRep h2
    ((upperCentralNilpotencyClass_eq_zero_iff h).1 h0 _)

/-- In characteristic two the sheared plane lies in every term of the chain `adjointSeries` of tensor
Serre subcategories, so no term of that chain is `Vec`. -/
theorem not_forall_adjointSeries_of_two_eq_zero (h2 : (2 : k) = 0) (n : ℕ) :
    ¬ ∀ X : Action (FGModuleCat k) ℤˣ, adjointSeries (Action (FGModuleCat k) ℤˣ) n X →
      ∃ m : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin m => 𝟙_ (Action (FGModuleCat k) ℤˣ)) := fun h =>
  RepSeries.not_exists_iso_biproduct_unit_shearRep h2 (h _
    (CentralSeriesSanity.adjointSeries_of_unit_selfExtension n (RepSeries.shearComplex h2)
      (RepSeries.shearComplex_shortExact h2) (Iso.refl _) (Iso.refl _)))

end CharTwo

end Supplements.NilpotentSeriesSanity
