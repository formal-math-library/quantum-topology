import Canon.DefectTQFT.RTDefect.RegionCategory
import Canon.Lemmas.FurtherTheory.RTDefect.RegionNone
import Canon.Lemmas.FurtherTheory.RTDefect.RegionRecursion
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.Lemmas.TensorCat.FusionCoeffValues
import Canon.Lemmas.TensorCat.ModularDeligneProduct
import Canon.Lemmas.TensorCat.SymmetricModular
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.TensorCat.RibbonEquivalence
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Tests of the category of finitely many regions
-/

noncomputable section

namespace FurtherTheory.RTDefect

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe v u

section Tests

attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon TensorCat.matCompletionLinear
  CategoryTheory.Mat_.embeddingFunctorMonoidal CategoryTheory.Mat_.embeddingBraided

variable {k : Type v} [Field k] {ι : Type} {C : ι → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)] [∀ i, MonoidalCategory (C i)]
  [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] [∀ i, BraidedCategory (C i)]
  [∀ i, RightRigidCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (hθ : ∀ i, IsRibbon (θ i))
  (S : Finset ι)

/-- Dimensions of morphism spaces multiply in the linear product. -/
theorem finrank_hom_familyCategory (X Y : (familyCategory k hθ S).Obj)
    [h : ∀ i, Module.Finite k (X i ⟶ Y i)] :
    Module.finrank k (X ⟶ Y) = ∏ i, Module.finrank k (X i ⟶ Y i) := by
  classical
  let M (i : S) : Type v := (X i : C i) ⟶ Y i
  let _ (i : S) : AddCommGroup (M i) := inferInstanceAs (AddCommGroup ((X i : C i) ⟶ Y i))
  let _ (i : S) : Module k (M i) := inferInstanceAs (Module k ((X i : C i) ⟶ Y i))
  have (i : S) : Module.Finite k (M i) := h i
  refine (Module.finrank_eq_card_basis
    (Basis.piTensorProduct fun i => Module.finBasis k (M i))).trans ?_
  simp [M]

/-- Scalar twists multiply. -/
theorem twist_familyCategory_eq_smul (X : (familyCategory k hθ S).Obj) (a : S → k)
    (ha : ∀ i : S, (θ i).hom.app (X i) = a i • 𝟙 (X i)) :
    (familyCategory k hθ S).twist.hom.app X = (∏ i, a i) • 𝟙 X := by
  let p : FamilyProduct k fun i : S => C i := X
  exact (congrArg FamilyProduct.homMk (funext ha)).trans
    (MultilinearMap.map_smul_univ (PiTensorProduct.tprod k) a fun i => 𝟙 (p.obj i))

/-- Finite direct sums exist. -/
theorem hasFiniteBiproducts_regionCategory :
    HasFiniteBiproducts (regionCategory k hθ S).Obj :=
  additiveCompletion.hasFiniteBiproducts _

/-- No region carries the vector spaces. -/
theorem isRibbonEquivalent_regionCategory_empty :
    IsRibbonEquivalent k (regionCategory k hθ ∅).twist (Iso.refl (𝟭 (FGModuleCat.{v} k))) := by
  have := Abelian.hasFiniteBiproducts (C := FGModuleCat.{v} k)
  have := units_full (C := C) (fgModuleCat_unit_end (k := k)).2
  have := units_faithful (C := C) (fgModuleCat_unit_end (k := k)).1
  obtain ⟨G, hb, _, _, hE, hG⟩ := exists_completionEquivalence (k := k)
    (units k C (FGModuleCat.{v} k)) fun V =>
      ⟨_, fun _ => fun l => absurd l.2 (Finset.notMem_empty _), fgModuleCatBasisBicone V,
        ⟨fgModuleCatBasisBiconeIsBilimit V⟩, ⟨Iso.refl V⟩⟩
  have hT : IsTensorFunctor k G := .of_isEquivalence G
  exact ⟨(regionCategory k hθ ∅).isRibbon, (fgModuleCat_isModular_refl k).1.2, G, hb, hT, hE,
    hG fun p => (congrArg (· • 𝟙 _) (scalarHom_homMk _)).trans (one_smul _ _)⟩

/-- One region carries its own category. -/
theorem isRibbonEquivalent_regionCategory_singleton (i : ι) [HasFiniteBiproducts (C i)] :
    IsRibbonEquivalent k (regionCategory k hθ {i}).twist (θ i) := by
  obtain ⟨G, hb, _, _, hE, hG⟩ :=
    exists_completionEquivalence (k := k) (member k C i) (exists_bicone_member k i)
  have hT : IsTensorFunctor k G := .of_isEquivalence G
  exact ⟨(regionCategory k hθ {i}).isRibbon, hθ i, G, hb, hT, hE, hG (member_map_twist θ i)⟩

variable [DecidableEq ι]

/-- Two regions carry the Deligne product of their categories. -/
theorem exists_isDeligneProduct_regionCategory_pair {i j : ι} (hij : i ≠ j) :
    ∃ (T : C i × C j ⥤ (regionCategory k hθ {i, j}).Obj) (_ : T.Monoidal),
      IsDeligneProduct k T ∧ IsProdBraided T ∧
        IsProdTwist T (θ i) (θ j) (regionCategory k hθ {i, j}).twist :=
  exists_isDeligneProduct_of_generates hθ (Finset.notMem_singleton.2 hij) (member k C j)
    (exists_bicone_member k j) (member_map_twist θ j)

/-- One region more multiplies by its category. -/
theorem exists_isDeligneProduct_regionCategory_insert {i : ι} (hi : i ∉ S) :
    ∃ (T : C i × (regionCategory k hθ S).Obj ⥤ (regionCategory k hθ (insert i S)).Obj)
      (_ : T.Monoidal), IsDeligneProduct k T ∧ IsProdBraided T ∧
        IsProdTwist T (θ i) (regionCategory k hθ S).twist
          (regionCategory k hθ (insert i S)).twist := by
  have := Mat_.embedding_linear (C := FamilyProduct k fun l : S => C l) k
  have := Mat_.monoidalLinear_envelope (C := FamilyProduct k fun l : S => C l) k
  have h := exists_isDeligneProduct_of_generates (L := Mat_ (FamilyProduct k fun l : S => C l))
    (θ' := Mat_.twist (FamilyProduct.twist fun l : S => θ l)) hθ hi (Mat_.embedding _)
    exists_bicone_embedding (embedding_map_app _)
  exact h

omit [DecidableEq ι] in
/-- Regions with modular categories carry a modular category. -/
theorem isModular_regionCategory [IsAlgClosed k] (h : ∀ i ∈ S, IsModular k (θ i)) :
    IsModular k (regionCategory k hθ S).twist := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact (IsRibbonEquivalent.isModular_iff (isRibbonEquivalent_regionCategory_empty (k := k) hθ)).2
      (fgModuleCat_isModular_refl k)
  | insert i S hi ih =>
    obtain ⟨T, _, hT, hb, ht⟩ :=
      exists_isDeligneProduct_regionCategory_insert (k := k) hθ S hi
    exact isModular_of_isDeligneProduct (h i (Finset.mem_insert_self i S))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) hT hb ht

omit [DecidableEq ι] in
/-- The numbers of classes of simple objects multiply. -/
theorem rank_regionCategory [IsAlgClosed k] (h : ∀ i ∈ S, IsModular k (θ i)) :
    rank (regionCategory k hθ S).Obj = ∏ i ∈ S, rank (C i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (IsRibbonEquivalent.rank_eq (isRibbonEquivalent_regionCategory_empty (k := k)
      hθ)).trans (rank_fgModuleCat k)
  | insert i S hi ih =>
    obtain ⟨T, _, hT, hb, ht⟩ :=
      exists_isDeligneProduct_regionCategory_insert (k := k) hθ S hi
    have := (h i (Finset.mem_insert_self i S)).1.1
    have hS := fun j hj => h j (Finset.mem_insert_of_mem hj)
    have := (isModular_regionCategory hθ S hS).1.1
    rw [Finset.prod_insert hi, ← ih hS]
    exact card_simpleClass_of_isDeligneProduct hT hb

end Tests

section Semions

open VecG groupCohomology

variable {ι : Type} (S : Finset ι)

/-- The twists of regions that all carry the semion. -/
private abbrev semions (ι : Type) (_ : ι) :
    IsRibbon (VecG.twist semion) :=
  VecG.isRibbon_twist semion

/-- Regions with semions carry a modular category. -/
theorem isModular_semions : IsModular ℂ (regionCategory ℂ (semions ι) S).twist :=
  isModular_regionCategory _ S fun _ _ => isModular_semion

/-- Each region with a semion doubles the number of simple objects. -/
theorem rank_semions : rank (regionCategory ℂ (semions ι) S).Obj = 2 ^ S.card := by
  rw [rank_regionCategory _ S fun _ _ => isModular_semion, Finset.prod_const]
  exact congrArg (· ^ S.card) ((Nat.card_congr (simpleClassEquiv ℂ _).symm).trans (Nat.card_zmod 2))

/-- One semion in every region. -/
private abbrev allSemions : (familyCategory ℂ (semions ι) S).Obj :=
  fun _ => VecG.single ℂ _ genTwo

/-- The semions of all regions together have the twist `i ^ n`. -/
theorem twist_semions : (familyCategory ℂ (semions ι) S).twist.hom.app (allSemions S) =
    Complex.I ^ S.card • 𝟙 (allSemions S) := by
  refine (twist_familyCategory_eq_smul (semions ι) S (allSemions S) (fun _ => Complex.I)
    fun _ => ?_).trans ?_
  · refine (VecG.twist_hom_app_single semion genTwo).trans ?_
    rw [semion_braid, if_pos ⟨rfl, rfl⟩]
    rfl
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]

end Semions

end FurtherTheory.RTDefect

end
