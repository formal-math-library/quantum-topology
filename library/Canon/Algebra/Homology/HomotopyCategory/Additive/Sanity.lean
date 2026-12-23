import Canon.Algebra.Homology.HomotopyCategory.Additive
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.TotalComplex

universe v u

open CategoryTheory Limits Opposite ZeroObject

namespace HomologicalComplex

section TwoTerm

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

/-- `0 ⟶ 1` is an arrow of `ComplexShape.up ℤ`. -/
lemma twoTermId_rel : (ComplexShape.up ℤ).Rel 0 1 := by simp

/-- The complex `⋯ → 0 → T --𝟙--> T → 0 → ⋯`, `T` in degrees `0` and `1`. -/
noncomputable abbrev twoTermId (T : C) : CochainComplex C ℤ :=
  double (𝟙 T) twoTermId_rel

/-- The contracting homotopy of `twoTermId T`: the identity `T¹ ⟶ T⁰`, zero elsewhere. -/
noncomputable def twoTermIdHomotopy (T : C) : Homotopy (𝟙 (twoTermId T)) 0 where
  hom i j := if h : i = 1 ∧ j = 0 then
      eqToHom (by rw [h.1]) ≫ (doubleXIso₁ (𝟙 T) twoTermId_rel zero_ne_one).hom ≫
        (doubleXIso₀ (𝟙 T) twoTermId_rel).inv ≫ eqToHom (by rw [h.2]) else 0
  zero i j hij := dif_neg fun h ↦ hij (by rw [h.1, h.2]; exact twoTermId_rel)
  comm n := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n by simp)]
    by_cases h0 : n = 0
    · subst h0
      simp [double_d (𝟙 T) twoTermId_rel zero_ne_one]
    · by_cases h1 : n = 1
      · subst h1
        simp [double_d (𝟙 T) twoTermId_rel zero_ne_one]
      · exact (isZero_double_X _ _ n h0 h1).eq_of_src _ _

/-- The complex `⋯ → 0 → T --𝟙--> T → 0 → ⋯` is contractible.
Catalogue: qt-def-contractible-null-homotopic-complex-sanity-1. -/
theorem isContractible_twoTermId (T : C) : (twoTermId T).IsContractible :=
  ⟨{ hom := 0, inv := 0
     homotopyHomInvId := (Homotopy.ofEq zero_comp).trans (twoTermIdHomotopy T).symm
     homotopyInvHomId := Homotopy.ofEq ((Limits.isZero_zero _).eq_of_src _ _) }⟩

end TwoTerm

section Cone

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

/-- The null-homotopy of the identity of `C(𝟙_K)`, `(m, k) ↦ (0, m)`. -/
noncomputable def mappingConeIdHomotopy (K : CochainComplex C ℤ) :
    Homotopy (𝟙 (CochainComplex.mappingCone (𝟙 K))) 0 :=
  CochainComplex.mappingCone.liftHomotopy _ _ _ (CochainComplex.mappingCone.snd _) 0
    (by simp) (by simp)

/-- The mapping cone of the identity of a complex in an abelian category is acyclic.
Catalogue: qt-con-mapping-cone-sanity-1. -/
theorem acyclic_mappingCone_id {A : Type u} [Category.{v} A] [Abelian A]
    (K : CochainComplex A ℤ) : (CochainComplex.mappingCone (𝟙 K)).Acyclic := fun n ↦ by
  rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero, ← homologyMap_id,
    (mappingConeIdHomotopy K).homologyMap_eq, homologyMap_zero]

end Cone

section Core

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasZeroObject V] [HasBinaryBiproducts V]
  {α : Type*} {c : ComplexShape α}

omit [HasBinaryBiproducts V] in
/-- A retract of a contractible complex is contractible. -/
lemma isContractible_of_retract {M N : HomologicalComplex V c} (i : N ⟶ M) (p : M ⟶ N)
    (hip : i ≫ p = 𝟙 N) (hM : M.IsContractible) : N.IsContractible := by
  obtain ⟨e⟩ := hM
  have h0 : e.hom ≫ e.inv = 0 := by rw [(Limits.isZero_zero _).eq_of_tgt e.hom 0, zero_comp]
  have h : Homotopy (𝟙 M) 0 := e.homotopyHomInvId.symm.trans (Homotopy.ofEq h0)
  have hN : Homotopy (𝟙 N) 0 := (Homotopy.ofEq (by simp [hip])).trans
    (((h.compLeft i).compRight p).trans (Homotopy.ofEq (by simp)))
  exact ⟨{ hom := 0, inv := 0
           homotopyHomInvId := (Homotopy.ofEq zero_comp).trans hN.symm
           homotopyInvHomId := Homotopy.ofEq ((Limits.isZero_zero _).eq_of_src _ _) }⟩

/-- If `M` is contractible then `Core(M) = 0`.
Catalogue: qt-def-core-of-a-complex-sanity-1. -/
theorem CoreDecomposition.isZero_core_of_isContractible {M : HomologicalComplex V c}
    (d : M.CoreDecomposition) (hM : M.IsContractible) : IsZero d.core :=
  d.isZero_of_summand d.core (𝟙 _) (𝟙 _) (Category.comp_id _)
    (isContractible_of_retract (biprod.inl ≫ d.iso.inv) (d.iso.hom ≫ biprod.fst) (by simp) hM)

/-- `ℤ` in degree `0` is not contractible. -/
lemma not_isContractible_single_up_int :
    ¬ ((single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj (ModuleCat.of ℤ ℤ)).IsContractible := by
  rintro ⟨e⟩
  have h0 : e.hom ≫ e.inv = 0 := by rw [(Limits.isZero_zero _).eq_of_tgt e.hom 0, zero_comp]
  have h := e.homotopyHomInvId.comm 0
  simp only [h0, zero_f, id_f, dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by simp),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by simp), single_obj_d, zero_comp,
    comp_zero, zero_add] at h
  have hZ : IsZero (ModuleCat.of ℤ ℤ) :=
    ((IsZero.iff_id_eq_zero _).2 h.symm).of_iso (singleObjXSelf _ _ _).symm
  have h1 := congrArg (fun f => f.hom (1 : ℤ)) (hZ.eq_of_src (𝟙 _) 0)
  simp at h1

/-- Non-instance: `ℤ` in degree `0` is its own core; no core decomposition has `Core = 0`.
Catalogue: qt-def-core-of-a-complex-sanity-2. -/
theorem CoreDecomposition.not_isZero_core_single_int
    (d : ((single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj
      (ModuleCat.of ℤ ℤ)).CoreDecomposition) : ¬ IsZero d.core := by
  intro hz
  apply not_isContractible_single_up_int
  refine isContractible_of_retract (d.iso.hom ≫ biprod.snd) (biprod.inr ≫ d.iso.inv) ?_
    d.isContractible_contractiblePart
  have h := biprod.total (X := d.core) (Y := d.contractiblePart)
  rw [hz.eq_of_src (biprod.inl : d.core ⟶ d.core ⊞ d.contractiblePart) 0, comp_zero,
    zero_add] at h
  simp only [Category.assoc]
  rw [← Category.assoc biprod.snd, h, Category.id_comp, Iso.hom_inv_id]

/-- A contractible retract of a complex with zero differentials is zero. -/
lemma isZero_of_retract_of_d_eq_zero {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] {M N : CochainComplex C ℤ} (hd : ∀ k l, M.d k l = 0) (i : N ⟶ M)
    (p : M ⟶ N) (hip : i ≫ p = 𝟙 N) (hN : N.IsContractible) : IsZero N := by
  obtain ⟨e⟩ := hN
  have h0 : e.hom ≫ e.inv = 0 := by rw [(Limits.isZero_zero _).eq_of_tgt e.hom 0, zero_comp]
  have h : Homotopy (𝟙 N) 0 := e.homotopyHomInvId.symm.trans (Homotopy.ofEq h0)
  have hdN : ∀ k l, N.d k l = 0 := fun k l ↦ by
    have := congrArg (fun φ ↦ φ.f k ≫ N.d k l) hip
    simp only [comp_f, id_f, Category.id_comp, Category.assoc, Hom.comm, hd, zero_comp,
      comp_zero] at this
    exact this.symm
  refine (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun k ↦ ?_)
  have hk := h.comm k
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel k (k + 1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (k - 1) k by simp)] at hk
  simpa [hdN] using hk

end Core

section CoreExample

/-- `ℤ` as a `ℤ`-module. -/
abbrev intMod : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- `ℤ²` as a `ℤ`-module. -/
abbrev intMod2 : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ℤ × ℤ)

/-- The sum map `ℤ² ⟶ ℤ`, `(x, y) ↦ x + y`. -/
noncomputable def sumMap : intMod2 ⟶ intMod :=
  ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ)

/-- The complex `⋯ → 0 → ℤ² --(x,y) ↦ x+y--> ℤ → 0 → ⋯`, `ℤ²` in degree `0`. -/
noncomputable abbrev sumComplex : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  double sumMap twoTermId_rel

/-- `ℤ` in degree `0`, the core of `sumComplex`. -/
noncomputable abbrev intSingle : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  (single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj intMod

/-- The generator `(1, -1)` of the kernel: `n ↦ (n, -n)`. -/
noncomputable def kerIncl : intMod ⟶ intMod2 :=
  ModuleCat.ofHom (LinearMap.prod LinearMap.id (-LinearMap.id))

/-- The projection onto the kernel coordinate, `(x, y) ↦ -y`. -/
noncomputable def kerProj : intMod2 ⟶ intMod :=
  ModuleCat.ofHom (-LinearMap.snd ℤ ℤ ℤ)

/-- The section `n ↦ (n, 0)` of the sum map. -/
noncomputable def sumSection : intMod ⟶ intMod2 :=
  ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)

lemma kerIncl_sumMap : kerIncl ≫ sumMap = 0 := by
  ext; simp [kerIncl, sumMap]

lemma sumSection_sumMap : sumSection ≫ sumMap = 𝟙 _ := by
  ext; simp [sumSection, sumMap]

lemma kerIncl_kerProj : kerIncl ≫ kerProj = 𝟙 _ := by
  ext; simp [kerIncl, kerProj]

lemma sumSection_kerProj : sumSection ≫ kerProj = 0 := by
  ext; simp [sumSection, kerProj]

lemma kerProj_kerIncl_add : kerProj ≫ kerIncl + sumMap ≫ sumSection = 𝟙 _ := by
  ext <;> simp [kerIncl, kerProj, sumMap, sumSection]

/-- `sumComplex ⟶ ℤ[0]`, the kernel coordinate in degree `0`. -/
noncomputable def toCore : sumComplex ⟶ intSingle :=
  mkHomFromDouble twoTermId_rel zero_ne_one (kerProj ≫ (singleObjXSelf _ _ _).inv) 0
    (by simp) (by simp)

/-- `sumComplex ⟶ (ℤ --𝟙--> ℤ)`, the sum map in degree `0`, the identity in degree `1`. -/
noncomputable def toCt : sumComplex ⟶ twoTermId intMod :=
  mkHomFromDouble twoTermId_rel zero_ne_one (sumMap ≫ (doubleXIso₀ _ _).inv)
    (doubleXIso₁ _ _ zero_ne_one).inv (by simp [double_d _ twoTermId_rel zero_ne_one])
    (fun k _ ↦ by rw [double_d_eq_zero₀ _ _ _ _ one_ne_zero, comp_zero])

/-- `ℤ[0] ⟶ sumComplex`, `n ↦ (n, -n)`. -/
noncomputable def fromCore : intSingle ⟶ sumComplex :=
  mkHomFromSingle (kerIncl ≫ (doubleXIso₀ _ _).inv) fun k hk ↦ by
    obtain rfl : k = 1 := by simp at hk; omega
    simp [double_d _ twoTermId_rel zero_ne_one, reassoc_of% kerIncl_sumMap]

/-- `(ℤ --𝟙--> ℤ) ⟶ sumComplex`, `n ↦ (n, 0)` in degree `0`, the identity in degree `1`. -/
noncomputable def fromCt : twoTermId intMod ⟶ sumComplex :=
  mkHomFromDouble twoTermId_rel zero_ne_one (sumSection ≫ (doubleXIso₀ _ _).inv)
    (doubleXIso₁ _ _ zero_ne_one).inv
    (by simp [double_d _ twoTermId_rel zero_ne_one, reassoc_of% sumSection_sumMap])
    (fun k _ ↦ by rw [double_d_eq_zero₀ _ _ _ _ one_ne_zero, comp_zero])

/-- `ℤ² --(x,y) ↦ x+y--> ℤ` splits as `ℤ[0] ⊞ (ℤ --𝟙--> ℤ)`. -/
noncomputable def sumComplexIso : sumComplex ≅ intSingle ⊞ twoTermId intMod where
  hom := biprod.lift toCore toCt
  inv := biprod.desc fromCore fromCt
  hom_inv_id := by
    rw [biprod.lift_desc]
    ext
    · have key : kerProj ≫ kerIncl ≫ (doubleXIso₀ sumMap twoTermId_rel).inv +
          sumMap ≫ sumSection ≫ (doubleXIso₀ sumMap twoTermId_rel).inv =
          (doubleXIso₀ sumMap twoTermId_rel).inv := by
        rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, kerProj_kerIncl_add,
          Category.id_comp]
      simp only [add_f_apply, comp_f, toCore, toCt, fromCore, fromCt, mkHomFromDouble_f₀,
        mkHomFromSingle_f, Category.assoc, Iso.inv_hom_id_assoc, id_f]
      rw [← Preadditive.comp_add, key, Iso.hom_inv_id]
    · simp [toCore, toCt, fromCt]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.lift_fst,
        biprod.lift_snd, Category.assoc, Category.comp_id, biprod.inl_fst, biprod.inl_snd,
        biprod.inr_fst, biprod.inr_snd]
    · exact from_single_hom_ext (by
        simp [toCore, fromCore, mkHomFromSingle_f, reassoc_of% kerIncl_kerProj])
    · exact from_single_hom_ext (by
        simp [toCt, fromCore, mkHomFromSingle_f, reassoc_of% kerIncl_sumMap])
    · ext
      · simp [toCore, fromCt, reassoc_of% sumSection_kerProj]
      · simp [toCore, fromCt]
    · ext
      · simp [toCt, fromCt, reassoc_of% sumSection_sumMap]
      · simp [toCt, fromCt]

/-- Instance: the core decomposition of `ℤ² --(x,y) ↦ x+y--> ℤ`: core `ℤ` in degree `0`
(the kernel `ℤ·(1, -1)`), contractible part `ℤ --𝟙--> ℤ` (the section `n ↦ (n, 0)`).
Catalogue: qt-def-core-of-a-complex. -/
noncomputable def sumComplexCoreDecomposition : CoreDecomposition sumComplex where
  core := intSingle
  contractiblePart := twoTermId intMod
  iso := sumComplexIso
  isContractible_contractiblePart := isContractible_twoTermId intMod
  isZero_of_summand _ i p hip hN :=
    isZero_of_retract_of_d_eq_zero (fun _ _ ↦ single_obj_d _ _ _ _ _) i p hip hN

end CoreExample

end HomologicalComplex

namespace HomotopyCategory

section Bounded

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

/-- An object placed in degree `0` is an object of `K(S)`.
Catalogue: qt-con-homotopy-category-of-an-additive-category-sanity-1. -/
theorem bounded_single (X : C) : HomotopyCategory.bounded C
    ((quotient C _).obj ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj X)) :=
  ⟨0, 0, (CochainComplex.isStrictlyGE_iff _ _).2 fun _ hi ↦
      HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega),
    (CochainComplex.isStrictlyLE_iff _ _).2 fun _ hi ↦
      HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)⟩

/-- The complex `ℤ^n` in each degree `n ≥ 0` (and `0` for `n < 0`), zero differential. -/
noncomputable def intPowers : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X n := ModuleCat.of ℤ (Fin n.toNat → ℤ)
  d _ _ := 0

/-- The complex `intPowers` is zero in every negative degree: for `n < 0` the rank `n.toNat` is
`0` and `Fin 0 → ℤ` is the zero module. This is the vanishing in negative degrees described in
the docstring of `intPowers`, and what makes `intPowers` bounded below. -/
theorem isZero_intPowers_X_of_neg : ∀ n < 0, IsZero (intPowers.X n) := by
  intro n hn
  have h0 : n.toNat = 0 := Int.toNat_of_nonpos hn.le
  have : Subsingleton (Fin n.toNat → ℤ) := by
    rw [h0]
    infer_instance
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ (Fin n.toNat → ℤ))

/-- Non-instance: the bounded-below complex `ℤ^n` (`n ≥ 0`) is not an object of `K(S)`.
Catalogue: qt-con-homotopy-category-of-an-additive-category-sanity-2. -/
theorem not_bounded_intPowers : ¬ HomotopyCategory.bounded _ ((quotient _ _).obj intPowers) := by
  rintro ⟨a, b, _, hb⟩
  have hz := (CochainComplex.isStrictlyLE_iff _ _).1 hb (max b 0 + 1) (by omega)
  have h := congrArg (fun f : intPowers.X (max b 0 + 1) ⟶ intPowers.X (max b 0 + 1) ↦
    f.hom (fun _ ↦ (1 : ℤ)) ⟨0, by omega⟩) (hz.eq_of_src (𝟙 _) 0)
  change (1 : ℤ) = 0 at h
  exact one_ne_zero h

/-- The two-term identity complex is bounded. -/
lemma bounded_twoTermId (T : C) :
    HomotopyCategory.bounded C ((quotient C _).obj (HomologicalComplex.twoTermId T)) :=
  ⟨0, 1, (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi ↦
      HomologicalComplex.isZero_double_X (𝟙 T) HomologicalComplex.twoTermId_rel i
        (by omega) (by omega),
    (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi ↦
      HomologicalComplex.isZero_double_X (𝟙 T) HomologicalComplex.twoTermId_rel i
        (by omega) (by omega)⟩

/-- Contractible means zero in `K(S)`: the complex `T --𝟙--> T` is a zero object of `K(S)`.
Catalogue: qt-con-homotopy-category-of-an-additive-category-sanity-3. -/
theorem isZero_twoTermId (T : C) :
    IsZero (⟨_, bounded_twoTermId T⟩ : HomotopyCategory.Bounded C) :=
  IsZero.of_full_of_faithful_of_isZero (HomotopyCategory.bounded C).ι _
    ((IsZero.iff_id_eq_zero _).2 (by
      change 𝟙 ((quotient C (ComplexShape.up ℤ)).obj (HomologicalComplex.twoTermId T)) = 0
      rw [← (quotient C _).map_id, HomotopyCategory.eq_of_homotopy _ _
        (HomologicalComplex.twoTermIdHomotopy T), Functor.map_zero]))

end Bounded

end HomotopyCategory

namespace CochainComplex

section BoundedUp

/-- The complex of graded abelian groups with zero differential and `ℤ^{n i j}` in cohomological
degree `i`, internal degree `j`. -/
noncomputable def gradedFree (n : ℤ → ℤ → ℕ) :
    CochainComplex (GradedObject ℤ (ModuleCat.{0} ℤ)) ℤ where
  X i j := ModuleCat.of ℤ (Fin (n i j) → ℤ)
  d _ _ := 0

/-- A piece of rank `0` is zero. -/
lemma isZero_gradedFree (n : ℤ → ℤ → ℕ) (i j : ℤ) (h : n i j = 0) :
    IsZero ((gradedFree n).X i j) := by
  have : Subsingleton (Fin (n i j) → ℤ) := by rw [h]; infer_instance
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ (Fin (n i j) → ℤ))

/-- A piece of positive rank is nonzero. -/
lemma not_isZero_gradedFree (n : ℤ → ℤ → ℕ) (i j : ℤ) (h : 0 < n i j) :
    ¬ IsZero ((gradedFree n).X i j) := by
  intro hz
  have h1 := congrArg (fun f : (gradedFree n).X i j ⟶ (gradedFree n).X i j ↦
    f.hom (fun _ ↦ (1 : ℤ)) ⟨0, h⟩) (hz.eq_of_src (𝟙 _) 0)
  change (1 : ℤ) = 0 at h1
  exact one_ne_zero h1

/-- Rank `1` in the bidegrees `(i, -i)`, `i ≤ 0`. -/
def rankDiag (i j : ℤ) : ℕ := if i ≤ 0 ∧ i + j = 0 then 1 else 0

/-- Rank `1` in the bidegrees `(0, j)`, `j ≤ 0`. -/
def rankLeft (i j : ℤ) : ℕ := if i = 0 ∧ j ≤ 0 then 1 else 0

/-- Instance: `ℤ` in each bidegree `(i, -i)`, `i ≤ 0`, is in `C↑` although it is unbounded
below in the cohomological degree `i`.
Catalogue: qt-def-the-category-c-t-of-bounded-complexes-of-graded-modules-sanity-1. -/
theorem boundedUp_gradedFree_rankDiag :
    boundedUp (𝟭 (GradedObject ℤ (ModuleCat.{0} ℤ))) (gradedFree rankDiag) :=
  ⟨0, 0, fun i j h ↦ isZero_gradedFree rankDiag i j (by unfold rankDiag; rw [if_neg (by omega)])⟩

/-- Non-instance: `ℤ` in each bidegree `(0, j)`, `j ≤ 0`, is not in `C↑` (`i + j` is unbounded
below), although it is bounded in the homological degree.
Catalogue: qt-def-the-category-c-t-of-bounded-complexes-of-graded-modules-sanity-2. -/
theorem not_boundedUp_gradedFree_rankLeft :
    ¬ boundedUp (𝟭 (GradedObject ℤ (ModuleCat.{0} ℤ))) (gradedFree rankLeft) := by
  rintro ⟨a, b, h⟩
  exact not_isZero_gradedFree rankLeft 0 (min 0 (a - 1))
    (by unfold rankLeft; rw [if_pos (by omega)]; exact Nat.one_pos)
    (h 0 (min 0 (a - 1)) (Or.inr (by omega)))

/-- Rank `1` in the bidegrees `(i, -2i)` and `(i, -2i + 2)`, `i ≤ 0`: `T(2i)` in degree `i`. -/
def rankRes (i j : ℤ) : ℕ := if i ≤ 0 ∧ (2 * i + j = 0 ∨ 2 * i + j = 2) then 1 else 0

/-- The map `ℤ^m ⟶ ℤ^{m'}` keeping the first `min m m'` coordinates. -/
def truncMap (m m' : ℕ) : (Fin m → ℤ) →ₗ[ℤ] (Fin m' → ℤ) :=
  LinearMap.pi fun t ↦ if h : t.val < m then LinearMap.proj ⟨t.val, h⟩ else 0

lemma truncMap_apply {m m' : ℕ} (x : Fin m → ℤ) (t : Fin m') :
    truncMap m m' x t = if h : t.val < m then x ⟨t.val, h⟩ else 0 := by
  unfold truncMap
  rw [LinearMap.pi_apply]
  split <;> rfl

/-- The source's minimal projective resolution `⋯ → T(-2n) → ⋯ → T(-2) → T` of the trivial
module over `T = ℤ[y]/(y²)`, `deg y = 2`: `T(-2n)` (`ℤ` in internal degrees `2n`, `2n + 2`) in
cohomological degree `-n`, and `d` multiplication by `y`, the identity from the bottom piece of
`T(-2n-2)` to the top piece of `T(-2n)` (internal degree `2n + 2`). -/
noncomputable def resolution : CochainComplex (GradedObject ℤ (ModuleCat.{0} ℤ)) ℤ where
  X i j := ModuleCat.of ℤ (Fin (rankRes i j) → ℤ)
  d i j k := ModuleCat.ofHom (if j = i + 1 ∧ k = -(2 * i) then truncMap _ _ else 0)
  shape i j hij := by
    funext k
    simp only [ComplexShape.up_Rel] at hij
    rw [if_neg (by omega)]
    rfl
  d_comp_d' i j l hij hjl := by
    funext k
    simp only [ComplexShape.up_Rel] at hij hjl
    by_cases hk : k = -(2 * i)
    · change ModuleCat.ofHom _ ≫ ModuleCat.ofHom _ = 0
      rw [if_neg (show ¬ (l = j + 1 ∧ k = -(2 * j)) by omega)]
      ext; simp
    · change ModuleCat.ofHom _ ≫ ModuleCat.ofHom _ = 0
      rw [if_neg (show ¬ (j = i + 1 ∧ k = -(2 * i)) by omega)]
      ext; simp

/-- Instance with nonzero differential (the source's example): the minimal projective resolution
`⋯ → T(-2n) → ⋯ → T(-2) → T` of the trivial module over `ℤ[y]/(y²)` is in `C↑`, and each of its
differentials `T(-2n-2) ⟶ T(-2n)` is nonzero.
Catalogue: qt-def-the-category-c-t-of-bounded-complexes-of-graded-modules-sanity-3. -/
theorem boundedUp_resolution :
    boundedUp (𝟭 (GradedObject ℤ (ModuleCat.{0} ℤ))) resolution ∧
      ∀ n : ℤ, 0 ≤ n → resolution.d (-(n + 1)) (-n) ≠ 0 := by
  refine ⟨⟨0, 0, fun i j h ↦ isZero_gradedFree rankRes i j ?_⟩, fun n hn hd ↦ ?_⟩
  · unfold rankRes; rw [if_neg (by omega)]
  · have h0 : 0 < rankRes (-n) (2 * (n + 1)) := by
      unfold rankRes; rw [if_pos (by omega)]; exact Nat.one_pos
    have h1 : 0 < rankRes (-(n + 1)) (2 * (n + 1)) := by
      unfold rankRes; rw [if_pos (by omega)]; exact Nat.one_pos
    have h : ((resolution.d (-(n + 1)) (-n)) (2 * (n + 1))).hom (fun _ ↦ (1 : ℤ)) ⟨0, h0⟩ = 1 := by
      change (if -n = -(n + 1) + 1 ∧ 2 * (n + 1) = -(2 * -(n + 1)) then truncMap _ _ else 0)
        (fun _ ↦ (1 : ℤ)) (⟨0, h0⟩ : Fin _) = 1
      rw [if_pos ⟨by omega, by omega⟩, truncMap_apply, dif_pos h1]
    rw [hd] at h
    exact one_ne_zero (h.symm.trans rfl)

end BoundedUp

end CochainComplex

namespace GradedModule

/-- The grading is mirrored: if `M` is concentrated in degree `1` then `(M*)_1 = 0`.
Catalogue: qt-def-graded-dual-module-sanity-1. -/
theorem isZero_dualFunctor_obj_one (M : GradedObject ℤ (ModuleCat.{0} ℤ))
    (hM : ∀ k, k ≠ 1 → IsZero (M k)) : IsZero (((dualFunctor ℤ).obj (op M)) 1) := by
  have : Subsingleton (Dual ℤ (fun k ↦ (M k : Type)) 1) := ⟨fun φ ψ ↦ by
    funext p
    have : Subsingleton (M p.1) :=
      ModuleCat.subsingleton_of_isZero (hM p.1 (by have := p.2; omega))
    ext x
    rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ (Dual ℤ (fun k ↦ (M k : Type)) 1))

/-- Agreement: the dual map is Mathlib's transpose, `f*(φ) = φ ∘ f`.
Catalogue: qt-def-graded-dual-module-sanity-2. -/
theorem dualFunctor_map_apply {M N : GradedObject ℤ (ModuleCat.{0} ℤ)} (f : M ⟶ N) (j : ℤ)
    (φ : (((dualFunctor ℤ).obj (op N)) j : Type)) (p : {i : ℤ // i + j = 0}) (x : M p.1) :
    ((dualFunctor ℤ).map f.op j).hom φ p x = φ p ((f p.1).hom x) := rfl

/-- If `M` is `ℤ` concentrated in degree `0`, then `M*` is `ℤ` concentrated in degree `0`.
Catalogue: qt-def-graded-dual-module-sanity-3. -/
theorem dualFunctor_obj_concentrated_zero (M : GradedObject ℤ (ModuleCat.{0} ℤ))
    (e : M 0 ≅ ModuleCat.of ℤ ℤ) (hM : ∀ k, k ≠ 0 → IsZero (M k)) :
    Nonempty (((dualFunctor ℤ).obj (op M)) 0 ≅ ModuleCat.of ℤ ℤ) ∧
      ∀ j, j ≠ 0 → IsZero (((dualFunctor ℤ).obj (op M)) j) := by
  refine ⟨⟨LinearEquiv.toModuleIso ?_⟩, fun j hj ↦ ?_⟩
  · letI : Unique {i : ℤ // i + 0 = 0} :=
      ⟨⟨⟨0, rfl⟩⟩, fun p ↦ Subtype.ext (show p.1 = 0 by have := p.2; omega)⟩
    exact LinearEquiv.piUnique ℤ (fun p : {i : ℤ // i + 0 = 0} ↦ Module.Dual ℤ (M p.1)) ≪≫ₗ
      e.toLinearEquiv.symm.dualMap ≪≫ₗ LinearMap.ringLmapEquivSelf ℤ ℤ ℤ
  · have : Subsingleton (Dual ℤ (fun k ↦ (M k : Type)) j) := ⟨fun φ ψ ↦ by
      funext p
      have : Subsingleton (M p.1) :=
        ModuleCat.subsingleton_of_isZero (hM p.1 (by have := p.2; omega))
      ext x
      rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    exact ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ (Dual ℤ (fun k ↦ (M k : Type)) j))

end GradedModule

namespace CochainComplex

/-- Agreement with the source's formula: `(d*)^i` sends `φ` to `φ ∘ d^{-i-1}`, with no sign.
Catalogue: qt-def-dual-cochain-complex-sanity-1. -/
theorem gradedDual_d_apply (K : CochainComplex (GradedObject ℤ (ModuleCat.{0} ℤ)) ℤ)
    (i j : ℤ) (φ : ((K.gradedDual.X i) j : Type)) (p : {k : ℤ // k + j = 0})
    (x : K.X (-(i + 1)) p.1) :
    ((K.gradedDual.d i (i + 1)) j).hom φ p x = φ p ((K.d (-(i + 1)) (-i) p.1).hom x) := rfl

/-- Degenerate: the dual of a complex concentrated in degree `1` vanishes outside degree `-1`.
Catalogue: qt-def-dual-cochain-complex-sanity-2. -/
theorem isZero_gradedDual_X (K : CochainComplex (GradedObject ℤ (ModuleCat.{0} ℤ)) ℤ)
    (hK : ∀ i, i ≠ 1 → ∀ k, IsZero (K.X i k)) (i : ℤ) (hi : i ≠ -1) (j : ℤ) :
    IsZero (K.gradedDual.X i j) := by
  have : Subsingleton (GradedModule.Dual ℤ (fun k ↦ (K.X (-i) k : Type)) j) := ⟨fun φ ψ ↦ by
    funext p
    have : Subsingleton (K.X (-i) p.1) :=
      ModuleCat.subsingleton_of_isZero (hK (-i) (by omega) p.1)
    ext x
    rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
  exact ModuleCat.isZero_of_subsingleton
    (ModuleCat.of ℤ (GradedModule.Dual ℤ (fun k ↦ (K.X (-i) k : Type)) j))

end CochainComplex

namespace CategoryTheory.Triangulated.SpectralObject

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (X : SpectralObject C ℤ)

/-- Agreement: `d_n` is the boundary map `δ` shifted by `-n`, with no sign.
Catalogue: qt-con-chain-complex-in-the-homotopy-category-associated-to-a-z-com-sanity-1. -/
theorem complexD_eq (n : ℤ) : X.complexD n =
    (X.δ (homOfLE (show n - 1 - 1 ≤ n - 1 by omega)) (homOfLE (show n - 1 ≤ n by omega)))⟦-n⟧' ≫
      (shiftFunctorAdd' C 1 (-n) (-(n - 1)) (by omega)).inv.app _ := rfl

/-- Two consecutive boundary maps compose to zero: `δ(b,c,d) ≫ δ(a,b,c)[1] = 0`. -/
lemma δ_comp_δ_shift {a b c d : ℤ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    X.δ (homOfLE hbc) (homOfLE hcd) ≫ (X.δ (homOfLE hab) (homOfLE hbc))⟦(1 : ℤ)⟧' = 0 := by
  let φ : ComposableArrows.mk₂ (homOfLE (hab.trans hbc)) (homOfLE hcd) ⟶
      ComposableArrows.mk₂ (homOfLE hbc) (homOfLE hcd) :=
    ComposableArrows.homMk₂ (homOfLE hab) (𝟙 _) (𝟙 _) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _)
  have h₁ : (ComposableArrows.functorArrows ℤ 1 2 2).map φ = 𝟙 _ := Subsingleton.elim _ _
  have e : (ComposableArrows.functorArrows ℤ 0 1 2).map φ =
      ComposableArrows.twoδ₁Toδ₀ (homOfLE hab) (homOfLE hbc) _ rfl := Subsingleton.elim _ _
  have h₂ : X.ω₁.map ((ComposableArrows.functorArrows ℤ 0 1 2).map φ) ≫
      X.δ (homOfLE hab) (homOfLE hbc) = 0 := by
    rw [e]
    exact Pretriangulated.comp_distTriang_mor_zero₂₃ _ (X.triangle_distinguished _ _)
  have hF : (ComposableArrows.functorArrows ℤ 1 2 2 ⋙ X.ω₁).map φ = 𝟙 _ := by
    rw [Functor.comp_map, h₁]
    exact X.ω₁.map_id _
  have key : X.δ'.app (ComposableArrows.mk₂ (homOfLE hbc) (homOfLE hcd)) =
      X.δ'.app _ ≫
        (ComposableArrows.functorArrows ℤ 0 1 2 ⋙ X.ω₁ ⋙ shiftFunctor C (1 : ℤ)).map φ := by
    have hnat := X.δ'.naturality φ
    rw [hF] at hnat
    exact (Category.id_comp _).symm.trans hnat
  have h₃ : (ComposableArrows.functorArrows ℤ 0 1 2 ⋙ X.ω₁ ⋙ shiftFunctor C (1 : ℤ)).map φ ≫
      (X.δ (homOfLE hab) (homOfLE hbc))⟦(1 : ℤ)⟧' = 0 :=
    ((shiftFunctor C (1 : ℤ)).map_comp _ _).symm.trans
      ((congrArg (shiftFunctor C (1 : ℤ)).map h₂).trans ((shiftFunctor C (1 : ℤ)).map_zero _ _))
  change X.δ'.app _ ≫ _ = 0
  rw [key]
  calc _ = X.δ'.app _ ≫ ((ComposableArrows.functorArrows ℤ 0 1 2 ⋙ X.ω₁ ⋙
        shiftFunctor C (1 : ℤ)).map φ ≫ (X.δ (homOfLE hab) (homOfLE hbc))⟦(1 : ℤ)⟧') :=
        Category.assoc _ _ _
    _ = 0 := by rw [h₃, comp_zero]

/-- Characterisation (the source's `d_{n-1} ∘ d_n ≃ 0`): the `C_n` form a chain complex.
Catalogue: qt-con-chain-complex-in-the-homotopy-category-associated-to-a-z-com-sanity-2. -/
theorem complexD_comp_complexD (n : ℤ) : X.complexD n ≫ X.complexD (n - 1) = 0 := by
  simp only [complexD, complexX, Category.assoc]
  rw [← NatTrans.naturality_assoc, Functor.comp_map, ← Functor.map_comp_assoc,
    X.δ_comp_δ_shift (show n - 1 - 1 - 1 ≤ n - 1 - 1 by omega) (show n - 1 - 1 ≤ n - 1 by omega)
      (show n - 1 ≤ n by omega), Functor.map_zero]
  exact zero_comp

/-- Naturality: a morphism `α : X ⟶ Y` of spectral objects (of `ℤ`-complexes) commutes with the
differentials, `α_n ≫ d_n = d_n ≫ α_{n-1}` on `C_n ⟶ C_{n-1}`.
Catalogue: qt-con-chain-complex-in-the-homotopy-category-associated-to-a-z-com-sanity-3. -/
theorem complexD_natural {Y : SpectralObject C ℤ} (α : X ⟶ Y) (n : ℤ) :
    (α.hom.app (ComposableArrows.mk₁ (homOfLE (show n - 1 ≤ n by omega))))⟦-n⟧' ≫
        Y.complexD n =
      X.complexD n ≫
        (α.hom.app (ComposableArrows.mk₁
          (homOfLE (show n - 1 - 1 ≤ n - 1 by omega))))⟦-(n - 1)⟧' := by
  have h := (shiftFunctorAdd' C 1 (-n) (-(n - 1)) (by omega)).inv.naturality
    (α.hom.app (ComposableArrows.mk₁ (homOfLE (show n - 1 - 1 ≤ n - 1 by omega))))
  simp only [complexD, complexX, Category.assoc]
  rw [← h, Functor.comp_map, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Hom.comm]

end CategoryTheory.Triangulated.SpectralObject

namespace HomologicalComplex

section Agreement

variable {V : Type u} [Category.{v} V] [Preadditive V] {α : Type*} {c : ComplexShape α}

/-- Agreement with the source (Bar-Natan, §4.1.1): `K ∼ L` means `K` and `L` are isomorphic in
the homotopy category, equivalently there are `F : K ⟶ L`, `G : L ⟶ K` with `F ≫ G ≃ 𝟙` and
`G ≫ F ≃ 𝟙`; both agree with Mathlib's `HomotopyEquiv`.
Catalogue: qt-def-chain-homotopy-equivalence. -/
theorem homotopyEquiv_agreement (K L : HomologicalComplex V c) :
    (Nonempty (HomotopyEquiv K L) ↔
      Nonempty ((HomotopyCategory.quotient V c).obj K ≅ (HomotopyCategory.quotient V c).obj L)) ∧
    (Nonempty (HomotopyEquiv K L) ↔
      ∃ (F : K ⟶ L) (G : L ⟶ K), Nonempty (Homotopy (F ≫ G) (𝟙 K)) ∧
        Nonempty (Homotopy (G ≫ F) (𝟙 L))) :=
  ⟨⟨fun ⟨e⟩ ↦ ⟨HomotopyCategory.isoOfHomotopyEquiv e⟩,
      fun ⟨i⟩ ↦ ⟨HomotopyCategory.homotopyEquivOfIso i⟩⟩,
    ⟨fun ⟨e⟩ ↦ ⟨e.hom, e.inv, ⟨e.homotopyHomInvId⟩, ⟨e.homotopyInvHomId⟩⟩,
      fun ⟨F, G, ⟨h₁⟩, ⟨h₂⟩⟩ ↦ ⟨⟨F, G, h₁, h₂⟩⟩⟩⟩

variable [HasZeroObject V]

/-- A complex is contractible iff its identity is null-homotopic. -/
lemma isContractible_iff_nonempty_homotopy (K : HomologicalComplex V c) :
    K.IsContractible ↔ Nonempty (Homotopy (𝟙 K) 0) := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨h⟩ ↦ ?_⟩
  · have h0 : e.hom ≫ e.inv = 0 := by
      rw [(Limits.isZero_zero _).eq_of_tgt e.hom 0, zero_comp]
    exact ⟨e.homotopyHomInvId.symm.trans (Homotopy.ofEq h0)⟩
  · exact ⟨{ hom := 0, inv := 0
             homotopyHomInvId := (Homotopy.ofEq zero_comp).trans h.symm
             homotopyInvHomId := Homotopy.ofEq ((Limits.isZero_zero _).eq_of_src _ _) }⟩

/-- Agreement with the source (Khovanov, §2.6.b): a complex is contractible iff it is isomorphic
to zero in the homotopy category.
Catalogue: qt-def-contractible-null-homotopic-complex. -/
theorem isContractible_agreement (K : HomologicalComplex V c) :
    K.IsContractible ↔ IsZero ((HomotopyCategory.quotient V c).obj K) := by
  rw [isContractible_iff_nonempty_homotopy, IsZero.iff_id_eq_zero,
    ← (HomotopyCategory.quotient V c).map_id, ← (HomotopyCategory.quotient V c).map_zero K K]
  exact ⟨fun ⟨h⟩ ↦ HomotopyCategory.eq_of_homotopy _ _ h,
    fun h ↦ ⟨HomotopyCategory.homotopyOfEq _ _ h⟩⟩

end Agreement

end HomologicalComplex

namespace CochainComplex

section ConeAgreement

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

/-- Agreement with the source (Khovanov, §2.6.b): `C(φ)^i = F^{i+1} ⊕ G^i` (the inclusions
`inl`, `inr` and projections `fst`, `snd` form a biproduct) and
`d(m, n) = (-d_F m, φ m + d_G n)`.
Catalogue: qt-con-mapping-cone. -/
theorem mappingCone_agreement {F G : CochainComplex C ℤ} (φ : F ⟶ G) (i j : ℤ)
    (hij : i + 1 = j) :
    (mappingCone.inl φ).v j i (by omega) ≫ (mappingCone.fst φ).1.v i j hij = 𝟙 _ ∧
    (mappingCone.inr φ).f i ≫ (mappingCone.snd φ).v i i (add_zero i) = 𝟙 _ ∧
    (mappingCone.inl φ).v j i (by omega) ≫ (mappingCone.snd φ).v i i (add_zero i) = 0 ∧
    (mappingCone.inr φ).f i ≫ (mappingCone.fst φ).1.v i j hij = 0 ∧
    (mappingCone.fst φ).1.v i j hij ≫ (mappingCone.inl φ).v j i (by omega) +
      (mappingCone.snd φ).v i i (add_zero i) ≫ (mappingCone.inr φ).f i = 𝟙 _ ∧
    (mappingCone φ).d i j ≫ (mappingCone.fst φ).1.v j (j + 1) rfl =
      -(mappingCone.fst φ).1.v i j hij ≫ F.d j (j + 1) ∧
    (mappingCone φ).d i j ≫ (mappingCone.snd φ).v j j (add_zero j) =
      (mappingCone.fst φ).1.v i j hij ≫ φ.f j +
        (mappingCone.snd φ).v i i (add_zero i) ≫ G.d i j :=
  ⟨mappingCone.inl_v_fst_v φ j i hij, mappingCone.inr_f_snd_v φ i,
    mappingCone.inl_v_snd_v φ j i (by omega), mappingCone.inr_f_fst_v φ i j hij,
    mappingCone.id_X φ i j hij, mappingCone.d_fst_v φ i j (j + 1) hij rfl,
    mappingCone.d_snd_v φ i j hij⟩

end ConeAgreement

end CochainComplex

namespace HomologicalComplex₂

section TotalAgreement

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Agreement with the source (Bar-Natan–Khovanov, §1.1): the flattening `(Tot K)^n` is the direct
sum of the pieces `K^{p,q}`, `p + q = n` (maps out of it are exactly families of maps out of the
summands), with differential `d_h + (-1)^p d_v` on the summand `K^{p,q}`.
Catalogue: qt-def-totalization-of-a-double-complex. -/
theorem total_agreement (K : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [K.HasTotal (ComplexShape.up ℤ)] (n : ℤ) :
    (∀ {A : C} (f g : (K.total (ComplexShape.up ℤ)).X n ⟶ A),
      (∀ (p q : ℤ) (h : p + q = n), K.ιTotal (ComplexShape.up ℤ) p q n h ≫ f =
        K.ιTotal (ComplexShape.up ℤ) p q n h ≫ g) → f = g) ∧
    (∀ {A : C} (f : ∀ (p q : ℤ), p + q = n → ((K.X p).X q ⟶ A)),
      ∃ g : (K.total (ComplexShape.up ℤ)).X n ⟶ A,
        ∀ (p q : ℤ) (h : p + q = n), K.ιTotal (ComplexShape.up ℤ) p q n h ≫ g = f p q h) ∧
    (∀ (p q : ℤ) (h : p + q = n),
      K.ιTotal (ComplexShape.up ℤ) p q n h ≫ (K.total (ComplexShape.up ℤ)).d n (n + 1) =
        (K.d p (p + 1)).f q ≫ K.ιTotal (ComplexShape.up ℤ) (p + 1) q (n + 1) (by
          change p + 1 + q = n + 1; omega) +
        p.negOnePow • ((K.X p).d q (q + 1) ≫
          K.ιTotal (ComplexShape.up ℤ) p (q + 1) (n + 1)
            (by change p + (q + 1) = n + 1; omega))) := by
  refine ⟨fun f g h ↦ by ext p q hpq; exact h p q hpq,
    fun f ↦ ⟨K.totalDesc f, fun p q h ↦ by rw [ι_totalDesc]⟩, fun p q h ↦ ?_⟩
  rw [total_d, Preadditive.comp_add, ι_D₁, ι_D₂,
    K.d₁_eq (ComplexShape.up ℤ) (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl) q (n + 1)
      (by change p + 1 + q = n + 1; omega),
    K.d₂_eq (ComplexShape.up ℤ) p (show (ComplexShape.up ℤ).Rel q (q + 1) from rfl) (n + 1)
      (by change p + (q + 1) = n + 1; omega),
    show ComplexShape.ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = 1
      from rfl, one_smul]
  rfl

end TotalAgreement

end HomologicalComplex₂

namespace HomotopyCategory

section BoundedCharacterisation

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

/-- Characterisation: a bounded complex is contractible iff it is a zero object
of `K(S)`. This is what passing to chain maps modulo null-homotopic maps buys: in `Kom^b(S)`
(bounded complexes with all chain maps) `T --𝟙--> T`, `T ≠ 0`, is contractible but not zero.
Catalogue: qt-con-homotopy-category-of-an-additive-category. -/
theorem isZero_bounded_iff_isContractible (K : CochainComplex C ℤ)
    (hb : HomotopyCategory.bounded C ((quotient C _).obj K)) :
    IsZero (⟨_, hb⟩ : HomotopyCategory.Bounded C) ↔ K.IsContractible := by
  rw [HomologicalComplex.isContractible_agreement]
  exact ⟨fun h ↦ (HomotopyCategory.bounded C).ι.map_isZero h,
    fun h ↦ IsZero.of_full_of_faithful_of_isZero (HomotopyCategory.bounded C).ι _ h⟩

end BoundedCharacterisation

end HomotopyCategory
