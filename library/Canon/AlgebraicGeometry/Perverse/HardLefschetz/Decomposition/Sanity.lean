import Canon.AlgebraicGeometry.Perverse.HardLefschetz.Decomposition
import Canon.AlgebraicGeometry.Perverse.Constructible
import Canon.AlgebraicGeometry.Perverse.Perversity.Sanity
import Canon.CategoryTheory.Triangulated.Filtered
import Canon.Lemmas.ComplementaryLemmas.Perverse.TwoPoint
import Canon.Models.AffineLineSquaring
import Canon.RT.Witnesses.AlgebraicGeometry.Variety.Smooth
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Pi.Monoidal
import Mathlib.CategoryTheory.Triangulated.TStructure.Heart

namespace HardLefschetzDecompositionSanity

universe w v u

open CategoryTheory Limits Opposite MonoidalCategory ZeroObject Triangulated

local notation "ℤ∞" => WithBot (WithTop ℤ)

section StandardTStructure

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The heart of the standard t-structure is `C`, placed in degree `0`. -/
theorem standard_heart_iff (X : DerivedCategory C) :
    (DerivedCategory.TStructure.t : TStructure (DerivedCategory C)).heart X ↔
      ∃ A : C, Nonempty (X ≅ (DerivedCategory.singleFunctor C 0).obj A) := by
  rw [TStructure.mem_heart_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE X 0
  · rintro ⟨A, ⟨e⟩⟩
    exact ⟨DerivedCategory.TStructure.t.isLE_of_iso e.symm 0,
      DerivedCategory.TStructure.t.isGE_of_iso e.symm 0⟩

/-- `K ∈ D^{≤0}` iff `H^j K = 0` for `j > 0`. -/
theorem standard_isLE_zero_iff (X : DerivedCategory C) :
    (DerivedCategory.TStructure.t : TStructure (DerivedCategory C)).IsLE X 0 ↔
      ∀ i : ℤ, 0 < i → IsZero ((DerivedCategory.homologyFunctor C i).obj X) :=
  DerivedCategory.isLE_iff X 0

/-- `K ∈ D^{≥0}` iff `H^j K = 0` for `j < 0`. -/
theorem standard_isGE_zero_iff (X : DerivedCategory C) :
    (DerivedCategory.TStructure.t : TStructure (DerivedCategory C)).IsGE X 0 ↔
      ∀ i : ℤ, i < 0 → IsZero ((DerivedCategory.homologyFunctor C i).obj X) :=
  DerivedCategory.isGE_iff X 0

/-- On `D_Y = D_con(X^an)` (`Scheme.constructibleComplexes`), the heart of the standard
t-structure is the constructible sheaves placed in degree `0` (take `F := H⁰ K`). -/
theorem constructible_standard_heart_iff {X : AlgebraicGeometry.Scheme.{0}}
    (s : X ⟶ AlgebraicGeometry.Spec (.of ℂ)) {k : Type} [Field k]
    [HasDerivedCategory.{w}
      ((TopCat.of (AlgebraicGeometry.Scheme.ComplexPoints X s)).Sheaf (ModuleCat.{0} k))]
    (K : DerivedCategory
      ((TopCat.of (AlgebraicGeometry.Scheme.ComplexPoints X s)).Sheaf (ModuleCat.{0} k)))
    (hK : AlgebraicGeometry.Scheme.constructibleComplexes s k K) :
    (DerivedCategory.TStructure.t).heart K ↔
      ∃ F, AlgebraicGeometry.Scheme.IsConstructibleSheaf s F ∧
        Nonempty (K ≅ (DerivedCategory.singleFunctor _ 0).obj F) := by
  rw [standard_heart_iff]
  refine ⟨fun ⟨A, ⟨e⟩⟩ ↦ ⟨(DerivedCategory.homologyFunctor _ 0).obj K, hK 0, ⟨e ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      (((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app A).symm ≪≫
        (DerivedCategory.homologyFunctor _ 0).mapIso e.symm)⟩⟩,
    fun ⟨F, _, e⟩ ↦ ⟨F, e⟩⟩

end StandardTStructure

section Soergel

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] [HasZeroObject C]
  [HasShift C ℤ] {IsPerverse : ObjectProperty C}

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

omit [HasZeroObject C] in
lemma pSplit_of_iso {S : Set ℤ} {X Y : C} (e : X ≅ Y) (h : IsPerverse.pSplit S Y) :
    IsPerverse.pSplit S X := by
  obtain ⟨D, hD⟩ := h
  exact ⟨{ D with iso := e ≪≫ D.iso }, hD⟩

omit [HasZeroObject C] in
lemma pSplit_shift {P : C} (hP : IsPerverse P) (hP' : Indecomposable P) {k : ℤ} {S : Set ℤ}
    (hk : k ∈ S) : IsPerverse.pSplit S (P⟦k⟧) :=
  ⟨⟨Unit, fun _ ↦ P, fun _ ↦ k, fun _ ↦ hP', fun _ ↦ hP,
    (biproductUniqueIso (fun _ : Unit ↦ P⟦k⟧)).symm⟩, fun _ ↦ hk⟩

omit [HasZeroObject C] in
lemma pSplit_of_isZero {S : Set ℤ} {X : C} (hX : IsZero X) : IsPerverse.pSplit S X :=
  ⟨⟨Empty, Empty.elim, Empty.elim, fun a ↦ a.elim, fun a ↦ a.elim,
    hX.iso ((IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun a ↦ a.elim))⟩,
    fun a ↦ a.elim⟩

lemma single_terms {P : C} (hP : IsPerverse P) (hP' : Indecomposable P) (n k : ℤ)
    (S : ℤ → Set ℤ) (hk : k ∈ S n) (i : ℤ) : IsPerverse.pSplit (S i)
      (((HomologicalComplex.single C (ComplexShape.up ℤ) n).obj (P⟦k⟧)).X i) := by
  by_cases hi : i = n
  · subst hi
    exact pSplit_of_iso (HomologicalComplex.singleObjXSelf _ _ _) (pSplit_shift hP hP' hk)
  · exact pSplit_of_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi)

/-- `P(1)` in degree `0` lies in `ᵖK^b_{≤0}` (its summand has shift `1 ≥ 0`). -/
theorem perverseLE_shift_one {P : C} (hP : IsPerverse P) (hP' : Indecomposable P) :
    HomotopyCategory.perverseLE IsPerverse ((HomotopyCategory.quotient C _).obj
      ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj (P⟦(1 : ℤ)⟧))) :=
  ⟨_, ⟨0, 0, inferInstance, inferInstance⟩, single_terms hP hP' 0 1 Set.Ici (by simp),
    ⟨Iso.refl _⟩⟩

/-- `P(-1)` in degree `-1` lies in `ᵖK^b_{≤0}` (shift `-1 ≥ -1`: the bound moves with the
degree). -/
theorem perverseLE_shift_neg_one_deg_neg_one {P : C} (hP : IsPerverse P)
    (hP' : Indecomposable P) :
    HomotopyCategory.perverseLE IsPerverse ((HomotopyCategory.quotient C _).obj
      ((HomologicalComplex.single C (ComplexShape.up ℤ) (-1)).obj (P⟦(-1 : ℤ)⟧))) :=
  ⟨_, ⟨-1, -1, inferInstance, inferInstance⟩,
    single_terms hP hP' (-1) (-1) Set.Ici (by simp), ⟨Iso.refl _⟩⟩

/-- `P(1)` in degree `1` lies in `ᵖK^b_{≥0}` (shift `1 ≤ 1`). -/
theorem perverseGE_shift_one_deg_one {P : C} (hP : IsPerverse P) (hP' : Indecomposable P) :
    HomotopyCategory.perverseGE IsPerverse ((HomotopyCategory.quotient C _).obj
      ((HomologicalComplex.single C (ComplexShape.up ℤ) 1).obj (P⟦(1 : ℤ)⟧))) :=
  ⟨_, ⟨1, 1, inferInstance, inferInstance⟩, single_terms hP hP' 1 1 Set.Iic (by simp),
    ⟨Iso.refl _⟩⟩

omit [HasZeroObject C] in
/-- With no admissible shift (`S = ∅`), only zero objects are p-split. -/
theorem pSplit_empty_iff (X : C) : IsPerverse.pSplit ∅ X ↔ IsZero X := by
  refine ⟨fun ⟨D, hD⟩ ↦ ?_, pSplit_of_isZero⟩
  refine IsZero.of_iso ?_ D.iso
  rw [IsZero.iff_id_eq_zero]
  exact biproduct.hom_ext _ _ fun a ↦ (hD a).elim

omit [HasZeroObject C] in
/-- With no perverse objects (`IsPerverse = ⊥`), `ᵖK^b_{≤0}` contains only zero objects. -/
theorem isZero_of_perverseLE_bot {X : HomotopyCategory C (ComplexShape.up ℤ)}
    (h : HomotopyCategory.perverseLE (⊥ : ObjectProperty C) X) : IsZero X := by
  obtain ⟨K, -, hK, ⟨e⟩⟩ := h
  have hK0 : IsZero K := by
    rw [IsZero.iff_id_eq_zero]
    ext i
    obtain ⟨D, -⟩ := hK i
    refine (IsZero.of_iso ?_ D.iso).eq_of_src _ _
    rw [IsZero.iff_id_eq_zero]
    exact biproduct.hom_ext _ _ fun a ↦ (D.perverse a).elim
  exact IsZero.of_iso (Functor.map_isZero _ hK0) e

end Soergel

section Perversity

variable {X : TopCat.{u}} {𝒮 : X.Stratification} {R : Type u} [Ring R]
  [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]
  [∀ S, HasDerivedCategory.{w} ((TopCat.of (𝒮.stratum S)).Sheaf (ModuleCat.{u} R))]
  {F : 𝒮.StrataFunctors R} (T : TStructure.PerversityFamily F)

/-- `K ∈ ᵖD^{≤n}` iff, for every stratum `S`, the sheaf `HⁱK` vanishes on `S` for `i > p(S) + n`. -/
theorem perverse_le_iff (p : 𝒮.ι → ℤ) (n : ℤ) (K : DerivedCategory (X.Sheaf (ModuleCat.{u} R))) :
    (T.t p).le n K ↔ ∀ S, ∀ i > p S + n,
      IsZero (((DerivedCategory.homologyFunctor _ i).obj K).restrictSubset (𝒮.stratum S)) := by
  have e (S : 𝒮.ι) (i j : ℤ) (h : n + i = j) :
      (DerivedCategory.homologyFunctor _ i).obj ((F.iUpperStar S).obj (K⟦n⟧)) ≅
        ((DerivedCategory.homologyFunctor _ j).obj K).restrictSubset (𝒮.stratum S) :=
    F.homologyIso S i (K⟦n⟧) ≪≫ (TopCat.Sheaf.pullback _ _).mapIso
      (((DerivedCategory.homologyFunctor _ 0).shiftIso n i j h).app K)
  rw [TStructure.le_iff_isLE, ← (T.t p).isLE_shift_iff K n n 0 (add_zero n),
    ← TStructure.le_iff_isLE, T.le_zero]
  refine forall_congr' fun S ↦ ((TStructure.le_iff_isLE _ _ _).trans
    (DerivedCategory.isLE_iff _ _)).trans ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · exact (h (i - n) (by omega)).of_iso (e S (i - n) i (by omega)).symm
  · exact (h (n + i) (by omega)).of_iso (e S i (n + i) rfl)

/-- BBD 2.1.7: `D_{p+n}^≤ = ᵖD^{≤n}`. -/
theorem perverseLE_add (p : 𝒮.ι → ℤ) (n : ℤ) : T.perverseLE (p + fun _ ↦ n) = (T.t p).le n := by
  ext K
  rw [TStructure.PerversityFamily.perverseLE, perverse_le_iff, perverse_le_iff]
  simp only [Pi.add_apply, add_zero]

/-- `p ≤ q` gives `ᵖD^{≤n} ⊆ ^qD^{≤n}`. -/
theorem perverse_le_mono {p q : 𝒮.ι → ℤ} (h : p ≤ q) (n : ℤ) : (T.t p).le n ≤ (T.t q).le n :=
  fun K hK ↦ (perverse_le_iff T q n K).2 fun S i hi ↦
    (perverse_le_iff T p n K).1 hK S i (lt_of_le_of_lt (Int.add_le_add_right (h S) n) hi)

/-- `K ∈ ᵖD^{≥n}` iff there is no map to `K` from `ᵖD^{≤m}` for `m = n - 1`, except zero. -/
theorem perverse_ge_iff (p : 𝒮.ι → ℤ) {m n : ℤ} (h : m + 1 = n)
    (K : DerivedCategory (X.Sheaf (ModuleCat.{u} R))) :
    (T.t p).ge n K ↔ ∀ L, (T.t p).le m L → ∀ f : L ⟶ K, f = 0 :=
  ((TStructure.ge_iff_isGE _ _ _).trans ((T.t p).isGE_iff_orthogonal m n h K)).trans
    ⟨fun H L hL f ↦ H L f ⟨hL⟩, fun H L f hL ↦ H L hL.1 f⟩

/-- `p ≤ q` gives `^qD^{≥n} ⊆ ᵖD^{≥n}`. -/
theorem perverse_ge_anti {p q : 𝒮.ι → ℤ} (h : p ≤ q) (n : ℤ) : (T.t q).ge n ≤ (T.t p).ge n :=
  fun K hK ↦ (perverse_ge_iff T p (sub_add_cancel n 1) K).2 fun L hL ↦
    (perverse_ge_iff T q (sub_add_cancel n 1) K).1 hK L (perverse_le_mono T h _ _ hL)

/-- BBD 2.1.7: `D_{p+n}^≥ = ᵖD^{≥n}`. -/
theorem perverseGE_add (p : 𝒮.ι → ℤ) (n : ℤ) : T.perverseGE (p + fun _ ↦ n) = (T.t p).ge n := by
  ext K
  rw [TStructure.PerversityFamily.perverseGE, perverse_ge_iff T _ (neg_add_cancel 1),
    perverse_ge_iff T p (sub_add_cancel n 1)]
  refine forall_congr' fun L ↦ imp_congr_left ?_
  rw [perverse_le_iff, perverse_le_iff]
  simp only [Pi.add_apply, add_assoc, sub_eq_add_neg]

/-- A constant perversity `a` gives the natural t-structure, shifted by `a`. -/
theorem perverse_le_const (a : ℤ) :
    (T.t fun _ ↦ a).le 0 = (DerivedCategory.TStructure.t.le a :
      ObjectProperty (DerivedCategory (X.Sheaf (ModuleCat.{u} R)))) := by
  ext K
  rw [T.le_zero, ComplementaryLemmas.perverseLE_const_iff]

/-- The perverse t-structures are determined by the strata functors. -/
theorem subsingleton_perversityFamily : Subsingleton (TStructure.PerversityFamily F) := by
  refine ⟨fun T T' ↦ ?_⟩
  have hle (p) : (T.t p).le = (T'.t p).le := funext fun n ↦ by
    ext K
    rw [perverse_le_iff, perverse_le_iff]
  have hge (p) : (T.t p).ge = (T'.t p).ge := funext fun n ↦ by
    ext K
    rw [perverse_ge_iff T p (sub_add_cancel n 1), perverse_ge_iff T' p (sub_add_cancel n 1), hle]
  have h : T.t = T'.t := funext fun p ↦ by
    have h₁ := hle p
    have h₂ := hge p
    revert h₁ h₂
    rcases T.t p with ⟨⟩
    rcases T'.t p with ⟨⟩
    rintro rfl rfl
    rfl
  cases T
  cases T'
  cases h
  rfl

end Perversity

section OneStratum

open TopCat.Stratification

/-- The shifted t-structure `D^{≤n} := t.le (a + n)`, `D^{≥n} := t.ge (a + n)`. -/
def shiftedTStructure {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (t : TStructure D) (a : ℤ) :
    TStructure D where
  le n := t.le (a + n)
  ge n := t.ge (a + n)
  le_shift n b n' h X hX := t.le_shift (a + n) b (a + n') (by omega) X hX
  ge_shift n b n' h X hX := t.ge_shift (a + n) b (a + n') (by omega) X hX
  zero' X Y f hX hY := by
    have : t.IsLE X (a + 0) := ⟨hX⟩
    have : t.IsGE Y (a + 1) := ⟨hY⟩
    exact t.zero f (a + 0) (a + 1)
  le_zero_le := t.le_monotone (by omega)
  ge_one_le := t.ge_antitone (by omega)
  exists_triangle_zero_one A := t.exists_triangle A (a + 0) (a + 1) (by omega)

variable (X : TopCat.{u}) (R : Type u) [Ring R] [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]
  [h : ∀ i, HasDerivedCategory.{w}
    ((TopCat.of ((oneStratum X).stratum i)).Sheaf (ModuleCat.{u} R))]

/-- The cohomology sheaves of `K` vanish iff those of the restriction to the stratum `X` do. -/
theorem isZero_homology_oneStratum_iff (S : (oneStratum X).ι) (n : ℤ)
    (K : DerivedCategory (X.Sheaf (ModuleCat.{u} R))) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj
      (((oneStratumStrataFunctors X R).iUpperStar S).obj K)) ↔
      IsZero ((DerivedCategory.homologyFunctor _ n).obj K) :=
  ((((oneStratumStrataFunctors X R).homologyIso S n K)).isZero_iff).trans
    ⟨fun h ↦ IsZero.of_full_of_faithful_of_isZero
      (TopCat.Sheaf.pullback (ModuleCat.{u} R) (univIso X).hom) _ h, fun h ↦ Functor.map_isZero _ h⟩

/-- One stratum: the perverse t-structures are the shifts of the natural one. -/
noncomputable def oneStratumPerversityFamily :
    TStructure.PerversityFamily (oneStratumStrataFunctors X R) where
  t p := shiftedTStructure DerivedCategory.TStructure.t (p PUnit.unit)
  le_zero p := by
    ext K
    change DerivedCategory.TStructure.t.le (p PUnit.unit + 0) K ↔ ∀ _, _
    rw [add_zero, TStructure.le_iff_isLE]
    refine (DerivedCategory.isLE_iff _ _).trans ⟨fun H S ↦ ?_, fun H n hn ↦ ?_⟩
    · exact ((DerivedCategory.isLE_iff _ _).2 fun n hn ↦
        (isZero_homology_oneStratum_iff X R S n K).2 (H n hn)).le
    · obtain ⟨S⟩ : Nonempty (oneStratum X).ι := ⟨PUnit.unit⟩
      exact (isZero_homology_oneStratum_iff X R S n K).1
        ((DerivedCategory.isLE_iff _ _).1 ⟨H S⟩ n hn)
  ge_zero p := by
    ext K
    change DerivedCategory.TStructure.t.ge (p PUnit.unit + 0) K ↔ _ ∧ ∀ _, _
    rw [add_zero]
    refine ⟨fun H ↦ ⟨⟨_, H⟩, fun S ↦ ?_⟩,
      fun H ↦ ((DerivedCategory.isGE_iff _ _).2 fun n hn ↦ ?_).ge⟩
    · exact ((DerivedCategory.isGE_iff _ _).2 fun n hn ↦
        (isZero_homology_oneStratum_iff X R S n K).2
          ((DerivedCategory.isGE_iff _ _).1 ⟨H⟩ n hn)).ge
    · obtain ⟨S⟩ : Nonempty (oneStratum X).ι := ⟨PUnit.unit⟩
      exact (isZero_homology_oneStratum_iff X R S n K).1
        ((DerivedCategory.isGE_iff _ _).1 ⟨H.2 S⟩ n hn)

end OneStratum

section TwoPoints

open ComplementaryLemmas

attribute [local instance] HasDerivedCategory.standard

/-- Two points: there is a perverse t-structure for every perversity of the two points. -/
theorem nonempty_twoPoint_perversityFamily :
    Nonempty (TStructure.PerversityFamily (twoPointFunctors ℤ)) := by
  choose t ht using exists_tStructure_twoPoint (twoPointFunctors ℤ)
  exact ⟨⟨t, fun p ↦ (ht p).1, fun p ↦ (ht p).2⟩⟩

/-- Two points: for a suitable complex at the point `S` (`ℤ` in degree `1`) only the perversity of
`S` counts, and it has to be at least `1`. -/
theorem twoPoint_exists_le_iff (T : TStructure.PerversityFamily (twoPointFunctors ℤ))
    (S : twoPointStratification.ι) : ∃ K, ∀ p, (T.t p).le 0 K ↔ 1 ≤ p S := by
  obtain ⟨K, hK⟩ := exists_perverseLE_iff (twoPointFunctors ℤ) (S := S)
    (Set.singleton_nonempty S) 1
  exact ⟨K, fun p ↦ by rw [T.le_zero]; exact hK p⟩

end TwoPoints

section External

/-- Pullback of families of types along a map of sets. -/
def famPullback {X Y : Type u} (f : X ⟶ Y) : (Y → Type u) ⥤ (X → Type u) :=
  Pi.comap (fun _ ↦ Type u) f

variable (X₁ X₂ : Type u) (K : X₁ → Type u) (L : X₂ → Type u)

/-- `(K ⊠ L)_{(x, y)} = K_x × L_y`. -/
theorem externalTensor_apply (x : X₁) (y : X₂) :
    ((MonoidalCategory.externalTensor (D := fun X : Type u ↦ X → Type u) famPullback
      (Types.binaryProductCone X₁ X₂)).obj K).obj L (x, y) = (K x × L y) := rfl

/-- `K ⊠ L = 0` when `L = 0`. -/
theorem externalTensor_empty (hL : ∀ y, IsEmpty (L y)) (q : X₁ × X₂) :
    IsEmpty (((MonoidalCategory.externalTensor (D := fun X : Type u ↦ X → Type u) famPullback
      (Types.binaryProductCone X₁ X₂)).obj K).obj L q) :=
  ⟨fun r ↦ (hL _).false r.2⟩

/-- `(K ⊠ 𝟙)_{(x, y)} ≃ K_x`. -/
theorem externalTensor_unit (x : X₁) (y : X₂) :
    Nonempty (((MonoidalCategory.externalTensor (D := fun X : Type u ↦ X → Type u) famPullback
      (Types.binaryProductCone X₁ X₂)).obj K).obj (𝟙_ (X₂ → Type u)) (x, y) ≃ K x) :=
  ⟨Equiv.prodPUnit _⟩

end External

section TrivialFiltration

variable {C : Type u} [Category.{v} C] [Abelian C] (K : CochainComplex C ℤ)

/-- `F¹ K = 0` for the trivial filtration. -/
theorem trivialFiltration_one_isZero :
    IsZero (((CochainComplex.trivialFiltration C).obj K).obj.obj
      (op (((1 : ℤ) : WithTop ℤ) : ℤ∞))) := by
  change IsZero ((ComposableArrows.mk₁ (0 : (0 : CochainComplex C ℤ) ⟶ K)).obj
    (if (((1 : ℤ) : WithTop ℤ) : ℤ∞) ≤ (((0 : ℤ) : WithTop ℤ) : ℤ∞) then (1 : Fin 2) else 0))
  rw [if_neg (show ¬ (((1 : ℤ) : WithTop ℤ) : ℤ∞) ≤ (((0 : ℤ) : WithTop ℤ) : ℤ∞) by decide)]
  exact isZero_zero _

/-- `Gr⁰ (K, Tr) ≅ K`. -/
theorem trivialFiltration_gr_zero :
    Nonempty ((CochainComplex.gr 0).obj ((CochainComplex.trivialFiltration C).obj K).obj ≅ K) := by
  let X := ((CochainComplex.trivialFiltration C).obj K).obj
  have H : (((0 : ℤ) : WithTop ℤ) : ℤ∞) ≤ (((0 + 1 : ℤ) : WithTop ℤ) : ℤ∞) :=
    WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (by omega))
  have hz : IsZero (X.obj (op (((0 + 1 : ℤ) : WithTop ℤ) : ℤ∞))) := by
    change IsZero ((ComposableArrows.mk₁ (0 : (0 : CochainComplex C ℤ) ⟶ K)).obj
      (if (((0 + 1 : ℤ) : WithTop ℤ) : ℤ∞) ≤ (((0 : ℤ) : WithTop ℤ) : ℤ∞) then (1 : Fin 2) else 0))
    rw [if_neg (show ¬ (((0 + 1 : ℤ) : WithTop ℤ) : ℤ∞) ≤ (((0 : ℤ) : WithTop ℤ) : ℤ∞) by decide)]
    exact isZero_zero _
  have h₁ : IsIso (cokernel.π (X.map (homOfLE H).op)) := cokernel.π_of_zero (hz.eq_of_src _ _)
  have e : (if (⊥ : ℤ∞) ≤ (((0 : ℤ) : WithTop ℤ) : ℤ∞) then (1 : Fin 2) else 0) ≤
      (if (((0 : ℤ) : WithTop ℤ) : ℤ∞) ≤ (((0 : ℤ) : WithTop ℤ) : ℤ∞) then (1 : Fin 2) else 0) :=
    le_of_eq ((if_pos (bot_le : (⊥ : ℤ∞) ≤ _)).trans (if_pos le_rfl).symm)
  have h₂ : IsIso (X.map (homOfLE (bot_le : ⊥ ≤ (((0 : ℤ) : WithTop ℤ) : ℤ∞))).op) :=
    (Functor.mapIso (ComposableArrows.mk₁ (0 : (0 : CochainComplex C ℤ) ⟶ K))
      ⟨_, homOfLE e, Subsingleton.elim _ _, Subsingleton.elim _ _⟩).isIso_hom
  have eK : X.obj (op ⊥) = K := by
    change (ComposableArrows.mk₁ (0 : (0 : CochainComplex C ℤ) ⟶ K)).obj
      (if (⊥ : ℤ∞) ≤ (((0 : ℤ) : WithTop ℤ) : ℤ∞) then (1 : Fin 2) else 0) = K
    rw [if_pos (bot_le : (⊥ : ℤ∞) ≤ (((0 : ℤ) : WithTop ℤ) : ℤ∞))]
    rfl
  exact ⟨(asIso (cokernel.π (X.map (homOfLE H).op))).symm ≪≫
    asIso (X.map (homOfLE (bot_le : ⊥ ≤ (((0 : ℤ) : WithTop ℤ) : ℤ∞))).op) ≪≫ eqToIso eK⟩

/-- `Gr¹ (K, Tr) = 0`. -/
theorem trivialFiltration_gr_one :
    IsZero ((CochainComplex.gr 1).obj ((CochainComplex.trivialFiltration C).obj K).obj) := by
  let X := ((CochainComplex.trivialFiltration C).obj K).obj
  have H : (((1 : ℤ) : WithTop ℤ) : ℤ∞) ≤ (((1 + 1 : ℤ) : WithTop ℤ) : ℤ∞) :=
    WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (by omega))
  have : Epi (X.map (homOfLE H).op) :=
    ⟨fun a b _ ↦ (trivialFiltration_one_isZero K).eq_of_src a b⟩
  exact isZero_cokernel_of_epi (X.map (homOfLE H).op)

variable (C) [HasDerivedCategory.{w} C]

/-- The descent `DA ⥤ DFA` of `Tr`: `Tr` followed by `DFA`'s localisation functor factors through
`Q : C(A) ⥤ DA`. -/
theorem trivialFiltration_derived_fac :
    Nonempty (DerivedCategory.Q ⋙ DerivedCategory.trivialFiltration C ≅
      CochainComplex.trivialFiltration C ⋙ (CochainComplex.Filtered.quasiIso C).Q) :=
  ⟨Localization.fac _ _ _⟩

/-- `Tr` is a section of the forgetful functor from the filtered derived category: the composite
`DerivedCategory.trivialFiltration C ⋙ FilteredDerivedCategory.forget C` is isomorphic to the
identity of `DerivedCategory C` (`F^{-∞}` of the trivial filtration is `K`; both sides are lifts
of `Q` along `Q`). -/
theorem forget_trivialFiltration :
    Nonempty (DerivedCategory.trivialFiltration C ⋙ FilteredDerivedCategory.forget C ≅
      𝟭 (DerivedCategory C)) := by
  let e₁ : CochainComplex.trivialFiltration C ⋙ (CochainComplex.IsFiniteFiltration C).ι ⋙
      (evaluation ℤ∞ᵒᵖ (CochainComplex C ℤ)).obj (op ⊥) ≅ 𝟭 _ :=
    NatIso.ofComponents (fun K ↦ Iso.refl K) (fun f ↦ by
      dsimp
      exact (Category.comp_id _).trans (Category.id_comp f).symm)
  let e : DerivedCategory.Q ⋙ DerivedCategory.trivialFiltration C ⋙
      FilteredDerivedCategory.forget C ≅ DerivedCategory.Q ⋙ 𝟭 (DerivedCategory C) :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Localization.fac _ _ _) _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (eqToIso (Localization.Construction.fac _ _)) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e₁ DerivedCategory.Q ≪≫ DerivedCategory.Q.leftUnitor ≪≫
      DerivedCategory.Q.rightUnitor.symm
  exact ⟨(Localization.whiskeringLeftFunctor' DerivedCategory.Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) (DerivedCategory C)).preimageIso e⟩

omit [Abelian C] [HasDerivedCategory C] in
/-- A localisation functor sends a zero object to a zero object. -/
lemma isZero_localization_obj {D E : Type*} [Category D] [Category E] (L : D ⥤ E)
    (W : MorphismProperty D) [L.IsLocalization W] {Z : D} (hZ : IsZero Z) :
    IsZero (L.obj Z) := by
  let α : L ⋙ 𝟭 E ⟶ L ⋙ (Functor.const E).obj (L.obj Z) :=
    { app := fun X ↦ L.map (hZ.from_ X), naturality := fun _ _ _ ↦ by
        simp [← L.map_comp, hZ.eq_of_tgt (_ ≫ hZ.from_ _) (hZ.from_ _)] }
  let β : L ⋙ (Functor.const E).obj (L.obj Z) ⟶ L ⋙ 𝟭 E :=
    { app := fun X ↦ L.map (hZ.to_ X), naturality := fun _ _ _ ↦ by
        simp [← L.map_comp, hZ.eq_of_src (hZ.to_ _ ≫ _) (hZ.to_ _)] }
  let α' := (Localization.whiskeringLeftFunctor' L W E).preimage α
  let β' := (Localization.whiskeringLeftFunctor' L W E).preimage β
  have hα : α'.app (L.obj Z) = 𝟙 _ := by
    refine (congr_app ((Localization.whiskeringLeftFunctor' L W E).map_preimage α) Z).trans ?_
    simp [α, hZ.eq_of_src (hZ.from_ Z) (𝟙 Z)]
  have hβ : β'.app (L.obj Z) = 𝟙 _ := by
    refine (congr_app ((Localization.whiskeringLeftFunctor' L W E).map_preimage β) Z).trans ?_
    simp [β, hZ.eq_of_src (hZ.to_ Z) (𝟙 Z)]
  refine ⟨fun Y ↦ ⟨⟨β'.app Y⟩, fun g ↦ ?_⟩, fun Y ↦ ⟨⟨α'.app Y⟩, fun g ↦ ?_⟩⟩
  · simpa [hβ] using (β'.naturality g).symm
  · simpa [hα] using α'.naturality g

/-- `Tr (0) = 0` in `DFA`: the trivial filtration of the zero complex is zero. -/
theorem trivialFiltration_obj_isZero :
    IsZero ((DerivedCategory.trivialFiltration C).obj 0) := by
  have hK : IsZero (DerivedCategory.Q.obj (0 : CochainComplex C ℤ)) :=
    Functor.map_isZero _ (isZero_zero _)
  have hT : IsZero ((CochainComplex.trivialFiltration C).obj (0 : CochainComplex C ℤ)) := by
    have h : ∀ a : Fin 2,
        IsZero ((ComposableArrows.mk₁ (0 : (0 : CochainComplex C ℤ) ⟶ 0)).obj a) := by
      intro a
      fin_cases a <;> exact isZero_zero _
    exact IsZero.of_full_of_faithful_of_isZero (CochainComplex.IsFiniteFiltration C).ι _
      (Functor.isZero _ fun _ ↦ h _)
  refine IsZero.of_iso ?_ ((DerivedCategory.trivialFiltration C).mapIso hK.isoZero.symm ≪≫
    (Localization.fac _ _ _).app 0)
  exact isZero_localization_obj (CochainComplex.Filtered.quasiIso C).Q
    (CochainComplex.Filtered.quasiIso C) hT

end TrivialFiltration

section Resolution

open AlgebraicGeometry

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {π : Y ⟶ X}

/-- Degenerate case: a proper `π` out of a smooth variety `g : Y ⟶ Spec k` is resolved by
`(π, Y, id)`; the boundary `Y ∖ Y` is empty, so normal crossings hold vacuously. -/
theorem resolution_of_isProper [IsProper π] {g : Y ⟶ Spec (.of k)} (hg : IsSmoothVariety g) :
    Nonempty (Scheme.Hom.Resolution k π) :=
  ⟨{ space := Y, ι := 𝟙 Y, structureMorphism := g, proj := π, fac := Category.id_comp π,
     isRegularExtension := ⟨inferInstance, hg, fun p _ hp ↦ absurd ⟨p, rfl⟩ hp⟩,
     isProper := inferInstance }⟩

/-- The space `Y⁺` of a resolution is a smooth variety over `k`. -/
theorem isSmoothVariety_space (r : Scheme.Hom.Resolution k π) :
    IsSmoothVariety r.structureMorphism :=
  r.isRegularExtension.isSmoothVariety

/-- `Y` is of finite type over `k` through `Y ⟶ Y⁺ ⟶ Spec k`: an open immersion into a variety. -/
theorem locallyOfFiniteType_ι_comp (r : Scheme.Hom.Resolution k π) :
    LocallyOfFiniteType (r.ι ≫ r.structureMorphism) := by
  have := r.isRegularExtension.isOpenImmersion
  have := r.isRegularExtension.isSmoothVariety.locallyOfFiniteType
  infer_instance

/-- If the regular extension of a resolution is an isomorphism, `π` is proper. -/
theorem isProper_of_isIso (r : Scheme.Hom.Resolution k π) [IsIso r.ι] : IsProper π := by
  rw [← r.fac]
  exact (MorphismProperty.cancel_left_of_respectsIso @IsProper r.ι r.proj).2 r.isProper

/-- The regular extension of a resolution is a monomorphism. -/
theorem mono_ι (r : Scheme.Hom.Resolution k π) : Mono r.ι := by
  have := r.isRegularExtension.isOpenImmersion
  infer_instance

open SmoothSanity in
/-- The inclusion `𝔾ₘ ⊆ 𝔸¹_ℂ` is resolved by `(id, 𝔸¹_ℂ, 𝔾ₘ ⊆ 𝔸¹_ℂ)`, boundary `{0}`. -/
noncomputable def gmA1Resolution : Scheme.Hom.Resolution ℂ (puncturedLine ℂ) where
  space := Spec (.of (Polynomial ℂ))
  ι := puncturedLine ℂ
  structureMorphism := affineLine ℂ
  proj := 𝟙 _
  fac := Category.comp_id _
  isRegularExtension := RT.Witnesses.AlgebraicGeometry.Variety.Smooth.gmA1
  isProper := inferInstance

section ResolutionSquare

open CategoryTheory AlgebraicGeometry SmoothSanity Canon.Models.AffineLineSquaring

/-- A resolution, in Bernstein's sense, of the map `𝔾ₘ → 𝔸¹_ℂ`, `t ↦ t²` (the source gives no
example; only the definition is taken from it): the regular extension `i : 𝔾ₘ ⊆ 𝔸¹_ℂ`
(boundary the divisor `{0}`) followed by the squaring map `π⁺ : 𝔸¹_ℂ → 𝔸¹_ℂ`, `x ↦ x²`, which
is finite, hence proper, and not an isomorphism; the map `t ↦ t²` itself is not proper.
Source of the definition, not of the example: Bernstein, *Algebraic theory of D-modules*, §5,
unnumbered (printed p. 33, pdf p. 25), where a resolution is defined as the data recorded in
`Scheme.Hom.Resolution`: a regular extension followed by a proper map. -/
noncomputable def gmA1SquareResolution : Scheme.Hom.Resolution ℂ (squarePunctured ℂ) where
  space := Spec (.of (Polynomial ℂ))
  ι := puncturedLine ℂ
  structureMorphism := affineLine ℂ
  proj := squareMap ℂ
  fac := puncturedLine_comp_squareMap ℂ
  isRegularExtension := RT.Witnesses.AlgebraicGeometry.Variety.Smooth.gmA1
  isProper := isProper_squareMap ℂ

/-- By three `rfl` on the constructor and `expand_X`, the regular extension
of the term is the inclusion `𝔾ₘ ⊆ 𝔸¹_ℂ`, its proper map is the squaring map `𝔸¹_ℂ → 𝔸¹_ℂ` (on
rings `X ↦ X²`), over the affine line `𝔸¹_ℂ → Spec ℂ`. -/
theorem gmA1SquareResolution_ident :
    gmA1SquareResolution.ι = puncturedLine ℂ ∧ gmA1SquareResolution.proj = squareMap ℂ ∧
      gmA1SquareResolution.structureMorphism = affineLine ℂ ∧
      squareHom ℂ Polynomial.X = Polynomial.X ^ 2 :=
  ⟨rfl, rfl, rfl, squareHom_X ℂ⟩

/-- The map `t ↦ t²` on `𝔾ₘ` is not proper; the other three conjuncts restate the fields `fac`,
`isRegularExtension`, `isProper` of the term, and hold of every resolution of `π`. The source's
next statement (Step 1) needs D-modules and is not stated here. -/
theorem gmA1SquareResolution_proposition :
    ¬ IsProper (squarePunctured ℂ) ∧
      gmA1SquareResolution.ι ≫ gmA1SquareResolution.proj = squarePunctured ℂ ∧
      IsRegularExtension gmA1SquareResolution.ι gmA1SquareResolution.structureMorphism ∧
      IsProper gmA1SquareResolution.proj :=
  ⟨not_isProper_squarePunctured ℂ, gmA1SquareResolution.fac,
    gmA1SquareResolution.isRegularExtension, gmA1SquareResolution.isProper⟩

/-- Separation: neither map of the term is an isomorphism (unlike `resolution_of_isProper`, whose
regular extension is the identity, and `gmA1Resolution`, whose proper map is the identity). -/
theorem gmA1SquareResolution_not_isIso :
    ¬ IsIso gmA1SquareResolution.ι ∧ ¬ IsIso gmA1SquareResolution.proj :=
  ⟨not_isIso_puncturedLine ℂ, not_isIso_squareMap ℂ⟩

/-- Separation from the degenerate form `(π, Y, id)` of `resolution_of_isProper`: no resolution
of `t ↦ t²` on `𝔾ₘ` has an isomorphism as its regular extension. -/
theorem squarePunctured_resolution_not_isIso_ι (r : Scheme.Hom.Resolution ℂ (squarePunctured ℂ)) :
    ¬ IsIso r.ι := fun _ ↦ not_isProper_squarePunctured ℂ (isProper_of_isIso r)

/-- Separation from the degenerate form of `gmA1Resolution`: no resolution of `t ↦ t²` on `𝔾ₘ`
has an isomorphism as its proper map (the regular extension is a monomorphism; `t ↦ t²` is not,
since `t = 1` and `t = -1` have the same square). -/
theorem squarePunctured_resolution_not_isIso_proj
    (r : Scheme.Hom.Resolution ℂ (squarePunctured ℂ)) : ¬ IsIso r.proj := fun _ ↦ by
  have := mono_ι r
  have h : Mono (r.ι ≫ r.proj) := inferInstance
  rw [r.fac] at h
  exact not_mono_squarePunctured ℂ two_ne_zero h

/-- The proper map `π⁺` of the term is a morphism over `Spec ℂ`: the squaring map of `𝔸¹_ℂ`
followed by the structure morphism `𝔸¹_ℂ → Spec ℂ` is the structure morphism. -/
theorem gmA1SquareResolution_over :
    gmA1SquareResolution.proj ≫ affineLine ℂ = affineLine ℂ :=
  squareMap_comp_structure ℂ

/-- Bernstein's Proposition holds at a map that is not proper: `t ↦ t²` on `𝔾ₘ` is not proper and
has a resolution. -/
theorem squarePunctured_not_isProper_and_resolution :
    ¬ IsProper (squarePunctured ℂ) ∧ Nonempty (Scheme.Hom.Resolution ℂ (squarePunctured ℂ)) :=
  ⟨not_isProper_squarePunctured ℂ, ⟨gmA1SquareResolution⟩⟩

end ResolutionSquare

end Resolution

section BottSamelson

variable {G : Type u} [Group G] (B : Subgroup G)

/-- The Bott–Samelson variety of the empty word is the base point. -/
theorem bottSamelson_zero (P : Fin 0 → Subgroup G) :
    QuotientGroup.bottSamelson B P = {fun _ ↦ ((1 : G) : G ⧸ B)} := by
  ext x
  constructor
  · rintro ⟨h₀, -⟩
    funext i
    obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 (by simp))
    exact h₀
  · rintro rfl
    exact ⟨rfl, fun k ↦ k.elim0⟩

/-- For `(P₁, P₂) = (G, B)` the resolution is onto `G/B`. -/
theorem bottSamelsonResolution_surjective :
    Function.Surjective (QuotientGroup.bottSamelsonResolution B ![⊤, B]) := by
  intro y
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  refine ⟨⟨![((1 : G) : G ⧸ B), (g : G ⧸ B), (g : G ⧸ B)], rfl, fun k ↦ ?_⟩, rfl⟩
  fin_cases k
  · exact ⟨1, g, rfl, rfl, Subgroup.mem_top _⟩
  · exact ⟨g, g, rfl, rfl, by rw [inv_mul_cancel]; exact B.one_mem⟩

/-- If every `P_k = B`, the resolution is constant at the base point. -/
theorem bottSamelsonResolution_of_eq {n : ℕ} (P : Fin n → Subgroup G) (hP : ∀ k, P k = B)
    (x : QuotientGroup.bottSamelson B P) :
    QuotientGroup.bottSamelsonResolution B P x = ((1 : G) : G ⧸ B) := by
  obtain ⟨x, h₀, hx⟩ := x
  suffices ∀ m (hm : m ≤ n), x ⟨m, by omega⟩ = ((1 : G) : G ⧸ B) from this n le_rfl
  intro m hm
  induction m with
  | zero => simpa using h₀
  | succ m ih =>
    obtain ⟨g, h, hg, hh, hgh⟩ := hx ⟨m, by omega⟩
    have hg₁ : (g : G ⧸ B) = ((1 : G) : G ⧸ B) := hg.trans (ih (by omega))
    change x (Fin.succ ⟨m, by omega⟩) = _
    rw [← hh]
    rw [hP] at hgh
    rw [QuotientGroup.eq] at hg₁ ⊢
    have : h⁻¹ * 1 = (g⁻¹ * h)⁻¹ * (g⁻¹ * 1) := by simp [mul_assoc]
    rw [this]
    exact B.mul_mem (B.inv_mem hgh) hg₁

end BottSamelson

end HardLefschetzDecompositionSanity
