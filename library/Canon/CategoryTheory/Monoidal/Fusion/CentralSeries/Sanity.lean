import Canon.CategoryTheory.Monoidal.Fusion.CentralSeries
import Canon.CategoryTheory.Monoidal.Fusion.Grading.Widening.CheckAdjointInside
import Canon.CategoryTheory.Monoidal.Fusion.Grading.Widening.ExampleCommutatorVec
import Canon.CategoryTheory.Monoidal.Fusion.Grading.Widening.FurtherChecks
import Canon.Lemmas.CategoryTheory.RepSeries.CentralAction
import Canon.Lemmas.CategoryTheory.RepSeries.DihedralPlane
import Canon.Lemmas.CategoryTheory.RepSeries.FiniteLength
import Canon.Lemmas.CategoryTheory.RepSeries.QuarterTurn
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Tests for the upper central series and for commutators of tensor subcategories
-/

namespace CategoryTheory.CentralSeriesSanity

universe v u

open CategoryTheory MonoidalCategory Limits ObjectProperty

attribute [local instance] Abelian.hasFiniteBiproducts

section General

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [RightRigidCategory C]
  [LeftRigidCategory C]

/-! ### Tensor Serre subcategories -/

/-- A tensor Serre subcategory is the same as a class of objects with the library's earlier
predicate `IsTensorSerreClass`. -/
theorem isSerreTensorSubcategory_iff_isTensorSerreClass (P : ObjectProperty C) :
    P.IsSerreTensorSubcategory ↔ P.IsTensorSerreClass :=
  ⟨fun h =>
    { toIsSerreClass := h.1
      toIsMonoidal := h.2.1
      prop_rightDual := fun hX => (h.2.2 _ hX).1
      prop_leftDual := fun hX => (h.2.2 _ hX).2 },
    fun h => ⟨h.toIsSerreClass, h.toIsMonoidal, fun _ hX =>
      ⟨h.prop_rightDual hX, h.prop_leftDual hX⟩⟩⟩

/-- The whole category is a tensor Serre subcategory of itself. -/
theorem isSerreTensorSubcategory_top : (⊤ : ObjectProperty C).IsSerreTensorSubcategory :=
  ⟨inferInstance, { prop_unit := trivial, prop_tensor := fun _ _ _ _ => trivial },
    fun _ _ => ⟨trivial, trivial⟩⟩

/-- The zero objects do not form a tensor Serre subcategory unless the unit object is zero. -/
theorem not_isSerreTensorSubcategory_isZero (h : ¬ IsZero (𝟙_ C)) :
    ¬ ObjectProperty.IsSerreTensorSubcategory (IsZero (C := C)) := fun hP =>
  h hP.2.1.prop_unit

/-- In a short exact sequence `0 → X₁ → X₂ → X₃ → 0` the middle term lies in a tensor Serre
subcategory exactly when both outer terms do. -/
theorem prop_iff_of_shortExact {P : ObjectProperty C} (hP : P.IsSerreTensorSubcategory)
    {S : ShortComplex C} (hS : S.ShortExact) : P S.X₂ ↔ P S.X₁ ∧ P S.X₃ :=
  have := hP.1
  P.prop_iff_of_shortExact hS

/-- A tensor Serre subcategory contains the unit object. -/
theorem prop_unit {P : ObjectProperty C} (hP : P.IsSerreTensorSubcategory) : P (𝟙_ C) :=
  hP.2.1.prop_unit

/-- A tensor Serre subcategory contains `X ⊗ Y` for its objects `X` and `Y`. -/
theorem prop_tensor {P : ObjectProperty C} (hP : P.IsSerreTensorSubcategory) {X Y : C}
    (hX : P X) (hY : P Y) : P (X ⊗ Y) :=
  have := hP.2.1
  ObjectProperty.prop_tensor hX hY

/-- A tensor Serre subcategory contains `X ⊗ Xᘁ` for each of its objects `X`. -/
theorem prop_tensor_rightDual {P : ObjectProperty C} (hP : P.IsSerreTensorSubcategory) {X : C}
    (hX : P X) : P (X ⊗ Xᘁ) :=
  prop_tensor hP hX (hP.2.2 X hX).1

/-- A tensor Serre subcategory contains every object isomorphic to one of its objects. -/
theorem prop_of_iso {P : ObjectProperty C} (hP : P.IsSerreTensorSubcategory) {X Y : C}
    (e : X ≅ Y) (hX : P X) : P Y :=
  have := hP.1
  P.prop_of_iso e hX

/-- A tensor Serre subcategory contains the direct sums of copies of the unit object: the
trivial subcategory `Vec` lies in every tensor Serre subcategory. -/
theorem prop_of_iso_biproduct_unit {P : ObjectProperty C} (hP : P.IsSerreTensorSubcategory)
    {X : C} {m : ℕ} (e : X ≅ ⨁ fun _ : Fin m => 𝟙_ C) : P X :=
  have := hP.1
  P.prop_of_iso e.symm (GradingFurtherChecks.prop_biproduct_of_isSerreClass _ _ fun _ => prop_unit hP)

/-- A tensor Serre subcategory contains every extension of the unit object by itself, split
or not. -/
theorem prop_of_unit_selfExtension {P : ObjectProperty C} (hP : P.IsSerreTensorSubcategory)
    (S : ShortComplex C) (hS : S.ShortExact) (e₁ : S.X₁ ≅ 𝟙_ C) (e₃ : S.X₃ ≅ 𝟙_ C) : P S.X₂ :=
  (prop_iff_of_shortExact hP hS).2
    ⟨prop_of_iso hP e₁.symm (prop_unit hP), prop_of_iso hP e₃.symm (prop_unit hP)⟩

/-! ### The adjoint subcategory -/

/-- The adjoint subcategory `D_ad` is a tensor Serre subcategory, whatever the class `D`. -/
theorem isSerreTensorSubcategory_adjointClosure (D : ObjectProperty C) :
    D.adjointClosure.IsSerreTensorSubcategory := by
  refine ⟨?_, ?_, fun X hX => ⟨fun Q hQ h => (hQ.2.2 X (hX Q hQ h)).1,
    fun Q hQ h => (hQ.2.2 X (hX Q hQ h)).2⟩⟩
  · exact
      { exists_zero := by
          obtain ⟨Z, hZ, -⟩ := (⊤ : ObjectProperty C).exists_prop_of_containsZero
          exact ⟨Z, hZ, fun Q hQ _ => by have := hQ.1; exact Q.prop_of_isZero hZ⟩
        prop_of_mono := fun f _ hY Q hQ h => by
          have := hQ.1
          exact Q.prop_of_mono f (hY Q hQ h)
        prop_of_epi := fun f _ hX Q hQ h => by
          have := hQ.1
          exact Q.prop_of_epi f (hX Q hQ h)
        prop_X₂_of_shortExact := fun hT h₁ h₃ Q hQ h => by
          have := hQ.1
          exact Q.prop_X₂_of_shortExact hT (h₁ Q hQ h) (h₃ Q hQ h) }
  · exact
      { prop_unit := fun Q hQ _ => prop_unit hQ
        prop_tensor := fun _ _ h₁ h₂ Q hQ h => prop_tensor hQ (h₁ Q hQ h) (h₂ Q hQ h) }

/-- The adjoint subcategory of a tensor Serre subcategory `D` lies inside `D`. -/
theorem adjointClosure_le {D : ObjectProperty C} (hD : D.IsSerreTensorSubcategory) :
    D.adjointClosure ≤ D :=
  fun _ hY => hY D hD fun _ _ hX => prop_tensor_rightDual hD hX

/-- The adjoint subcategory of `D` contains `X ⊗ Xᘁ` for every simple object `X` of `D`. -/
theorem tensor_rightDual_mem_adjointClosure {D : ObjectProperty C} {X : C} (hX : Simple X)
    (hD : D X) : D.adjointClosure (X ⊗ Xᘁ) :=
  fun _ _ h => h X hX hD

/-- The adjoint subcategory of `D` is the least tensor Serre subcategory that contains
`X ⊗ Xᘁ` for every simple object `X` of `D`. -/
theorem adjointClosure_le_of {D Q : ObjectProperty C} (hQ : Q.IsSerreTensorSubcategory)
    (h : ∀ X : C, Simple X → D X → Q (X ⊗ Xᘁ)) : D.adjointClosure ≤ Q :=
  fun _ hY => hY Q hQ h

/-- A larger subcategory has a larger adjoint subcategory. -/
theorem adjointClosure_mono {D D' : ObjectProperty C} (h : D ≤ D') :
    D.adjointClosure ≤ D'.adjointClosure :=
  adjointClosure_le_of (isSerreTensorSubcategory_adjointClosure D') fun _ hX hD =>
    tensor_rightDual_mem_adjointClosure hX (h _ hD)

/-- The adjoint subcategory agrees with the library's earlier `ObjectProperty.adjoint`. -/
theorem adjointClosure_eq_adjoint (D : ObjectProperty C) : D.adjointClosure = D.adjoint := by
  refine le_antisymm ?_ ?_
  · exact adjointClosure_le_of
      ((isSerreTensorSubcategory_iff_isTensorSerreClass _).2
        (GradingSanity.adjoint_isTensorSerreClass D))
      fun _ hX hD => GradingSanity.adjoint_tensor_rightDual hX hD
  · exact GradingSanity.tensorSerreClosure_le
      ((isSerreTensorSubcategory_iff_isTensorSerreClass _).1
        (isSerreTensorSubcategory_adjointClosure D))
      fun _ ⟨X, hX, hD, hY⟩ => hY ▸ tensor_rightDual_mem_adjointClosure hX hD

/-! ### The upper central series -/

/-- The term `C⁽⁰⁾` of the upper central series is the whole category. -/
theorem adjointSeries_zero (X : C) : adjointSeries C 0 X :=
  trivial

/-- Every term of the upper central series is a tensor Serre subcategory. -/
theorem isSerreTensorSubcategory_adjointSeries :
    ∀ n : ℕ, (adjointSeries C n).IsSerreTensorSubcategory
  | 0 => isSerreTensorSubcategory_top
  | n + 1 => isSerreTensorSubcategory_adjointClosure (adjointSeries C n)

/-- Every term of the upper central series is a Serre class. -/
theorem isSerreClass_adjointSeries (n : ℕ) : (adjointSeries C n).IsSerreClass :=
  (isSerreTensorSubcategory_adjointSeries n).1

/-- Every term of the upper central series contains the unit object and is closed under
tensor products. -/
theorem isMonoidal_adjointSeries (n : ℕ) : (adjointSeries C n).IsMonoidal :=
  (isSerreTensorSubcategory_adjointSeries n).2.1

/-- Every term of the upper central series is closed under both duals. -/
theorem adjointSeries_rightDual_and_leftDual (n : ℕ) {X : C} (hX : adjointSeries C n X) :
    adjointSeries C n Xᘁ ∧ adjointSeries C n (ᘁX) :=
  (isSerreTensorSubcategory_adjointSeries n).2.2 X hX

/-- The upper central series does not increase: `C⁽ⁿ⁺¹⁾ ⊆ C⁽ⁿ⁾`. -/
theorem adjointSeries_succ_le (n : ℕ) : adjointSeries C (n + 1) ≤ adjointSeries C n :=
  adjointClosure_le (isSerreTensorSubcategory_adjointSeries n)

/-- The upper central series is a non-increasing chain: `C⁽ᵐ⁾ ⊆ C⁽ⁿ⁾` for `n ≤ m`. -/
theorem adjointSeries_antitone : Antitone (adjointSeries C) :=
  antitone_nat_of_succ_le adjointSeries_succ_le

/-- The term `C⁽ⁿ⁺¹⁾` contains `X ⊗ Xᘁ` for every simple object `X` of `C⁽ⁿ⁾`. -/
theorem tensor_rightDual_mem_adjointSeries_succ (n : ℕ) {X : C} (hX : Simple X)
    (hn : adjointSeries C n X) : adjointSeries C (n + 1) (X ⊗ Xᘁ) :=
  tensor_rightDual_mem_adjointClosure hX hn

/-- The term `C⁽ⁿ⁺¹⁾` is the least tensor Serre subcategory that contains `X ⊗ Xᘁ` for every
simple object `X` of `C⁽ⁿ⁾`, not only for those of `C`. -/
theorem adjointSeries_succ_le_of (n : ℕ) {Q : ObjectProperty C}
    (hQ : Q.IsSerreTensorSubcategory)
    (h : ∀ X : C, Simple X → adjointSeries C n X → Q (X ⊗ Xᘁ)) :
    adjointSeries C (n + 1) ≤ Q :=
  adjointClosure_le_of hQ h

/-- Every term of the upper central series contains the direct sums of copies of the unit
object: the trivial subcategory lies in each `C⁽ⁿ⁾`. -/
theorem adjointSeries_of_iso_biproduct_unit (n : ℕ) {X : C} {m : ℕ}
    (e : X ≅ ⨁ fun _ : Fin m => 𝟙_ C) : adjointSeries C n X :=
  prop_of_iso_biproduct_unit (isSerreTensorSubcategory_adjointSeries n) e

/-- Every term of the upper central series contains every extension of the unit object by
itself, split or not. -/
theorem adjointSeries_of_unit_selfExtension (n : ℕ) (S : ShortComplex C) (hS : S.ShortExact)
    (e₁ : S.X₁ ≅ 𝟙_ C) (e₃ : S.X₃ ≅ 𝟙_ C) : adjointSeries C n S.X₂ :=
  prop_of_unit_selfExtension (isSerreTensorSubcategory_adjointSeries n) S hS e₁ e₃

/-- Once two consecutive terms of the upper central series agree, the series is constant from
there on. -/
theorem adjointSeries_eq_of_succ_eq {n : ℕ} (h : adjointSeries C (n + 1) = adjointSeries C n)
    (m : ℕ) : adjointSeries C (n + m) = adjointSeries C n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (adjointSeries C (n + m)).adjointClosure = _
    rw [ih]
    exact h

/-- The library's `adjointSubcategory C`, the class generated by the `X ⊗ Xᘁ` for simple `X`
under tensor products, right duals, subquotients and direct sums, lies in `C⁽¹⁾`. -/
theorem adjointSubcategory_le_adjointSeries_one :
    adjointSubcategory C ≤ adjointSeries C 1 := by
  change adjointSubcategory C ≤ (⊤ : ObjectProperty C).adjointClosure
  rw [adjointClosure_eq_adjoint]
  exact GradingSanity.adjointSubcategory_le_adjoint_top

/-- When every short exact sequence of `C` splits and left and right duals are isomorphic, the
term `C⁽¹⁾` is the library's `adjointSubcategory C`. -/
theorem adjointSeries_one_eq_adjointSubcategory
    (hsplit : ∀ S : ShortComplex C, S.ShortExact → Nonempty S.Splitting)
    (hdual : ∀ X : C, Nonempty ((ᘁX) ≅ Xᘁ)) : adjointSeries C 1 = adjointSubcategory C := by
  change (⊤ : ObjectProperty C).adjointClosure = adjointSubcategory C
  rw [adjointClosure_eq_adjoint]
  exact (GradingSanity.adjointSubcategory_eq_adjoint_top hsplit hdual).symm

/-! ### The commutator -/

/-- The commutator `K^co` is a tensor Serre subcategory, whatever the class `K`. -/
theorem isSerreTensorSubcategory_tensorCommutator (K : ObjectProperty C) :
    K.tensorCommutator.IsSerreTensorSubcategory := by
  refine ⟨?_, ?_, fun X hX => ⟨fun Q hQ h => (hQ.2.2 X (hX Q hQ h)).1,
    fun Q hQ h => (hQ.2.2 X (hX Q hQ h)).2⟩⟩
  · exact
      { exists_zero := by
          obtain ⟨Z, hZ, -⟩ := (⊤ : ObjectProperty C).exists_prop_of_containsZero
          exact ⟨Z, hZ, fun Q hQ _ => by have := hQ.1; exact Q.prop_of_isZero hZ⟩
        prop_of_mono := fun f _ hY Q hQ h => by
          have := hQ.1
          exact Q.prop_of_mono f (hY Q hQ h)
        prop_of_epi := fun f _ hX Q hQ h => by
          have := hQ.1
          exact Q.prop_of_epi f (hX Q hQ h)
        prop_X₂_of_shortExact := fun hT h₁ h₃ Q hQ h => by
          have := hQ.1
          exact Q.prop_X₂_of_shortExact hT (h₁ Q hQ h) (h₃ Q hQ h) }
  · exact
      { prop_unit := fun Q hQ _ => prop_unit hQ
        prop_tensor := fun _ _ h₁ h₂ Q hQ h => prop_tensor hQ (h₁ Q hQ h) (h₂ Q hQ h) }

/-- A simple object `X` with `X ⊗ Xᘁ` in `K` lies in the commutator of `K`. -/
theorem tensorCommutator_of_simple {K : ObjectProperty C} {X : C} (hX : Simple X)
    (hK : K (X ⊗ Xᘁ)) : K.tensorCommutator X :=
  fun _ _ h => h X hX hK

/-- The commutator of `K` is the least tensor Serre subcategory that contains every simple
object `X` with `X ⊗ Xᘁ` in `K`. -/
theorem tensorCommutator_le_of {K Q : ObjectProperty C} (hQ : Q.IsSerreTensorSubcategory)
    (h : ∀ X : C, Simple X → K (X ⊗ Xᘁ) → Q X) : K.tensorCommutator ≤ Q :=
  fun _ hY => hY Q hQ h

/-- A larger subcategory has a larger commutator. -/
theorem tensorCommutator_mono {K K' : ObjectProperty C} (h : K ≤ K') :
    K.tensorCommutator ≤ K'.tensorCommutator :=
  tensorCommutator_le_of (isSerreTensorSubcategory_tensorCommutator K') fun _ hX hK =>
    tensorCommutator_of_simple hX (h _ hK)

/-- The commutator of the whole category contains every simple object. -/
theorem tensorCommutator_top_of_simple {X : C} (hX : Simple X) :
    (⊤ : ObjectProperty C).tensorCommutator X :=
  tensorCommutator_of_simple hX trivial

/-- Every simple object of a subcategory `R` whose adjoint subcategory lies in `K` belongs to
the commutator of `K`: on simple objects `K^co` is the greatest such `R`. -/
theorem tensorCommutator_of_simple_of_adjointClosure_le {K R : ObjectProperty C}
    (hR : R.adjointClosure ≤ K) {X : C} (hX : Simple X) (hRX : R X) : K.tensorCommutator X :=
  tensorCommutator_of_simple hX (hR _ (tensor_rightDual_mem_adjointClosure hX hRX))

/-- Every simple object of `K` lies in the commutator of the adjoint subcategory of `K`:
on simple objects, `K ⊆ (K_ad)^co`. -/
theorem tensorCommutator_adjointClosure_of_simple {K : ObjectProperty C} {X : C}
    (hX : Simple X) (hK : K X) : K.adjointClosure.tensorCommutator X :=
  tensorCommutator_of_simple_of_adjointClosure_le le_rfl hX hK

/-- The commutator agrees with the library's earlier `ObjectProperty.commutator`. -/
theorem tensorCommutator_eq_commutator (K : ObjectProperty C) :
    K.tensorCommutator = K.commutator := by
  refine le_antisymm ?_ ?_
  · exact tensorCommutator_le_of
      ((isSerreTensorSubcategory_iff_isTensorSerreClass _).2
        (GradingSanity.commutator_isTensorSerreClass K))
      fun _ hX hK => GradingSanity.commutator_simple hX hK
  · exact GradingSanity.tensorSerreClosure_le
      ((isSerreTensorSubcategory_iff_isTensorSerreClass _).1
        (isSerreTensorSubcategory_tensorCommutator K))
      fun _ ⟨hX, hK⟩ => tensorCommutator_of_simple hX hK

end General

section Inside

attribute [local instance] GradingAdjointInside.isClosedUnderFiniteProducts

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [RightRigidCategory C]
  [LeftRigidCategory C]

/-- The adjoint subcategory of a tensor Serre subcategory `P` of `C` is the adjoint subcategory
of `P` taken as a tensor category of its own: an object of `P` lies in the least tensor Serre
subcategory of `C` containing `X ⊗ Xᘁ` for the simple objects `X` of `P` exactly when it lies
in the least tensor Serre subcategory of `P` containing them, whatever duals `P` is given. -/
theorem adjointClosure_inverseImage_ι (P : ObjectProperty C) [P.IsSerreClass] [P.IsMonoidal]
    [RightRigidCategory P.FullSubcategory] [LeftRigidCategory P.FullSubcategory]
    (hP : ∀ X : C, P X → P Xᘁ ∧ P (ᘁX)) :
    P.adjointClosure.inverseImage P.ι =
      (⊤ : ObjectProperty P.FullSubcategory).adjointClosure := by
  have : P.IsTensorSerreClass :=
    { prop_rightDual := fun h => (hP _ h).1
      prop_leftDual := fun h => (hP _ h).2 }
  rw [adjointClosure_eq_adjoint, adjointClosure_eq_adjoint]
  exact GradingAdjointInside.adjoint_inverseImage_ι P

end Inside

section Vec

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory

/-- In the category of finite-dimensional vector spaces over a field every term of the upper
central series is the whole category. -/
theorem adjointSeries_fgModuleCat (k : Type) [Field k] (n : ℕ) :
    adjointSeries (FGModuleCat k) n = ⊤ :=
  top_unique fun X _ => by
    obtain ⟨m, ⟨e⟩⟩ := RepSeries.exists_iso_biproduct_unit_fgModuleCat X
    exact adjointSeries_of_iso_biproduct_unit n e

end Vec

section RepTwo

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory

/-- For a finite group `G` and a field `k` of characteristic zero, the representations of `G`
on which a subgroup `N` acts trivially form a tensor Serre subcategory of the category of
finite-dimensional representations of `G` over `k`. -/
theorem isSerreTensorSubcategory_trivialOn {k : Type} [Field k] [CharZero k] {G : Type}
    [Group G] [Finite G] (N : Subgroup G) :
    (RepSeries.trivialOn (k := k) N).IsSerreTensorSubcategory :=
  ⟨RepSeries.trivialOn_isSerreClass N, RepSeries.trivialOn_isMonoidal N, fun _ hX =>
    ⟨RepSeries.trivialOn_rightDual hX, RepSeries.trivialOn_leftDual hX⟩⟩

/-- In the finite-dimensional representations of a group over a field, the commutator `K^co`
contains every tensor Serre subcategory `R` whose adjoint subcategory lies in `K`: every object
of `R` is built from simple objects of `R` by finitely many extensions. -/
theorem le_tensorCommutator_of_adjointClosure_le_rep {k : Type} [Field k] {G : Type} [Group G]
    {K R : ObjectProperty (Action (FGModuleCat.{0} k) G)} (hR : R.IsSerreTensorSubcategory)
    (h : R.adjointClosure ≤ K) : R ≤ K.tensorCommutator :=
  have := hR.1
  have := (isSerreTensorSubcategory_tensorCommutator K).1
  RepSeries.le_of_forall_simple fun _ hX hRX =>
    tensorCommutator_of_simple_of_adjointClosure_le h hX hRX

/-- In the finite-dimensional representations of a group over a field, a tensor Serre
subcategory `K` lies in the commutator of its adjoint subcategory. -/
theorem le_tensorCommutator_adjointClosure_rep {k : Type} [Field k] {G : Type} [Group G]
    {K : ObjectProperty (Action (FGModuleCat.{0} k) G)} (hK : K.IsSerreTensorSubcategory) :
    K ≤ K.adjointClosure.tensorCommutator :=
  le_tensorCommutator_of_adjointClosure_le_rep hK le_rfl

/-- The group `ℤˣ` with two elements does not act trivially on its sign line, the rational
line on which `-1` acts by `-1`. -/
theorem not_trivialOn_signLine :
    ¬ RepSeries.trivialOn (k := ℚ) (⊤ : Subgroup ℤˣ)
      (TensorCat.characterLine (TensorCat.intUnitsSign ℚ)) :=
  RepSeries.not_trivialOn_characterLine (TensorCat.intUnitsSign ℚ) (Subgroup.mem_top (-1))
    (by rw [TensorCat.intUnitsSign_neg_one]; norm_num)

/-- In the rational representations of the group with two elements every object of `C⁽¹⁾`
carries the trivial action: on a simple object `X` the element `-1` acts by a sign, hence
trivially on `X ⊗ Xᘁ`. -/
theorem adjointSeries_one_le_trivialOn :
    adjointSeries (Action (FGModuleCat ℚ) ℤˣ) 1 ≤
      RepSeries.trivialOn (k := ℚ) (⊤ : Subgroup ℤˣ) :=
  adjointSeries_succ_le_of 0 (isSerreTensorSubcategory_trivialOn ⊤) fun X hX _ g _ =>
    have := hX
    RepSeries.tensor_rightDual_ρ_eq_id_of_simple X g (fun h => mul_comm h g)
      (by rw [Int.units_mul_self, map_one]; rfl)

/-- In the rational representations of the group with two elements, every term `C⁽ⁿ⁺¹⁾` of the
upper central series is the trivial subcategory: its objects are the direct sums of copies of
the unit representation. -/
theorem adjointSeries_succ_iff_rep_two (n : ℕ) (X : Action (FGModuleCat ℚ) ℤˣ) :
    adjointSeries (Action (FGModuleCat ℚ) ℤˣ) (n + 1) X ↔
      ∃ m : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin m => 𝟙_ (Action (FGModuleCat ℚ) ℤˣ)) :=
  ⟨fun h => RepSeries.exists_iso_biproduct_unit_of_forall_ρ_eq_id X fun g =>
      adjointSeries_one_le_trivialOn X (adjointSeries_antitone (Nat.le_add_left 1 n) X h) g
        (Subgroup.mem_top g),
    fun ⟨_, ⟨e⟩⟩ => adjointSeries_of_iso_biproduct_unit (n + 1) e⟩

/-- The sign line of the group with two elements lies in `C⁽⁰⁾`. -/
theorem adjointSeries_zero_signLine :
    adjointSeries (Action (FGModuleCat ℚ) ℤˣ) 0
      (TensorCat.characterLine (TensorCat.intUnitsSign ℚ)) :=
  adjointSeries_zero _

/-- The sign line of the group with two elements does not lie in `C⁽¹⁾`: the upper central
series of its rational representations drops at the first step. -/
theorem not_adjointSeries_one_signLine :
    ¬ adjointSeries (Action (FGModuleCat ℚ) ℤˣ) 1
      (TensorCat.characterLine (TensorCat.intUnitsSign ℚ)) :=
  fun h => not_trivialOn_signLine (adjointSeries_one_le_trivialOn _ h)

/-- In the rational representations of the group with two elements the sign line lies in the
commutator of the trivial subcategory, the representations with trivial action, though not in
the trivial subcategory itself: the group acts trivially on `L ⊗ Lᘁ` for the sign line `L`. -/
theorem tensorCommutator_trivialOn_signLine :
    (RepSeries.trivialOn (k := ℚ) (⊤ : Subgroup ℤˣ)).tensorCommutator
      (TensorCat.characterLine (TensorCat.intUnitsSign ℚ)) :=
  have := TensorCat.characterLine_simple (TensorCat.intUnitsSign ℚ)
  tensorCommutator_of_simple (TensorCat.characterLine_simple _) fun g _ =>
    RepSeries.tensor_rightDual_ρ_eq_id_of_simple _ g (fun h => mul_comm h g)
      (by rw [Int.units_mul_self, map_one]; rfl)

/-- In the rational representations of the group with two elements the commutator of the
trivial subcategory is the whole category: the whole category is a tensor Serre subcategory
whose adjoint subcategory lies in the trivial subcategory. -/
theorem tensorCommutator_trivialOn_eq_top :
    (RepSeries.trivialOn (k := ℚ) (⊤ : Subgroup ℤˣ)).tensorCommutator = ⊤ :=
  le_antisymm le_top
    (le_tensorCommutator_of_adjointClosure_le_rep isSerreTensorSubcategory_top
      adjointSeries_one_le_trivialOn)

/-- In the rational representations of the group with two elements the adjoint subcategory of
the commutator of the trivial subcategory `K` lies in `K`. -/
theorem adjointClosure_tensorCommutator_trivialOn_le :
    (RepSeries.trivialOn (k := ℚ) (⊤ : Subgroup ℤˣ)).tensorCommutator.adjointClosure ≤
      RepSeries.trivialOn (k := ℚ) (⊤ : Subgroup ℤˣ) :=
  (adjointClosure_mono le_top).trans adjointSeries_one_le_trivialOn

end RepTwo

section RepGroup

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {G : Type} [Group G] [Finite G]

/-- For a finite group `G` and an algebraically closed field `k` of characteristic zero, the
term `Zₙ` of the upper central series of the group `G` acts trivially on every object of the
term `C⁽ⁿ⁾` of the upper central series of the category `C` of finite-dimensional
representations of `G` over `k`: the objects of `C⁽ⁿ⁾` are representations of `G ⧸ Zₙ`. -/
theorem adjointSeries_le_trivialOn_upperCentralSeries (n : ℕ) :
    adjointSeries (Action (FGModuleCat k) G) n ≤
      RepSeries.trivialOn (k := k) (Subgroup.upperCentralSeries G n) := by
  induction n with
  | zero =>
    intro X _ g hg
    rw [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot] at hg
    rw [hg, map_one]
    rfl
  | succ n ih =>
    exact adjointSeries_succ_le_of n (isSerreTensorSubcategory_trivialOn _) fun X hX hn g hg =>
      have := hX
      RepSeries.tensor_rightDual_ρ_eq_id_of_mem_upperCentralSeries_succ X (ih X hn) hg

/-- For a finite nilpotent group `G` of nilpotency class `c` and an algebraically closed field
`k` of characteristic zero, the term `C⁽ᶜ⁾` of the upper central series of the category of
finite-dimensional representations of `G` over `k` is the trivial subcategory: its objects are
the direct sums of copies of the unit representation. -/
theorem adjointSeries_nilpotencyClass_iff_rep [Group.IsNilpotent G]
    (X : Action (FGModuleCat k) G) :
    adjointSeries (Action (FGModuleCat k) G) (Group.nilpotencyClass G) X ↔
      ∃ m : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin m => 𝟙_ (Action (FGModuleCat k) G)) :=
  ⟨fun h => RepSeries.exists_iso_biproduct_unit_of_forall_ρ_eq_id X fun g =>
      adjointSeries_le_trivialOn_upperCentralSeries _ X h g
        (by rw [Subgroup.upperCentralSeries_nilpotencyClass]; exact Subgroup.mem_top g),
    fun ⟨_, ⟨e⟩⟩ => adjointSeries_of_iso_biproduct_unit _ e⟩

/-- For a finite group `G` and an algebraically closed field `k` of characteristic zero, the
centre of `G` acts trivially on every object of the adjoint subcategory `C⁽¹⁾` of the category
of finite-dimensional representations of `G` over `k`. -/
theorem adjointSeries_one_le_trivialOn_center :
    adjointSeries (Action (FGModuleCat k) G) 1 ≤
      RepSeries.trivialOn (k := k) (Subgroup.center G) := by
  rw [← Subgroup.upperCentralSeries_one]
  exact adjointSeries_le_trivialOn_upperCentralSeries 1

end RepGroup

section RepTwoClosed

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory

variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]

/-- Over an algebraically closed field `k` of characteristic zero, every term `C⁽ⁿ⁺¹⁾` of the
upper central series of the representations of the group `ℤˣ` with two elements is the trivial
subcategory: its objects are the direct sums of copies of the unit representation. -/
theorem adjointSeries_succ_iff_rep_two_of_isAlgClosed (n : ℕ) (X : Action (FGModuleCat k) ℤˣ) :
    adjointSeries (Action (FGModuleCat k) ℤˣ) (n + 1) X ↔
      ∃ m : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin m => 𝟙_ (Action (FGModuleCat k) ℤˣ)) :=
  ⟨fun h => RepSeries.exists_iso_biproduct_unit_of_forall_ρ_eq_id X fun g =>
      adjointSeries_one_le_trivialOn_center X (adjointSeries_antitone (Nat.le_add_left 1 n) X h)
        g (Subgroup.mem_center_iff.2 fun h => mul_comm h g),
    fun ⟨_, ⟨e⟩⟩ => adjointSeries_of_iso_biproduct_unit (n + 1) e⟩

/-- Over an algebraically closed field of characteristic zero, the sign line of the group with
two elements does not lie in `C⁽¹⁾`. -/
theorem not_adjointSeries_one_signLine_of_isAlgClosed :
    ¬ adjointSeries (Action (FGModuleCat k) ℤˣ) 1
      (TensorCat.characterLine (TensorCat.intUnitsSign k)) := fun h =>
  RepSeries.not_trivialOn_characterLine (TensorCat.intUnitsSign k)
    (Subgroup.mem_center_iff.2 fun g => mul_comm g (-1))
    (by
      rw [TensorCat.intUnitsSign_neg_one]
      exact fun h1 => two_ne_zero (α := k) (by linear_combination -h1))
    (adjointSeries_one_le_trivialOn_center _ h)

end RepTwoClosed

section RepRoots

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory

variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]

/-- Over an algebraically closed field `k` of characteristic zero, let `L` be the line on which
the group of cube roots of unity of `k` acts by multiplication. Then `L ⊗ L` does not lie in
`C⁽¹⁾`, although `L ⊗ Lᘁ` does: a primitive cube root of unity acts on `L ⊗ L` by its square.
The adjoint subcategory is generated by the objects `X ⊗ Xᘁ`, not by the objects `X ⊗ X`. -/
theorem not_adjointSeries_one_characterLine_tensor_self :
    ¬ adjointSeries (Action (FGModuleCat k) (rootsOfUnity 3 k)) 1
      (TensorCat.characterLine ((Units.coeHom k).comp (rootsOfUnity 3 k).subtype) ⊗
        TensorCat.characterLine ((Units.coeHom k).comp (rootsOfUnity 3 k).subtype)) := by
  intro h
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k 3
  obtain ⟨e⟩ := TensorCat.characterLine_tensor_iso
    ((Units.coeHom k).comp (rootsOfUnity 3 k).subtype)
    ((Units.coeHom k).comp (rootsOfUnity 3 k).subtype)
  refine RepSeries.not_trivialOn_characterLine _ (n := hζ.toRootsOfUnity)
    (Subgroup.mem_center_iff.2 fun g => mul_comm g _) ?_
    (adjointSeries_one_le_trivialOn_center _
      (prop_of_iso (isSerreTensorSubcategory_adjointSeries 1) e h))
  intro h1
  have h2 : ζ ^ 2 = 1 := by
    rw [pow_two]
    exact h1
  have h3 := hζ.dvd_of_pow_eq_one 2 h2
  omega

end RepRoots

section RepDihedral

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory

variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]

/-- Over an algebraically closed field `k` of characteristic zero, every term `C⁽ⁿ⁺²⁾` of the
upper central series of the representations of the dihedral group of order eight is the
trivial subcategory: its objects are the direct sums of copies of the unit representation. -/
theorem adjointSeries_add_two_iff_rep_dihedral (n : ℕ)
    (X : Action (FGModuleCat k) (DihedralGroup 4)) :
    adjointSeries (Action (FGModuleCat k) (DihedralGroup 4)) (n + 2) X ↔
      ∃ m : ℕ, Nonempty
        (X ≅ ⨁ fun _ : Fin m => 𝟙_ (Action (FGModuleCat k) (DihedralGroup 4))) :=
  ⟨fun h => RepSeries.exists_iso_biproduct_unit_of_forall_ρ_eq_id X fun g =>
      adjointSeries_le_trivialOn_upperCentralSeries 2 X
        (adjointSeries_antitone (Nat.le_add_left 2 n) X h) g
        (by rw [RepSeries.upperCentralSeries_two_dihedralGroup_four]; exact Subgroup.mem_top g),
    fun ⟨_, ⟨e⟩⟩ => adjointSeries_of_iso_biproduct_unit (n + 2) e⟩

/-- The plane of the dihedral group of order eight, a simple representation, does not lie in
`C⁽¹⁾`: the central rotation `r 2` acts on it by the half turn. -/
theorem not_adjointSeries_one_dihedralPlane :
    ¬ adjointSeries (Action (FGModuleCat k) (DihedralGroup 4)) 1 (RepSeries.dihedralPlane k) :=
  fun h => RepSeries.not_trivialOn_center_dihedralPlane two_ne_zero
    (adjointSeries_one_le_trivialOn_center _ h)

omit [IsAlgClosed k] in
/-- For the plane `X` of the dihedral group of order eight, the object `X ⊗ Xᘁ` lies in
`C⁽¹⁾`. -/
theorem adjointSeries_one_dihedralPlane_tensor_rightDual :
    adjointSeries (Action (FGModuleCat k) (DihedralGroup 4)) 1
      (RepSeries.dihedralPlane k ⊗ (RepSeries.dihedralPlane k)ᘁ) :=
  tensor_rightDual_mem_adjointSeries_succ 0 (RepSeries.simple_dihedralPlane two_ne_zero) trivial

/-- For the plane `X` of the dihedral group of order eight, the object `X ⊗ Xᘁ` does not lie
in `C⁽²⁾`: a reflection does not act on it as the identity. The upper central series of the
representations of this group over an algebraically closed field of characteristic zero drops
at the second step too, and `C⁽²⁾` is the adjoint subcategory of `C⁽¹⁾`, not of `C`. -/
theorem not_adjointSeries_two_dihedralPlane_tensor_rightDual :
    ¬ adjointSeries (Action (FGModuleCat k) (DihedralGroup 4)) 2
      (RepSeries.dihedralPlane k ⊗ (RepSeries.dihedralPlane k)ᘁ) :=
  fun h => RepSeries.dihedralPlane_tensor_rightDual_ρ_ne_id two_ne_zero
    (adjointSeries_le_trivialOn_upperCentralSeries 2 _ h (DihedralGroup.sr 0)
      (by rw [RepSeries.upperCentralSeries_two_dihedralGroup_four]; exact Subgroup.mem_top _))

end RepDihedral

section RepFour

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory

/-- In the rational representations of the cyclic group of order four the square of the
generator acts trivially on every object of `C⁽¹⁾`: it acts on a simple object by a sign. -/
theorem adjointSeries_one_le_trivialOn_zpowers :
    adjointSeries (Action (FGModuleCat ℚ) (Multiplicative (ZMod 4))) 1 ≤
      RepSeries.trivialOn (k := ℚ) (Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))) :=
  adjointSeries_succ_le_of 0 (isSerreTensorSubcategory_trivialOn _) fun X hX _ n hn =>
    have := hX
    RepSeries.tensor_rightDual_ρ_eq_id_of_simple X n (fun h => mul_comm h n)
      (by rw [RepSeries.mul_self_eq_one_of_mem_zpowers_ofAdd_two hn, map_one]; rfl)

/-- In the rational representations of the cyclic group of order four the whole group acts
trivially on every object of `C⁽²⁾`: on a simple object of `C⁽¹⁾` every element acts by an
involution that commutes with the action, hence by a sign. -/
theorem adjointSeries_two_le_trivialOn :
    adjointSeries (Action (FGModuleCat ℚ) (Multiplicative (ZMod 4))) 2 ≤
      RepSeries.trivialOn (k := ℚ) (⊤ : Subgroup (Multiplicative (ZMod 4))) :=
  adjointSeries_succ_le_of 1 (isSerreTensorSubcategory_trivialOn ⊤) fun X hX h1 g _ =>
    have := hX
    RepSeries.tensor_rightDual_ρ_eq_id_of_simple X g (fun h => mul_comm h g)
      (adjointSeries_one_le_trivialOn_zpowers X h1 (g * g)
        (RepSeries.mul_self_mem_zpowers_ofAdd_two g))

/-- The plane of quarter turns, a simple rational representation of the cyclic group of order
four, does not lie in `C⁽¹⁾`: the square of the generator acts on it by the half turn. -/
theorem not_adjointSeries_one_quarterTurnRep :
    ¬ adjointSeries (Action (FGModuleCat ℚ) (Multiplicative (ZMod 4))) 1
      RepSeries.quarterTurnRep :=
  fun h => RepSeries.not_trivialOn_zpowers_quarterTurnRep
    (adjointSeries_one_le_trivialOn_zpowers _ h)

/-- For the plane of quarter turns `X`, the object `X ⊗ Xᘁ` lies in `C⁽¹⁾`. -/
theorem adjointSeries_one_quarterTurnRep_tensor_rightDual :
    adjointSeries (Action (FGModuleCat ℚ) (Multiplicative (ZMod 4))) 1
      (RepSeries.quarterTurnRep ⊗ RepSeries.quarterTurnRepᘁ) :=
  tensor_rightDual_mem_adjointSeries_succ 0 RepSeries.simple_quarterTurnRep trivial

/-- For the plane of quarter turns `X`, the object `X ⊗ Xᘁ` does not lie in `C⁽²⁾`: the
generator does not act on it as the identity. The upper central series of the rational
representations of the cyclic group of order four drops at the second step too, and `C⁽²⁾` is
the adjoint subcategory of `C⁽¹⁾`, not of `C`. The field `ℚ` is not algebraically closed and
the plane is simple over it; over an algebraically closed field of characteristic zero the
centre of a finite group acts trivially on `C⁽¹⁾` (`adjointSeries_one_le_trivialOn_center`),
so for this commutative group `C⁽¹⁾` is already the trivial subcategory. -/
theorem not_adjointSeries_two_quarterTurnRep_tensor_rightDual :
    ¬ adjointSeries (Action (FGModuleCat ℚ) (Multiplicative (ZMod 4))) 2
      (RepSeries.quarterTurnRep ⊗ RepSeries.quarterTurnRepᘁ) :=
  fun h => RepSeries.quarterTurnRep_tensor_rightDual_ρ_ne_id
    (adjointSeries_two_le_trivialOn _ h (Multiplicative.ofAdd 1) (Subgroup.mem_top _))

/-- In the rational representations of the cyclic group of order four, every term `C⁽ⁿ⁺²⁾` of
the upper central series is the trivial subcategory: its objects are the direct sums of copies
of the unit representation. -/
theorem adjointSeries_add_two_iff_rep_four (n : ℕ)
    (X : Action (FGModuleCat ℚ) (Multiplicative (ZMod 4))) :
    adjointSeries (Action (FGModuleCat ℚ) (Multiplicative (ZMod 4))) (n + 2) X ↔
      ∃ m : ℕ, Nonempty
        (X ≅ ⨁ fun _ : Fin m => 𝟙_ (Action (FGModuleCat ℚ) (Multiplicative (ZMod 4)))) :=
  ⟨fun h => RepSeries.exists_iso_biproduct_unit_of_forall_ρ_eq_id X fun g =>
      adjointSeries_two_le_trivialOn X (adjointSeries_antitone (Nat.le_add_left 2 n) X h) g
        (Subgroup.mem_top g),
    fun ⟨_, ⟨e⟩⟩ => adjointSeries_of_iso_biproduct_unit (n + 2) e⟩

end RepFour

section PermThree

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory

open CommutatorVecExample

/-- In the rational representations of the symmetric group `S₃` the sign representation lies
in the commutator of the trivial subcategory `Vec` of representations with trivial action. -/
theorem tensorCommutator_vec_signRep :
    (RepSeries.trivialOn (k := ℚ) (⊤ : Subgroup S3)).tensorCommutator signRep := by
  rw [tensorCommutator_eq_commutator]
  exact signRep_mem_commutator_vec

/-- The sign representation of `S₃` does not lie in the trivial subcategory itself. -/
theorem not_trivialOn_signRep : ¬ RepSeries.trivialOn (k := ℚ) (⊤ : Subgroup S3) signRep :=
  signRep_not_mem_vec

/-- In the rational representations of `S₃` the commutator of the trivial subcategory lies in
the representations on which the rotations act trivially: the representations of the
quotient of `S₃` by its subgroup of order three. -/
theorem tensorCommutator_vec_le_trivialOn_zpowers :
    (RepSeries.trivialOn (k := ℚ) (⊤ : Subgroup S3)).tensorCommutator ≤
      RepSeries.trivialOn (k := ℚ) (Subgroup.zpowers (finRotate 3)) := by
  rw [tensorCommutator_eq_commutator]
  exact commutator_vec_le_repS3A3

/-- In the rational representations of `S₃` the permutation representation on three points
does not lie in the commutator of the trivial subcategory. -/
theorem not_tensorCommutator_vec_permRep :
    ¬ (RepSeries.trivialOn (k := ℚ) (⊤ : Subgroup S3)).tensorCommutator
      GradingSanity.permRep := by
  rw [tensorCommutator_eq_commutator]
  exact permRep_not_mem_commutator_vec

/-- The square of every permutation of three points is a power of the rotation. -/
theorem mul_self_mem_zpowers_finRotate (g : S3) : g * g ∈ Subgroup.zpowers (finRotate 3) := by
  have h : ∀ g : S3, ∃ i : Fin 3, g * g = finRotate 3 ^ (i : ℕ) := by decide
  obtain ⟨i, hi⟩ := h g
  exact hi ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _

/-- The commutator of any two permutations of three points is a power of the rotation. -/
theorem commutator_mem_zpowers_finRotate (g h : S3) :
    h * g * h⁻¹ * g⁻¹ ∈ Subgroup.zpowers (finRotate 3) := by
  have H : ∀ g h : S3, ∃ i : Fin 3, h * g * h⁻¹ * g⁻¹ = finRotate 3 ^ (i : ℕ) := by decide
  obtain ⟨i, hi⟩ := H g h
  exact hi ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _

/-- In the rational representations of `S₃`, the adjoint subcategory of the representations on
which the rotations act trivially lies in the trivial subcategory: on a simple representation
of the quotient of order two every permutation acts by a sign. -/
theorem adjointClosure_trivialOn_zpowers_le :
    (RepSeries.trivialOn (k := ℚ) (Subgroup.zpowers (finRotate 3))).adjointClosure ≤
      RepSeries.trivialOn (k := ℚ) (⊤ : Subgroup S3) :=
  adjointClosure_le_of (isSerreTensorSubcategory_trivialOn ⊤) fun X hX hN g _ => by
    have := hX
    have hcomm : ∀ h : S3, X.ρ h ≫ X.ρ g = X.ρ g ≫ X.ρ h := fun h => by
      have h1 : X.ρ (h * g * h⁻¹ * g⁻¹) = 𝟙 X.V := hN _ (commutator_mem_zpowers_finRotate g h)
      have h2 : h * g = h * g * h⁻¹ * g⁻¹ * (g * h) := by group
      have h3 : X.ρ (h * g) = X.ρ (g * h) := by
        conv_lhs => rw [h2, map_mul, h1]
        exact Category.comp_id _
      rw [← End.mul_def, ← End.mul_def, ← map_mul, ← map_mul]
      exact h3.symm
    have hsq : X.ρ g ≫ X.ρ g = 𝟙 X.V := by
      rw [← End.mul_def, ← map_mul]
      exact hN _ (mul_self_mem_zpowers_finRotate g)
    rcases RepSeries.ρ_eq_id_or_eq_neg_id_of_simple X g hcomm hsq with h | h
    · exact RepSeries.tensor_rightDual_ρ_eq_id X g 1 (one_mul 1) (by rw [h, one_smul])
    · exact RepSeries.tensor_rightDual_ρ_eq_id X g (-1) (by norm_num)
        (by rw [h, neg_smul, one_smul])

/-- In the rational representations of `S₃` the commutator of the trivial subcategory consists
of the representations on which the rotations act trivially: the representations of the
quotient of `S₃` by its commutator subgroup. -/
theorem tensorCommutator_vec_eq_trivialOn_zpowers :
    (RepSeries.trivialOn (k := ℚ) (⊤ : Subgroup S3)).tensorCommutator =
      RepSeries.trivialOn (k := ℚ) (Subgroup.zpowers (finRotate 3)) :=
  le_antisymm tensorCommutator_vec_le_trivialOn_zpowers
    (le_tensorCommutator_of_adjointClosure_le_rep (isSerreTensorSubcategory_trivialOn _)
      adjointClosure_trivialOn_zpowers_le)

/-- In the rational representations of `S₃` the adjoint subcategory of the commutator of the
trivial subcategory `K` lies in `K` again. -/
theorem adjointClosure_tensorCommutator_vec_le :
    (RepSeries.trivialOn (k := ℚ) (⊤ : Subgroup S3)).tensorCommutator.adjointClosure ≤
      RepSeries.trivialOn (k := ℚ) (⊤ : Subgroup S3) := by
  rw [tensorCommutator_vec_eq_trivialOn_zpowers]
  exact adjointClosure_trivialOn_zpowers_le

end PermThree

section Shear

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory

/-- Over the field with two elements every term of the upper central series of the
representations of the group with two elements contains the sheared plane, an extension of the
unit representation by itself. -/
theorem adjointSeries_shearRep (n : ℕ) :
    adjointSeries (Action (FGModuleCat (ZMod 2)) ℤˣ) n (RepSeries.shearRep (k := ZMod 2) rfl) :=
  adjointSeries_of_unit_selfExtension n (RepSeries.shearComplex (k := ZMod 2) rfl)
    (RepSeries.shearComplex_shortExact rfl) (Iso.refl _) (Iso.refl _)

/-- Over the field with two elements the representations of the group with two elements on
which the group acts trivially do not form a tensor Serre subcategory: they contain the unit
representation and not the sheared plane, an extension of it by itself. -/
theorem not_isSerreTensorSubcategory_trivialOn_char_two :
    ¬ (RepSeries.trivialOn (k := ZMod 2) (⊤ : Subgroup ℤˣ)).IsSerreTensorSubcategory :=
  fun h => RepSeries.not_trivialOn_shearRep (k := ZMod 2) rfl
    (prop_of_unit_selfExtension h (RepSeries.shearComplex (k := ZMod 2) rfl)
      (RepSeries.shearComplex_shortExact rfl) (Iso.refl _) (Iso.refl _))

/-- Over the field with two elements the commutator of the class of representations of the
group with two elements with trivial action contains the sheared plane, an extension of the unit
representation by itself on which the group does not act trivially. -/
theorem tensorCommutator_trivialOn_shearRep :
    (RepSeries.trivialOn (k := ZMod 2) (⊤ : Subgroup ℤˣ)).tensorCommutator
      (RepSeries.shearRep (k := ZMod 2) rfl) :=
  prop_of_unit_selfExtension (isSerreTensorSubcategory_tensorCommutator _)
    (RepSeries.shearComplex (k := ZMod 2) rfl) (RepSeries.shearComplex_shortExact rfl)
    (Iso.refl _) (Iso.refl _)

end Shear

end CategoryTheory.CentralSeriesSanity
