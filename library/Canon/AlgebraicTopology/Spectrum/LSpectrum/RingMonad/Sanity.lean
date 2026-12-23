import Canon.AlgebraicTopology.Spectrum.LSpectrum.RingMonad
import Mathlib.CategoryTheory.Monad.Coequalizer
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Category.Preorder

universe u

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.WeakSymmetricMonoidalCategory

/-- The weak symmetric monoidal structure of a symmetric monoidal category: `λ` is the left
unitor. -/
def ofSymmetric (C : Type*) [Category* C] [MonoidalCategory C] [SymmetricCategory C] :
    WeakSymmetricMonoidalCategory C where
  tensor := curriedTensor C
  assoc := curriedAssociatorNatIso C
  braid := BraidedCategory.curriedBraidingNatIso C
  unit := 𝟙_ C
  unitMap := (leftUnitorNatIso C).hom
  pentagon M N P Q := MonoidalCategory.pentagon M N P Q
  hexagon M N P := BraidedCategory.hexagon_forward M N P
  braid_braid M N := SymmetricCategory.symmetry M N
  unitMap_assoc M N := by
    change (α_ (𝟙_ C) M N).hom ≫ (λ_ (M ⊗ N)).hom = (λ_ M).hom ▷ N
    rw [leftUnitor_tensor_hom, Iso.hom_inv_id_assoc]
  triangle M N := by
    change (α_ M (𝟙_ C) N).hom ≫ M ◁ (λ_ N).hom = ((β_ M (𝟙_ C)).hom ≫ (λ_ M).hom) ▷ N
    rw [braiding_leftUnitor, MonoidalCategory.triangle]
  unitMap_unit := by
    change (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom
    rw [braiding_leftUnitor, unitors_equal]

/-- Types under `×` with unit object `PEmpty` and the empty unit map `PEmpty × X → X`. -/
def typesEmptyUnit : WeakSymmetricMonoidalCategory (Type u) :=
  { ofSymmetric (Type u) with
    unit := PEmpty
    unitMap :=
      { app := fun X => TypeCat.ofHom fun p : PEmpty × X => p.1.elim
        naturality := fun X _ _ => ConcreteCategory.hom_ext _ _ fun p => (p : PEmpty × X).1.elim }
    unitMap_assoc := fun M N => ConcreteCategory.hom_ext _ _ fun p =>
      (p : (PEmpty × M) × N).1.1.elim
    triangle := fun M N => ConcreteCategory.hom_ext _ _ fun p => (p : (M × PEmpty) × N).1.2.elim
    unitMap_unit := ConcreteCategory.hom_ext _ _ fun p => (p : PEmpty × PEmpty).1.elim }

/-- The unit map need not be invertible: `λ : PEmpty × PUnit → PUnit` is not an isomorphism in
`typesEmptyUnit`. -/
theorem typesEmptyUnit_unitMap_not_isIso : ¬ IsIso (typesEmptyUnit.{u}.unitMap.app PUnit) := by
  intro h
  exact (inv (typesEmptyUnit.{u}.unitMap.app PUnit) PUnit.unit : PEmpty × PUnit).1.elim

/-- Multiplication of natural numbers, a bifunctor on the preorder category `ℕ`. -/
def natMul : ℕ ⥤ ℕ ⥤ ℕ where
  obj m :=
    { obj := fun n => m * n
      map := fun f => homOfLE (Nat.mul_le_mul le_rfl (leOfHom f))
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ }
  map f :=
    { app := fun n => homOfLE (Nat.mul_le_mul (leOfHom f) le_rfl)
      naturality := fun _ _ _ => Subsingleton.elim _ _ }
  map_id := fun _ => by ext; exact Subsingleton.elim _ _
  map_comp := fun _ _ => by ext; exact Subsingleton.elim _ _

/-- `(ℕ, ≤, ·, 0)`: a weak symmetric monoidal category whose `λ : 0 · n ≤ n` is not invertible. -/
def natMulW : WeakSymmetricMonoidalCategory ℕ where
  tensor := natMul
  assoc := NatIso.ofComponents (fun m => NatIso.ofComponents (fun n => NatIso.ofComponents
    (fun p => eqToIso (Nat.mul_assoc m n p)) (fun _ => Subsingleton.elim _ _))
    (fun _ => by ext; exact Subsingleton.elim _ _))
    (fun _ => by ext; exact Subsingleton.elim _ _)
  braid := NatIso.ofComponents (fun m => NatIso.ofComponents
    (fun n => eqToIso (Nat.mul_comm m n)) (fun _ => Subsingleton.elim _ _))
    (fun _ => by ext; exact Subsingleton.elim _ _)
  unit := 0
  unitMap :=
    { app := fun n => homOfLE (by simp only [natMul, Nat.zero_mul, Nat.zero_le])
      naturality := fun _ _ _ => Subsingleton.elim _ _ }
  pentagon := fun _ _ _ _ => Subsingleton.elim _ _
  hexagon := fun _ _ _ => Subsingleton.elim _ _
  braid_braid := fun _ _ => Subsingleton.elim _ _
  unitMap_assoc := fun _ _ => Subsingleton.elim _ _
  triangle := fun _ _ => Subsingleton.elim _ _
  unitMap_unit := Subsingleton.elim _ _

/-- Not every weak symmetric monoidal category is closed: `(ℕ, ≤, ·, 0)` is not, since a right
adjoint `G` to `0 · −` would give `G 0 + 1 ≤ G 0`. -/
theorem natMulW_not_isClosed : ¬ natMulW.IsClosed := by
  intro h
  have := h 0
  let adj := Adjunction.ofIsLeftAdjoint (natMulW.tensor.obj 0)
  let G := (natMulW.tensor.obj 0).rightAdjoint
  have h1 : G.obj 0 + 1 ≤ G.obj 0 :=
    leOfHom (adj.homEquiv _ _ (homOfLE (by change 0 * _ ≤ 0; rw [Nat.zero_mul])))
  omega

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]

/-- In a symmetric monoidal category, monoids in the weak sense are exactly Mathlib's monoid
objects. -/
theorem ofSymmetric_mon_iff (X : C) :
    Nonempty (MonObj X) ↔ ∃ R : (ofSymmetric C).Mon, R.X = X := by
  constructor
  · rintro ⟨h⟩
    exact ⟨⟨X, MonObj.one, MonObj.mul, MonObj.mul_assoc X, MonObj.one_mul X,
      (MonObj.mul_one X).trans (braiding_leftUnitor X).symm⟩, rfl⟩
  · rintro ⟨R, rfl⟩
    refine ⟨{ one := R.one, mul := R.mul, one_mul := ?_, mul_one := ?_, mul_assoc := ?_ }⟩
    exacts [R.one_mul, R.mul_one.trans (braiding_leftUnitor R.X), R.mul_assoc]

/-- The Mathlib monoid object of a monoid of `ofSymmetric C` (as in `ofSymmetric_mon_iff`). -/
abbrev Mon.toMonObj (R : (ofSymmetric C).Mon) : MonObj R.X where
  one := R.one
  mul := R.mul
  one_mul := R.one_mul
  mul_one := R.mul_one.trans (braiding_leftUnitor R.X)
  mul_assoc := R.mul_assoc

/-- In a symmetric monoidal category, a monoid is commutative iff its Mathlib monoid object is
`IsCommMonObj`. -/
theorem ofSymmetric_isCommutative_iff (R : (ofSymmetric C).Mon) :
    letI := R.toMonObj; R.IsCommutative ↔ IsCommMonObj R.X := by
  let := R.toMonObj
  exact ⟨fun h => ⟨h⟩, fun ⟨h⟩ => h⟩

/-- In a symmetric monoidal category, the maps of monoids are exactly Mathlib's monoid
morphisms `IsMonHom`. -/
theorem ofSymmetric_isMonHom_iff {R R' : (ofSymmetric C).Mon} (f : R.X ⟶ R'.X) :
    letI := R.toMonObj; letI := R'.toMonObj; (∃ g : R ⟶ R', g.hom = f) ↔ IsMonHom f := by
  let := R.toMonObj
  let := R'.toMonObj
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g.one_hom, g.mul_hom.trans (by rw [tensorHom_def, Category.assoc]; rfl)⟩
  · intro h
    exact ⟨⟨f, h.one_hom, h.mul_hom.trans (by rw [tensorHom_def, Category.assoc]; rfl)⟩, rfl⟩

/-- Types under `×` form a closed weak symmetric monoidal category. -/
theorem types_isClosed : (ofSymmetric (Type u)).IsClosed := fun X =>
  (inferInstance : (tensorLeft X).IsLeftAdjoint)

end CategoryTheory.WeakSymmetricMonoidalCategory

namespace CategoryTheory.Monad

variable {C : Type*} [Category* C] {D : Type*} [Category* D]

/-- `T ⊗_T R ≅ R`: the monadic tensor product of `T` acting on itself with an algebra `R` is `R`
(Beck's coequalizer). -/
theorem toRightModule_tensor_iso [HasCoequalizers C] (T : Monad C) (R : T.Algebra) :
    Nonempty ((toRightModule T).tensor R ≅ R.A) :=
  ⟨(colimit.isColimit _).coconePointUniqueUpToIso (beckCoequalizer R)⟩

/-- `F ⊗_T (T X) ≅ F X` for the free algebra `T X` (a split coequalizer, split by `F η_X`). -/
theorem RightModule.tensor_free_iso [HasCoequalizers D] {T : Monad C} (M : RightModule T D)
    (X : C) : Nonempty (M.tensor (T.free.obj X) ≅ M.F.obj X) := by
  refine ⟨(colimit.isColimit _).coconePointUniqueUpToIso
    (Cofork.IsColimit.mk (Cofork.ofπ (M.act.app X) (M.assoc X))
      (fun s => M.F.map (T.η.app X) ≫ s.π) (fun s => ?_) (fun s m hm => ?_))⟩
  · have e1 : M.act.app X ≫ M.F.map (T.η.app X) =
        M.F.map (T.map (T.η.app X)) ≫ M.act.app (T.obj X) := (M.act.naturality (T.η.app X)).symm
    have e2 : M.F.map (T.μ.app X) ≫ s.π = M.act.app (T.obj X) ≫ s.π := s.condition
    have e3 : M.F.map (T.map (T.η.app X)) ≫ M.F.map (T.μ.app X) = 𝟙 _ := by
      rw [← M.F.map_comp, T.right_unit, M.F.map_id]
    calc M.act.app X ≫ M.F.map (T.η.app X) ≫ s.π
        = (M.F.map (T.map (T.η.app X)) ≫ M.act.app (T.obj X)) ≫ s.π := by
          rw [← e1, Category.assoc]
      _ = (M.F.map (T.map (T.η.app X)) ≫ M.F.map (T.μ.app X)) ≫ s.π := by
          rw [Category.assoc, Category.assoc, e2]
      _ = s.π := by rw [e3, Category.id_comp]
  · have hm' : M.act.app X ≫ m = s.π := hm
    change m = M.F.map (T.η.app X) ≫ s.π
    rw [← hm', ← Category.assoc, M.unit X]
    exact (Category.id_comp _).symm

/-- The monad `T` as a `(T, T)`-bifunctor, with left and right actions `μ`: the laws of `Bimodule`
are satisfiable, in this orientation. -/
def selfBimodule (T : Monad C) : T.Bimodule T where
  toRightModule := T.toRightModule
  lact := T.μ
  lunit X := T.left_unit X
  lassoc X := (T.assoc X).symm
  comm X := T.assoc X

/-- The right action `ν_X : F T X → F X` of a bifunctor is a map of `T'`-algebras for the left
actions. -/
theorem Bimodule.act_isAlgebraHom {T' : Monad D} {T : Monad C} (B : Bimodule T' T) (X : C) :
    ∃ f : (⟨B.F.obj (T.obj X), B.lact.app (T.obj X), B.lunit _, B.lassoc _⟩ : T'.Algebra) ⟶
      ⟨B.F.obj X, B.lact.app X, B.lunit X, B.lassoc X⟩, f.f = B.act.app X :=
  ⟨⟨B.act.app X, B.comm X⟩, rfl⟩

/-- `B ⊗_B R ≅ R` along the identity map of monads. -/
theorem quotientTensor_id_iso [HasCoequalizers C] (B : Monad C) (R : B.Algebra) :
    Nonempty (quotientTensor (𝟙 B) R ≅ R.A) := by
  have h : B.map ((𝟙 B : B ⟶ B).app R.A) ≫ B.μ.app R.A = B.μ.app R.A := by
    simp only [MonadHom.id_toNatTrans, NatTrans.id_app, CategoryTheory.Functor.map_id,
      Category.id_comp]
  change Nonempty (coequalizer (B.map R.a) (B.map ((𝟙 B : B ⟶ B).app R.A) ≫ B.μ.app R.A) ≅ R.A)
  rw [h]
  exact ⟨(colimit.isColimit _).coconePointUniqueUpToIso (beckCoequalizer R)⟩

/-- For a `C'`-algebra `A`, the structure map `C' A → A` factors through `C' ⊗_B θ^*A`. -/
theorem quotientTensor_counit [HasCoequalizers C] {B C' : Monad C} (θ : B ⟶ C')
    (A : C'.Algebra) : ∃ f : quotientTensor θ ((algebraFunctorOfMonadHom θ).obj A) ⟶ A.A,
      (coequalizer.π (C'.map (θ.app A.A ≫ A.a)) (C'.map (θ.app A.A) ≫ C'.μ.app A.A) :
        C'.obj A.A ⟶ _) ≫ f = A.a :=
  ⟨coequalizer.desc A.a (by
    change C'.map (θ.app A.A ≫ A.a) ≫ A.a = (C'.map (θ.app A.A) ≫ C'.μ.app A.A) ≫ A.a
    rw [Functor.map_comp, Category.assoc, Category.assoc, A.assoc]),
    coequalizer.π_desc _ _⟩

/-- The underlying object of the `C`-algebra `C ⊗_B R` is `quotientTensor θ R`. -/
theorem quotientTensorAlgebra_A_iso [HasCoequalizers C] {B C' : Monad C} (θ : B ⟶ C')
    (R : B.Algebra) [PreservesColimitsOfShape WalkingReflexivePair (C' : C ⥤ C)] :
    Nonempty ((quotientTensorAlgebra θ R).A ≅ quotientTensor θ R) := by
  have : HasColimitsOfShape WalkingReflexivePair C := hasReflexiveCoequalizers_iff.2 inferInstance
  have : HasColimitsOfShape WalkingReflexivePair C'.Algebra :=
    hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape C'.forget
  exact ⟨preservesColimitIso C'.forget _ ≪≫ reflexiveCoequalizerIsoCoequalizer _⟩

/-- Along the identity, the `C`-algebra `B ⊗_B R` has underlying object `R`. -/
theorem quotientTensorAlgebra_id_A_iso [HasCoequalizers C] (B : Monad C) (R : B.Algebra)
    [PreservesColimitsOfShape WalkingReflexivePair (B : C ⥤ C)] :
    Nonempty ((quotientTensorAlgebra (𝟙 B) R).A ≅ R.A) :=
  ⟨(quotientTensorAlgebra_A_iso (𝟙 B) R).some ≪≫ (quotientTensor_id_iso B R).some⟩

end CategoryTheory.Monad

namespace CategoryTheory

variable {C : Type*} [Category* C] {D : Type*} [Category* D] {E : Type*} [Category* E]

/-- The unit of the composite monad `G T F` is `G η_T F ∘ η_adj`. -/
theorem Adjunction.compMonad_η {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (T : Monad D) (X : C) :
    (adj.compMonad T).η.app X = adj.unit.app X ≫ G.map (T.η.app (F.obj X)) := by
  simp only [CategoryTheory.Functor.id_obj, compMonad, toMonad_η, comp_unit_app, Monad.adj_unit,
    CategoryTheory.Functor.comp_obj]
  rfl

/-- A reduction identifies `G M̄ F X` with `M X`. -/
theorem Adjunction.Reduction.objIso {F : C ⥤ D} {G : D ⥤ C} {adj : F ⊣ G} {M : Monad C}
    (R : adj.Reduction M) (X : C) : Nonempty (G.obj (R.reduced.obj (F.obj X)) ≅ M.obj X) :=
  ⟨(MonadIso.toNatIso R.iso).app X⟩

/-- A reduction matches the units: the unit of `G M̄ F` followed by the identification is the unit
of `M` (the preassigned unit agrees with the monad-induced one). -/
theorem Adjunction.Reduction.unit_comp {F : C ⥤ D} {G : D ⥤ C} {adj : F ⊣ G} {M : Monad C}
    (R : adj.Reduction M) (X : C) :
    (adj.compMonad R.reduced).η.app X ≫ R.iso.hom.app X = M.η.app X :=
  R.iso.hom.app_η X

/-- Every monad `U` is a reduction of itself along its free-forgetful adjunction, with reduced
monad the identity monad on `U`-algebras. -/
def Adjunction.Reduction.self (U : Monad C) : U.adj.Reduction U where
  reduced := Monad.id _
  iso := MonadIso.mk (Iso.refl _)
    (fun X => by
      simp only [CategoryTheory.Functor.id_obj, Monad.id, Adjunction.compMonad,
        Adjunction.toMonad_η, Adjunction.comp_unit_app, Monad.adj_unit, NatTrans.id_app,
        Iso.refl_hom]
      erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id])
    (fun X => by
      simp only [Iso.refl_hom, NatTrans.id_app]
      erw [Category.comp_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
      simp only [Monad.id, Adjunction.compMonad, CategoryTheory.Functor.comp_obj,
        Adjunction.toMonad_μ, CategoryTheory.Functor.whiskerRight_app,
        CategoryTheory.Functor.id_obj, CategoryTheory.Functor.whiskerLeft_app,
        Adjunction.comp_counit_app, Monad.adj_counit, Monad.free_obj_a, NatTrans.id_app,
        CategoryTheory.Functor.comp_map, Monad.forget_map]
      exact Category.comp_id (U.μ.app X))

/-- Reductions exist: `U X = S ⨿ X` is a reduction of itself along `U` (reduced monad the
identity on objects under `S`). -/
theorem Adjunction.Reduction.nonempty_coprodMonad [HasBinaryCoproducts C] (S : C) :
    Nonempty ((coprodMonad S).adj.Reduction (coprodMonad S)) :=
  ⟨Adjunction.Reduction.self _⟩

/-- The first coordinate of `S[1](X; Y)` is `S X`. -/
theorem Monad.PairMonad.fstIso {S : Monad C} (P : S.PairMonad D) (X : C) (Y : D) :
    Nonempty ((P.toMonad.obj (X, Y)).1 ≅ S.obj X) :=
  haveI := P.fst_isIso (S.free.obj X, Y)
  ⟨S.forget.mapIso (asIso (P.module.η.app (S.free.obj X, Y)).1).symm⟩

/-- The degenerate pair-monad datum the abstract `PairMonad` admits: the identity monad on pairs,
so that `S[1](X; Y) = (S X; Y)` and the ⸢module⸣ `Y` is any object. -/
def Monad.trivialPairMonad (S : Monad C) : S.PairMonad D where
  module := Monad.id _
  fst_isIso _ := by
    dsimp only [Functor.id_obj, Monad.id, NatTrans.id_app, prod_id_fst]; infer_instance

/-- Degenerate: for the trivial datum, `S[1](X; Y) = (S X; Y)`; the abstract `PairMonad` does not
force the second coordinate to be a free module. -/
theorem Monad.trivialPairMonad_obj (S : Monad C) (X : C) (Y : D) :
    (Monad.trivialPairMonad (D := D) S).toMonad.obj (X, Y) = (S.obj X, Y) := rfl

/-- A reduced pair-monad identifies `M̄[1](U X; Y)` with `M[1](X; Y)`. -/
theorem Monad.ReducedPairMonad.objIso {U M : Monad C} {R : U.adj.Reduction M}
    {P : M.PairMonad D} (Q : Monad.ReducedPairMonad R P) (X : C) (Y : D) :
    Nonempty (((U.adj.prod (Adjunction.id (C := D))).compMonad Q.toMonad).obj (X, Y) ≅
      P.toMonad.obj (X, Y)) :=
  ⟨(MonadIso.toNatIso Q.iso).app (X, Y)⟩

/-- The first coordinate of a reduced pair-monad `M̄[1](X; Y)` is `M̄ X`. -/
theorem Monad.ReducedPairMonad.fstIso {U M : Monad C} {R : U.adj.Reduction M}
    {P : M.PairMonad D} (Q : Monad.ReducedPairMonad R P) (X : U.Algebra) (Y : D) :
    Nonempty ((Q.toMonad.obj (X, Y)).1 ≅ R.reduced.obj X) :=
  Q.toPairMonad.fstIso X Y

/-- Reduced pair-monads exist (non-vacuity, degenerate case): over the thin category `ℕ`, the
self-reduction of the identity monad with the trivial pair-monad data on both sides. -/
def Monad.thinReducedPair :
    Monad.ReducedPairMonad (D := ℕ) (Adjunction.Reduction.self (Monad.id ℕ))
      (Monad.trivialPairMonad (Monad.id ℕ)) where
  toPairMonad := Monad.trivialPairMonad _
  iso := MonadIso.mk (Iso.refl _)
    (fun _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
    (fun _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))

end CategoryTheory

namespace CoordinateFree

universe v

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝕃 : Monad (Spectrum.{u, v}
  (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃} [HasBinaryCoproducts 𝕃.Algebra]

/-- The unit of `T̄ ∘ U` (`U M = S ⨿ M`), followed by the identification with `T`, is the
arity-one summand `M = M¹ → TM`. -/
theorem ReducedTensorAlgebraMonad.unit_comp {T : TensorAlgebraMonad L}
    (R : ReducedTensorAlgebraMonad L T) (M : 𝕃.Algebra) :
    ((coprodMonad L.sphere).adj.compMonad R.reduced).η.app M ≫ R.iso.hom.app M =
      L.powerOne.inv.app M ≫ (T.summand 1).app M :=
  (CategoryTheory.Adjunction.Reduction.unit_comp R M).trans (T.unit_eq M)

/-- The unit of `P̄ ∘ U` (`U M = S ⨿ M`), followed by the identification with `P`, is the
arity-one summand `M = M¹ → PM`. -/
theorem ReducedSymmetricAlgebraMonad.unit_comp {P : SymmetricAlgebraMonad L}
    (R : ReducedSymmetricAlgebraMonad L P) (M : 𝕃.Algebra) :
    ((coprodMonad L.sphere).adj.compMonad R.reduced).η.app M ≫ R.iso.hom.app M =
      L.powerOne.inv.app M ≫ (P.summand 1).app M :=
  (CategoryTheory.Adjunction.Reduction.unit_comp R M).trans (P.unit_eq M)

end CoordinateFree

namespace CoordinateFree

universe v

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝕃 : Monad (Spectrum.{u, v}
  (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃} [HasPushouts 𝕃.Algebra]

/-- The second coordinate of `T[1](X; Y)` is the free module `(T X)⟨Y⟩` along the unit of the free
`T`-algebra `T X`. -/
theorem TensorAlgebraPairMonad.sndIso {T : TensorAlgebraMonad L} (Q : TensorAlgebraPairMonad T)
    (X Y : 𝕃.Algebra) : Nonempty ((Q.toPairMonad.toMonad.obj (X, Y)).2 ≅
      L.freeModule (T.algebraUnit (T.toMonad.free.obj X)) Y) :=
  ⟨(Q.freeIso (T.toMonad.free.obj X)).app Y⟩

/-- The second coordinate of `P[1](X; Y)` is the free module `(P X)⟨Y⟩` along the unit of the free
`P`-algebra `P X`. -/
theorem SymmetricAlgebraPairMonad.sndIso {P : SymmetricAlgebraMonad L}
    (Q : SymmetricAlgebraPairMonad P) (X Y : 𝕃.Algebra) :
    Nonempty ((Q.toPairMonad.toMonad.obj (X, Y)).2 ≅
      L.freeModule (P.algebraUnit (P.toMonad.free.obj X)) Y) :=
  ⟨(Q.freeIso (P.toMonad.free.obj X)).app Y⟩

/-- The second coordinate of a reduced `T̄[1](U X; Y)` is the free module `(T X)⟨Y⟩`. -/
theorem ReducedTensorAlgebraPairMonad.sndIso [HasBinaryCoproducts 𝕃.Algebra]
    {T : TensorAlgebraMonad L} {R : ReducedTensorAlgebraMonad L T} {P : TensorAlgebraPairMonad T}
    (Q : CategoryTheory.Monad.ReducedPairMonad R P.toPairMonad) (X Y : 𝕃.Algebra) :
    Nonempty ((Q.toPairMonad.toMonad.obj ((coprodMonad L.sphere).free.obj X, Y)).2 ≅
      L.freeModule (T.algebraUnit (T.toMonad.free.obj X)) Y) := by
  have e : (Q.toPairMonad.toMonad.obj ((coprodMonad L.sphere).free.obj X, Y)).2 ≅
      (P.toPairMonad.toMonad.obj (X, Y)).2 :=
    (CategoryTheory.Prod.snd _ _).mapIso ((MonadIso.toNatIso Q.iso).app (X, Y))
  exact ⟨e ≪≫ (TensorAlgebraPairMonad.sndIso P X Y).some⟩

end CoordinateFree
