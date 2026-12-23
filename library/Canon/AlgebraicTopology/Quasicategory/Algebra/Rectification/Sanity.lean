import Canon.AlgebraicTopology.Quasicategory.Algebra.Rectification
import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic.ModelCategory.Sanity
import Canon.Lemmas.ComplementaryLemmas.LocalizationOverBase
import Canon.Lemmas.ComplementaryLemmas.MonoidProducts
import Canon.Lemmas.ComplementaryLemmas.NonemptyMembers
import Canon.Lemmas.FurtherTheory.RightSelfTensored.InertLifts
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex
import Canon.Lemmas.SSet.FunctorComplexHo

/-!
# Tests for the rectification of associative algebras

The underlying (symmetric) monoidal ∞-category of a monoidal model category exists and is unique.
Its structure remembers the associator and the symmetry: a monoid object of the model category is
an algebra of the category of operators, a commutative one a commutative algebra. In the simplicial
category `M^⊗` and in the simplicial operad `A°` morphisms are composed as in `A`.
-/

namespace ComplementaryLemmas.RectificationSanity

universe v u

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra Simplicial SimplicialCategory SSet
  MonObj

noncomputable section

section Underlying

variable (M : Type u) [Category.{v} M] [MonoidalCategory M] [ModelCategory M]

/-- The structure map inverts the morphisms that lie over identities. -/
theorem isInvertibleEdge_cofibrantPlanarProj {e : (nerve (CofibrantPlanarOperators M)) _⦋1⦌}
    (he : IsPlanarWeakEquivalence M e) :
    assNerve.IsInvertibleEdge ((cofibrantPlanarProj M).app _ e) := by
  obtain ⟨⟨n, hn⟩, -⟩ := he
  have h : assEdge.{max u v} (𝟙 (show Assoc from n)) = assNerve.σ 0 (assVertex n) :=
    ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
  rw [hn, h]
  exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩

variable [MonoidalModelCategory M] [IsCofibrant (𝟙_ M)]

/-- **Every monoidal model category has an underlying monoidal ∞-category.** -/
theorem nonempty_underlyingMonoidal : Nonempty (UnderlyingMonoidalInfinityCategory M) := by
  have : Quasicategory assNerve.{max u v} :=
    inferInstanceAs (Quasicategory (SSet.uliftFunctor.{max u v, 0}.obj (nerve Assoc)))
  obtain ⟨T, q, i, h, hq, hi⟩ :=
    exists_localization_over fun _ => isInvertibleEdge_cofibrantPlanarProj M
  exact ⟨⟨T, q, i, h, hq, hi⟩⟩

variable {M} in
open CobordismGeneral.Localisation in
/-- **The underlying monoidal ∞-category is unique**: any two are equivalent over `N(Assoc^⊗)`, and
the equivalence is compatible with the maps from the cofibrant objects. -/
theorem exists_isEquivalence_underlyingMonoidal (U V : UnderlyingMonoidalInfinityCategory M) :
    ∃ t : U.total ⟶ V.total, InfinityCat.IsEquivalence t ∧ t ≫ V.q = U.q ∧
      NatEquiv (U.loc ≫ t) V.loc := by
  have : Quasicategory assNerve.{max u v} :=
    inferInstanceAs (Quasicategory (SSet.uliftFunctor.{max u v, 0}.obj (nerve Assoc)))
  exact exists_isEquivalence_over U.loc_q V.loc_q U.isIsofibration V.isIsofibration
    U.isLocalization V.isLocalization

variable [SymmetricCategory M]

/-- **Every symmetric monoidal model category has an underlying symmetric monoidal ∞-category.** -/
theorem nonempty_underlyingSymmetricMonoidal :
    Nonempty (UnderlyingSymmetricMonoidalInfinityCategory M) :=
  FoundationalLemmas.nonempty_symmetricMonoidalLocalization _ _

variable {M} in
open CobordismGeneral.Localisation in
/-- **The underlying symmetric monoidal ∞-category is unique**: any two are equivalent over
`N(Fin∗)`, and the equivalence is compatible with the maps from the cofibrant objects. -/
theorem exists_isEquivalence_underlyingSymmetricMonoidal
    (U V : UnderlyingSymmetricMonoidalInfinityCategory M) :
    ∃ t : U.total ⟶ V.total, InfinityCat.IsEquivalence t ∧ t ≫ V.proj = U.proj ∧
      NatEquiv (U.loc ≫ t) V.loc :=
  FoundationalLemmas.exists_isEquivalence_over_of_symmetricMonoidalLocalizations U V

omit [MonoidalModelCategory M] [IsCofibrant (𝟙_ M)]

variable {M} in
open FoundationalLemmas.LocalizationFibre SymmetricCoherence in
/-- **The weak equivalences of cofibrant objects are inverted** in the underlying symmetric monoidal
∞-category. -/
theorem isInvertibleEdge_singleMap [MonoidalModelCategory M] [IsCofibrant (𝟙_ M)]
    (U : UnderlyingSymmetricMonoidalInfinityCategory M) {X Y : M} (hX : IsCofibrant X)
    (hY : IsCofibrant Y) (f : X ⟶ Y) (hf : WeakEquivalence f) :
    U.total.IsInvertibleEdge (U.loc.app _ (ComposableArrows.mk₁
      (ObjectProperty.homMk (singleMap f) :
        (⟨single X, fun _ => hX⟩ : CofibrantOperators M) ⟶ ⟨single Y, fun _ => hY⟩))) := by
  have h (j : Fin 1) : weakEquivalences M (fibreTensorIdHom (fun _ => X) j ≫ f) := by
    have : IsIso (fibreTensorIdHom (fun _ => X) j) := by
      unfold fibreTensorIdHom listTensorSingletonHom
      infer_instance
    exact (MorphismProperty.cancel_left_of_respectsIso _ _ f).2 ((weakEquivalence_iff f).1 hf)
  obtain ⟨w, hw⟩ := exists_underlyingι_app_eq (cofibrantProj M) (ComposableArrows.mk₁
    (ObjectProperty.homMk (singleMap f) :
      (⟨single X, fun _ => hX⟩ : CofibrantOperators M) ⟶ ⟨single Y, fun _ => hY⟩))
    (ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))
  rw [← hw]
  refine U.isLocalization.1 _ (isTensorWeakEquivalence_underlyingι
    (FurtherTheory.InertLifts.innerFibration_finPointedNerve _).mem ?_)
  unfold IsCofibrantWeakEquivalence
  rw [hw]
  exact h

end Underlying

section Algebras

variable {M : Type u} [Category.{v} M] [MonoidalCategory M]

/-- The associator is part of the category of operators: a monoid object of `M` is an algebra, that
is a section over `Assoc^⊗`, with the ordered products as its operations. -/
def algebra (A : M) [MonObj A] : Assoc ⥤ PlanarOperators M where
  obj n := ⟨n, fun _ => A⟩
  map f := ⟨f, fun j => MonoidProducts.prod A (Ass.Hom.fibre f j)⟩
  map_id n := PlanarOperators.Hom.ext rfl fun j => by
    have h : A ◁ η[A] ≫ μ[A] = (ρ_ A).hom := MonObj.mul_one A
    exact h.trans (Category.id_comp _).symm
  map_comp f g := PlanarOperators.Hom.ext rfl fun j =>
    (MonoidProducts.regroup_prod A _ _).symm.trans (Category.id_comp _).symm

theorem algebra_forget (A : M) [MonObj A] : algebra A ⋙ PlanarOperators.forget M = 𝟭 Assoc :=
  rfl

variable [SymmetricCategory M]

/-- The symmetry is part of the category of operators: the products in a commutative monoid object
are compatible with all maps of finite pointed sets. -/
theorem commutative_algebra (A : M) [MonObj A] [IsCommMonObj A] {m n p : ℕ}
    (f : FinPointed.of m ⟶ FinPointed.of n) (g : FinPointed.of n ⟶ FinPointed.of p) (k : Fin p) :
    (regroup f g (fun _ => A) k).hom ≫
      listTensorMap (fun j => MonoidProducts.prod A (FinPointed.fibreList f j)) _ ≫
        MonoidProducts.prod A (FinPointed.fibreList g k) =
      MonoidProducts.prod A (FinPointed.fibreList (f ≫ g) k) := by
  obtain ⟨p, hp⟩ := SymmetricCoherence.exists_regroup_eq M f g k
  rw [hp]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (MonoidProducts.regroup_prod A _ _)).trans (MonoidProducts.pathHom_prod A p))

end Algebras

section Interpolating

open InterpolatingObj LevelCat

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [ModelCategory A] [SimplicialCategory A]

omit [MonoidalCategory A] [SimplicialCategory A] in
/-- The objects of `M^⊗` with `i = 1` are the sequences of fibrant and cofibrant objects. -/
theorem exists_interpolatingObj_one_iff {n : ℕ} (X : Fin n → A) :
    (∃ a : InterpolatingObj A, a.i = 1 ∧ (⟨a.n, a.obj⟩ : Σ n, Fin n → A) = ⟨n, X⟩) ↔
      ∀ j, IsFibrant (X j) ∧ IsCofibrant (X j) := by
  refine ⟨?_, fun h => ⟨⟨1, n, X, fun j => (h j).2, fun _ j => (h j).1⟩, rfl, rfl⟩⟩
  rintro ⟨⟨i, n, Y, hc, hf⟩, hi, h⟩
  cases h
  exact fun j => ⟨hf hi j, hc j⟩

/-- There is no morphism of `M^⊗` from an object with `i = 1` to one with `i = 0`. -/
theorem isEmpty_mapSpace {a b : InterpolatingObj A} (h : b.i < a.i) (m : SimplexCategoryᵒᵖ) :
    IsEmpty ((a.mapSpace b).obj m) :=
  ⟨fun x => absurd x.1.2 (not_le.2 h)⟩

variable {n : ℕ} {m : SimplexCategoryᵒᵖ}

/-- A family of fibrant-cofibrant objects, as an object of `M^⊗` with `i = 1`. -/
abbrev family (X : Fin n → A) (hX : ∀ j, IsFibrant (X j) ∧ IsCofibrant (X j)) :
    InterpolatingObj A :=
  ⟨1, n, X, fun j => (hX j).2, fun _ j => (hX j).1⟩

variable [SymmetricCategory A] {h : WeaklyCompatibleSymmetric A} {X Y Z : Fin n → A}
  {hX : ∀ j, IsFibrant (X j) ∧ IsCofibrant (X j)} {hY : ∀ j, IsFibrant (Y j) ∧ IsCofibrant (Y j)}
  {hZ : ∀ j, IsFibrant (Z j) ∧ IsCofibrant (Z j)}

variable (hX hY) in
/-- A family of simplices of mapping spaces of `A`, as a simplex of a mapping space of `M^⊗` over an
identity. -/
def familyMap (f : ∀ j, (of (X j) : LevelCat h.toWeaklyCompatibleMonoidal m) ⟶ of (Y j)) :
    ((family X hX).mapSpace (family Y hY)).obj m :=
  ⟨⟨𝟙 (FinPointed.of n), le_rfl⟩, fun j =>
    (factorOne (a := family X hX) (b := family Y hY) (α := 𝟙 (FinPointed.of n)) rfl j).inv.app m
      (idOperator h m X j ≫ f j)⟩

theorem toHom_familyMap
    (f : ∀ j, (of (X j) : LevelCat h.toWeaklyCompatibleMonoidal m) ⟶ of (Y j)) (j : Fin n) :
    (toHom (a := family X hX) (b := family Y hY) j).app m ((familyMap hX hY f).2 j) =
      idOperator h m X j ≫ f j := by
  rw [toHom_one (b := family Y hY) rfl]
  exact ((factorOne (a := family X hX) (b := family Y hY) (α := 𝟙 (FinPointed.of n)) rfl
    j).app m).toEquiv.apply_symm_apply (idOperator h m X j ≫ f j)

/-- The identities of `M^⊗` are those of `A`. -/
theorem id_family (x : (𝟙_ SSet.{v}).obj m) :
    (eId SSet.{v} (C := InterpolatingCategory h) (family X hX)).app m x =
      familyMap hX hX fun j => 𝟙 (of (X j) : LevelCat h.toWeaklyCompatibleMonoidal m) :=
  mapSpace_ext fun j => (toHom_factorId h (family X hX) j).trans
    ((Category.comp_id _).symm.trans (toHom_familyMap (hX := hX) (hY := hX)
      (fun j => 𝟙 (of (X j) : LevelCat h.toWeaklyCompatibleMonoidal m)) j).symm)

/-- Over identities of finite pointed sets the composition of `M^⊗` is that of `A`. -/
theorem comp_family (f : ∀ j, (of (X j) : LevelCat h.toWeaklyCompatibleMonoidal m) ⟶ of (Y j))
    (g : ∀ j, (of (Y j) : LevelCat h.toWeaklyCompatibleMonoidal m) ⟶ of (Z j)) :
    (eComp SSet.{v} (C := InterpolatingCategory h) (family X hX) (family Y hY) (family Z hZ)).app m
      (familyMap hX hY f, familyMap hY hZ g) = familyMap hX hZ fun j => f j ≫ g j := by
  refine mapSpace_ext fun k => (toHom_factorComp (a := family X hX) (b := family Y hY)
    (c := family Z hZ) h le_rfl (familyMap hX hY f).2 (familyMap hY hZ g).2 k).trans
    (Eq.trans ?_ (toHom_familyMap (hX := hX) (hY := hZ) (fun j => f j ≫ g j) k).symm)
  have e := congrFun (compOperator_id fun j => idOperator h m X j ≫ f j) k
  refine (congrArg₂ (fun φ ψ => compOperator (h := h) (n := m) φ ψ k)
    (funext (toHom_familyMap f)) (funext (toHom_familyMap g))).trans ?_
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm.trans
    ((congrArg (· ≫ g k) e).trans (Category.assoc _ _ _))

end Interpolating

section Associative

open LevelCat

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [ModelCategory A] [SimplicialCategory A]
  {h : WeaklyCompatibleMonoidal A} {m : SimplexCategoryᵒᵖ}

/-- The product of copies of a fibrant-cofibrant monoid object in a given order, as an operation
of `A°`. -/
def product (X : (AssocOperad h).Color) [MonObj X.obj] {I : Type} [Finite I]
    (l : {l : List I // l.Nodup ∧ ∀ i, i ∈ l}) : ((AssocOperad h).Mul I (fun _ => X) X).obj m :=
  ⟨l, (ofCategory h m).map (MonoidProducts.prod X.obj l.1)⟩

/-- A fibrant-cofibrant monoid object is an algebra over the simplicial operad `A°`: its products
are closed under composition, and the orders of the factors are substituted. -/
theorem comp_product (X : (AssocOperad h).Color) [MonObj X.obj] {J : Type} [Finite J]
    {I : J → Type} [∀ j, Finite (I j)] (l : ∀ j, {l : List (I j) // l.Nodup ∧ ∀ i, i ∈ l})
    (k : {k : List J // k.Nodup ∧ ∀ j, j ∈ k}) :
    ∃ r, r.1 = (k.1.flatMap fun j => (l j).1.map (Sigma.mk j)) ∧
      ((AssocOperad h).level m).comp (fun j => product X (l j)) (product X k) = product X r := by
  refine ⟨_, rfl, Sigma.ext rfl (heq_of_eq ?_)⟩
  have e : OrderedOperation.regroupSigma (fun j (_ : I j) => X.obj) (fun j => (l j).1) k.1 ≫
      listTensorMap (fun j => MonoidProducts.prod X.obj (l j).1) k.1 ≫
        MonoidProducts.prod X.obj k.1 =
      MonoidProducts.prod X.obj (k.1.flatMap fun j => (l j).1.map (Sigma.mk j)) := by
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_)
      (MonoidProducts.regroup_prod X.obj _ _))
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    refine (PlanarCoherence.listTensorMap_comp _ _ _).symm.trans ?_
    exact congrArg (fun φ => listTensorMap φ k.1)
      (funext fun j => MonoidProducts.mapIso_prod X.obj (Sigma.mk j) (l j).1)
  refine (congrArg (fun t => _ ≫ t ≫ _) (ofCategory_map_listTensorMap _ _).symm).trans ?_
  exact ((congrArg (ofCategory h m).map e).symm.trans (((ofCategory h m).map_comp _ _).trans
    (congrArg (_ ≫ ·) ((ofCategory h m).map_comp _ _)))).symm

end Associative

section Truncated

open SymmetricMonoidalBasicSanity

attribute [local instance] truncWeakEquivalences truncFibrations truncCofibrations
  truncModelCategory

/-- The set of proofs that all members of a sequence of sets are nonempty. -/
def allNonempty : CofibrantPlanarOperators Type ⥤ Type where
  obj X := PLift (∀ i, Nonempty (X.obj.obj i))
  map f := TypeCat.ofHom fun h => ⟨fun j => by
    obtain ⟨x⟩ := (NonemptyMembers.nonempty_listTensor_iff
      (((ObjectProperty.ι _).map f).base.fibre j)).2 fun i _ => h.down i
    exact ⟨((ObjectProperty.ι _).map f).comp j x⟩⟩

instance monoidalModelCategory_type : MonoidalModelCategory Type :=
  trunc_symmetricMonoidalModelCategory.toMonoidalModelCategory

instance isCofibrant_type (X : Type) : IsCofibrant X :=
  have : IsEmpty (⊥_ Type) := (Types.initial_iff_empty _).1 ⟨initialIsInitial⟩
  (isCofibrant_iff _).2 ((cofibration_iff _).2
    ((trunc_cofibrations_iff _).2 (Function.injective_of_subsingleton _)))

/-- A set as a sequence with one member. -/
def single (X : Type) : CofibrantPlanarOperators Type :=
  ⟨⟨1, fun _ => X⟩, fun _ => isCofibrant_type X⟩

/-- A map of sets as a morphism of sequences with one member. -/
def singleMap {X Y : Type} (f : X ⟶ Y) : single X ⟶ single Y :=
  ObjectProperty.homMk ⟨𝟙 (show Assoc from (1 : ℕ)), fun _ => (ρ_ X).hom ≫ f⟩

/-- A morphism whose members are weak equivalences does not change the truth value. -/
theorem isIso_allNonempty {X Y : CofibrantPlanarOperators Type} (f : X ⟶ Y)
    (h : IsPlanarWeakEquivalence Type (ComposableArrows.mk₁ f)) : IsIso (allNonempty.map f) := by
  obtain ⟨⟨m, X⟩, hX⟩ := X
  obtain ⟨⟨n, Y⟩, hY⟩ := Y
  obtain ⟨⟨b, c⟩⟩ := f
  obtain ⟨⟨k, hk⟩, hc⟩ := h
  have e := congrArg ULift.down hk
  obtain rfl : m = k := congrArg (fun F : ComposableArrows Assoc 1 => F.obj 0) e
  obtain rfl : n = m := congrArg (fun F : ComposableArrows Assoc 1 => F.obj 1) e
  obtain rfl : b = 𝟙 (show Assoc from n) :=
    (Functor.congr_hom e (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).trans
      ((Category.id_comp (obj := Assoc) _).trans (Category.comp_id (obj := Assoc) _))
  have h' (h : ∀ j, Nonempty (Y j)) (j : Fin n) : Nonempty (X j) := by
    obtain ⟨x⟩ := (hc j).2 (h j)
    exact ⟨x.1⟩
  exact ⟨TypeCat.ofHom fun h => ⟨h' h.down⟩, rfl, rfl⟩

/-- **Example.** For sets with the (−1)-truncated model structure the underlying monoidal
∞-category only remembers whether a set is empty. -/
theorem isInvertibleEdge_loc_iff (U : UnderlyingMonoidalInfinityCategory Type) {X Y : Type}
    (f : X ⟶ Y) : U.total.IsInvertibleEdge (U.loc.app _ (ComposableArrows.mk₁ (singleMap f))) ↔
      (Nonempty X ↔ Nonempty Y) := by
  constructor
  · intro h
    have : Quasicategory assNerve.{1} :=
      inferInstanceAs (Quasicategory (SSet.uliftFunctor.{1, 0}.obj (nerve Assoc)))
    have : InnerFibration U.q := ⟨U.isIsofibration.1⟩
    have := SSet.quasicategory_of_innerFibration U.q
    have h' := isInvertibleEdge_of_isLocalizationAt U.isLocalization (nerveMap allNonempty)
      (fun e he => by
        obtain ⟨A, B, g, rfl⟩ := ComposableArrows.mk₁_surjective e
        have := isIso_allNonempty g he
        rw [InfinityCat.nerveMap_app_mk₁]
        exact isInvertibleEdge_nerve_mk₁ _) h
    rw [InfinityCat.nerveMap_app_mk₁] at h'
    have := isIso_of_isInvertibleEdge_nerve_mk₁ _ h'
    exact ⟨fun ⟨x⟩ => ⟨f x⟩, fun h =>
      ((inv (allNonempty.map (singleMap f))) ⟨fun _ => h⟩).down (0 : Fin 1)⟩
  · intro h
    refine U.isLocalization.1 _ ⟨⟨1, ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl ?_)⟩,
      fun j => ?_⟩
    · exact ((Category.id_comp (obj := Assoc) _).trans (Category.comp_id (obj := Assoc) _)).symm
    · exact ⟨fun ⟨x⟩ => h.1 ⟨x.1⟩, fun h' => (h.2 h').map fun x => ⟨x, PUnit.unit⟩⟩

/-- **Example.** Likewise the underlying symmetric monoidal ∞-category only remembers whether a set
is empty. -/
theorem isInvertibleEdge_singleMap_iff (U : UnderlyingSymmetricMonoidalInfinityCategory Type)
    {X Y : Type} (f : X ⟶ Y) :
    U.total.IsInvertibleEdge (U.loc.app _ (ComposableArrows.mk₁
      (ObjectProperty.homMk (SymmetricCoherence.singleMap f) :
        (⟨SymmetricCoherence.single X, fun _ => isCofibrant_type X⟩ : CofibrantOperators Type) ⟶
          ⟨SymmetricCoherence.single Y, fun _ => isCofibrant_type Y⟩))) ↔
      (Nonempty X ↔ Nonempty Y) :=
  ⟨fun h => ⟨fun ⟨x⟩ => ⟨f x⟩, fun hY =>
    NonemptyMembers.allNonempty_of_isInvertibleEdge (fun X i => isCofibrant_type (X.obj i))
      (fun _ hw j => (hw j).2) U _ h (fun _ => hY) (0 : Fin 1)⟩,
    fun h => isInvertibleEdge_singleMap U _ _ f ((weakEquivalence_iff f).2 h)⟩

end Truncated

end

end ComplementaryLemmas.RectificationSanity
