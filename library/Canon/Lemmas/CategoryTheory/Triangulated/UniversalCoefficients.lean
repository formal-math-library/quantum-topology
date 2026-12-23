import Canon.Lemmas.CategoryTheory.Triangulated.CompactLifting
import Canon.Lemmas.CategoryTheory.Triangulated.HomologicalTransformation
import Mathlib.CategoryTheory.Triangulated.Yoneda
import Mathlib.RingTheory.Flat.Basic

/-!
# Universal coefficients in triangulated categories

Let a ring `R` be the maps of all degrees from a compact object `O` to itself, and let `O` generate
a triangulated category under coproducts.  An exact functor `Φ` that preserves coproducts is then
determined by its values at `O`: if the maps from a compact object to the shifts of `Φ O` are flat
over `R`, those to the shifts of `Φ M` are their tensor products with the maps from `O` to `M`, for
each `M` that sees no maps of other degrees from `O`.

## Main results

* `CategoryTheory.Triangulated.bijective_valueMap`
* `CategoryTheory.Triangulated.exists_baseChange_linearEquiv`
-/

universe w v u v' u'

noncomputable section

namespace CategoryTheory.Triangulated

open Limits Pretriangulated CompactThick TensorProduct Opposite

/-- Direct sums are exact. -/
theorem exact_lmap {R ι : Type*} [Semiring R] {L M N : ι → Type*} [∀ i, AddCommMonoid (L i)]
    [∀ i, AddCommMonoid (M i)] [∀ i, AddCommMonoid (N i)] [∀ i, Module R (L i)]
    [∀ i, Module R (M i)] [∀ i, Module R (N i)] {f : ∀ i, L i →ₗ[R] M i} {g : ∀ i, M i →ₗ[R] N i}
    (h : ∀ i, Function.Exact (f i) (g i)) :
    Function.Exact (DirectSum.lmap f) (DirectSum.lmap g) := by
  refine LinearMap.exact_iff.2 ?_
  rw [DirectSum.ker_lmap, DirectSum.range_lmap]
  simp only [fun i => LinearMap.exact_iff.1 (h i)]

variable {C : Type u} [Category.{v} C] [Preadditive C] {R : Type*} [CommRing R] {O : C}

/-- The maps out of an object, as a module over a ring that acts on it. -/
def MapsFrom (_ : R →+* End O) (M : C) : Type v := O ⟶ M

namespace MapsFrom

variable (σ : R →+* End O)

instance (M : C) : AddCommGroup (MapsFrom σ M) := inferInstanceAs (AddCommGroup (O ⟶ M))

instance (M : C) : Module R (MapsFrom σ M) where
  smul r b := (σ r ≫ b : O ⟶ M)
  one_smul b := (congrArg (· ≫ (b : O ⟶ M)) (map_one σ)).trans (Category.id_comp _)
  mul_smul r s b := ((congrArg (· ≫ (b : O ⟶ M)) ((congrArg σ (mul_comm r s)).trans
    (map_mul σ s r))).trans (Category.assoc _ _ _) :)
  smul_zero _ := comp_zero
  smul_add _ _ _ := Preadditive.comp_add _ _ _ _ _ _
  add_smul r s b := (congrArg (· ≫ (b : O ⟶ M)) (map_add σ r s)).trans
    (Preadditive.add_comp _ _ _ _ _ _)
  zero_smul b := (congrArg (· ≫ (b : O ⟶ M)) (map_zero σ)).trans zero_comp

/-- Composition with a map. -/
def map {M N : C} (f : M ⟶ N) : MapsFrom σ M →ₗ[R] MapsFrom σ N where
  toFun b := (show O ⟶ M from b) ≫ f
  map_add' _ _ := Preadditive.add_comp _ _ _ _ _ _
  map_smul' _ _ := Category.assoc _ _ _

end MapsFrom

variable [HasShift C ℤ] (σ : R →+* End O) (V : ℤ → Type*) [∀ i, AddCommGroup (V i)]
  [∀ i, Module R (V i)]

/-- The tensor products of modules with the maps of all degrees out of `O`. -/
def tensorMaps : C ⥤ AddCommGrpCat where
  obj M := AddCommGrpCat.of (DirectSum ℤ fun i => V i ⊗[R] MapsFrom σ (M⟦-i⟧))
  map f := AddCommGrpCat.ofHom
    (DirectSum.lmap fun i => (MapsFrom.map σ (f⟦-i⟧' )).lTensor (V i)).toAddMonoidHom
  map_id M := by
    have h (i : ℤ) : (MapsFrom.map σ ((𝟙 M)⟦-i⟧' )).lTensor (V i) = LinearMap.id := by
      refine Eq.trans ?_ (LinearMap.lTensor_id (V i) _)
      congr 1
      ext b
      exact (congrArg (b ≫ ·) (Functor.map_id _ _)).trans (Category.comp_id _)
    simp only [h, DirectSum.lmap_id]
    rfl
  map_comp {L M N} f g := by
    have h (i : ℤ) : (MapsFrom.map σ ((f ≫ g)⟦-i⟧' )).lTensor (V i) =
        (MapsFrom.map σ (g⟦-i⟧' )).lTensor (V i) ∘ₗ (MapsFrom.map σ (f⟦-i⟧' )).lTensor (V i) := by
      rw [← LinearMap.lTensor_comp]
      congr 1
      ext b
      exact (congrArg (b ≫ ·) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _).symm
    simp only [h, DirectSum.lmap_comp]
    rfl

theorem exact_mapsFrom [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] {T : Triangle C} (hT : T ∈ distTriang C) (n : ℤ) :
    Function.Exact (MapsFrom.map σ (T.mor₁⟦n⟧' )) (MapsFrom.map σ (T.mor₂⟦n⟧' )) := fun b => by
  have h (b : O ⟶ T.obj₂⟦n⟧) : b ≫ T.mor₂⟦n⟧' = 0 ↔ ∃ a, a ≫ T.mor₁⟦n⟧' = b := by
    refine ⟨fun hb => ?_, ?_⟩
    · have h : n.negOnePow • (b ≫ T.mor₂⟦n⟧' ) = 0 := by rw [hb, smul_zero]
      obtain ⟨a, ha⟩ := Triangle.coyoneda_exact₂ _ (Triangle.shift_distinguished T hT n) b
        ((Linear.comp_units_smul _ _ _).trans h)
      refine ⟨n.negOnePow • a, ?_⟩
      rw [ha]
      exact (Linear.units_smul_comp _ _ _).trans (Linear.comp_units_smul _ _ _).symm
    · rintro ⟨a, rfl⟩
      rw [Category.assoc, ← Functor.map_comp, comp_distTriang_mor_zero₁₂ _ hT, Functor.map_zero,
        comp_zero]
  exact h b

instance [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [∀ i, Module.Flat R (V i)] : (tensorMaps σ V).IsHomological where
  map_zero M N := by
    have h (i : ℤ) : (MapsFrom.map σ ((0 : M ⟶ N)⟦-i⟧' )).lTensor (V i) = 0 := by
      refine Eq.trans ?_ (LinearMap.lTensor_zero (V i))
      congr 1
      ext b
      exact (congrArg (b ≫ ·) (Functor.map_zero _ _ _)).trans comp_zero
    ext x
    refine DFinsupp.ext fun i => ?_
    exact (DirectSum.lmap_apply _ _ _).trans (LinearMap.congr_fun (h i) _)
  exact T hT := (ShortComplex.ab_exact_iff_function_exact _).2
    (exact_lmap fun i => Module.Flat.lTensor_exact (V i) (exact_mapsFrom σ hT (-i)))

theorem isFinitary_tensorMaps [∀ n : ℤ, (shiftFunctor C n).Additive] [HasCoproducts.{w} C]
    (hO : factorsFiniteSums.{w} C O) : IsFinitary.{w} (tensorMaps σ V) := fun J Y _ x => by
  classical
  have hmono {x : (tensorMaps σ V).obj (∐ Y)} {s t : Finset J} (hst : s ⊆ t)
      (hx : (tensorMaps σ V).map (sigmaRestrict Y s) x = x) :
      (tensorMaps σ V).map (sigmaRestrict Y t) x = x := by
    have h : sigmaRestrict Y s ≫ sigmaRestrict Y t = sigmaRestrict Y s :=
      comp_sigmaRestrict_mono Y hst (by
        conv_lhs => rw [sigmaRestrict, Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun j hj => (Category.assoc _ _ _).trans
          (congrArg (sigmaProj Y j ≫ ·) (ι_sigmaRestrict_of_mem Y hj)))
    conv_lhs => rw [← hx]
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, h, hx]
  have hadd {x y : (tensorMaps σ V).obj (∐ Y)}
      (hx : ∃ s : Finset J, (tensorMaps σ V).map (sigmaRestrict Y s) x = x)
      (hy : ∃ s : Finset J, (tensorMaps σ V).map (sigmaRestrict Y s) y = y) :
      ∃ s : Finset J, (tensorMaps σ V).map (sigmaRestrict Y s) (x + y) = x + y := by
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    exact ⟨s ∪ t, by rw [map_add, hmono Finset.subset_union_left hs,
      hmono Finset.subset_union_right ht]⟩
  induction x using DirectSum.induction_on with
  | zero => exact ⟨∅, map_zero _⟩
  | add x y hx hy => exact hadd hx hy
  | of i x =>
    induction x with
    | zero => exact ⟨∅, by rw [map_zero]; exact map_zero _⟩
    | add x y hx hy => rw [map_add]; exact hadd hx hy
    | tmul v b =>
      obtain ⟨s, hs⟩ := exists_finset_comp_map_sigmaRestrict (shiftFunctor C (-i)) Y hO b
      refine ⟨s, (DirectSum.lmap_of _ _ _).trans (congrArg (DirectSum.of _ i) ?_)⟩
      exact (LinearMap.lTensor_tmul _ _ _ _).trans (congrArg (v ⊗ₜ ·) hs)

section Values

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] (Φ : C ⥤ D) [Φ.Additive] {y : D} {σ V}
  {val : ∀ i, V i →+ (y ⟶ (Φ.obj O)⟦i⟧)}
  (hval : ∀ i r a, val i (r • a) = val i a ≫ (Φ.map (σ r))⟦i⟧' )

/-- Values of a functor at an object from the maps to it. -/
def valueMap (i : ℤ) (M : C) : V i ⊗[R] MapsFrom σ M →+ (y ⟶ (Φ.obj M)⟦i⟧) :=
  TensorProduct.liftAddHom
    { toFun a :=
        { toFun b := val i a ≫ (Φ.map (show O ⟶ M from b))⟦i⟧'
          map_zero' := (congrArg (fun g => val i a ≫ g⟦i⟧' ) (Φ.map_zero _ _)).trans
            ((congrArg (val i a ≫ ·) (Functor.map_zero _ _ _)).trans comp_zero)
          map_add' b c := (congrArg (fun g => val i a ≫ g⟦i⟧' ) Φ.map_add).trans
            ((congrArg (val i a ≫ ·) (Functor.map_add _)).trans
              (Preadditive.comp_add _ _ _ _ _ _)) }
      map_zero' := by
        ext b
        exact (congrArg (· ≫ _) (map_zero (val i))).trans zero_comp
      map_add' a a' := by
        ext b
        exact (congrArg (· ≫ _) (map_add (val i) a a')).trans (Preadditive.add_comp _ _ _ _ _ _) }
    fun r a b => by
      refine (congrArg (· ≫ _) (hval i r a)).trans ((Category.assoc _ _ _).trans ?_)
      refine congrArg (val i a ≫ ·) ((Functor.map_comp _ _ _).symm.trans ?_)
      exact congrArg (fun g => g⟦i⟧' ) (Φ.map_comp _ _).symm

omit [HasShift C ℤ] in
/-- Values are natural. -/
theorem valueMap_lTensor (i : ℤ) {M N : C} (f : M ⟶ N) (x : V i ⊗[R] MapsFrom σ M) :
    valueMap Φ hval i N ((MapsFrom.map σ f).lTensor (V i) x) =
      valueMap Φ hval i M x ≫ (Φ.map f)⟦i⟧' := by
  induction x with
  | zero => simp only [map_zero, zero_comp]
  | add x y hx hy => simp only [map_add, hx, hy, Preadditive.add_comp]
  | tmul a b =>
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (val i a ≫ ·) (Eq.trans ?_ (Functor.map_comp _ _ _))
    exact congrArg (fun g => g⟦i⟧' ) (Φ.map_comp _ _)

variable [Φ.CommShift ℤ]

/-- A functor that commutes with shifts commutes with a shift and its inverse. -/
def unshiftIso (i : ℤ) : shiftFunctor C (-i) ⋙ Φ ⋙ shiftFunctor D i ≅ Φ :=
  Functor.isoWhiskerRight (Φ.commShiftIso (-i)) (shiftFunctor D i) ≪≫
    Functor.isoWhiskerLeft Φ (shiftFunctorCompIsoId D (-i) i (neg_add_cancel i)) ≪≫
      Φ.rightUnitor

/-- The sum of the values of all degrees. -/
def totalValue (M : C) :
    (tensorMaps σ V).obj M →+ (Φ ⋙ preadditiveCoyoneda.obj (op y)).obj M :=
  DirectSum.toAddMonoid fun i =>
    (Preadditive.rightComp y ((unshiftIso Φ i).hom.app M)).comp (valueMap Φ hval i (M⟦-i⟧))

theorem totalValue_map {M N : C} (f : M ⟶ N) (x : (tensorMaps σ V).obj M) :
    totalValue Φ hval N ((tensorMaps σ V).map f x) =
      (Φ ⋙ preadditiveCoyoneda.obj (op y)).map f (totalValue Φ hval M x) := by
  let F := (totalValue Φ hval N).comp ((tensorMaps σ V).map f).hom
  let G := ((Φ ⋙ preadditiveCoyoneda.obj (op y)).map f).hom.comp (totalValue Φ hval M)
  suffices h : F = G from DFunLike.congr_fun h x
  refine DirectSum.addHom_ext fun i x => ?_
  refine (congrArg (totalValue Φ hval N) (DirectSum.lmap_of _ _ _)).trans ?_
  refine (DirectSum.toAddMonoid_of _ _ _).trans (Eq.trans ?_ (congrArg
    ((Φ ⋙ preadditiveCoyoneda.obj (op y)).map f) (DirectSum.toAddMonoid_of _ _ _)).symm)
  refine (congrArg (· ≫ (unshiftIso Φ i).hom.app N) (valueMap_lTensor Φ hval i _ x)).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (valueMap Φ hval i _ x ≫ ·)
    ((unshiftIso Φ i).hom.naturality f)).trans (Category.assoc _ _ _).symm)

/-- Only one summand sees maps of one degree. -/
theorem bijective_totalValue_iff {M : C} (hM : ∀ i : ℤ, i ≠ 0 → Subsingleton (O ⟶ M⟦i⟧)) (n : ℤ) :
    Function.Bijective (totalValue Φ hval (M⟦n⟧)) ↔ Function.Bijective (valueMap Φ hval n M) := by
  let κ : M ≅ M⟦n⟧⟦-n⟧ := ((shiftFunctorCompIsoId C n (-n) (add_neg_cancel n)).app M).symm
  have h₀ (i : ℤ) (hi : i ≠ n) : Subsingleton (V i ⊗[R] MapsFrom σ (M⟦n⟧⟦-i⟧)) := by
    have := hM (n + -i) (by omega)
    have : Subsingleton (MapsFrom σ (M⟦n⟧⟦-i⟧)) :=
      (((shiftFunctorAdd C n (-i)).app M).symm.homToEquiv (Z := O)).subsingleton
    exact inferInstance
  have h₁ : Function.Bijective (DirectSum.of (fun i => V i ⊗[R] MapsFrom σ (M⟦n⟧⟦-i⟧)) n) := by
    refine ⟨DirectSum.of_injective n, fun x => ⟨x n, DFinsupp.ext fun i => ?_⟩⟩
    by_cases hi : i = n
    · subst hi
      exact DirectSum.of_eq_same _ _
    · exact @Subsingleton.elim _ (h₀ i hi) _ _
  have h₂ : Function.Bijective ((MapsFrom.map σ κ.hom).lTensor (V n)) :=
    (LinearEquiv.lTensor (V n) (LinearEquiv.ofLinearMap (MapsFrom.map σ κ.hom)
      (MapsFrom.map σ κ.inv)
      (LinearMap.ext fun b => (Category.assoc _ _ _).trans
        ((congrArg ((b : O ⟶ _) ≫ ·) κ.inv_hom_id).trans (Category.comp_id _)))
      (LinearMap.ext fun b => (Category.assoc _ _ _).trans
        ((congrArg ((b : O ⟶ _) ≫ ·) κ.hom_inv_id).trans (Category.comp_id _))))).bijective
  let e := (shiftFunctor D n).mapIso (Φ.mapIso κ) ≪≫ (unshiftIso Φ n).app (M⟦n⟧)
  have h₃ : totalValue Φ hval (M⟦n⟧) ∘ DirectSum.of _ n ∘ (MapsFrom.map σ κ.hom).lTensor (V n) =
      (fun g => g ≫ e.hom) ∘ valueMap Φ hval n M := funext fun x =>
    (DirectSum.toAddMonoid_of _ _ _).trans ((congrArg (· ≫ (unshiftIso Φ n).hom.app (M⟦n⟧))
      (valueMap_lTensor Φ hval n κ.hom x)).trans (Category.assoc _ _ _))
  have h₄ : Function.Bijective fun g : y ⟶ (Φ.obj M)⟦n⟧ => g ≫ e.hom := e.homToEquiv.bijective
  exact (Function.Bijective.of_comp_iff _ (h₁.comp h₂)).symm.trans
    ((iff_of_eq (congrArg Function.Bijective h₃)).trans (Function.Bijective.of_comp_iff' h₄ _))

omit [HasShift C ℤ] [Φ.CommShift ℤ] in
/-- The values at the generator. -/
theorem bijective_valueMap_self (hσ : Function.Bijective σ) {n : ℤ}
    (hn : Function.Bijective (val n)) : Function.Bijective (valueMap Φ hval n O) := by
  have hσ' : Function.Bijective fun r => σ r ≫ 𝟙 O := by
    simpa only [Category.comp_id] using hσ
  let e : R ≃ₗ[R] MapsFrom σ O :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton R (MapsFrom σ O) (𝟙 O)) hσ'
  have h : Function.Bijective fun a : V n => a ⊗ₜ[R] (show MapsFrom σ O from 𝟙 O) := by
    convert ((TensorProduct.rid R (V n)).symm ≪≫ₗ e.lTensor (V n)).bijective using 1
    exact funext fun a => congrArg (a ⊗ₜ[R] ·) (one_smul R (show MapsFrom σ O from 𝟙 O)).symm
  refine (Function.Bijective.of_comp_iff _ h).1 ?_
  convert hn using 1
  ext a
  refine (congrArg (val n a ≫ ·) ?_).trans (Category.comp_id _)
  exact (congrArg (fun g => g⟦n⟧' ) (Φ.map_id O)).trans (Functor.map_id _ _)

omit [HasShift C ℤ] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Φ.CommShift ℤ] in
theorem isFinitary_comp_coyoneda [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Φ]
    (hy : factorsFiniteSums.{w} D y) :
    IsFinitary.{w} (Φ ⋙ preadditiveCoyoneda.obj (op y)) := fun J Y _ x => by
  have : HasCoproduct fun j => Φ.obj (Y j) :=
    ⟨⟨⟨_, isColimitCofanMkObjOfIsColimit Φ _ _ (coproductIsCoproduct Y)⟩⟩⟩
  exact exists_finset_comp_map_sigmaRestrict Φ Y hy x

/-- **Universal coefficients.** -/
theorem bijective_valueMap [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [HasCoproducts.{w} C] [HasZeroObject D] [Pretriangulated D]
    [Φ.IsTriangulated] [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Φ]
    [∀ i, Module.Flat R (V i)]
    -- a generator and its maps
    (hO : factorsFiniteSums.{w} C O)
    (hgen : ∀ (Q : ObjectProperty C) [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]
      [∀ J : Type w, Q.IsClosedUnderColimitsOfShape (Discrete J)], Q O → ∀ M, Q M)
    (hσ : Function.Bijective σ) (hO₀ : ∀ i : ℤ, i ≠ 0 → Subsingleton (O ⟶ O⟦i⟧))
    -- the values
    (hy : factorsFiniteSums.{w} D y) (hv : ∀ i, Function.Bijective (val i))
    {M : C} (hM : ∀ i : ℤ, i ≠ 0 → Subsingleton (O ⟶ M⟦i⟧)) (n : ℤ) :
    Function.Bijective (valueMap Φ hval n M) := by
  have h {M N : C} (f : M ⟶ N) (x) := totalValue_map Φ hval f x
  have := isTriangulated_bijectiveAtShifts h
  have := isClosedUnderIsomorphisms_bijectiveAtShifts h
  have := isClosedUnderColimitsOfShape_bijectiveAtShifts h (isFinitary_tensorMaps σ V hO)
    (isFinitary_comp_coyoneda Φ hy)
  exact (bijective_totalValue_iff Φ hval hM n).1 (hgen (bijectiveAtShifts (totalValue Φ hval))
    (fun n => (bijective_totalValue_iff Φ hval hO₀ n).2
      (bijective_valueMap_self Φ hval hσ (hv n))) M n)

end Values

omit [HasShift C ℤ] in
/-- Let `G ⊣ p`, and let `R` and `R'` be the maps from `O` and from `G O` to itself.  The maps from
`O` to `p G O` are `R'`. -/
theorem exists_linearEquiv_mapsFrom {C' : Type*} [Category* C'] [Preadditive C'] {G : C ⥤ C'}
    {p : C' ⥤ C} [p.Additive] (P : G ⊣ p) {O' : C'} (j : G.obj O ≅ O') {R' : Type*} [CommRing R']
    [Algebra R R'] {σ : R →+* End O} {σ' : R' →+* End O'} (hσ' : Function.Bijective σ')
    (hj : ∀ r, G.map (σ r) ≫ j.hom = j.hom ≫ σ' (algebraMap R R' r)) :
    ∃ β : R' ≃ₗ[R] MapsFrom σ (p.obj O'), ∀ r, β r = P.homEquiv _ _ j.hom ≫ p.map (σ' r) := by
  let c : O ⟶ p.obj O' := P.homEquiv _ _ j.hom
  have hc (r : R) : σ r ≫ c = c ≫ p.map (σ' (algebraMap R R' r)) := by
    rw [← P.homEquiv_naturality_left, hj, P.homEquiv_naturality_right]
  let β : R' →ₗ[R] MapsFrom σ (p.obj O') :=
    { toFun r := c ≫ p.map (σ' r)
      map_add' r s := by
        rw [map_add]
        exact (congrArg (c ≫ ·) p.map_add).trans (Preadditive.comp_add _ _ _ _ _ _)
      map_smul' r s := by
        rw [Algebra.smul_def, mul_comm, map_mul]
        refine (congrArg (c ≫ ·) (p.map_comp _ _)).trans ?_
        refine (Category.assoc _ _ _).symm.trans ?_
        exact (congrArg (· ≫ p.map (σ' s)) (hc r).symm).trans (Category.assoc _ _ _) }
  have hβ : Function.Bijective fun r => c ≫ p.map (σ' r) := by
    convert (P.homEquiv O O').bijective.comp (j.symm.homFromEquiv.bijective.comp hσ') using 1
    exact funext fun r => (P.homEquiv_naturality_right _ _).symm
  exact ⟨.ofBijective β hβ, fun _ => rfl⟩

section Values

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] (Φ : C ⥤ D) [Φ.Additive] {y : D} {σ V}
  {val : ∀ i, V i →+ (y ⟶ (Φ.obj O)⟦i⟧)}
  (hval : ∀ i r a, val i (r • a) = val i a ≫ (Φ.map (σ r))⟦i⟧' )

omit [HasShift C ℤ] in
include hval in
/-- **Base change.**  Let `G ⊣ p`, and let `R` and `R'` be the maps from `O` and from `G O` to
itself.  The values of `Φ' = p ⋙ Φ` at `G O` are the base change of those of `Φ` at `O`, if these
determine the values at `p G O`. -/
theorem exists_baseChange_linearEquiv {C' : Type*} [Category* C'] [Preadditive C'] {G : C ⥤ C'}
    {p : C' ⥤ C} [p.Additive] (P : G ⊣ p) {O' : C'} (j : G.obj O ≅ O') {R' : Type*} [CommRing R']
    [Algebra R R'] {σ' : R' →+* End O'} (hσ' : Function.Bijective σ')
    (hj : ∀ r, G.map (σ r) ≫ j.hom = j.hom ≫ σ' (algebraMap R R' r))
    {Φ' : C' ⥤ D} (ρ : p ⋙ Φ ≅ Φ') {i : ℤ} {V' : Type*} [AddCommGroup V'] [Module R' V']
    {val' : V' →+ (y ⟶ (Φ'.obj O')⟦i⟧)}
    (hval' : ∀ r a, val' (r • a) = val' a ≫ (Φ'.map (σ' r))⟦i⟧' ) (hv' : Function.Bijective val')
    (h : Function.Bijective (valueMap Φ hval i (p.obj O'))) :
    ∃ θ : R' ⊗[R] V i ≃ₗ[R'] V', ∀ a, val' (θ (1 ⊗ₜ a)) =
      val i a ≫ (Φ.map (P.homEquiv _ _ j.hom) ≫ ρ.hom.app O')⟦i⟧' := by
  let c : O ⟶ p.obj O' := P.homEquiv _ _ j.hom
  have hc (r : R) : σ r ≫ c = c ≫ p.map (σ' (algebraMap R R' r)) := by
    rw [← P.homEquiv_naturality_left, hj, P.homEquiv_naturality_right]
  obtain ⟨β, hβ⟩ := exists_linearEquiv_mapsFrom P j hσ' hj
  -- the values
  let f : V i →+ V' := (AddEquiv.ofBijective val' hv').symm.toAddMonoidHom.comp
    ((Preadditive.rightComp y ((Φ.map c ≫ ρ.hom.app O')⟦i⟧' )).comp (val i))
  have hf (a : V i) : val' (f a) = val i a ≫ (Φ.map c ≫ ρ.hom.app O')⟦i⟧' :=
    (AddEquiv.ofBijective val' hv').apply_symm_apply _
  have hρ (r : R') : (Φ.map c ≫ ρ.hom.app O') ≫ Φ'.map (σ' r) =
      Φ.map (c ≫ p.map (σ' r)) ≫ ρ.hom.app O' := by
    rw [Φ.map_comp, Category.assoc, Category.assoc]
    exact congrArg (Φ.map c ≫ ·) (ρ.hom.naturality _).symm
  have hf' (r : R) (a : V i) : f (r • a) = algebraMap R R' r • f a := hv'.1 <| by
    rw [hf, hval, hval', hf, Category.assoc, Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, hρ, ← hc, Φ.map_comp, Category.assoc]
  let : Module R V' := Module.compHom _ (algebraMap R R')
  have : IsScalarTower R R' V' := .of_algebraMap_smul fun _ _ => rfl
  let φ : V i →ₗ[R] V' := { f with map_smul' := hf' }
  refine ⟨LinearEquiv.ofBijective (φ.liftBaseChange R') ?_, fun a =>
    (congrArg val' (LinearMap.liftBaseChange_one_tmul R' φ a)).trans (hf a)⟩
  let e : R' ⊗[R] V i ≃ₗ[R] V i ⊗[R] MapsFrom σ (p.obj O') :=
    TensorProduct.comm R R' (V i) ≪≫ₗ β.lTensor (V i)
  have h' (x : R' ⊗[R] V i) : val' (φ.liftBaseChange R' x) =
      valueMap Φ hval i (p.obj O') (e x) ≫ (ρ.hom.app O')⟦i⟧' := by
    induction x with
    | zero => simp only [map_zero, zero_comp]
    | add x y hx hy => simp only [map_add, hx, hy, Preadditive.add_comp]
    | tmul r a =>
      refine (hval' r (f a)).trans ((congrArg (· ≫ _) (hf a)).trans ?_)
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine congrArg (val i a ≫ ·) ((Functor.map_comp _ _ _).symm.trans
        ((congrArg (fun g => g⟦i⟧' ) (hρ r)).trans ((Functor.map_comp _ _ _).trans ?_)))
      exact congrArg (fun b : O ⟶ p.obj O' => (Φ.map b)⟦i⟧' ≫ (ρ.hom.app O')⟦i⟧' ) (hβ r).symm
  have h'' : Function.Bijective fun g : y ⟶ (Φ.obj (p.obj O'))⟦i⟧ => g ≫ (ρ.hom.app O')⟦i⟧' :=
    ((shiftFunctor D i).mapIso (ρ.app O')).homToEquiv.bijective
  refine (Function.Bijective.of_comp_iff' hv' _).1 ?_
  convert h''.comp (h.comp e.bijective) using 1
  exact funext h'

end Values

/-- If the maps of a degree from `G O` to an object are zero, so are those from `O` to its image
under the right adjoint of `G`. -/
theorem subsingleton_hom_rightAdjoint {C C' : Type*} [Category* C] [HasShift C ℤ] [Category* C']
    [HasShift C' ℤ] {G : C ⥤ C'} [G.CommShift ℤ] {p : C' ⥤ C} (P : G ⊣ p) {O : C} {O' M : C'}
    (j : G.obj O ≅ O') {i : ℤ} (hi : Subsingleton (O' ⟶ M⟦i⟧)) :
    Subsingleton (O ⟶ (p.obj M)⟦i⟧) :=
  let := P.rightAdjointCommShift ℤ
  (((p.commShiftIso i).symm.app M).homToEquiv.trans
    ((P.homEquiv _ _).symm.trans j.homFromEquiv)).subsingleton

end CategoryTheory.Triangulated
