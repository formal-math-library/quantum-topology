import Canon.LanglandsStatement.Satake.Torus
import Canon.ClassicalLanglands.DModule.Holonomic
import Canon.ClassicalLanglands.DeRhamCohomology
import Canon.ClassicalLanglands.GrassmannianOrbit
import Canon.Lemmas.ClassicalLanglands.TorusGrassmannian.SheafCocharacter
import Canon.Lemmas.LanglandsStatement.Torus.CocharacterPoint
import Canon.Lemmas.LanglandsStatement.Torus.GradedVecEquivalence
import Mathlib.Algebra.Category.ModuleCat.Products

/-!
# Tests for the Satake category of a torus
-/

section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory Limits

namespace LanglandsStatement.Satake.TorusTests

/-! ### Tests -/

open scoped Classical

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-- The value of the loop `t^λ` at a character. -/
theorem tPow_apply (lam : M →+ ℤ) (χ : M) :
    ((AffineGrassmannian.tPow k (AddMonoidAlgebra k M)
      (AddMonoidAlgebra.mapDomainBialgHom k lam)).val.ofConv)
        (AddMonoidAlgebra.single χ 1) = HahnSeries.single (lam χ) (1 : k) := by
  simp [AffineGrassmannian.tPow, HopfAlgebra.Points.ofAlgHom, HopfAlgebra.universalPoint,
    HopfAlgebra.pointsMap, LaurentPolynomial.toLaurentSeriesAlgHom,
    -LaurentPolynomial.single_eq_C_mul_T]
  rw [Algebra.smul_def]
  simp

/-- The zero cocharacter gives the base point. -/
theorem cocharacterPoint_zero : cocharacterPoint k (0 : M →+ ℤ) = 0 := by
  apply Additive.toMul.injective
  refine congrArg (AffineGrassmannian.ofLoop k (AddMonoidAlgebra k M) k) ?_
  refine Units.ext (WithConv.ofConv_injective ?_)
  ext χ
  simp [tPow_apply]

/-- Addition of cocharacters is the addition of points. -/
theorem cocharacterPoint_add (l m : M →+ ℤ) :
    cocharacterPoint k (l + m) = cocharacterPoint k l + cocharacterPoint k m := by
  apply Additive.toMul.injective
  refine congrArg (AffineGrassmannian.ofLoop k (AddMonoidAlgebra k M) k)
    (a₂ := AffineGrassmannian.tPow k (AddMonoidAlgebra k M)
      (AddMonoidAlgebra.mapDomainBialgHom k l) * AffineGrassmannian.tPow k (AddMonoidAlgebra k M)
      (AddMonoidAlgebra.mapDomainBialgHom k m)) ?_
  refine Units.ext (WithConv.ofConv_injective ?_)
  refine AddMonoidAlgebra.algHom_ext (fun χ => ?_) (Subsingleton.elim _ _)
  rw [tPow_apply]
  simp [AlgHom.convMul_apply, tPow_apply]

/-- Different cocharacters give different points. -/
theorem cocharacterPoint_ne_zero {lam : M →+ ℤ} {χ : M} (h : lam χ ≠ 0) :
    cocharacterPoint k lam ≠ 0 := by
  intro h0
  obtain ⟨g, hg⟩ := (QuotientGroup.eq_one_iff _).1 (congrArg Additive.toMul h0)
  have hval : ∀ ψ : M, 0 ≤ lam ψ := fun ψ => by
    have := congrArg (fun p : LoopGroup k (AddMonoidAlgebra k M) k =>
      p.val.ofConv (AddMonoidAlgebra.single ψ 1)) hg
    simp only [tPow_apply] at this
    by_contra hlt
    have hc := congrArg (fun f : LaurentSeries k => f.coeff (lam ψ)) this
    simp only [HahnSeries.coeff_single_same] at hc
    rw [show ((ArcGroup.toLoopGroup k (AddMonoidAlgebra k M) k g).val.ofConv
        (AddMonoidAlgebra.single ψ 1)) = HahnSeries.ofPowerSeries ℤ k
          (g.val.ofConv (AddMonoidAlgebra.single ψ 1)) from rfl, PowerSeries.coeff_coe,
      if_pos (not_le.1 hlt)] at hc
    exact zero_ne_one hc
  have h1 := hval χ
  have h2 := hval (-χ)
  rw [map_neg] at h2
  omega

/-- The point `t^λ` is the class of every loop on which each character `χ` takes the value
`t^⟨λ, χ⟩`. -/
theorem cocharacterPoint_eq_ofLoop (lam : M →+ ℤ) (g : LoopGroup k (AddMonoidAlgebra k M) k)
    (hg : ∀ χ, g.val.ofConv (AddMonoidAlgebra.single χ 1) = HahnSeries.single (lam χ) (1 : k)) :
    cocharacterPoint k lam =
      Additive.ofMul (AffineGrassmannian.ofLoop k (AddMonoidAlgebra k M) k g) := by
  refine congrArg (fun a => Additive.ofMul (AffineGrassmannian.ofLoop k (AddMonoidAlgebra k M) k a))
    (Units.ext (WithConv.ofConv_injective ?_))
  refine AddMonoidAlgebra.algHom_ext (fun χ => ?_) (Subsingleton.elim _ _)
  rw [tPow_apply, hg]

/-- The fibres of an object are finite-dimensional and its support is finite. -/
theorem finite_stalks (A : TorusSatakeCat k M) :
    (∀ y, Module.Finite k ((TorusSatakeCat.stalks (k := k) (M := M)).obj A y : ModuleCat.{u} k)) ∧
      {y | Nontrivial ((TorusSatakeCat.stalks (k := k) (M := M)).obj A y :
        ModuleCat.{u} k)}.Finite :=
  ⟨((familyEquivalence k M).inverse.obj A).property.1,
    ((familyEquivalence k M).inverse.obj A).property.2.1⟩

/-- The fibre of a delta module at its point is the ground field. -/
theorem nonempty_stalks_delta_self (y : TorusGrassmannianPoints k M) :
    Nonempty ((TorusSatakeCat.stalks (k := k) (M := M)).obj (TorusSatakeCat.delta y) y ≅ 𝟙_ (ModuleCat.{u} k)) :=
  ⟨(GradedObject.eval y).mapIso ((IsTorusSatakeFamily (k := k) (M := M)).ι.mapIso
      (((familyEquivalence k M).unitIso.app _).symm)) ≪≫
    GradedObject.singleObjApplyIso y (𝟙_ (ModuleCat.{u} k))⟩

/-- The fibre of a delta module at another point is zero. -/
theorem isZero_stalks_delta {y z : TorusGrassmannianPoints k M} (h : z ≠ y) :
    IsZero ((TorusSatakeCat.stalks (k := k) (M := M)).obj (TorusSatakeCat.delta y) z) :=
  (GradedObject.isInitialSingleObjApply y (𝟙_ (ModuleCat.{u} k)) z h).isZero.of_iso
    ((GradedObject.eval z).mapIso ((IsTorusSatakeFamily (k := k) (M := M)).ι.mapIso
      (((familyEquivalence k M).unitIso.app _).symm)))

/-- A family with a non-zero fibre at infinitely many points is no object of the category. -/
theorem not_isTorusSatakeFamily_const [Infinite (TorusGrassmannianPoints k M)] :
    ¬ IsTorusSatakeFamily (k := k) (M := M) fun _ => ModuleCat.of k k := by
  intro h
  exact Set.infinite_univ (h.2.1.subset fun y _ => (inferInstance : Nontrivial k))

/-- An infinite-dimensional fibre is excluded. -/
theorem not_isTorusSatakeFamily_infinite (y : TorusGrassmannianPoints k M) :
    ¬ IsTorusSatakeFamily (k := k) (M := M)
      fun z => if z = y then ModuleCat.of k (Polynomial k) else ModuleCat.of k PUnit := by
  intro h
  have := h.1 y
  have e : (if y = y then ModuleCat.of k (Polynomial k) else ModuleCat.of k PUnit.{u + 1}) ≅
      ModuleCat.of k (Polynomial k) := eqToIso (if_pos rfl)
  exact Polynomial.not_finite (Module.Finite.equiv e.toLinearEquiv)

set_option synthInstance.maxSize 2000 in
/-- The fibre of a convolution is the sum over the decompositions of the point. -/
theorem nonempty_stalks_tensor (A B : TorusSatakeCat k M) (y : TorusGrassmannianPoints k M) :
    Nonempty ((TorusSatakeCat.stalks (k := k) (M := M)).obj (A ⊗ B) y ≅
      (((TorusSatakeCat.stalks (k := k) (M := M)).obj A ⊗ (TorusSatakeCat.stalks (k := k) (M := M)).obj B :
        GradedObject (TorusGrassmannianPoints k M) (ModuleCat.{u} k)) y)) :=
  ⟨(GradedObject.eval y).mapIso ((IsTorusSatakeFamily (k := k) (M := M)).ι.mapIso
    ((familyEquivalence k M).unitIso.app _).symm)⟩

/-- The de Rham cohomology of a delta module is the ground field. -/
theorem nonempty_deRhamCohomology_delta (y : TorusGrassmannianPoints k M) :
    Nonempty ((TorusSatakeCat.deRhamCohomology (k := k) (M := M)).obj (TorusSatakeCat.delta y) ≅
      𝟙_ (ModuleCat.{u} k)) := by
  obtain ⟨e⟩ := nonempty_stalks_delta_self (k := k) y
  let F : TorusGrassmannianPoints k M → ModuleCat.{u} k :=
    (TorusSatakeCat.stalks (k := k) (M := M)).obj (TorusSatakeCat.delta y)
  have hz : ∀ z, z ≠ y → IsZero (F z) := fun z hz => isZero_stalks_delta hz
  change Nonempty (∐ F ≅ 𝟙_ (ModuleCat.{u} k))
  refine ⟨{ hom := Sigma.desc fun z => if h : z = y then eqToHom (congrArg F h) ≫ e.hom else 0
            inv := e.inv ≫ Sigma.ι F y
            hom_inv_id := Sigma.hom_ext _ _ fun z => ?_
            inv_hom_id := ?_ }⟩
  · by_cases h : z = y
    · subst h
      simp [F]
    · exact (hz z h).eq_of_src _ _
  · simp [F]

/-- The convolution of the delta modules at `a` and `b` is concentrated at the product `a + b`
in the group of rational points. -/
theorem isZero_stalks_tensor_delta {a b y : TorusGrassmannianPoints k M} (h : y ≠ a + b) :
    IsZero ((TorusSatakeCat.stalks (k := k) (M := M)).obj
      (TorusSatakeCat.delta a ⊗ TorusSatakeCat.delta b) y) := by
  obtain ⟨e⟩ := nonempty_stalks_tensor (TorusSatakeCat.delta a) (TorusSatakeCat.delta b) y
  refine IsZero.of_iso ?_ e
  refine (IsZero.iff_id_eq_zero _).2 (GradedObject.Monoidal.tensorObj_ext _ _ fun i j hij => ?_)
  have : i ≠ a ∨ j ≠ b := by
    by_contra h'
    rw [not_or, not_not, not_not] at h'
    exact h (by rw [← hij, h'.1, h'.2])
  refine IsZero.eq_of_src ?_ _ _
  rcases this with hi | hj
  · exact Functor.map_isZero (tensorRight _) (isZero_stalks_delta hi)
  · exact Functor.map_isZero (tensorLeft _) (isZero_stalks_delta hj)

set_option synthInstance.maxSize 2000 in
/-- The stalk at `a + b` of the convolution of the delta modules at `a` and `b` is the ground
field. -/
theorem nonempty_stalks_tensor_delta (a b : TorusGrassmannianPoints k M) :
    Nonempty ((TorusSatakeCat.stalks (k := k) (M := M)).obj
      (TorusSatakeCat.delta a ⊗ TorusSatakeCat.delta b) (a + b) ≅ 𝟙_ (ModuleCat.{u} k)) := by
  obtain ⟨e⟩ := nonempty_stalks_tensor (TorusSatakeCat.delta a) (TorusSatakeCat.delta b) (a + b)
  obtain ⟨ea⟩ := nonempty_stalks_delta_self (k := k) a
  obtain ⟨eb⟩ := nonempty_stalks_delta_self (k := k) b
  set A := (TorusSatakeCat.stalks (k := k) (M := M)).obj (TorusSatakeCat.delta a)
  set B := (TorusSatakeCat.stalks (k := k) (M := M)).obj (TorusSatakeCat.delta b)
  refine ⟨e ≪≫ ({
    hom := GradedObject.Monoidal.tensorObjDesc fun i j _ =>
      if h : i = a ∧ j = b then
        eqToHom (congrArg₂ (fun i j => A i ⊗ B j) h.1 h.2) ≫ (ea.hom ⊗ₘ eb.hom) ≫ (λ_ _).hom
      else 0
    inv := (λ_ _).inv ≫ (ea.inv ⊗ₘ eb.inv) ≫ GradedObject.Monoidal.ιTensorObj A B a b _ rfl
    hom_inv_id := GradedObject.Monoidal.tensorObj_ext _ _ fun i j hij => ?_
    inv_hom_id := ?_ } : (A ⊗ B) (a + b) ≅ _)⟩
  · by_cases h : i = a ∧ j = b
    · obtain ⟨h1, h2⟩ := h
      subst i
      subst j
      simp
      erw [Category.comp_id]
    · refine IsZero.eq_of_src ?_ _ _
      rcases not_and_or.1 h with hi | hj
      · exact Functor.map_isZero (tensorRight _) (isZero_stalks_delta hi)
      · exact Functor.map_isZero (tensorLeft _) (isZero_stalks_delta hj)
  · simp

/-! ### The rational points of the Grassmannian are the cocharacters -/

section Lattice

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The points `t^λ` are all the rational points of the Grassmannian of a torus, each once. -/
theorem bijective_cocharacterPoint :
    Function.Bijective fun lam : M →+ ℤ => cocharacterPoint k lam :=
  cocharacterPoint_bijective k

/-- The points indexing the stalks are the `k`-points of the quotient sheaf `LT/L⁺T`, the class
of a loop going to the class of that loop. -/
theorem exists_equiv_loopQuotient :
    ∃ e : TorusGrassmannianPoints k M ≃
        (loopQuotient k (AddMonoidAlgebra k M)).obj (CommAlgCat.of k k),
      ∀ g : LoopGroup k (AddMonoidAlgebra k M) k,
        e (Additive.ofMul (AffineGrassmannian.ofLoop k (AddMonoidAlgebra k M) k g)) =
          loopQuotientPoint k (AddMonoidAlgebra k M) (CommAlgCat.of k k) g :=
  ⟨Additive.toMul.trans ((torusCosetEquiv k M k).trans
      (torusQuotientEquiv k M (CommAlgCat.of k k)).symm),
    fun g => (Equiv.symm_apply_eq _).2
      (torusQuotientEquiv_point k M (CommAlgCat.of k k) g).symm⟩

/-- The category is that of the vector spaces of finite dimension graded by the cocharacters, the
delta module at `t^λ` being the character `λ`. -/
theorem exists_equivalence_finGradedVec :
    ∃ e : TorusSatakeCat k M ≌ FinGradedVec k (M →+ ℤ), ∀ lam : M →+ ℤ, Nonempty
      (e.functor.obj (TorusSatakeCat.delta (cocharacterPoint k lam)) ≅
        FinGradedVec.character lam) :=
  ⟨(TorusSatakeCat.toGradedVec (k := k) (M := M)).asEquivalence,
    fun lam => ⟨TorusSatakeCat.toGradedVecDeltaIso lam⟩⟩

/-- The delta modules at different cocharacters are different. -/
theorem isEmpty_delta_iso {l m : M →+ ℤ} (h : l ≠ m) :
    IsEmpty (TorusSatakeCat.delta (cocharacterPoint k l) ≅
      TorusSatakeCat.delta (cocharacterPoint k m)) := by
  refine ⟨fun i => ?_⟩
  obtain ⟨e⟩ := nonempty_stalks_delta_self (k := k) (cocharacterPoint k l)
  have hz := isZero_stalks_delta ((bijective_cocharacterPoint (k := k)).1.ne h)
  have h1 := ((hz.of_iso ((GradedObject.eval _).mapIso
    ((TorusSatakeCat.stalks (k := k) (M := M)).mapIso i))).of_iso e.symm)
  have := ModuleCat.subsingleton_of_isZero h1
  exact not_subsingleton k this

end Lattice

/-! ### Comparison with the point of a cocharacter in a reductive group -/

section BorelTorus

variable [IsAlgClosed k] [Module.Free ℤ M] [Module.Finite ℤ M]
  (P : HopfAlgebra.BorelTorus k (AddMonoidAlgebra k M) M)

/-- For the torus as its own maximal torus the point `t^λ` is the class of the loop `t^λ` of
that maximal torus. -/
theorem cocharacterPoint_eq_loopPoint (h : P.torus = BialgHom.id k (AddMonoidAlgebra k M))
    (lam : M →+ ℤ) :
    cocharacterPoint k lam =
      Additive.ofMul (AffineGrassmannian.ofLoop k (AddMonoidAlgebra k M) k (P.loopPoint lam)) := by
  rw [HopfAlgebra.BorelTorus.loopPoint, HopfAlgebra.BorelTorus.cocharacterHom, h,
    BialgHom.comp_id]
  rfl

/-- The orbit of `t^λ` under the arc group is that one point. -/
theorem arcOrbit_eq_singleton (lam : M →+ ℤ) :
    P.arcOrbit lam = {P.grassmannianPoint lam} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, by simp [HopfAlgebra.BorelTorus.grassmannianPoint]⟩,
    ?_⟩
  rintro _ ⟨g, rfl⟩
  have h : AffineGrassmannian.ofLoop k (AddMonoidAlgebra k M) k
      (ArcGroup.toLoopGroup k (AddMonoidAlgebra k M) k g * P.loopPoint lam) =
        AffineGrassmannian.ofLoop k (AddMonoidAlgebra k M) k (P.loopPoint lam) :=
    arc_smul_eq g (Additive.ofMul
      (AffineGrassmannian.ofLoop k (AddMonoidAlgebra k M) k (P.loopPoint lam)))
  simp only [HopfAlgebra.BorelTorus.grassmannianPoint, loopQuotientPoint]
  erw [h]

end BorelTorus

/-! ### Comparison with de Rham cohomology of D-modules -/

noncomputable section DeRham

open ClassicalLanglands DerivedGeometry Opposite CategoryTheory.Abelian

/-- A disjoint union of rational points is smooth over the ground field. -/
theorem smooth_discretePoints (Y : Type u) : Smooth (discretePoints k Y).hom :=
  haveI := HasRingHomProperty.isLocal_ringHomProperty @Smooth
  haveI : IsZariskiLocalAtSource @Smooth.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{u}) (Q := RingHom.Smooth)
  (IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth) (f := (discretePoints k Y).hom)
    (sigmaOpenCover fun _ : Y => Spec (CommRingCat.of k))).2 fun y => by
      change Smooth (Sigma.ι (fun _ : Y => Spec (CommRingCat.of k)) y ≫ (discretePoints k Y).hom)
      rw [show Sigma.ι (fun _ : Y => Spec (CommRingCat.of k)) y ≫ (discretePoints k Y).hom = 𝟙 _
        from pointInclusion_hom k y]
      infer_instance

attribute [local instance] smooth_discretePoints hasExt_differentialOperatorSheaf

/-- The value at `1` on each point of a map out of the structure sheaf. -/
def homToFibres {Y : Type u}
    (N : SheafOfModules.{u} (differentialOperatorSheaf (discretePoints k Y))) :
    (structureModule (discretePoints k Y) ⟶ N) →ₗ[k] ∀ y, (fibre k y).obj N where
  toFun f y := f.val.app (op (component k y))
    (show Γ((discretePoints k Y).left, component k y) from 1)
  map_add' _ _ := funext fun _ => rfl
  map_smul' _ _ := funext fun _ => rfl

/-- A map out of the structure sheaf is the same as a vector in each fibre. -/
theorem bijective_homToFibres {Y : Type u}
    (N : SheafOfModules.{u} (differentialOperatorSheaf (discretePoints k Y))) :
    Function.Bijective (homToFibres N) := by
  let := sectionsAlgebra (X := discretePoints k Y)
  let S : ∀ y, Γ((discretePoints k Y).left, component k y) ≃ k := fun y =>
    (Equiv.ofBijective _ (algebraMap_component_bijective k y)).symm
  have hgen : ∀ y (a : (fibre k y).obj (structureModule (discretePoints k Y))),
      a = S y a • (show (fibre k y).obj (structureModule (discretePoints k Y)) from
        (1 : Γ((discretePoints k Y).left, component k y))) := fun y a =>
    ((Equiv.ofBijective _ (algebraMap_component_bijective k y)).apply_symm_apply a).symm.trans
      (Algebra.algebraMap_eq_smul_one (S y a))
  let one : ∀ y, (fibre k y).obj (structureModule (discretePoints k Y)) := fun y =>
    (1 : Γ((discretePoints k Y).left, component k y))
  refine ⟨fun f g h => (fibresEquivalence k Y).functor.map_injective ?_, fun v => ?_⟩
  · funext y
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    change ((fibre k y).map f).hom a = ((fibre k y).map g).hom a
    rw [hgen y a]
    erw [map_smul, map_smul]
    exact congrArg _ (congrFun h y)
  · let φ : ∀ y, (fibre k y).obj (structureModule (discretePoints k Y)) →ₗ[k] (fibre k y).obj N :=
      fun y =>
      { toFun := fun a => S y a • v y
        map_add' := fun a b => by
          rw [← add_smul]
          congr 1
          refine (Equiv.symm_apply_eq _).2 ?_
          rw [Equiv.ofBijective_apply, map_add]
          exact (congrArg₂ (· + ·)
            ((Equiv.ofBijective _ (algebraMap_component_bijective k y)).apply_symm_apply a)
            ((Equiv.ofBijective _ (algebraMap_component_bijective k y)).apply_symm_apply b)).symm
        map_smul' := fun c a => by
          rw [RingHom.id_apply, smul_smul]
          congr 1
          refine (Equiv.symm_apply_eq _).2 ?_
          rw [Equiv.ofBijective_apply, map_mul]
          refine Eq.trans ?_ (congrArg (algebraMap k _ c * ·)
            ((Equiv.ofBijective _ (algebraMap_component_bijective k y)).apply_symm_apply a)).symm
          exact Algebra.smul_def c (show Γ((discretePoints k Y).left, component k y) from a) }
    let Φ : (fibresEquivalence k Y).functor.obj (structureModule (discretePoints k Y)) ⟶
        (fibresEquivalence k Y).functor.obj N := fun y => (ConcreteCategory.ofHom (φ y) :
      (fibre k y).obj (structureModule (discretePoints k Y)) ⟶ (fibre k y).obj N)
    refine ⟨(fibresEquivalence k Y).functor.preimage Φ, funext fun y => ?_⟩
    refine (congrArg (fun ψ : (fibresEquivalence k Y).functor.obj
        (structureModule (discretePoints k Y)) ⟶ (fibresEquivalence k Y).functor.obj N =>
      (ψ y).hom (one y)) ((fibresEquivalence k Y).functor.map_preimage Φ)).trans ?_
    change S y (1 : Γ((discretePoints k Y).left, component k y)) • v y = v y
    rw [show S y (1 : Γ((discretePoints k Y).left, component k y)) = 1 from
      (Equiv.symm_apply_eq _).2 (map_one (algebraMap k _)).symm, one_smul]

/-- The fibres of the underlying D-module. -/
abbrev fibreFamily (A : TorusSatakeCat k M) : TorusGrassmannianPoints k M → ModuleCat.{u} k :=
  (fibres k (TorusGrassmannianPoints k M)).obj A.obj

/-- The sum of the stalks maps to the family of stalks. -/
def sumToFibres (A : TorusSatakeCat k M) :
    (∐ ((TorusSatakeCat.stalks (k := k) (M := M)).obj A :
        TorusGrassmannianPoints k M → ModuleCat.{u} k)) ⟶
      ModuleCat.of k (∀ y, fibreFamily A y) :=
  Sigma.desc fun y => (ConcreteCategory.ofHom (LinearMap.single k (fun y => fibreFamily A y) y) :
    fibreFamily A y ⟶ ModuleCat.of k (∀ y, fibreFamily A y))

/-- For finite support the sum of the stalks is their product. -/
theorem isIso_sumToFibres (A : TorusSatakeCat k M) : IsIso (sumToFibres A) := by
  have hfin : {y | Nontrivial (fibreFamily A y)}.Finite := (finite_stalks A).2
  let c : ModuleCat.of k (DirectSum _ fun y => fibreFamily A y) ⟶
      ModuleCat.of k (∀ y, fibreFamily A y) := ModuleCat.ofHom (DFinsupp.coeFnLinearMap k)
  have : IsIso c := (ConcreteCategory.isIso_iff_bijective _).2 ⟨DFunLike.coe_injective, fun v =>
      ⟨DFinsupp.mk (β := fun y => fibreFamily A y) hfin.toFinset fun y => v y,
        funext fun y => by
          change DFinsupp.mk (β := fun y => fibreFamily A y) hfin.toFinset (fun y => v y) y = v y
          rw [DFinsupp.mk_apply]
          split_ifs with h
          · rfl
          · exact @Subsingleton.elim _ (not_nontrivial_iff_subsingleton.1 fun hn =>
              h (hfin.mem_toFinset.2 hn)) _ _⟩⟩
  have e : sumToFibres A = (ModuleCat.coprodIsoDirectSum.{u, u, u} (fibreFamily A)).hom ≫ c :=
    Sigma.hom_ext _ _ fun y => by
      refine (Sigma.ι_desc _ _).trans ?_
      erw [← Category.assoc, ModuleCat.ι_coprodIsoDirectSum_hom]
      refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun z => ?_)
      change Pi.single (M := fun y => (fibreFamily A y : Type u)) y v z = DFinsupp.single (β := fun y => fibreFamily A y) y v z
      rw [DFinsupp.single_eq_pi_single]
  rw [e]
  exact IsIso.comp_isIso' (Iso.isIso_hom _) this

/-- The map of families of fibres induced by a map of D-modules. -/
def fibresMap {A B : TorusSatakeCat k M} (f : A ⟶ B) :
    ModuleCat.of k (∀ y, fibreFamily A y) ⟶ ModuleCat.of k (∀ y, fibreFamily B y) :=
  ModuleCat.ofHom (LinearMap.pi fun y =>
    ((fibres k (TorusGrassmannianPoints k M)).map f.hom y).hom ∘ₗ LinearMap.proj y)

/-- Passing from the sum of the stalks to their family commutes with maps. -/
theorem sumToFibres_natural {A B : TorusSatakeCat k M} (f : A ⟶ B) :
    TorusSatakeCat.deRhamCohomology.map f ≫ sumToFibres B = sumToFibres A ≫ fibresMap f := by
  refine Sigma.hom_ext _ _ fun y => ?_
  simp only [sumToFibres, TorusSatakeCat.deRhamCohomology]
  erw [Sigma.ι_map_assoc, Sigma.ι_desc, Sigma.ι_desc_assoc]
  refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun z => ?_)
  change Pi.single (M := fun z => (fibreFamily B z : Type u)) y
      (((fibres k (TorusGrassmannianPoints k M)).map f.hom y).hom v) z =
    ((fibres k (TorusGrassmannianPoints k M)).map f.hom z).hom
      (Pi.single (M := fun z => (fibreFamily A z : Type u)) y v z)
  exact Pi.apply_single (fun z w => ((fibres k (TorusGrassmannianPoints k M)).map f.hom z).hom w)
    (fun z => map_zero _) y v z |>.symm

/-- Degree-zero de Rham cohomology of a D-module as the family of its fibres. -/
def extEquiv [CharZero k] (A : TorusSatakeCat k M) :
    Ext (structureModule (discretePoints k (TorusGrassmannianPoints k M))) A.obj 0 ≃ₗ[k]
      ∀ y, fibreFamily A y :=
  Ext.linearEquiv₀.trans
    (LinearEquiv.ofBijective (homToFibres A.obj) (bijective_homToFibres A.obj))

/-- The identification with the family of fibres commutes with maps. -/
theorem extEquiv_natural [CharZero k] {A B : TorusSatakeCat k M} (f : A ⟶ B) :
    fibresMap f ≫ (extEquiv B).symm.toModuleIso.hom =
      (extEquiv A).symm.toModuleIso.hom ≫ (ClassicalLanglands.deRhamCohomology
        (discretePoints k (TorusGrassmannianPoints k M)) 0).map f.hom := by
  refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  obtain ⟨x, rfl⟩ := (extEquiv A).surjective v
  obtain ⟨g, rfl⟩ := Ext.addEquiv₀.symm.surjective x
  refine (extEquiv B).injective ?_
  change extEquiv B ((extEquiv B).symm ((fibresMap f).hom (extEquiv A (Ext.mk₀ g)))) =
    extEquiv B (((extEquiv A).symm (extEquiv A (Ext.mk₀ g))).comp (Ext.mk₀ f.hom) (add_zero 0))
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, Ext.mk₀_comp_mk₀]
  have hmk : ∀ {N : SheafOfModules.{u} (differentialOperatorSheaf
      (discretePoints k (TorusGrassmannianPoints k M)))}
      (h : structureModule (discretePoints k (TorusGrassmannianPoints k M)) ⟶ N),
      Ext.linearEquiv₀ (R := k) (Ext.mk₀ h) = h := fun h => Ext.homEquiv₀.apply_symm_apply h
  refine ((congrArg (fibresMap f).hom (congrArg (homToFibres A.obj) (hmk g))).trans ?_).trans
    (congrArg (homToFibres B.obj) (hmk (g ≫ f.hom))).symm
  rfl

/-- The sum of the stalks is de Rham cohomology in degree zero of the D-module, `Hom_D(O, A)`. -/
theorem nonempty_deRhamCohomology_iso [CharZero k] :
    Nonempty (TorusSatakeCat.deRhamCohomology (k := k) (M := M) ≅
      (IsTorusSatakeObject k M).ι ⋙ ClassicalLanglands.deRhamCohomology
        (discretePoints k (TorusGrassmannianPoints k M)) 0) :=
  ⟨NatIso.ofComponents (fun A => @asIso _ _ _ _ (sumToFibres A) (isIso_sumToFibres A) ≪≫
    (extEquiv A).symm.toModuleIso) fun {A B} f => by
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (sumToFibres_natural f)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (extEquiv_natural f)).trans
          (Category.assoc _ _ _).symm)))⟩

end DeRham

/-! ### Comparison with coherent D-modules -/

section Coherent

open ClassicalLanglands DerivedGeometry Opposite

attribute [local instance] sectionsAlgebra operatorsRing

/-- On a rational point the sections of a D-module are finitely generated over the differential
operators exactly when the fibre is finite-dimensional. -/
theorem finite_sections_iff {Y : Type u}
    (N : SheafOfModules.{u} (differentialOperatorSheaf (discretePoints k Y))) (y : Y) :
    Module.Finite (differentialOperatorsOn (discretePoints k Y) (component k y))
        (dSections N (component k y)) ↔ Module.Finite k ((fibre k y).obj N) := by
  let S := differentialOperatorsOn (discretePoints k Y) (component k y)
  let V := ((fibre k y).obj N : ModuleCat.{u} k)
  let D := dSections N (component k y)
  constructor
  · intro h
    obtain ⟨T, hT, ht⟩ := Submodule.fg_def.1 (Module.Finite.fg_top (R := S) (M := D))
    refine ⟨Submodule.fg_def.2 ⟨(show Set V from T), hT, eq_top_iff.2 fun v _ => ?_⟩⟩
    have hv : (show D from v) ∈ Submodule.span S T := by rw [ht]; trivial
    refine Submodule.span_induction
      (p := fun (x : D) _ => (show V from x) ∈ Submodule.span k (show Set V from T))
      (fun x hx => Submodule.subset_span hx) (zero_mem _) (fun x z _ _ hx hz => add_mem hx hz)
      (fun P x _ hx => ?_) hv
    have hP : (show V from P • x) = operatorValue k y P • (show V from x) :=
      smul_eq_operatorValue_smul k N P x
    exact hP ▸ Submodule.smul_mem _ (operatorValue k y P) hx
  · intro h
    obtain ⟨T, hT, ht⟩ := Submodule.fg_def.1 (Module.Finite.fg_top (R := k) (M := V))
    refine ⟨Submodule.fg_def.2 ⟨(show Set D from T), hT, eq_top_iff.2 fun v _ => ?_⟩⟩
    have hv : (show V from v) ∈ Submodule.span k (show Set V from T) := by erw [ht]; trivial
    exact Submodule.span_induction
      (p := fun (x : V) _ => (show D from x) ∈ Submodule.span S (show Set D from T))
      (fun x hx => Submodule.subset_span hx) (zero_mem _) (fun x z _ _ hx hz => add_mem hx hz)
      (fun c x _ hx => Submodule.smul_mem _ (algebraMap k S c) hx) hv

/-- An object of the category is locally finitely generated over the differential operators, as
a coherent D-module is. -/
theorem exists_affine_finite_sections (A : TorusSatakeCat k M)
    (x : (discretePoints k (TorusGrassmannianPoints k M)).left) :
    ∃ U : (discretePoints k (TorusGrassmannianPoints k M)).left.Opens, x ∈ U ∧ IsAffineOpen U ∧
      Module.Finite (differentialOperatorsOn (discretePoints k (TorusGrassmannianPoints k M)) U)
        (dSections A.obj U) := by
  obtain ⟨y, hy⟩ := exists_mem_component k x
  exact ⟨component k y, hy, isAffineOpen_opensRange _,
    (finite_sections_iff A.obj y).2 ((finite_stalks A).1 y)⟩

end Coherent

end LanglandsStatement.Satake.TorusTests

end
