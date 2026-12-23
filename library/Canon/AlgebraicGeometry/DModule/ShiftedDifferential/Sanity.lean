import Canon.AlgebraicGeometry.DModule.ShiftedDifferential
import Canon.AlgebraicGeometry.Group.FiniteFlat.Order
import Canon.AlgebraicGeometry.Spectral.FormalGroup.Completion
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
import Mathlib.Tactic.FinCases

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Opposite
  Simplicial SSet TypeCat ZeroObject AlgebraicGeometry

namespace ShiftedDifferentialSanity

section Convention

open Functor

/-- Agreement: an exact functor `F` has `F.mapDerivedCategory` as both its right and its left
derived reading (the derived functor of an exact functor is computed termwise). -/
theorem mapDerivedCategory_isDerivedFunctorOf {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] (F : A ⥤ B)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    F.mapDerivedCategory.IsDerivedFunctorOf F .right ∧
      F.mapDerivedCategory.IsDerivedFunctorOf F .left := by
  dsimp only [Functor.IsDerivedFunctorOf]
  exact ⟨⟨_, isRightDerivedFunctor_of_inverts _ _ F.mapDerivedCategoryFactors⟩,
    ⟨_, isLeftDerivedFunctor_of_inverts _ _ F.mapDerivedCategoryFactors⟩⟩

/-- Non-instance: the zero functor `D(ℚ) ⥤ D(ℚ)` is not the right derived reading of the identity
of `ℚ`-modules: it would make `ℚ[0]` zero in `D(ℚ)`, and `H⁰(ℚ[0]) = ℚ`. -/
theorem not_isDerivedFunctorOf_zero_id [HasDerivedCategory.{w} (ModuleCat.{0} ℚ)] :
    ¬ ((Functor.const (DerivedCategory (ModuleCat.{0} ℚ))).obj
      (0 : DerivedCategory (ModuleCat.{0} ℚ))).IsDerivedFunctorOf (𝟭 (ModuleCat.{0} ℚ)) .right := by
  dsimp only [Functor.IsDerivedFunctorOf]
  rintro ⟨α, hα⟩
  have hF : (HomologicalComplex.quasiIso (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).IsInvertedBy
      ((𝟭 (ModuleCat.{0} ℚ)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) := by
    intro X Y f hf
    have : QuasiIso f := hf
    have : QuasiIso (((𝟭 (ModuleCat.{0} ℚ)).mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
      infer_instance
    exact (inferInstance : IsIso (DerivedCategory.Q.map
      (((𝟭 (ModuleCat.{0} ℚ)).mapHomologicalComplex (ComplexShape.up ℤ)).map f)))
  have : IsIso α := Functor.isIso_of_isRightDerivedFunctor_of_inverts _ α hF
  let K := (HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).obj
    (ModuleCat.of ℚ ℚ)
  have h0 : IsZero (DerivedCategory.Q.obj
      (((𝟭 (ModuleCat.{0} ℚ)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) :=
    (isZero_zero (DerivedCategory (ModuleCat.{0} ℚ))).of_iso (asIso (α.app K))
  have h0' : IsZero (DerivedCategory.Q.obj K) :=
    h0.of_iso (DerivedCategory.Q.mapIso
      ((Functor.mapHomologicalComplexIdIso (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).app K)).symm
  have h1 : IsZero (K.homology 0) :=
    ((DerivedCategory.homologyFunctor _ 0).map_isZero h0').of_iso
      ((DerivedCategory.homologyFunctorFactors _ 0).app K).symm
  have h2 : IsZero (ModuleCat.of ℚ ℚ) :=
    h1.of_iso (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 _).symm
  have h3 := congrArg (fun f => f.hom (1 : ℚ)) (h2.eq_of_src (𝟙 _) 0)
  simp only [ModuleCat.hom_id, LinearMap.id_coe, _root_.id_eq, ModuleCat.hom_zero,
    LinearMap.zero_apply, one_ne_zero] at h3

end Convention

section Completion

variable (k : Type u) [Field k]

/-- `V0^∧(k[ε])` for `V = k` is nontrivial: `φ ↦ φ(1) ε` is a first-order point of the
completion (the formal neighbourhood, not the origin alone). -/
theorem nontrivial_formalCompletionAtZero_dualNumber :
    Nontrivial ((formalCompletionAtZero k k).obj (CommAlgCat.of k (DualNumber k))) := by
  have hε : (DualNumber.eps : DualNumber k) ∈ (nilradical (DualNumber k)).restrictScalars k := by
    show (DualNumber.eps : DualNumber k) ∈ nilradical (DualNumber k)
    exact mem_nilradical.mpr ⟨2, by rw [pow_two, DualNumber.eps_mul_eps]⟩
  let x : Module.Dual k k →ₗ[k] (nilradical (DualNumber k)).restrictScalars k :=
    (Module.Dual.eval k k 1).smulRight ⟨DualNumber.eps, hε⟩
  have hx : x ≠ 0 := fun h => by
    have h2 := congrArg
      (fun g : Module.Dual k k →ₗ[k] (nilradical (DualNumber k)).restrictScalars k =>
        TrivSqZeroExt.snd ((g LinearMap.id : (nilradical (DualNumber k)).restrictScalars k) :
          DualNumber k)) h
    simp only [LinearMap.coe_smulRight, Module.Dual.eval_apply, LinearMap.id_coe, _root_.id_eq,
      one_smul, DualNumber.snd_eps, LinearMap.zero_apply, ZeroMemClass.coe_zero,
      TrivSqZeroExt.snd_zero, one_ne_zero, x] at h2
  exact ⟨⟨x, 0, hx⟩⟩

/-- Non-instance: over the reduced ring `k`, `V0^∧(k)` has only the origin (the completion is not
all of `V`). -/
theorem subsingleton_formalCompletionAtZero_self (V : Type u) [AddCommGroup V] [Module k V] :
    Subsingleton ((formalCompletionAtZero k V).obj (CommAlgCat.of k k)) :=
  ⟨fun (x y : Module.Dual k V →ₗ[k] (nilradical k).restrictScalars k) =>
    LinearMap.ext fun φ => Subtype.ext ((IsReduced.eq_zero _ (mem_nilradical.mp (x φ).2)).trans
      (IsReduced.eq_zero _ (mem_nilradical.mp (y φ).2)).symm)⟩

/-- Degenerate: for `V = 0` the completion is the trivial group over every `k`-algebra. -/
theorem subsingleton_formalCompletionAtZero_punit (A : CommAlgCat.{u} k) :
    Subsingleton ((formalCompletionAtZero k PUnit.{u + 1}).obj A) :=
  ⟨fun (x y : Module.Dual k PUnit.{u + 1} →ₗ[k] (nilradical A).restrictScalars k) =>
    LinearMap.ext fun φ => by
      have hφ : φ = 0 := LinearMap.ext fun v => by
        rw [Subsingleton.elim v 0, map_zero, LinearMap.zero_apply]
      rw [hφ, map_zero, map_zero]⟩

/-- The vector group `Spec Sym(M)` over `Spec k` (for `M = V^*` it is `V`), built as
`GroupScheme.Ga` is, from the Hopf algebra `Sym(M)` with primitive generators. -/
noncomputable def vectorGroup (M : Type u) [AddCommGroup M] [Module k M] :
    CommGrp (Over (Spec (.of k))) :=
  ⟨(Spec (.of (SymmetricAlgebra k M))).asOver (Spec (.of k))⟩

variable {k} in
/-- `SymmetricAlgebra.lift` carries the sum of linear maps `M → B` to the convolution
product of algebra maps `Sym(M) → B` (every generator is primitive). -/
noncomputable def symmetricAlgebraLiftConv {M : Type u} [AddCommGroup M] [Module k M]
    (B : Type u) [CommRing B] [Algebra k B] :
    Multiplicative (M →ₗ[k] B) ≃* WithConv (SymmetricAlgebra k M →ₐ[k] B) where
  toFun φ := WithConv.toConv (SymmetricAlgebra.lift φ.toAdd)
  invFun f := Multiplicative.ofAdd (SymmetricAlgebra.lift.symm f.ofConv)
  left_inv φ := by simp only [Equiv.symm_apply_apply, ofAdd_toAdd]
  right_inv f := by simp only [toAdd_ofAdd, Equiv.apply_symm_apply, WithConv.toConv_ofConv]
  map_mul' φ ψ := by
    apply WithConv.ext
    apply SymmetricAlgebra.algHom_ext
    ext m
    simp only [toAdd_mul, SymmetricAlgebra.lift_comp_ι, LinearMap.add_apply,
      LinearMap.coe_comp, LinearMap.coe_coe, Function.comp_apply, AlgHom.convMul_apply,
      SymmetricAlgebra.comul_ι, map_add, Algebra.TensorProduct.lift_tmul,
      SymmetricAlgebra.lift_ι_apply, map_one, mul_one, one_mul]

variable {k} in
/-- The `B`-points of the vector group `Spec Sym(M)` are the linear maps `M → B`, with
the sum going to the group law. -/
noncomputable def vectorGroupPointsEquiv (M : Type u) [AddCommGroup M] [Module k M]
    (B : CommAlgCat.{u} k) :
    Multiplicative (M →ₗ[k] B) ≃* (Scheme.groupPoints (vectorGroup k M).X).obj B :=
  (symmetricAlgebraLiftConv B).trans Spec.mapMulEquiv

variable {k} in
/-- `vectorGroupPointsEquiv` is natural in `B`. -/
theorem vectorGroupPointsEquiv_natural {M : Type u} [AddCommGroup M] [Module k M]
    {B C : CommAlgCat.{u} k} (f : B ⟶ C) (φ : M →ₗ[k] B) :
    ((Scheme.groupPoints (vectorGroup k M).X).map f).hom
        (vectorGroupPointsEquiv M B (.ofAdd φ)) =
      vectorGroupPointsEquiv M C (.ofAdd (f.hom.toLinearMap ∘ₗ φ)) := by
  apply Over.OverMorphism.ext
  have h : (f.hom.comp (SymmetricAlgebra.lift φ) : SymmetricAlgebra k M →ₐ[k] C) =
      SymmetricAlgebra.lift (f.hom.toLinearMap ∘ₗ φ) :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun m => by
      simp only [LinearMap.coe_comp, LinearMap.coe_coe, AlgHom.coe_comp, Function.comp_apply,
        SymmetricAlgebra.lift_ι_apply, SymmetricAlgebra.lift_comp_ι, AlgHom.coe_toLinearMap])
  show (Spec.map (CommRingCat.ofHom f.hom.toRingHom) : Spec (.of C) ⟶ Spec (.of B)) ≫
      Spec.map (CommRingCat.ofHom (SymmetricAlgebra.lift φ).toRingHom) =
    Spec.map (CommRingCat.ofHom (SymmetricAlgebra.lift (f.hom.toLinearMap ∘ₗ φ)).toRingHom)
  rw [← Spec.map_comp, ← h]
  rfl

variable {k} in
/-- A point `φ : M → B` of `Spec Sym(M)` is the identity modulo nilpotents exactly when
it takes values in `nil B`. -/
theorem vectorGroupPointsEquiv_mem_ker_iff {M : Type u} [AddCommGroup M] [Module k M]
    (B : CommAlgCat.{u} k) (φ : M →ₗ[k] B) :
    vectorGroupPointsEquiv M B (.ofAdd φ) ∈
        ((Scheme.groupPoints (vectorGroup k M).X).map (Scheme.nilReduction B)).hom.ker ↔
      ∀ m, φ m ∈ nilradical B := by
  rw [MonoidHom.mem_ker, vectorGroupPointsEquiv_natural, MulEquiv.map_eq_one_iff, ofAdd_eq_one,
    LinearMap.ext_iff]
  exact forall_congr' fun m => Ideal.Quotient.eq_zero_iff_mem

variable {k} in
/-- `Hom_k(M, nil B) ≃+ Ĝ(B)` for the vector group `G = Spec Sym(M)`. -/
noncomputable def vectorGroupFormalCompletionEquiv {M : Type u} [AddCommGroup M] [Module k M]
    (B : CommAlgCat.{u} k) :
    (M →ₗ[k] (nilradical B).restrictScalars k) ≃+
      Additive ((Scheme.formalCompletion (vectorGroup k M).X).obj B) where
  toFun x := .ofMul ⟨vectorGroupPointsEquiv M B (.ofAdd (Submodule.subtype _ ∘ₗ x)),
    (vectorGroupPointsEquiv_mem_ker_iff B _).2 fun m => (x m).2⟩
  invFun y := LinearMap.codRestrict _ ((vectorGroupPointsEquiv M B).symm y.toMul.1).toAdd
    fun m => (vectorGroupPointsEquiv_mem_ker_iff B _).1
      (by rw [ofAdd_toAdd, MulEquiv.apply_symm_apply]; exact y.toMul.2) m
  left_inv x := LinearMap.ext fun m => Subtype.ext (by
    change ((vectorGroupPointsEquiv M B).symm
      (vectorGroupPointsEquiv M B (.ofAdd (Submodule.subtype _ ∘ₗ x)))).toAdd m = _
    rw [MulEquiv.symm_apply_apply]
    rfl)
  right_inv y := by
    apply Additive.toMul.injective
    apply Subtype.ext
    change vectorGroupPointsEquiv M B
      (.ofAdd (Submodule.subtype _ ∘ₗ LinearMap.codRestrict _ _ _)) = y.toMul.1
    exact (congrArg (fun φ => vectorGroupPointsEquiv M B (.ofAdd φ))
      (LinearMap.subtype_comp_codRestrict _ _ _)).trans
        ((vectorGroupPointsEquiv M B).apply_symm_apply _)
  map_add' x y := by
    apply Additive.toMul.injective
    apply Subtype.ext
    change vectorGroupPointsEquiv M B (.ofAdd (Submodule.subtype _ ∘ₗ (x + y))) =
      vectorGroupPointsEquiv M B (.ofAdd (Submodule.subtype _ ∘ₗ x)) *
        vectorGroupPointsEquiv M B (.ofAdd (Submodule.subtype _ ∘ₗ y))
    rw [← map_mul, LinearMap.comp_add, ofAdd_add]

/-- Agreement (ht-def-algebroid-formal-group): `V0^∧` is the library's formal completion
`Scheme.formalCompletion` of the vector group `V = Spec Sym(V^*)` at its identity:
`V0^∧(B) ≃+ Additive Ĝ(B)` for every `k`-algebra `B`, naturally in `B`. -/
theorem formalCompletionAtZero_addEquiv_formalCompletion (V : Type u) [AddCommGroup V]
    [Module k V] :
    ∃ e : ∀ B : CommAlgCat.{u} k, (formalCompletionAtZero k V).obj B ≃+
        Additive ((Scheme.formalCompletion (vectorGroup k (Module.Dual k V)).X).obj B),
      ∀ {B C : CommAlgCat.{u} k} (f : B ⟶ C) (x : (formalCompletionAtZero k V).obj B),
        e C ((formalCompletionAtZero k V).map f x) =
          .ofMul ((Scheme.formalCompletion (vectorGroup k (Module.Dual k V)).X).map f
            (e B x).toMul) := by
  refine ⟨vectorGroupFormalCompletionEquiv, fun {B C} f x => ?_⟩
  apply Additive.toMul.injective
  apply Subtype.ext
  change vectorGroupPointsEquiv _ C (.ofAdd _) =
    ((Scheme.groupPoints (vectorGroup k (Module.Dual k V)).X).map f).hom
      (vectorGroupPointsEquiv _ B (.ofAdd _))
  rw [vectorGroupPointsEquiv_natural]
  rfl

end Completion

section Neighborhood

namespace AffineScheme

/-- The affine line `𝔸¹` as a prestack, `S ↦ Γ(S, O_S)`. -/
noncomputable abbrev affineLine : AffineScheme.{u}ᵒᵖ ⥤ Type u where
  obj S := AffineScheme.Γ.obj S
  map g := ↾fun a => AffineScheme.Γ.map g a
  map_id S := by
    ext a
    simp only [CategoryTheory.Functor.map_id, CommRingCat.hom_id, RingHom.id_apply, hom_ofHom,
      Fun.toFun_apply, Fun.coe_mk, id_apply]
  map_comp g g' := by
    ext a
    simp only [Functor.map_comp, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
      hom_ofHom, Fun.toFun_apply, Fun.coe_mk, comp_apply]

open AlgebraicGeometry.AffineScheme

/-- Characterisation: on `𝔸¹`, `(e, 0)` is a point of `V<2>(S)` for every nilpotent `e`: the
formal neighbourhood contains first-order off-diagonal points, not only the diagonal. -/
theorem mem_diagonalNeighborhood_of_isNilpotent {S : AffineScheme.{u}}
    (e : affineLine.obj (op S)) (he : IsNilpotent e) :
    (![e, 0] : Fin 2 → affineLine.obj (op S)) ∈
      (diagonalNeighborhood affineLine 2).obj (op S) := by
  show ∀ ⦃T : AffineScheme.{u}⦄ (g : T ⟶ S), _ → _
  intro T g hT
  have : _root_.IsReduced Γ(T.obj, ⊤) := inferInstance
  have : _root_.IsReduced (AffineScheme.Γ.obj (op T)) := this
  have h0 : AffineScheme.Γ.map g.op e = 0 :=
    IsReduced.eq_zero _ (he.map (AffineScheme.Γ.map g.op).hom)
  refine ⟨0, funext fun i => ?_⟩
  fin_cases i
  · exact h0.symm
  · exact (map_zero (AffineScheme.Γ.map g.op).hom).symm

/-- Non-instance: at a reduced `S`, a point `(a, b)` of `V<2>(S)` on `𝔸¹` is diagonal: the
neighbourhood is not all of `𝔸¹ × 𝔸¹`. -/
theorem eq_of_mem_diagonalNeighborhood {S : AffineScheme.{u}} [IsReduced S.obj]
    (a b : affineLine.obj (op S))
    (h : (![a, b] : Fin 2 → affineLine.obj (op S)) ∈
      (diagonalNeighborhood affineLine 2).obj (op S)) : a = b := by
  have h' : ∀ ⦃T : AffineScheme.{u}⦄ (g : T ⟶ S), IsReduced T.obj →
      (power affineLine 2).map g.op ![a, b] ∈ Set.range ((diagonal affineLine 2).app (op T)) := h
  obtain ⟨y, hy⟩ := h' (𝟙 S) inferInstance
  have e : ∀ x : affineLine.obj (op S), affineLine.map (𝟙 S).op x = x := fun x => by
    simp only [op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id, RingHom.id_apply,
      ofHom_apply]
  calc a = affineLine.map (𝟙 S).op a := (e a).symm
    _ = y := (congrFun hy 0).symm
    _ = affineLine.map (𝟙 S).op b := congrFun hy 1
    _ = b := e b

/-- Degenerate: `V<1>` is all of `Y¹` (characterisation 2, `V<1> ≅ Y`): the diagonal
`Y → Y¹` is bijective, so every point of `Y¹` is diagonal at every reduced affine. -/
theorem diagonalNeighborhood_one (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) :
    diagonalNeighborhood Y 1 = ⊤ := by
  ext S y
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  show ∀ ⦃T : AffineScheme.{u}⦄ (g : T ⟶ S.unop), _ → _
  intro T g _
  exact ⟨Y.map g.op (y 0), funext fun i => by rw [Subsingleton.elim i 0]; rfl⟩

/-- Characterisation: the structure maps of the groupoid `V<•>` are compatible with the
projections: `p₁ ∘ p₁₂ = p₁`, `p₁ ∘ p₂₃ = p₂`, `p₂ ∘ p₁₃ = p₃`. -/
theorem eval_proj (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) :
    diagonalNeighborhood.proj Y (![0, 1] : Fin 2 → Fin 3) ≫ diagonalNeighborhood.eval Y 0 =
        diagonalNeighborhood.eval Y 0 ∧
      diagonalNeighborhood.proj Y (![1, 2] : Fin 2 → Fin 3) ≫ diagonalNeighborhood.eval Y 0 =
        diagonalNeighborhood.eval Y 1 ∧
      diagonalNeighborhood.proj Y (![0, 2] : Fin 2 → Fin 3) ≫ diagonalNeighborhood.eval Y 1 =
        diagonalNeighborhood.eval Y 2 :=
  ⟨rfl, rfl, rfl⟩

end AffineScheme

end Neighborhood

section Flat

/-- Evaluating a curried map. -/
theorem lift_curry_ev {A Y X : SSet.{u}} (g : Y ⟶ A) (f : A ⊗ Y ⟶ X) :
    lift g (curry f) ≫ (ihom.ev A).app X = lift g (𝟙 Y) ≫ f := by
  calc lift g (curry f) ≫ (ihom.ev A).app X
        = (lift g (𝟙 Y) ≫ (A ◁ curry f)) ≫ (ihom.ev A).app X := by
          rw [lift_whiskerLeft, Category.id_comp]
    _ = lift g (𝟙 Y) ≫ f := by rw [Category.assoc, whiskerLeft_curry_ihom_ev_app]

/-- Maps into a simplicial set with subsingleton simplices agree. -/
theorem subsingleton_hom_of {W X : SSet.{u}} (h : ∀ n, Subsingleton (X.obj n)) :
    Subsingleton (W ⟶ X) :=
  ⟨fun _ _ => NatTrans.ext (funext fun n =>
    ConcreteCategory.ext_apply fun _ => @Subsingleton.elim _ (h n) _ _)⟩

/-- The empty prestack. -/
noncomputable abbrev emptyPrestack : AffineScheme.{u}ᵒᵖ ⥤ Type u := (Functor.const _).obj PEmpty

variable {V : SSet.{u + 1}} {μ : V.MonoidalData} {Q : AffineQCoh.{w} V μ}
  {D : AffineIndCoh.{w} AffineScheme.{u} V μ} (A : AffineQCohAction Q D) (ω : D.DualizingSheaf)

/-- At a reduced affine `S`, `Y(S) → Y_dR(S) = Y(S_red)` is a bijection (`S_red = S`). -/
theorem toDeRham_app_bijective (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) (S : AffineScheme.{u})
    [IsReduced S.obj] : Function.Bijective ((AffineScheme.toDeRham Y).app (op S)) := by
  have : _root_.IsReduced (AffineScheme.Γ.obj (op S)) :=
    (inferInstance : _root_.IsReduced Γ(S.obj, ⊤))
  have hR : IsIso (CommRingCat.toReduction.app (AffineScheme.Γ.obj (op S))) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨fun a b h => ?_, Ideal.Quotient.mk_surjective⟩
    have h' := Ideal.Quotient.eq.mp h
    rw [nilradical_eq_zero, Ideal.zero_eq_bot, Ideal.mem_bot, sub_eq_zero] at h'
    exact h'
  have h2 : IsIso ((AffineScheme.ringPrecompMap CommRingCat.toReduction Y).app (op S)) := by
    change IsIso (Y.map ((AffineScheme.equivCommRingCat.inverse.map
      (CommRingCat.toReduction.app (unop (AffineScheme.equivCommRingCat.functor.obj S))).op).op))
    have : IsIso (CommRingCat.toReduction.app
      (unop (AffineScheme.equivCommRingCat.functor.obj S))) := hR
    infer_instance
  have h1 : IsIso ((AffineScheme.ringPrecompId Y).hom.app (op S)) := inferInstance
  have h : (AffineScheme.toDeRham Y).app (op S) = (AffineScheme.ringPrecompId Y).hom.app (op S) ≫
      (AffineScheme.ringPrecompMap CommRingCat.toReduction Y).app (op S) := rfl
  rw [h]
  exact ((isIso_iff_bijective _).mp h2).comp ((isIso_iff_bijective _).mp h1)

/-- Characterisation: the completion map `f̂ : Y → Z^∧_Y = Y_dR ×_{Z_dR} Z` is injective at every
reduced affine `S` (its first leg is `Y(S) → Y(S_red) = Y(S)`), whatever `f` is; the image-style
completion (a sub-prestack of `Z`) fails this for `f : Y → pt`. -/
theorem toFormalCompletion_app_injective {Y Z : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y ⟶ Z)
    (S : AffineScheme.{u}) [IsReduced S.obj] :
    Function.Injective ((AffineScheme.toFormalCompletion f).app (op S)) := by
  intro a b h
  have e : ∀ y, (pullback.fst (Functor.whiskerLeft _ f : AffineScheme.deRham Y ⟶ _)
      (AffineScheme.toDeRham Z)).app (op S) ((AffineScheme.toFormalCompletion f).app (op S) y) =
      (AffineScheme.toDeRham Y).app (op S) y := fun y =>
    congrFun (congrArg (fun g => (g.app (op S) : Y.obj (op S) → _))
      (pullback.lift_fst (AffineScheme.toDeRham Y) f _)) y
  exact (toDeRham_app_bijective Y S).1 ((e a).symm.trans ((congrArg _ h).trans (e b)))

/-- The point prestack `pt` and the map `Y → pt`. -/
noncomputable abbrev toPointPrestack (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) :
    Y ⟶ (Functor.const AffineScheme.{u}ᵒᵖ).obj PUnit.{u + 1} where
  app _ := ↾fun _ => PUnit.unit

/-- Test (BSV §18.1.2, `pt^∧_Y = Y_dR`): for `f : 𝔸¹ → pt` and a reduced affine `S` with
`Γ(S) ≠ 0`, the completion `pt^∧_{𝔸¹}(S) = 𝔸¹(S_red) = Γ(S)` is not a point (the image of `f`,
`pt`, would be). -/
theorem not_subsingleton_relativeDeRham_affineLine (S : AffineScheme.{u}) [IsReduced S.obj]
    [Nontrivial (AffineScheme.Γ.obj (op S))] :
    ¬ Subsingleton
      ((AffineScheme.relativeDeRham (toPointPrestack AffineScheme.affineLine)).obj (op S)) := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne (AffineScheme.Γ.obj (op S))
  exact (toFormalCompletion_app_injective (toPointPrestack AffineScheme.affineLine) S).ne hab
    (@Subsingleton.elim _ h _ _)

/-- Characterisation: every `F ∈ QC(Y)` and `M ∈ QC^!(Z^∧_Y)` with an equivalence
`φ : Υ_Y F ≃ f̂^! M` (a map from the walking isomorphism) is an object of `Flat(Y/Z)` with
underlying `F` and `M`. -/
theorem relativeFlat_exists_of_equiv {Y Z : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y ⟶ Z)
    (F : Δ[0] ⟶ Q.qcoh Y) (M : Δ[0] ⟶ D.qcohShriek (AffineScheme.relativeDeRham f))
    (φ : coherentIso.{u + 1} ⟶ D.qcohShriek Y)
    (h₀ : const coherentIso.x₀ ≫ φ = F ≫ A.upsilon Y ω)
    (h₁ : const coherentIso.x₁ ≫ φ = M ≫ D.shriekPrestack (AffineScheme.toFormalCompletion f)) :
    ∃ x : Δ[0] ⟶ A.relativeFlat ω f, x ≫ AffineQCohAction.relativeFlat.oblv A ω f = F ∧
      x ≫ AffineQCohAction.relativeFlat.toCompletion A ω f = M := by
  refine ⟨pullback.lift (curry (fst _ _ ≫ φ)) (lift F M) ?_, ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, tensorHom_fst, lift_fst_assoc]
      rw [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id, lift_curry_ev,
        lift_fst_assoc, h₀]
    · simp only [Category.assoc, lift_snd, tensorHom_snd, lift_snd_assoc]
      rw [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id, lift_curry_ev,
        lift_fst_assoc, h₁]
  · dsimp only [AffineQCohAction.relativeFlat.oblv]
    exact (pullback.lift_snd_assoc _ _ _ _).trans (lift_fst _ _)
  · dsimp only [AffineQCohAction.relativeFlat.toCompletion]
    exact (pullback.lift_snd_assoc _ _ _ _).trans (lift_snd _ _)

/-- Degenerate: over the empty prestack, `Flat(∅/Z)` is the point (`QC(∅)`, `QC^!(∅)` and
`QC^!(Z^∧_∅) = QC^!(∅)` are points; the completion `∅_dR ×_{Z_dR} Z` along `∅` is empty). -/
theorem relativeFlat_empty {Z : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : emptyPrestack.{u} ⟶ Z) :
    Subsingleton (Δ[0] ⟶ A.relativeFlat ω f) := by
  have hne : ∀ (S : AffineScheme.{u}ᵒᵖ)
      (z : (AffineScheme.relativeDeRham f).obj S), False := fun S z =>
    PEmpty.elim ((pullback.fst (Functor.whiskerLeft _ f : AffineScheme.deRham _ ⟶ _)
      (AffineScheme.toDeRham Z)).app S z)
  have h1 : ∀ n, Subsingleton ((D.qcohShriek emptyPrestack.{u}).obj n) := fun n =>
    ⟨fun α β => Subtype.ext (NatTrans.ext (funext fun i => PEmpty.elim i.2))⟩
  have h2 : ∀ n, Subsingleton ((Q.qcoh emptyPrestack.{u}).obj n) := fun n =>
    ⟨fun α β => Subtype.ext (NatTrans.ext (funext fun i => PEmpty.elim i.2))⟩
  have h3 : ∀ n, Subsingleton
      ((D.qcohShriek (AffineScheme.relativeDeRham f)).obj n) := fun n =>
    ⟨fun α β => Subtype.ext (NatTrans.ext (funext fun i => (hne i.1 i.2).elim))⟩
  refine ⟨fun a b => pullback.hom_ext ?_ ?_⟩
  · apply uncurry_injective
    exact (subsingleton_hom_of h1).elim _ _
  · apply CartesianMonoidalCategory.hom_ext
    · exact (subsingleton_hom_of h2).elim _ _
    · exact (subsingleton_hom_of h3).elim _ _

/-- Characterisation: objects of `H(Y)` are `(F, M, φ)` with `M` on the formal neighbourhood of
the diagonal of `Y × Y` and `φ : Υ_Y F ≃ Δ̂^! M`. -/
theorem shiftedDifferentialOperators_exists_of_equiv (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u)
    (F : Δ[0] ⟶ Q.qcoh Y)
    (M : Δ[0] ⟶ D.qcohShriek (AffineScheme.relativeDeRham (lift (𝟙 Y) (𝟙 Y) : Y ⟶ Y ⊗ Y)))
    (φ : coherentIso.{u + 1} ⟶ D.qcohShriek Y)
    (h₀ : const coherentIso.x₀ ≫ φ = F ≫ A.upsilon Y ω)
    (h₁ : const coherentIso.x₁ ≫ φ =
      M ≫ D.shriekPrestack (AffineScheme.toFormalCompletion (lift (𝟙 Y) (𝟙 Y) : Y ⟶ Y ⊗ Y))) :
    ∃ x : Δ[0] ⟶ A.shiftedDifferentialOperators ω Y,
      x ≫ AffineQCohAction.relativeFlat.oblv A ω (lift (𝟙 Y) (𝟙 Y) : Y ⟶ Y ⊗ Y) = F ∧
      x ≫ AffineQCohAction.relativeFlat.toCompletion A ω (lift (𝟙 Y) (𝟙 Y) : Y ⟶ Y ⊗ Y) = M :=
  relativeFlat_exists_of_equiv A ω _ F M φ h₀ h₁

/-- `!`-pullback is strictly contravariant, `(f ≫ g)^! = g^! ≫ f^!`. -/
theorem shriekPrestack_comp {Y Y' Y'' : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y'' ⟶ Y')
    (g : Y' ⟶ Y) : D.shriekPrestack (f ≫ g) = D.shriekPrestack g ≫ D.shriekPrestack f := by
  ext n α
  refine Subtype.ext (NatTrans.ext (funext fun i => ?_))
  have hw : AffineIndCoh.weightMap (f ≫ g) i = AffineIndCoh.weightMap f i ≫
      AffineIndCoh.weightMap g ((CategoryOfElements.map f).obj i) :=
    (nerveFunctor.map_comp (Over.post (CategoryOfElements.map f)).toCatHom
      (Over.post (CategoryOfElements.map g)).toCatHom).symm
  change _ ◁ AffineIndCoh.weightMap (f ≫ g) i ≫ α.1.app _ = _ ◁ _ ≫ _ ◁ _ ≫ α.1.app _
  exact (congrArg (fun w => _ ◁ w ≫ α.1.app ((CategoryOfElements.map (f ≫ g)).obj i)) hw).trans
    (whiskerLeft_comp_assoc _ _ _ _)

/-- `!`-pullback along the identity is the identity. -/
theorem shriekPrestack_id' (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) :
    D.shriekPrestack (𝟙 Y) = 𝟙 _ := by
  ext n α
  exact Subtype.ext (NatTrans.ext (funext fun i => rfl))

/-- Characterisation (induction along the diagonal neighbourhood): for every `F ∈ QC(Y)`,
`(F, p₁^!(Υ_Y F), id)` is an object of `H(Y)` with underlying `F`, where
`p₁ : (Y × Y)^∧_Y → Y × Y → Y` is the first projection and `p₁ ∘ Δ̂ = 𝟙_Y`. -/
theorem shiftedDifferentialOperators_exists_induced (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u)
    (F : Δ[0] ⟶ Q.qcoh Y) :
    ∃ x : Δ[0] ⟶ A.shiftedDifferentialOperators ω Y,
      x ≫ AffineQCohAction.relativeFlat.oblv A ω (lift (𝟙 Y) (𝟙 Y) : Y ⟶ Y ⊗ Y) = F ∧
      x ≫ AffineQCohAction.relativeFlat.toCompletion A ω (lift (𝟙 Y) (𝟙 Y) : Y ⟶ Y ⊗ Y) =
        F ≫ A.upsilon Y ω ≫ D.shriekPrestack (pullback.snd _ _ ≫ fst Y Y) := by
  have hp : AffineScheme.toFormalCompletion (lift (𝟙 Y) (𝟙 Y) : Y ⟶ Y ⊗ Y) ≫
      pullback.snd _ _ ≫ fst Y Y = 𝟙 Y :=
    (pullback.lift_snd_assoc _ _ _ _).trans (lift_fst _ _)
  have ht : ∀ x : Δ[0] ⟶ Δ[0], x = 𝟙 _ := fun x => stdSimplex.isTerminalObj₀.hom_ext _ _
  have hc : ∀ v : Δ[0] ⟶ coherentIso.{u + 1},
      v ≫ stdSimplex.isTerminalObj₀.from _ ≫ F ≫ A.upsilon Y ω = F ≫ A.upsilon Y ω := fun v =>
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ F ≫ A.upsilon Y ω) (ht _)).trans (Category.id_comp _))
  have hM : (F ≫ A.upsilon Y ω ≫ D.shriekPrestack (pullback.snd _ _ ≫ fst Y Y)) ≫
      D.shriekPrestack (AffineScheme.toFormalCompletion (lift (𝟙 Y) (𝟙 Y) : Y ⟶ Y ⊗ Y)) =
      F ≫ A.upsilon Y ω := by
    have e := (shriekPrestack_comp (D := D) _ _).symm.trans
      ((congrArg D.shriekPrestack hp).trans (shriekPrestack_id' Y))
    rw [Category.assoc, Category.assoc]
    exact (congrArg (fun g => F ≫ A.upsilon Y ω ≫ g) e).trans
      (congrArg (F ≫ ·) (Category.comp_id _))
  exact relativeFlat_exists_of_equiv A ω _ F _
    (stdSimplex.isTerminalObj₀.from _ ≫ F ≫ A.upsilon Y ω) (hc _) ((hc _).trans hM.symm)

/-- Degenerate: `H(∅)` is the point. -/
theorem shiftedDifferentialOperators_empty :
    Subsingleton (Δ[0] ⟶ A.shiftedDifferentialOperators ω emptyPrestack.{u}) :=
  relativeFlat_empty A ω _

end Flat

end ShiftedDifferentialSanity
