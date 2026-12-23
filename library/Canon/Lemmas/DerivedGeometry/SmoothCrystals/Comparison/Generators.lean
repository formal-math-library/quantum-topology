import Canon.Lemmas.DerivedGeometry.DGModule.ModulePairCycles
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Coordinates
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.LocalisationUniversal

/-!
# The generators of the crystal of the operators in coordinates

Let `R` be formally étale over a polynomial algebra and `y` a cycle over `1` of a resolution of
the operators, placed in one degree. At a point with algebra `A` the cycles `1 ⊗ D_α y`, for the
coordinate operators `D_α`, give a map from a free module over the model of the point to the
resolution of the crystal, and it is a quasi-isomorphism; on a thickening `1 ⊗ y` is their
combination with the monomials in the differences.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.PointModels.coordinateCycle`: the cycles;
* `DerivedGeometry.SmoothCrystals.PointModels.thickening_cycle_eq_sum`: the expansion;
* `DerivedGeometry.SmoothCrystals.PointModels.quasiIsomorphisms_cyclesHom_coordinateCycle`: they
  generate freely.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry.SmoothCrystals.PointModels

attribute [local instance] DerivedGeometry.SmoothCrystals.fintypeBoundedExponent

attribute [local instance] functionsModule

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (Q : PointModels k R)
  {L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ} {n : ℤ}

/-- The value `1 ⊗ m` of a cycle `m` in the crystal at a point. -/
def tmulCycle (z : ClassicalPoint k R) (m : L.X (-n)) (hm : (L.d (-n) (-n + 1)).hom m = 0) :
    {v : (Q.crystalObj (z, L)).module.Homog // (Q.crystalObj (z, L)).module.d v.val = 0} :=
  ⟨⟨n, DirectSum.of (fun i : ℤ => (fibreComplex z L).X (-i)) n ((1 : z.alg) ⊗ₜ[R] m), ⟨_, rfl⟩⟩,
    (DGModule.sumDifferential_of (fibreComplex z L) n _).trans (by
      rw [show ((fibreComplex z L).d (-n) (-(n - 1))).hom ((1 : z.alg) ⊗ₜ[R] m) = 0 from
        (fibreDifferential_tmul z L (-n) (-(n - 1)) 1 m).trans (by
          rw [show -(n - 1) = -n + 1 by ring, hm, TensorProduct.tmul_zero]; rfl)]
      exact map_zero _)⟩

variable {σ : Type u} [Algebra (MvPolynomial σ k) R] [IsScalarTower k (MvPolynomial σ k) R]
  [Algebra.FormallyEtale (MvPolynomial σ k) R]

variable (σ) in
/-- The cycle `1 ⊗ D_d y` of a cycle `y`. -/
def coordinateCycle (z : ClassicalPoint k R) (y : L.X (-n))
    (hy : (L.d (-n) (-n + 1)).hom y = 0) (d : σ →₀ ℕ) :
    {v : (Q.crystalObj (z, L)).module.Homog // (Q.crystalObj (z, L)).module.d v.val = 0} :=
  Q.tmulCycle z (toDifferentialOperator k R (coordinateOperator k σ R d) • y)
    (by rw [map_smul, hy, smul_zero])

/-- The cycles have the degree of `y`. -/
@[simp]
theorem coordinateCycle_degree (z : ClassicalPoint k R) (y : L.X (-n))
    (hy : (L.d (-n) (-n + 1)).hom y = 0) (d : σ →₀ ℕ) :
    (Q.coordinateCycle σ z y hy d).1.degree = n :=
  rfl

variable [Algebra.FiniteType k R]
  [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n, Module.Projective R (PrincipalParts k R n)]

omit [Algebra (MvPolynomial σ k) R] [IsScalarTower k (MvPolynomial σ k) R]
  [Algebra.FormallyEtale (MvPolynomial σ k) R] in
/-- Maps of points carry `1 ⊗ m` to its transport. -/
theorem crystalMap_tmulCycle {z w : ClassicalPoint k R} (g : z ⟶ w) (m : L.X (-n))
    (hm : (L.d (-n) (-n + 1)).hom m = 0) :
    DGModuleOver.Hom.apply (Q.crystal.map (Prod.mkHom g (𝟙 L))) (Q.tmulCycle z m hm).1.val =
      DirectSum.of (fun i : ℤ => (fibreComplex w L).X (-i)) n
        (transport (L.X (-n)) (mulOperator_smul _) g.toAlgHom g.finiteOrder
          ((1 : z.alg) ⊗ₜ[R] m)) := by
  refine (DGModule.sumMap_of g.toAlgHom (fibreMap g (𝟙 L)) n _).trans (congrArg _ ?_)
  refine (fibreHom_apply g ((𝟙 L : L ⟶ L).f (-n)) _).trans ?_
  rw [HomologicalComplex.id_f, show functionsMap (𝟙 (L.X (-n))) = LinearMap.id from rfl,
    LinearMap.lTensor_id_apply]

variable [Finite σ]

variable (σ) in
/-- On a thickening `1 ⊗ y` is the combination of the images of the coordinate cycles with any
elements of the model over the monomials in the differences. -/
theorem thickening_cycle_eq_sum (z : ClassicalPoint k R) (N : ℕ) (y : L.X (-n))
    (hy : (L.d (-n) (-n + 1)).hom y = 0)
    (a : BoundedExponent σ N → (Q.alg.obj (z.thickening N)).1.obj.carrier)
    (ha : ∀ d, (Q.aug (z.thickening N)).toAlgHom (a d) = z.thickeningMonomial σ N d.1) :
    (Q.tmulCycle (z.thickening N) y hy).1.val =
      ∑ d : BoundedExponent σ N, a d •
        DGModuleOver.Hom.apply (Q.crystalMap (Prod.mkHom (z.toThickening N) (𝟙 L)))
          (Q.coordinateCycle σ z y hy d.1).1.val := by
  refine (congrArg (DirectSum.lof (z.thickening N).alg ℤ
    (fun i : ℤ => (fibreComplex (z.thickening N) L).X (-i)) n)
      (ClassicalPoint.one_tmul_eq_sum_transport (σ := σ) (L.X (-n)) (mulOperator_smul _) z N
        y)).trans ((map_sum _ _ _).trans (Finset.sum_congr rfl fun d _ => ?_))
  exact (LinearMap.map_smul _ _ _).trans ((congrArg
    (fun v : DirectSum ℤ fun i : ℤ => (fibreComplex (z.thickening N) L).X (-i) =>
      z.thickeningMonomial σ N d.1 • v)
    (Q.crystalMap_tmulCycle (z.toThickening N) _ _).symm).trans (congrArg
      (fun c : (z.thickening N).alg => c • (show DirectSum ℤ fun i : ℤ =>
        (fibreComplex (z.thickening N) L).X (-i) from DGModuleOver.Hom.apply
          (Q.crystal.map (Prod.mkHom (z.toThickening N) (𝟙 L)))
            (Q.coordinateCycle σ z y hy d.1).1.val)) (ha d)).symm)

omit [Algebra (MvPolynomial σ k) R] [IsScalarTower k (MvPolynomial σ k) R]
  [Algebra.FormallyEtale (MvPolynomial σ k) R] [Algebra.FiniteType k R]
  [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n, Module.Projective R (PrincipalParts k R n)]
  [Finite σ] in
/-- The operators in one degree form a K-projective complex. -/
theorem isKProjective_operatorsComplex (n : ℤ) :
    (operatorsComplex (k := k) (R := R) n).IsKProjective := by
  have h : CategoryTheory.Projective (ModuleCat.of (differentialOperators k R)
      (differentialOperators k R)) := ModuleCat.projective_of_categoryTheory_projective _
  have : ∀ i, CategoryTheory.Projective ((operatorsComplex (k := k) (R := R) n).X i) := fun i => by
    by_cases hi : i = -n
    · subst hi
      exact CategoryTheory.Projective.of_iso
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-n)
          (ModuleCat.of _ (differentialOperators k R))).symm h
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (-n) _ i hi).projective
  exact CochainComplex.isKProjective_of_projective _ (-n)

omit [Algebra (MvPolynomial σ k) R] [IsScalarTower k (MvPolynomial σ k) R]
  [Algebra.FormallyEtale (MvPolynomial σ k) R] [Algebra.FiniteType k R]
  [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n, Module.Projective R (PrincipalParts k R n)]
  [Finite σ] in
/-- The operators of finite order are the term of their complex, over functions. -/
def operatorsComplexEquiv (n : ℤ) :
    operators k R R ≃ₗ[R] (operatorsComplex (k := k) (R := R) n).X (-n) :=
  let e := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-n)
    (ModuleCat.of (differentialOperators k R) (differentialOperators k R))).toLinearEquiv.symm
  { toFun := fun P => e (toDifferentialOperator k R P)
    invFun := fun x => (operatorsEquiv k R).symm (e.symm x)
    map_add' := fun P P' => (congrArg e (map_add _ P P')).trans (map_add e _ _)
    map_smul' := fun a P => (congrArg e (toDifferentialOperator_smul a P)).trans
      (map_smul e (mulOperator (k := k) a : differentialOperators k R)
        (toDifferentialOperator k R P))
    left_inv := fun P => (congrArg (operatorsEquiv k R).symm (e.symm_apply_apply _)).trans
      ((operatorsEquiv k R).symm_apply_apply P)
    right_inv := fun x => (congrArg e
      ((operatorsEquiv k R).apply_symm_apply (e.symm x))).trans (e.apply_symm_apply x) }

variable {Q}

omit [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)] in
/-- A map from the free module that carries the generators to the coordinate operators is a
quasi-isomorphism. -/
private theorem quasiIsomorphisms_of_gen {z : ClassicalPoint k R} {R₀ : DGAlgCat.{u} k}
    {ψ : R₀ ⟶ (Q.alg.obj z).1.obj}
    {g : (((SemifreeModule.free R₀ fun _ : σ →₀ ℕ => n).baseChange ψ).baseChange
      (Q.aug z)).toDGModule ⟶ DGModule.ofComplex k (fibreComplex z (operatorsComplex n))}
    (hgen : ∀ d : σ →₀ ℕ, g.toLinearMap
      ((((SemifreeModule.free R₀ fun _ : σ →₀ ℕ => n).baseChange ψ).baseChange
        (Q.aug z)).gen d).val =
      DirectSum.lof z.alg ℤ (fun i : ℤ => (fibreComplex z (operatorsComplex n)).X (-i)) n
        (((coordinateBasis k σ R).map (operatorsComplexEquiv n)).baseChange z.alg d)) :
    DGModule.quasiIsomorphisms _ g := by
  let F := (SemifreeModule.free R₀ fun _ : σ →₀ ℕ => n).baseChange ψ
  let b := ((coordinateBasis k σ R).map (operatorsComplexEquiv n)).baseChange z.alg
  let ι := DirectSum.lof z.alg ℤ (fun i : ℤ => (fibreComplex z (operatorsComplex n)).X (-i)) n
  have hg : ∀ x : (σ →₀ ℕ) →₀ z.alg, g.toLinearMap x = ι (b.repr.symm x) := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero =>
      exact (map_zero g.toLinearMap).trans
        ((congrArg ι (map_zero b.repr.symm)).trans (map_zero ι)).symm
    | add x x' hx hx' =>
      exact (map_add g.toLinearMap x x').trans ((congrArg₂ (· + ·) hx hx').trans
        ((congrArg ι (map_add b.repr.symm x x')).trans (map_add ι _ _)).symm)
    | single d a =>
      rw [Module.Basis.repr_symm_single]
      refine Eq.trans ?_ (ι.map_smul a (b d)).symm
      refine Eq.trans ?_ (congrArg (a • ·) (hgen d))
      let := (F.baseChange (Q.aug z)).toDGModule.module
      let := (DGModule.ofComplex k (fibreComplex z (operatorsComplex n))).module
      refine Eq.trans ?_ (g.toLinearMap.map_smul a _)
      exact congrArg g.toLinearMap ((Finsupp.smul_single a d (1 : z.alg)).trans
        (congrArg _ (mul_one a))).symm
  have hzero : ∀ i ≠ n, ∀ w : (fibreComplex z (operatorsComplex (k := k) (R := R) n)).X (-i),
      w = 0 := fun i hi w => by
    have hz := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (-n)
      (ModuleCat.of (differentialOperators k R) (differentialOperators k R)) (-i) (by omega)
    induction w using TensorProduct.induction_on with
    | zero => rfl
    | add w w' hw hw' => rw [hw, hw']; exact add_zero _
    | tmul a m =>
      have := ModuleCat.subsingleton_of_isZero hz
      rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
      rfl
  have hdeg : ∀ i, ∀ w ∈ (DGModule.ofComplex k (fibreComplex z (operatorsComplex n))).deg i,
      ∃ x ∈ (F.baseChange (Q.aug z)).toDGModule.deg i, g.toLinearMap x = w := by
    rintro i _ ⟨w, rfl⟩
    by_cases hi : i = n
    · subst hi
      refine ⟨b.repr w, fun d => ?_, ?_⟩
      · show b.repr w d ∈ (CommDGAlgCat.ofAlgebra k z.alg).obj.deg (i - i)
        rw [sub_self]
        exact CommDGAlgCat.mem_degreeZeroDeg_zero _
      · exact (hg _).trans (congrArg ι (b.repr.symm_apply_apply w))
    · refine ⟨0, zero_mem _, (map_zero g.toLinearMap).trans ?_⟩
      rw [hzero i hi w, map_zero]
      rfl
  refine DGModule.quasiIsomorphisms_of_bijective ⟨fun x x' hxx => ?_, fun w => ?_⟩ hdeg
  · exact b.repr.symm.injective
      (DirectSum.of_injective n (((hg x).symm.trans hxx).trans (hg x')))
  · change DirectSum ℤ fun i : ℤ => (fibreComplex z (operatorsComplex n)).X (-i) at w
    induction w using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero g.toLinearMap⟩
    | add w w' hw hw' =>
      obtain ⟨x, hx⟩ := hw
      obtain ⟨x', hx'⟩ := hw'
      exact ⟨x + x', (map_add g.toLinearMap x x').trans (congrArg₂ (· + ·) hx hx')⟩
    | of i w =>
      obtain ⟨x, -, hx⟩ := hdeg i _ ⟨w, rfl⟩
      exact ⟨x, hx⟩

omit [Algebra.FiniteType k R] in
variable (σ) in
/-- **The coordinate cycles generate freely.** Along any map to the model of a point, the map from
the free module on the coordinate cycles of a cycle over `1` of the resolution of the operators is
a quasi-isomorphism onto the resolution of the crystal. -/
theorem quasiIsomorphisms_cyclesHom_coordinateCycle (hQ : Q.IsResolved) (z : ClassicalPoint k R)
    (y : ((CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj
      (operatorsComplex n)).X (-n))
    (hy : (((CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj
      (operatorsComplex n)).d (-n) (-n + 1)).hom y = 0)
    (hy' : ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-n)
      (ModuleCat.of _ (differentialOperators k R))).hom).hom
        ((((CochainComplex.SemifreeResolution.augmentation (differentialOperators k R)).app
          (operatorsComplex n)).f (-n)).hom y) = (1 : differentialOperators k R))
    {R₀ : DGAlgCat.{u} k} (ψ : R₀ ⟶ (Q.alg.obj z).1.obj) :
    DGModule.quasiIsomorphisms (Q.alg.obj z).1.obj
      (DGModulePair.cyclesHom (deg := fun _ : σ →₀ ℕ => n)
        (Q.crystalObj (z, (CochainComplex.SemifreeResolution.functor
          (differentialOperators k R)).obj (operatorsComplex n)))
        ψ (Q.coordinateCycle σ z y hy) fun _ => rfl) := by
  let P := (CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj
    (operatorsComplex (k := k) (R := R) n)
  let π : P ⟶ operatorsComplex n :=
    (CochainComplex.SemifreeResolution.augmentation (differentialOperators k R)).app _
  have : QuasiIso π := CochainComplex.SemifreeResolution.quasiIso_augmentation_app _ _
  have : P.IsKProjective :=
    CochainComplex.SemifreeResolution.isKProjective_complex (operatorsComplex n)
  have := isKProjective_operatorsComplex (k := k) (R := R) n
  have := quasiIso_fibreComplexMap z π
  let X := Q.crystalObj (z, P)
  let F := (SemifreeModule.free R₀ fun _ : σ →₀ ℕ => n).baseChange ψ
  let h := DGModulePair.cyclesHom (deg := fun _ : σ →₀ ℕ => n) X ψ (Q.coordinateCycle σ z y hy)
    (fun _ => rfl) ≫ DGModule.Resolution.totalMap X.module
  suffices hh : DGModule.quasiIsomorphisms _ h from
    (DGModule.quasiIsomorphisms _).of_postcomp _ _
      (DGModule.Resolution.isAcyclicSurjection_totalMap X.module).quasiIsomorphisms hh
  rw [← DGModule.toBaseChangeHom_baseChangeLift (Q.aug z) (M := F)
    (P := DGModule.ofComplex k (fibreComplex z P)) h]
  refine (DGModule.quasiIsomorphisms _).comp_mem _ _
    (DGModule.isAcyclicSurjection_toBaseChangeHom_of_kernel (Q.aug z) (hQ.surjective z)
      (hQ.acyclic_kernel z) F).quasiIsomorphisms
    (DGModule.quasiIsomorphisms_restrictHom _ ?_)
  refine (DGModule.quasiIsomorphisms _).of_postcomp _
    (DGModule.ofComplexMap k (fibreComplexMap z π)) (DGModule.quasiIsomorphisms_ofComplexMap _) ?_
  refine quasiIsomorphisms_of_gen fun d => ?_
  refine (congrArg (DGModule.ofComplexMap k (fibreComplexMap z π)).toLinearMap
    ((DGModule.baseChangeLift_gen (Q.aug z) h d).trans
      ((congrArg (DGModule.Resolution.totalMap X.module).toLinearMap
        (DGModulePair.cyclesHom_gen X ψ _ _ d)).trans
          (DGModulePair.totalMap_cycleGen _)))).trans ?_
  refine (DGModule.ofComplexMap_apply _ _).trans ((DGModule.sumMap_of _ _ n _).trans ?_)
  refine congrArg (DirectSum.of _ n) ?_
  refine Eq.trans ?_ (Module.Basis.baseChange_apply _ _ _).symm
  show (1 : z.alg) ⊗ₜ[R] (π.f (-n)).hom _ = _
  rw [Module.Basis.map_apply, coordinateBasis_apply, map_smul]
  refine congrArg _ ?_
  let e := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-n)
    (ModuleCat.of (differentialOperators k R) (differentialOperators k R))).toLinearEquiv
  change toDifferentialOperator k R (coordinateOperator k σ R d) • (π.f (-n)).hom y =
    e.symm (toDifferentialOperator k R (coordinateOperator k σ R d))
  rw [show (π.f (-n)).hom y = e.symm 1 from e.eq_symm_apply.2 hy', ← map_smul, smul_eq_mul,
    mul_one]

end DerivedGeometry.SmoothCrystals.PointModels

end
