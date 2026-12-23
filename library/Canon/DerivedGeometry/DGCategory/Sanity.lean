import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.DerivedGeometry.DGCategory
import Canon.InfinityCat.Models.TypeProductsUnit
import Canon.InfinityCat.PresentablyMonoidal.Sanity
import Canon.InfinityCat.UnitAndTensor
import Canon.Lemmas.DerivedGeometry.AffineProduct.TensorModel
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.DGExamples.CompactComplexes
import Canon.Lemmas.DerivedGeometry.DGExamples.ExteriorTensor
import Canon.Lemmas.DerivedGeometry.DGExamples.PolynomialTensor
import Canon.Lemmas.DerivedGeometry.DGModule.AcyclicAlgebra
import Canon.Lemmas.DerivedGeometry.DGModule.Restriction
import Canon.Lemmas.DerivedGeometry.DGModule.SemifreeDualPair
import Canon.Lemmas.DerivedGeometry.DGModule.TensorOfComplexes
import Canon.Lemmas.DerivedGeometry.DGModule.UnitFunctor
import Canon.Lemmas.FoundationalLemmas.PrL.AdjointFunctors
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.FurtherNotions.ModuleUnit.Unique
import Canon.Lemmas.FurtherNotions.PerfectStacks.DGCategories
import Canon.Lemmas.FurtherNotions.SelfModule.EquivalentFunctors
import Canon.Lemmas.FurtherNotions.SelfModule.EquivalentModules
import Canon.Lemmas.FurtherNotions.SelfModule.UnitAction
import Canon.Lemmas.FurtherNotions.SelfModule.ZeroCategory
import Canon.Lemmas.SSet.NerveZeroVertex
import Canon.Models.FurtherNotions.VectDerivedCategory

/-!
# Tests for complexes, tensor models and DG categories

The objects of `Vect` are the tuples of semifree complexes over `k` and no tuples over a
polynomial algebra; over a field of characteristic zero they are the derived category, and the
compact complexes are the finite-dimensional ones.  Complexes are stable, with all colimits, and
rigid.  Their tensor product is that of complexes, with the Koszul sign in the differential; its
unit is `k` in degree zero, and finite complexes have duals.  A tensor product of algebras is their
coproduct, as for polynomials and for algebras with odd generators.

A presentably symmetric monoidal infinity-category on which complexes act through a symmetric
monoidal functor is a DG category exactly if it is stable and the functor preserves colimits.  What
is equivalent to a DG category is one, and there are complexes of morphisms in it.  Complexes are a
DG category; sets are none, and neither are complexes when all act as `k` does.

The modules over every algebra are a DG category, unique up to equivalence, on which `k` acts
through the algebra.  Over `k` these are the complexes, and over polynomials the derived
infinity-category of their modules; the DG category is zero exactly if `1` is a boundary in the
algebra.
-/

namespace DerivedGeometry.DGCategorySanity

universe w u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory CommDGAlgCat
  InfinityCat

variable {k : Type u} [CommRing k]

/-- Every tuple of semifree complexes over `k` is an object of `Vect`, over its set of
positions. -/
theorem exists_tuple (n : ℕ) (M : Fin n → SemifreeModule (groundAlgebra k).obj) :
    ∃ x : (Vect k : SSet.{u + 1}) _⦋0⦌,
      tupleOf ((Mod (algebraVertex (groundSemifree k))).ι.app _ x) =
          ⟨groundSemifree k, FinPtd.of n, M⟩ ∧
        (vectProj k).app _ x = InfinityCat.NFin.pt.{u + 1} n := by
  let X : SemifreeTuple k := ⟨groundSemifree k, FinPtd.of n, M⟩
  have h₁ : (moduleFamilyToAlgebra k).app (op ⦋0⦌) (tupleVertex X) =
      algebraVertex (groundSemifree k) := by
    refine EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => (Category.comp_id _).trans ?_)
    rfl
  refine ⟨⟨tupleVertex X, ?_⟩, rfl, ?_⟩
  · show (moduleFamilyToAlgebra k).app (op ⦋0⦌) (tupleVertex X) ∈
      (SSet.Subcomplex.ofSimplex (algebraVertex (groundSemifree k))).obj (op ⦋0⦌)
    rw [h₁]
    exact SSet.Subcomplex.mem_ofSimplex_obj _
  · refine (CoherentNerve.toNerveApp_ofOrderFunctor _ 0 _).trans ?_
    show ComposableArrows.mk₀ _ ⋙ moduleTuplesToFinPtd k =
      ComposableArrows.mk₀ (FinPtd.of n)
    exact ComposableArrows.ext₀ rfl

/-- The algebra of every object of `Vect` is the ground ring. -/
theorem tuple_algebra (x : (Vect k : SSet.{u + 1}) _⦋0⦌) :
    (tupleOf ((Mod (algebraVertex (groundSemifree k))).ι.app _ x)).alg = groundSemifree k := by
  have h := x.2
  have h' : (moduleFamilyToAlgebra k).app (op ⦋0⦌) x.1 = algebraVertex (groundSemifree k) :=
    (vertex_mem_fibre_iff _ _ _).1 h
  exact congrArg algebraOf h'

/-- A constant is all there is in the ground ring. -/
theorem eq_const_of_eq_ground {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (h : R = groundSemifree k) (x : R.1.obj.carrier) : ∃ c, algebraMap k _ c = x := by
  subst h
  exact ⟨x, rfl⟩

/-- A variable is not a constant. -/
theorem X_ne_const [Nontrivial k] (c : k) :
    algebraMap k (MvPolynomial (Fin 1) k) c ≠ MvPolynomial.X 0 := fun h => by
  have := congrArg (MvPolynomial.coeff (Finsupp.single (0 : Fin 1) 1)) h
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C, MvPolynomial.coeff_X,
    if_neg (Ne.symm (Finsupp.single_ne_zero.2 one_ne_zero))] at this
  rw [if_pos rfl] at this
  exact zero_ne_one this

/-- No object of `Vect` is a tuple over the polynomials in one variable. -/
theorem not_over_polynomial [Nontrivial k] (x : (Vect k : SSet.{u + 1}) _⦋0⦌) :
    (tupleOf ((Mod (algebraVertex (groundSemifree k))).ι.app _ x)).alg ≠
      polynomialDGAlgebra k 1 := fun h => by
  obtain ⟨c, hc⟩ := eq_const_of_eq_ground (h.symm.trans (tuple_algebra x))
    (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k)
  exact X_ne_const c hc

/-- An object of `Vect` has no scalars but those of `k`. -/
theorem exists_algebraMap_eq (x : (underlying (vectProj k) : SSet.{u + 1}) _⦋0⦌)
    (r : (tupleOf ((moduleCategoryIncl (groundSemifree k)).app _ x)).alg.1.obj.carrier) :
    ∃ c : k, algebraMap k _ c = r :=
  eq_const_of_eq_ground (tuple_algebra x.1) r

/-! ### The tensor product of complexes -/

/-- **The derived category.**  Over a field of characteristic zero the homotopy category of the
complexes is the derived category of vector spaces. -/
theorem nonempty_equivalence_derivedCategory (K : Type u) [Field K] [CharZero K]
    [HasDerivedCategory.{w} (ModuleCat.{u} K)] :
    Nonempty (SSet.hoFunctor.obj (underlying (vectProj K) : SSet.{u + 1}) ≌
      DerivedCategory (ModuleCat.{u} K)) :=
  ⟨DGExamples.exists_equivalence_derivedCategory.choose⟩

/-- Complexes are even the derived infinity-category of vector spaces. -/
theorem exists_isEquivalence_derivedInfinityCategory (K : Type u) [Field K] [CharZero K] :
    ∃ E : (underlying (vectProj K) : SSet.{u + 1}) ⟶ derivedInfinityCategory (ModuleCat.{u} K),
      IsEquivalence E :=
  DGExamples.exists_isEquivalence_derivedInfinityCategory (isSemifree_groundAlgebra K)

/-- Over a field of characteristic zero complexes are a symmetric monoidal infinity-category. -/
theorem isSymmetricMonoidal_vectProj (K : Type u) [Field K] [CharZero K] :
    IsSymmetricMonoidal (vectProj K) :=
  isSymmetricMonoidal_modProj (groundSemifree K)

/-- Complexes are a stable infinity-category. -/
theorem isStableCategory_vect [Algebra ℚ k] :
    SSet.IsStableCategory (underlying (vectProj k) : SSet.{u + 1}) :=
  FurtherNotions.PerfectModules.isStableCategory_moduleCategory (groundSemifree k)

/-- Complexes have all small colimits, and their tensor product preserves these in each
variable. -/
theorem isPresentablySymmetricMonoidal_vect [Algebra ℚ k] :
    SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.{u}
      ⟨Vect k, vectProj k, isSymmetricMonoidal_modProj (groundSemifree k)⟩ :=
  FurtherNotions.PerfectModules.isPresentablySymmetricMonoidal_modTensorCategory (groundSemifree k)

/-- **Complexes are rigid**: they are compactly generated, and the compact complexes are the
dualisable ones. -/
theorem isCompactlyGenerated_vect [Algebra ℚ k] :
    IsCompactlyGenerated.{u} (underlying (vectProj k) : SSet.{u + 1}) ∧
      ∀ x, SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} x ↔ IsDualisable (vectProj k) x :=
  FurtherNotions.PerfectModules.compactlyGenerated_modTensorCategory (groundSemifree k)

/-- **The compact complexes are the finite-dimensional ones**: over a field of characteristic zero a
complex is compact exactly if its homology, in all degrees together, is finite-dimensional. -/
theorem isCardinalCompact_iff_isCoherent (K : Type u) [Field K] [CharZero K]
    (M : SemifreeModule (groundSemifree K).1.obj) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} (moduleObject (groundSemifree K) M) ↔
      M.toDGModule.IsCoherent :=
  DGExamples.isCardinalCompact_iff_isCoherent M

/-- **The tensor product of two complexes** is the complex on the pairs of generators, with added
degrees and the differential `d(x ⊗ y) = dx ⊗ y + (-1)^|x| x ⊗ dy`. -/
theorem exists_isTensorOf [Algebra ℚ k] (M N : SemifreeModule (groundSemifree k).1.obj) :
    ∃ (T : SemifreeModule (groundSemifree k).1.obj) (e : M.basis × N.basis ≃ T.basis),
      IsTensorOf (vectProj k) ![(moduleObject (groundSemifree k) M).1,
          (moduleObject (groundSemifree k) N).1] (moduleObject (groundSemifree k) T).1 ∧
        ∀ i j, T.degree (e (i, j)) = M.degree i + N.degree j ∧
          T.differential (e (i, j)) = (M.differential i).mapDomain (fun i' => e (i', j)) +
            ((M.degree i).negOnePow : ℤ) •
              (N.differential j).mapDomain fun j' => e (i, j') :=
  exists_isTensorOf_complex M N

/-- Complexes with finitely many generators have duals. -/
theorem isDualisable_finite [Algebra ℚ k] (M : SemifreeModule (groundSemifree k).1.obj)
    [Finite M.basis] : IsDualisable (vectProj k) (moduleObject (groundSemifree k) M) :=
  isDualisable_of_finite M

/-! ### The unit -/

theorem d_unit (x : (SemifreeModule.unit (groundAlgebra k).obj).toDGModule.carrier) :
    (SemifreeModule.unit (groundAlgebra k).obj).toDGModule.d x = 0 := by
  change SemifreeModule.extendD _ _ x = 0
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | single i c =>
    rw [SemifreeModule.extendD_single]
    show Finsupp.single i ((groundAlgebra k).obj.d c) + Twist.twist _ c • (0 : _ →₀ _) = 0
    rw [smul_zero, add_zero, show (groundAlgebra k).obj.d c = 0 from rfl, Finsupp.single_zero]

/-- The homology of the unit vanishes outside degree zero. -/
theorem homologyVanishes_vectUnit {n : ℤ} (hn : n ≠ 0) : ∀ a,
    ((tupleOf ((moduleCategoryIncl (groundSemifree k)).app _ (vectUnit k))).obj
      a).toDGModule.HomologyVanishes n :=
  fun _ x hx => by
    rw [show x = (0 : PUnit.{u + 1} →₀ k) from Finsupp.ext fun i =>
      eq_zero_of_mem_groundDeg k (show n - 0 ≠ 0 by simpa using hn) (hx.1 i)]
    exact zero_mem _

/-- The homology of the unit in degree zero is `k`. -/
theorem nonempty_homology_vectUnit_equiv : ∀ a,
    Nonempty (((tupleOf ((moduleCategoryIncl (groundSemifree k)).app _ (vectUnit k))).obj
      a).toDGModule.homology 0 ≃+ k) := by
  let M := (SemifreeModule.unit (groundAlgebra k).obj).toDGModule
  have hd : ∀ x : M.carrier, M.d x = 0 := d_unit
  let f : M.cycles 0 →+ k := (Finsupp.applyAddHom PUnit.unit : (PUnit.{u + 1} →₀ k) →+ k).comp
    (M.cycles 0).subtype
  have hf : Function.Surjective f := fun c =>
    ⟨⟨(Finsupp.single PUnit.unit c : PUnit.{u + 1} →₀ k), SemifreeModule.single_mem _
      (show c ∈ groundDeg k 0 by simp [groundDeg]) (zero_add _), hd _⟩, Finsupp.single_eq_same⟩
  have e : (M.boundaries 0).addSubgroupOf (M.cycles 0) = f.ker := by
    ext x
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨y, -, hy⟩
      exact congrArg (fun v : PUnit.{u + 1} →₀ k => v PUnit.unit) (hy.symm.trans (hd y))
    · intro h
      rw [show x.1 = (0 : PUnit.{u + 1} →₀ k) from Finsupp.ext fun _ => h]
      exact zero_mem _
  have key : Nonempty (M.homology 0 ≃+ k) := ⟨(QuotientAddGroup.quotientAddEquivOfEq e).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hf)⟩
  exact fun _ => key

/-- The complex `k` is the unit of the tensor product. -/
theorem isUnitObject_vectUnit [Algebra ℚ k] (h : IsSymmetricMonoidal (vectProj k)) :
    SymmetricMonoidalInfinityCategory.IsUnitObject ⟨Vect k, vectProj k, h⟩ (vectUnit k) :=
  isUnitObject_unitObject (groundSemifree k) h

/-! ### Tensor models -/

/-- `1 ⊗ b` is an isomorphism from an algebra to its tensor product with the ground ring. -/
theorem nonempty_iso_tensor_ground (B : CommDGAlgCat.{u} k) :
    Nonempty (B ≅ tensor (groundAlgebra k) B) := by
  let r : TensorCarrier (groundAlgebra k) B →ₗ[k] B.obj.carrier :=
    (TensorProduct.lid k B.obj.carrier).toLinearMap ∘ₗ
      (GradedTensorProduct.of k (groundAlgebra k).obj.deg B.obj.deg).symm.toLinearMap
  have hr : ∀ (c : k) (b : B.obj.carrier),
      r (tm (A := groundAlgebra k) c b) = c • b := fun c b => by
    show TensorProduct.lid k _ (c ⊗ₜ b) = _
    rw [TensorProduct.lid_tmul]
  have hl : ∀ b, r ((tensorRight (groundAlgebra k) B).hom.toAlgHom b) = b := fun b =>
    (hr 1 b).trans (one_smul _ _)
  have hri : ∀ z, (tensorRight (groundAlgebra k) B).hom.toAlgHom (r z) = z := fun z => by
    induction z using tensor_induction with
    | h0 => exact (congrArg _ (map_zero r)).trans (map_zero _)
    | hadd z z' hz hz' =>
      exact (congrArg _ (map_add r z z')).trans ((map_add _ _ _).trans (congrArg₂ (· + ·) hz hz'))
    | h i j c b hc hb =>
      rw [hr]
      show tm (A := groundAlgebra k) 1 (c • b) = tm c b
      rw [tm_smul, ← smul_tm]
      exact congrArg (tm · b) (mul_one (c : k))
  let e := AlgEquiv.ofBijective (tensorRight (groundAlgebra k) B).hom.toAlgHom
    (Function.bijective_iff_has_inverse.2 ⟨r, hl, hri⟩)
  have he : ∀ z, e.symm z = r z := fun z => e.symm_apply_eq.2 (hri z).symm
  refine ⟨⟨tensorRight _ _, ObjectProperty.homMk
    { toAlgHom := e.symm.toAlgHom, map_mem := ?_, map_d := ?_ }, ?_, ?_⟩⟩
  · intro n z hz
    show e.symm z ∈ _
    rw [he]
    refine Submodule.span_le (p := (B.obj.deg n).comap r) |>.2 ?_ hz
    rintro _ ⟨i, j, a, b, rfl, ha, hb, rfl⟩
    show r (tm a b) ∈ B.obj.deg (i + j)
    rw [hr]
    by_cases hi : i = 0
    · subst hi
      rw [zero_add]
      exact Submodule.smul_mem _ _ hb
    · simp [eq_zero_of_mem_groundDeg k hi ha]
  · intro z
    apply e.injective
    obtain ⟨b, rfl⟩ := e.surjective z
    show e (e.symm _) = e (B.obj.d (e.symm (e b)))
    rw [e.apply_symm_apply, e.symm_apply_apply]
    exact ((tensorRight (groundAlgebra k) B).hom.map_d b).symm
  · exact ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun b => e.symm_apply_apply b))
  · exact ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun z => e.apply_symm_apply z))

/-- Every algebra is its own tensor product with the ground ring. -/
theorem isTensorModel_ground (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    IsTensorModel (algebraVertex (groundSemifree k)) (algebraVertex R) (algebraVertex R) :=
  nonempty_iso_tensor_ground R.1

/-- **A tensor product is a coproduct**: it receives maps from both factors such that every pair of
maps from the factors to a commutative dg algebra extends uniquely. -/
theorem isTensorModel_iff_existsUnique (R S T : (DGAlgebra k) _⦋0⦌) :
    IsTensorModel R S T ↔
      ∃ (i : (algebraOf R).1 ⟶ (algebraOf T).1) (j : (algebraOf S).1 ⟶ (algebraOf T).1),
        ∀ ⦃A : CommDGAlgCat.{u} k⦄ (f : (algebraOf R).1 ⟶ A) (g : (algebraOf S).1 ⟶ A),
          ∃! h : (algebraOf T).1 ⟶ A, i ≫ h = f ∧ j ≫ h = g :=
  DerivedGeometry.isTensorModel_iff_existsUnique

/-- The order of the factors does not matter. -/
theorem isTensorModel_comm (R S T : (DGAlgebra k) _⦋0⦌) :
    IsTensorModel R S T ↔ IsTensorModel S R T :=
  ⟨IsTensorModel.symm, IsTensorModel.symm⟩

/-- The tensor product of polynomials in `m` and in `n` variables is that in `m + n` variables. -/
theorem isTensorModel_polynomial (m n : ℕ) :
    IsTensorModel (algebraVertex (polynomialDGAlgebra k m))
      (algebraVertex (polynomialDGAlgebra k n)) (algebraVertex (polynomialDGAlgebra k (m + n))) :=
  DGExamples.isTensorModel_polynomial

/-- Odd generators of the two factors anticommute: the tensor product of the exterior algebras on
`V` and on `W`, with generators in degree one, is the exterior algebra on `V × W`. -/
theorem isTensorModel_exterior (V W : Type u) [AddCommGroup V] [Module k V] [Module.Free k V]
    [AddCommGroup W] [Module k W] [Module.Free k W] :
    IsTensorModel (DGExamples.exteriorVertex (k := k) V) (DGExamples.exteriorVertex W)
      (DGExamples.exteriorVertex (V × W)) :=
  DGExamples.isTensorModel_exterior

/-- The polynomials in one variable are not the tensor product of two ground rings. -/
theorem not_isTensorModel_polynomial [Nontrivial k] :
    ¬ IsTensorModel (algebraVertex (groundSemifree k)) (algebraVertex (groundSemifree k))
        (algebraVertex (polynomialDGAlgebra k 1)) := fun ⟨i⟩ => by
  obtain ⟨j⟩ := nonempty_iso_tensor_ground (groundAlgebra k)
  let f : (polynomialDGAlgebra k 1).1 ≅ groundAlgebra k := i.trans j.symm
  let x : MvPolynomial (Fin 1) k := MvPolynomial.X 0
  refine X_ne_const (f.hom.hom.toAlgHom x : k) ?_
  have h : f.inv.hom.toAlgHom (f.hom.hom.toAlgHom x) = x :=
    congrArg (fun g : (polynomialDGAlgebra k 1).1 ⟶ (polynomialDGAlgebra k 1).1 =>
      g.hom.toAlgHom x) f.hom_inv_id
  exact ((f.inv.hom.toAlgHom.commutes (f.hom.hom.toAlgHom x : k)).symm.trans h)

/-- The ground ring is no tensor product of the polynomials in one variable with it. -/
theorem not_isTensorModel_ground [Nontrivial k] :
    ¬ IsTensorModel (algebraVertex (polynomialDGAlgebra k 1))
        (algebraVertex (groundSemifree k)) (algebraVertex (groundSemifree k)) := fun ⟨i⟩ => by
  let i' : groundAlgebra k ≅ tensor (polynomialDGAlgebra k 1).1 (groundAlgebra k) := i
  let r : TensorCarrier (polynomialDGAlgebra k 1).1 (groundAlgebra k) →ₐ[k]
      MvPolynomial (Fin 1) k :=
    GradedTensorProduct.lift _ _ (AlgHom.id k (MvPolynomial (Fin 1) k))
      (Algebra.ofId k (MvPolynomial (Fin 1) k)) fun i j a b => by
      by_cases hj : j = 0
      · subst hj
        simp [mul_comm]
      · simp [eq_zero_of_mem_groundDeg k hj b.2]
  let x : MvPolynomial (Fin 1) k := MvPolynomial.X 0
  let y := (tensorLeft (polynomialDGAlgebra k 1).1 (groundAlgebra k)).hom.toAlgHom x
  have hr : r y = x := mul_one x
  let c : k := i'.inv.hom.toAlgHom y
  have hy : i'.hom.hom.toAlgHom c = y :=
    congrArg (fun g : tensor (polynomialDGAlgebra k 1).1 (groundAlgebra k) ⟶
      tensor (polynomialDGAlgebra k 1).1 (groundAlgebra k) => g.hom.toAlgHom y) i'.inv_hom_id
  exact X_ne_const c (((r.comp i'.hom.hom.toAlgHom).commutes c).symm.trans
    ((congrArg r hy).trans hr))

/-! ### DG categories -/

/-- **Complexes are a DG category**, on which they act by their tensor product. -/
theorem isDGCategory_vect [Algebra ℚ k] :
    IsDGCategory k (selfModule.toBase (vectProj k)) (selfModule.toAlgebra (vectProj k)) :=
  FurtherNotions.PerfectModules.isDGCategory_selfModule

/-- **DG categories from symmetric monoidal functors.**  A presentably symmetric monoidal
infinity-category on which complexes act through a symmetric monoidal functor is a DG category
exactly if it is stable and the functor preserves small colimits. -/
theorem isDGCategory_functorModule_iff [Algebra ℚ k] {C : SymmetricMonoidalInfinityCategory.{u + 1}}
    (hC : C.IsPresentablySymmetricMonoidal.{u}) {F : (Vect k : SSet.{u + 1}) ⟶ C.total}
    (hF : IsSymMonFunctor (vectProj k) C.proj F) :
    IsDGCategory k (functorModule.toBase C.proj F) (functorModule.toAlgebra C.proj F) ↔
      SSet.IsStableCategory (underlying C.proj : SSet.{u + 1}) ∧
        SSet.PreservesSmallColimits.{u} (fibreMap F hF.1 (NFin.pt 1)) :=
  FurtherNotions.isPresentableStable_functorModule_iff
    (isSymmetricMonoidal_modProj (groundSemifree k)) hC hF

/-- **DG categories are invariant under equivalences**: what is equivalent to one is one, with the
action from there, if its map to the sets with a marked point and to `Vect` is an isofibration. -/
theorem isDGCategory_of_isEquivalence {M M' : SSet.{u + 1}} {s : M ⟶ NMarked.{u + 1} Unit}
    {r : M ⟶ (Vect k : SSet.{u + 1})} (h : IsDGCategory k s r) {E : M' ⟶ M} (hE : IsEquivalence E)
    {he : (E ≫ r) ≫ vectProj k = (E ≫ s) ≫ NMarked.collapse}
    (hM' : InfinityCat.IsIsofibration (Limits.pullback.lift (E ≫ r) (E ≫ s) he)) :
    IsDGCategory k (E ≫ s) (E ≫ r) := by
  have hp := FurtherNotions.isPresentableCommutativeModule_of_isEquivalence hE hM' h.1
  have hs := h.1.choose.isCoCartesianFibration
  have hs' := hp.choose.isCoCartesianFibration
  have := hs.1
  have := hs'.1
  have : SSet.Quasicategory (NMarked.{u + 1} Unit) :=
    inferInstanceAs (SSet.Quasicategory (nerve _))
  obtain ⟨h₁, h₂, _, h₃, h₄⟩ :=
    (hE.isEquivalenceOver hs' hs rfl).isEquivalence_fibreMap (NMarked.pt 0)
  exact ⟨hp, isStableCategory_of_isEquivalence ⟨h₂, h₁, _, h₄.symm, h₃.symm⟩ h.2⟩

/-- **The zero DG category**: the point, on which complexes act. -/
theorem isDGCategory_zero [Algebra ℚ k] :
    IsDGCategory k (functorModule.toBase (𝟙 NFin.{u + 1}) (vectProj k))
      (functorModule.toAlgebra (𝟙 NFin.{u + 1}) (vectProj k)) :=
  FurtherNotions.isPresentableStable_zero (isSymmetricMonoidal_modProj (groundSemifree k))

/-- The infinity-category of complexes, from which the action on a DG category is read. -/
noncomputable abbrev Complexes (k : Type u) [CommRing k] : SSet.{u + 1} :=
  deltaUnderlying 1 (associativeMonoidal (vectProj k))

/-- The infinity-category underlying a DG category, on which complexes act from the left. -/
noncomputable abbrev Objects {M : SSet.{u + 1}} {s : M ⟶ NMarked.{u + 1} Unit}
    {r : M ⟶ (Vect k : SSet.{u + 1})} (h : IsDGCategory k s r) : SSet.{u + 1} :=
  tensoredUnderlying (associativeMonoidal (vectProj k))
    (commutativeModuleRestrictionToMonoidal (vectProj k) s r h.1.choose.comp_eq)

/-- **Complexes of morphisms.**  In a DG category, tensoring an object `m` with complexes has a
right adjoint: it sends an object to the complex of morphisms from `m` to it. -/
theorem exists_adjunction_tensoring [Algebra ℚ k] {M : SSet.{u + 1}} {s : M ⟶ NMarked.{u + 1} Unit}
    {r : M ⟶ (Vect k : SSet.{u + 1})} (h : IsDGCategory k s r)
    {T : Complexes k ⊗ Objects h ⟶ Objects h} (hT : IsActionFunctor _ _ T)
    (m : (Objects h) _⦋0⦌) :
    ∃ (hV : SSet.Quasicategory (Complexes k)) (hC : SSet.Quasicategory (Objects h))
      (G : (⟨Objects h, hC⟩ : SSet.QCat.{u + 1}) ⟶ ⟨Complexes k, hV⟩),
      Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk (lift (𝟙 _) (SSet.const m) ≫ T))
        G) := by
  obtain ⟨⟨_, -, hC, hc⟩, -⟩ := id h
  have := isIso_associativeUnderlying (vectProj k)
  obtain ⟨hk, hp⟩ : ∃ _ : SSet.Quasicategory (underlying (vectProj k) : SSet.{u + 1}), _ :=
    isPresentablySymmetricMonoidal_vect.1
  have hE := isEquivalence_of_isIso (inv (associativeUnderlying (vectProj k)))
  have hV := hE.2.1
  exact ⟨hV, hC.1, (FoundationalLemmas.PrL.preservesSmallColimits_iff_exists_adjunction
    (X := ⟨_, hV, hE.isPresentable_iff.1 hp⟩) (Y := ⟨_, hC⟩) _).1 ((hc T hT).1 m)⟩

/-- In a DG category, tensoring an object with complexes is a left adjoint. -/
theorem exists_isLeftAdjoint_tensoring [Algebra ℚ k] {M : SSet.{u + 1}}
    {s : M ⟶ NMarked.{u + 1} Unit} {r : M ⟶ (Vect k : SSet.{u + 1})} (h : IsDGCategory k s r)
    {T : Complexes k ⊗ Objects h ⟶ Objects h} (hT : IsActionFunctor _ _ T)
    (m : (Objects h) _⦋0⦌) : ∃ G, IsLeftAdjoint (lift (𝟙 _) (SSet.const m) ≫ T) G :=
  have ⟨_, _, G, ⟨hG⟩⟩ := exists_adjunction_tensoring h hT m
  ⟨G.hom, hG.isLeftAdjoint⟩

/-- A point with a vertex of `Vect` over the set `{*, 1}` as its action is not a DG category: the
action does not lie over the pointed sets of the module. -/
theorem not_isDGCategory_point :
    ¬ IsDGCategory k (SSet.const (InfinityCat.NMarked.pt 0) : (Δ[0] : SSet.{u + 1}) ⟶ _)
      (SSet.const ((InfinityCat.underlying (vectProj k)).ι.app _ (vectUnit k))) := by
  rintro ⟨⟨h, -⟩, -⟩
  have h₁ := congrArg (fun f : (Δ[0] : SSet.{u + 1}) ⟶ NFin.{u + 1} =>
    f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) h.comp_eq
  have h₂ : (vectProj k).app _ ((InfinityCat.underlying (vectProj k)).ι.app _ (vectUnit k)) =
      NFin.pt.{u + 1} 1 :=
    (vertex_mem_fibre_iff _ _ _).1 (vectUnit k).2
  simp only [SSet.const_comp, SSet.const_app] at h₁
  have h₃ : (NMarked.collapse.{u + 1}).app _ (NMarked.pt (ι := Unit) 0) = NFin.pt.{u + 1} 0 :=
    nerveEquiv.injective rfl
  exact absurd (congrArg (fun F => (ComposableArrows.left F).card) (h₂.symm.trans (h₁.trans h₃)))
    Nat.one_ne_zero

/-- **The action must preserve colimits.**  Through the symmetric monoidal functor that sends every
complex to `k`, complexes act on complexes, which are presentable and stable, but this is no DG
category. -/
theorem exists_not_isDGCategory_constantAction [Algebra ℚ k] [Nontrivial k] :
    ∃ F : (Vect k : SSet.{u + 1}) ⟶ Vect k, IsSymMonFunctor (vectProj k) (vectProj k) F ∧
      SSet.IsStableCategory (fibre (functorModule.toBase (vectProj k) F) (NMarked.pt 0) :
        SSet.{u + 1}) ∧
      ¬ IsDGCategory k (functorModule.toBase (vectProj k) F)
        (functorModule.toAlgebra (vectProj k) F) := by
  obtain ⟨F, hF, hu⟩ := exists_isSymMonFunctor_unitObject (groundSemifree k)
  have hk := isSymmetricMonoidal_modProj (groundSemifree k)
  obtain ⟨i₁, _, S', h₁, h₂⟩ := FurtherNotions.isEquivalence_functorModuleFamily_zero hk hk hF
  refine ⟨F, hF, isStableCategory_of_isEquivalence ⟨inferInstance, i₁, _, h₂.symm, h₁.symm⟩
    isStableCategory_vect, fun h => ?_⟩
  obtain ⟨hst, hcol⟩ := (isDGCategory_functorModule_iff (C := ⟨Vect k, vectProj k, hk⟩)
    isPresentablySymmetricMonoidal_vect hF).1 h
  have := hst.quasicategory
  obtain ⟨z, hz⟩ := hst.exists_zero
  have h₁ := isZero_hoObj (hu z ▸ isZeroVertex_app_of_preservesSmallColimits hcol ⟨z, hz⟩ hz)
  have h₂ : (1 : (groundSemifree k).1.zeroHomology) = 0 :=
    bijective_scalarEnd_unitObject.1 (h₁.eq_of_src _ _)
  obtain ⟨b, -, hb⟩ := Ideal.Quotient.eq_zero_iff_mem.1 h₂
  exact zero_ne_one (α := k) hb

open TensorPresentableSanity in
/-- **Sets are no DG category.**  Products of sets preserve colimits in each variable, and every
complex acts as the one-point set, but sets are not stable. -/
theorem not_isDGCategory_sets :
    setsProd.IsPresentablySymmetricMonoidal.{0} ∧
      IsSymMonFunctor (vectProj ℚ) setsProd.proj (vectProj ℚ ≫ TypeProd.unitMap) ∧
        ¬ IsDGCategory ℚ (functorModule.toBase setsProd.proj (vectProj ℚ ≫ TypeProd.unitMap))
          (functorModule.toAlgebra setsProd.proj (vectProj ℚ ≫ TypeProd.unitMap)) := by
  have hF : IsSymMonFunctor (vectProj ℚ) setsProd.proj (vectProj ℚ ≫ TypeProd.unitMap) :=
    ⟨(Category.assoc _ _ _).trans (Category.comp_id _), fun e _ =>
      TypeProd.isCoCartesianEdge_unitMap _⟩
  have hC := PresentablyMonoidalSanity.isPresentablySymmetricMonoidal_setsProd
  refine ⟨hC, hF, fun h => ?_⟩
  obtain ⟨hst, -⟩ := (isDGCategory_functorModule_iff (k := ℚ) hC hF).1 h
  have := hst.quasicategory
  obtain ⟨z, hz⟩ := (isStableCategory_of_isEquivalence
    (isEquivalence_of_isIso TypeProd.underlyingIso.inv) hst).exists_zero
  obtain ⟨Z, rfl⟩ := nerveEquiv.symm.surjective z
  have hZ := (SSet.isZeroVertex_nerve_iff_isZero Z).1 hz
  exact (hZ.to_ PEmpty (hZ.from_ PUnit PUnit.unit)).elim

/-! ### Modules over an algebra -/

/-- The infinity-category underlying the DG category of modules over `R` is that of the modules
over `R`. -/
theorem exists_isEquivalence_underlying [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {C : Over (NMarked.{u + 1} Unit ⊗ (Vect k : SSet.{u + 1}))}
    (h : IsDGCategoryByBaseChange (algebraVertex R) C) :
    ∃ E : (fibre (C.hom ≫ fst _ _) (NMarked.pt 0) : SSet.{u + 1}) ⟶ moduleCategory R,
      IsEquivalence E := by
  obtain ⟨hC, -, F, G, -, hF, hG⟩ := h
  have hR := isSymmetricMonoidal_modProj R
  have hk := isSymmetricMonoidal_modProj (groundSemifree k)
  have : SSet.InnerFibration (C.hom ≫ fst _ _) := hC.1.choose.isCoCartesianFibration.1
  have : SSet.InnerFibration (functorModule.toBase (modProj (algebraVertex R)) F) :=
    (FurtherNotions.isCommutativeModule_functorModule hk hR hF).isCoCartesianFibration.1
  have : SSet.InnerFibration (lift (functorModule.toBase (modProj (algebraVertex R)) F)
      (functorModule.toAlgebra (modProj (algebraVertex R)) F) ≫ fst _ _) := by
    rwa [lift_fst]
  have h : IsEquivalenceOver (C.hom ≫ fst _ _)
      (functorModule.toBase (modProj (algebraVertex R)) F) G := by
    simpa only [lift_fst] using hG.comp_base (b := fst _ _)
  exact ⟨_, (h.isEquivalence_fibreMap (NMarked.pt 0)).comp
    (FurtherNotions.isEquivalence_functorModuleFamily_zero hk hR hF)⟩

/-- **The modules over every algebra are a DG category** by base change from `k`. -/
theorem exists_isDGCategoryByBaseChange [Algebra ℚ k]
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    ∃ C, IsDGCategoryByBaseChange (algebraVertex R) C ∧
      ∃ E : (fibre (C.hom ≫ fst _ _) (NMarked.pt 0) : SSet.{u + 1}) ⟶ moduleCategory R,
        IsEquivalence E := by
  obtain ⟨C, hC⟩ := FurtherNotions.PerfectModules.exists_isDGCategoryByBaseChange (algebraVertex R)
  exact ⟨C, hC, exists_isEquivalence_underlying hC⟩

/-- **Modules over polynomials.**  Over a field of characteristic zero the DG category of modules
over the polynomials in `n` variables is the derived infinity-category of these modules. -/
theorem exists_isEquivalence_polynomial (K : Type u) [Field K] [CharZero K] (n : ℕ)
    {C : Over (NMarked.{u + 1} Unit ⊗ (Vect K : SSet.{u + 1}))}
    (h : IsDGCategoryByBaseChange (algebraVertex (polynomialDGAlgebra K n)) C) :
    ∃ E : (fibre (C.hom ≫ fst _ _) (NMarked.pt 0) : SSet.{u + 1}) ⟶
      derivedInfinityCategory (ModuleCat.{u} (MvPolynomial (Fin n) K)), IsEquivalence E :=
  have ⟨_, hE⟩ := exists_isEquivalence_underlying h
  have ⟨_, hE'⟩ := DGExamples.exists_isEquivalence_derivedInfinityCategory
    (isSemifree_ofAlgebra_mvPolynomial K n)
  ⟨_, hE.comp hE'⟩

/-- A module over complexes is an infinity-category. -/
theorem quasicategory_of_isCommutativeModule {M : SSet.{u + 1}} {s : M ⟶ NMarked.{u + 1} Unit}
    {r : M ⟶ (Vect k : SSet.{u + 1})} (h : IsCommutativeModule (vectProj k) s r) :
    SSet.Quasicategory M := by
  have := h.isCoCartesianFibration.1
  have : SSet.Quasicategory (NMarked.{u + 1} Unit) :=
    inferInstanceAs (SSet.Quasicategory (nerve _))
  exact SSet.quasicategory_of_innerFibration s

/-- Every base change from `k` to `R` gives the DG category of modules over `R`. -/
theorem exists_isEquivalenceOver_functorModule [Algebra ℚ k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {C : Over (NMarked.{u + 1} Unit ⊗ (Vect k : SSet.{u + 1}))}
    (h : IsDGCategoryByBaseChange (algebraVertex R) C)
    {e : SSet.Edge (algebraVertex (groundSemifree k)) (algebraVertex R)}
    {F : (Vect k : SSet.{u + 1}) ⟶ Mod (algebraVertex R)}
    (he : IsAssociatedFunctor (moduleFamilyToAlgebra k) e F)
    (hF : IsSymMonFunctor (vectProj k) (modProj (algebraVertex R)) F) :
    ∃ G, IsEquivalenceOver C.hom (lift (functorModule.toBase (modProj (algebraVertex R)) F)
      (functorModule.toAlgebra (modProj (algebraVertex R)) F)) G := by
  obtain ⟨hC, e', F', G, he', hF', hG⟩ := h
  have hR := isSymmetricMonoidal_modProj R
  have hk := isSymmetricMonoidal_modProj (groundSemifree k)
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq e
  obtain ⟨φ', hφ'⟩ := exists_algebraEdge_eq e'
  obtain ⟨E, hE⟩ := FurtherNotions.exists_isEquivalenceOver_functorModule hk hR hF' hF
    (IsAssociatedFunctor.areNaturallyEquivalent
      (isCoCartesianFibration_moduleFamilyProj k).of_lift_fst (hφ'.symm.trans
        ((congrArg (fun ψ => (algebraEdge ψ).edge) (groundAlgebra_hom_ext φ' φ)).trans hφ)) he' he)
  have := quasicategory_of_isCommutativeModule hC.1.choose
  have := quasicategory_of_isCommutativeModule
    (FurtherNotions.isCommutativeModule_functorModule hk hR hF)
  exact ⟨_, FurtherNotions.isEquivalenceOver_comp hG hE⟩

/-- **The DG category of modules over `R` is unique** up to equivalence over the finite sets with a
marked point and over `Vect`, and nothing else is fixed. -/
theorem isDGCategoryByBaseChange_iff_exists_isEquivalenceOver [Algebra ℚ k] {R : (DGAlgebra k) _⦋0⦌}
    {C C' : Over (NMarked.{u + 1} Unit ⊗ (Vect k : SSet.{u + 1}))}
    (h : IsDGCategoryByBaseChange R C)
    (h' : IsDGCategory k (C'.hom ≫ fst _ _) (C'.hom ≫ snd _ _)) :
    IsDGCategoryByBaseChange R C' ↔ ∃ E : C'.left ⟶ C.left, IsEquivalenceOver C'.hom C.hom E := by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq R
  obtain ⟨h, e, F, G, he, hF, hG⟩ := h
  have := quasicategory_of_isCommutativeModule h.1.choose
  have := quasicategory_of_isCommutativeModule h'.1.choose
  have := quasicategory_of_isCommutativeModule (FurtherNotions.isCommutativeModule_functorModule
    (isSymmetricMonoidal_modProj (groundSemifree k)) (isSymmetricMonoidal_modProj R) hF)
  refine ⟨fun h' => ?_, fun ⟨E, hE⟩ =>
    ⟨h', e, F, E ≫ G, he, hF, FurtherNotions.isEquivalenceOver_comp hE hG⟩⟩
  obtain ⟨E, hE⟩ := exists_isEquivalenceOver_functorModule h' he hF
  obtain ⟨H, hH⟩ := FurtherNotions.exists_isEquivalenceOver_inverse hG
  exact ⟨_, FurtherNotions.isEquivalenceOver_comp hE hH⟩

/-- **The ground ring acts through the structure map of `R`.**  In the DG category of modules over
`R` there is an object `m` such that the complex of morphisms from `m` to a module is that module,
with the scalars restricted to `k`. -/
theorem exists_adjunction_restriction [Algebra ℚ k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {C : Over (NMarked.{u + 1} Unit ⊗ (Vect k : SSet.{u + 1}))}
    (h : IsDGCategoryByBaseChange (algebraVertex R) C)
    {T : Complexes k ⊗ Objects h.1 ⟶ Objects h.1} (hT : IsActionFunctor _ _ T)
    (φ : groundAlgebra k ⟶ R.1) :
    ∃ (m : (Objects h.1) _⦋0⦌) (G : Objects h.1 ⟶ Complexes k)
      (E : Objects h.1 ⟶ moduleCategory R)
      (ρ : moduleCategory R ⟶ moduleCategory (groundSemifree k)),
      IsLeftAdjoint (lift (𝟙 _) (SSet.const m) ≫ T) G ∧
        IsEquivalence E ∧ IsRestrictionOfScalars φ ρ ∧
          AreNaturallyEquivalent (G ≫ associativeUnderlying (vectProj k)) (E ≫ ρ) := by
  have hR := isSymmetricMonoidal_modProj R
  have hk := isSymmetricMonoidal_modProj (groundSemifree k)
  obtain ⟨F, F₁, ρ, he, hF, hF₁, hρ, hV, hM, ⟨adj⟩⟩ :=
    exists_transport_restriction (R := groundSemifree k) φ
  obtain ⟨E, hE⟩ := exists_isEquivalenceOver_functorModule h he hF
  have hC := h.1.1.choose
  have hM' := FurtherNotions.isCommutativeModule_functorModule hk hR hF
  have := quasicategory_of_isCommutativeModule hC
  have := quasicategory_of_isCommutativeModule hM'
  have : SSet.InnerFibration (C.hom ≫ fst _ _) := hC.isCoCartesianFibration.1
  have : SSet.InnerFibration (lift (functorModule.toBase (modProj (algebraVertex R)) F)
      (functorModule.toAlgebra (modProj (algebraVertex R)) F) ≫ fst _ _) := by
    rw [lift_fst]
    exact hM'.isCoCartesianFibration.1
  obtain ⟨m, Ψ, hΨ, hmΨ⟩ := FurtherNotions.exists_isActionFunctor_unit
    (C := ⟨Mod (algebraVertex R), modProj (algebraVertex R), hR⟩) hC hF
    (by simpa only [lift_fst] using hE.comp_base (b := fst _ _))
    (by simpa using hE.1 =≫ snd _ _) rfl hT
  have := isIso_associativeUnderlying (vectProj k)
  have hA := (isEquivalence_of_isIso (inv (associativeUnderlying (vectProj k)))).2.1
  obtain rfl : F₁ = fibreMap F hF.1 (NFin.pt 1) :=
    (cancel_mono (underlying (modProj (algebraVertex R))).ι).1
      (hF₁.trans (SSet.Subcomplex.lift_ι _ _).symm)
  obtain ⟨G, ⟨hG⟩, hρ'⟩ := exists_rightAdjoint_square
    (C := ⟨Complexes k, hA⟩) (D := ⟨Objects h.1, hΨ.1⟩)
    (ObjectProperty.homMk (lift (𝟙 _) (SSet.const m) ≫ T)) adj
    (ΦC := ObjectProperty.homMk (associativeUnderlying (vectProj k))) (ΦD := ObjectProperty.homMk Ψ)
    (isEquivalence_of_isIso (associativeUnderlying (vectProj k))) hΨ hmΨ
  exact ⟨m, G.hom, Ψ, ρ, hG.isLeftAdjoint, hΨ, hρ, hρ'⟩

/-- Complexes, acting on themselves by their tensor product, are the DG category of modules over
`k`. -/
theorem isDGCategoryByBaseChange_vect [Algebra ℚ k] :
    IsDGCategoryByBaseChange (algebraVertex (groundSemifree k))
      (Over.mk (lift (selfModule.toBase (vectProj k)) (selfModule.toAlgebra (vectProj k)))) := by
  have hk : IsSymmetricMonoidal (vectProj k) := isSymmetricMonoidal_modProj (groundSemifree k)
  have hI : IsSymMonFunctor (vectProj k) (modProj (algebraVertex (groundSemifree k))) (𝟙 _) :=
    ⟨Category.id_comp _, fun _ he => he⟩
  obtain ⟨G, hG⟩ := FurtherNotions.exists_isEquivalenceOver_selfModule hk
  obtain ⟨C, hC, -⟩ := exists_isDGCategoryByBaseChange (groundSemifree k)
  obtain ⟨E, hE⟩ := exists_isEquivalenceOver_functorModule hC (e := SSet.Edge.id _) (F := 𝟙 _)
    (isAssociatedFunctor_id (isCoCartesianFibration_moduleFamilyProj k).of_lift_fst _) hI
  have := quasicategory_of_isCommutativeModule hC.1.1.choose
  have := quasicategory_of_isCommutativeModule (isDGCategory_vect (k := k)).1.choose
  have := quasicategory_of_isCommutativeModule (FurtherNotions.isCommutativeModule_functorModule
    hk (isSymmetricMonoidal_modProj (groundSemifree k)) hI)
  obtain ⟨H, hH⟩ := FurtherNotions.exists_isEquivalenceOver_inverse hE
  have hGH := FurtherNotions.isEquivalenceOver_comp hG hH
  exact (isDGCategoryByBaseChange_iff_exists_isEquivalenceOver hC
    (by simpa using isDGCategory_vect)).2 ⟨_, hGH⟩

open Limits in
/-- **The algebra matters**: the DG category of modules over `R` is zero exactly if `1` is a
boundary in `R`. -/
theorem isZero_iff_subsingleton_zeroHomology [Algebra ℚ k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {C : Over (NMarked.{u + 1} Unit ⊗ (Vect k : SSet.{u + 1}))}
    (h : IsDGCategoryByBaseChange (algebraVertex R) C) :
    (∀ X : SSet.hoFunctor.obj (fibre (C.hom ≫ fst _ _) (NMarked.pt 0) : SSet.{u + 1}),
      IsZero X) ↔ Subsingleton (zeroHomology R.1) := by
  obtain ⟨E, hE⟩ := exists_isEquivalence_underlying h
  have := isEquivalence_hoFunctor_map hE
  let F := (SSet.hoFunctor.map E).toFunctor
  rw [← isZero_modules_iff]
  exact ⟨fun h X => .of_full_of_faithful_of_isZero F.inv X (h _),
    fun h X => .of_full_of_faithful_of_isZero F X (h _)⟩

/-- The zero DG category is not that of modules over `k`. -/
theorem not_isDGCategoryByBaseChange_zero [Algebra ℚ k] [Nontrivial k] :
    ¬ IsDGCategoryByBaseChange (algebraVertex (groundSemifree k))
      (Over.mk (lift (functorModule.toBase (𝟙 NFin.{u + 1}) (vectProj k))
        (functorModule.toAlgebra (𝟙 NFin.{u + 1}) (vectProj k)))) := by
  intro h
  have h₁ := (isZero_iff_subsingleton_zeroHomology h).1 ((congrArg
    (fun s : _ ⟶ NMarked.{u + 1} Unit => ∀ X : SSet.hoFunctor.obj (fibre s (NMarked.pt 0) :
      SSet.{u + 1}), Limits.IsZero X) (lift_fst _ _)).mpr
        (FurtherNotions.isZero_functorModule_zero (isSymmetricMonoidal_modProj (groundSemifree k))))
  obtain ⟨b, -, hb⟩ := Ideal.Quotient.eq_zero_iff_mem.1 (h₁.elim 1 0)
  exact zero_ne_one (α := k) hb

end DerivedGeometry.DGCategorySanity
