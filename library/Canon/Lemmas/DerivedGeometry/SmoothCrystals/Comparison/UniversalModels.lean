import Canon.Lemmas.DerivedGeometry.DGModule.DerivedBaseChange
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.LocalisationUniversal
import Canon.Lemmas.InfinityCat.DerivedCategory.FibrantReplacement
import Mathlib.Algebra.Homology.CochainComplexOpposite
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The crystals at the universal point are the complexes with scalars restricted

A resolved model of `R` has no elements of negative degree and its homology is `R`, in degree
zero.  Over it the fibre at the universal point of a complex of modules over the operators is the
complex itself, with scalars restricted to functions; so the modules of the crystals at that
point are, up to natural quasi-isomorphism, the resolutions of the restricted complexes.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.PointModels.homologyVanishes_universalAlg`;
* `DerivedGeometry.SmoothCrystals.PointModels.zeroHomologyEquiv`: `H₀` of the model is `R`;
* `DerivedGeometry.SmoothCrystals.PointModels.universalModules`: the modules at the point;
* `DerivedGeometry.SmoothCrystals.PointModels.toRestricted`: the natural quasi-isomorphism.
-/

noncomputable section

universe u

open CategoryTheory Opposite DirectSum TensorProduct

namespace ModuleCat

variable {A S : Type u} [CommRing A] [Ring S]

/-- Restriction of scalars to a commutative ring keeps quasi-isomorphisms of complexes. -/
theorem quasiIso_mapHomologicalComplex_restrictScalars (j : A →+* S)
    {K K' : CochainComplex (ModuleCat.{u} S) ℤ} (φ : K ⟶ K') [QuasiIso φ] :
    QuasiIso (((restrictScalars.{u} j).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) := by
  have hexact : (∀ T : ShortComplex (ModuleCat.{u} S), T.Exact →
      (T.map (restrictScalars.{u} j)).Exact) ↔
      (Limits.PreservesFiniteLimits (restrictScalars.{u} j) ∧
        Limits.PreservesFiniteColimits (restrictScalars.{u} j)) :=
    (Functor.exact_tfae _).out 1 3
  obtain ⟨_, _⟩ := hexact.1 fun T hT => by
    rw [ShortComplex.moduleCat_exact_iff] at hT ⊢
    exact hT
  infer_instance

end ModuleCat

namespace InfinityCat

/-- Reindexing cochain complexes as chain complexes keeps quasi-isomorphisms. -/
theorem quasiIso_cochainComplexEquivalence_inverse_map {A : Type*} [Category* A] [Abelian A]
    {K K' : CochainComplex A ℤ} (φ : K ⟶ K') [QuasiIso φ] :
    QuasiIso ((ChainComplex.cochainComplexEquivalence A).inverse.map φ) := by
  let e := ChainComplex.cochainComplexEquivalence A
  refine (quasiIso_cochainComplexEquivalence_functor_map_iff _).1 ?_
  exact (quasiIso_iff_of_arrow_mk_iso _ φ (Arrow.isoMk (e.counitIso.app K) (e.counitIso.app K')
    (e.counitIso.hom.naturality φ).symm)).2 inferInstance

end InfinityCat

namespace DerivedGeometry.SmoothCrystals.PointModels

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] {Q : PointModels k R}

attribute [local instance] functionsModule

/-- The model of `R` has no elements of negative degree. -/
theorem deg_universalAlg_eq_bot : ∀ m < 0, Q.universalAlg.1.obj.deg m = ⊥ :=
  Q.universalAlg.2.deg_eq_bot

/-- The map to `R`, on an element of degree other than zero. -/
theorem aug_eq_zero_of_ne {n : ℤ} (hn : n ≠ 0) {a : Q.universalAlg.1.obj.carrier}
    (ha : a ∈ Q.universalAlg.1.obj.deg n) :
    (Q.aug (ClassicalPoint.universal k R)).toAlgHom a = (0 : R) :=
  CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hn ((Q.aug (ClassicalPoint.universal k R)).map_mem ha)

/-- The homology of the model of `R` vanishes outside degree zero. -/
theorem homologyVanishes_universalAlg (hQ : Q.IsResolved) (i : ℤ) (hi : i ≠ 0) :
    (DGModule.self Q.universalAlg.1.obj).HomologyVanishes i := by
  intro a ha
  have ha' : a ∈ Q.universalAlg.1.obj.deg (i + 1 - 1) := by
    rw [add_sub_cancel_right]
    exact ha.1
  obtain ⟨c, hc, -, hdc⟩ := hQ.acyclic_kernel (ClassicalPoint.universal k R) (i + 1) a ha'
    (aug_eq_zero_of_ne hi ha.1) ha.2
  exact ⟨c, hc, hdc⟩

/-- The map to `R` on the cycles of degree zero. -/
def zeroCyclesAug : CommDGAlgCat.zeroCycles Q.universalAlg.1 →+* R :=
  (Q.aug (ClassicalPoint.universal k R)).toAlgHom.toRingHom.comp
    (CommDGAlgCat.zeroCycles Q.universalAlg.1).val.toRingHom

/-- It kills the boundaries. -/
theorem zeroBoundaries_le_ker_zeroCyclesAug :
    CommDGAlgCat.zeroBoundaries Q.universalAlg.1 ≤ RingHom.ker (zeroCyclesAug (Q := Q)) := by
  rintro z ⟨c, -, hc⟩
  refine (congrArg (Q.aug (ClassicalPoint.universal k R)).toAlgHom hc.symm).trans ?_
  exact ((Q.aug (ClassicalPoint.universal k R)).map_d c).trans rfl

/-- The map from homology in degree zero to `R`. -/
def zeroHomologyAug : CommDGAlgCat.zeroHomology Q.universalAlg.1 →+* R :=
  Ideal.Quotient.lift (CommDGAlgCat.zeroBoundaries Q.universalAlg.1) zeroCyclesAug
    zeroBoundaries_le_ker_zeroCyclesAug

/-- It is bijective when the models are resolved. -/
theorem bijective_zeroHomologyAug (hQ : Q.IsResolved) :
    Function.Bijective (zeroHomologyAug (Q := Q)) := by
  let u := ClassicalPoint.universal k R
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun r => ?_⟩
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, hc, -, hdc⟩ := hQ.acyclic_kernel u 1 z.1 (by simpa using z.2.1) hx z.2.2
    exact Ideal.Quotient.eq_zero_iff_mem.2 ⟨c, hc, hdc⟩
  · obtain ⟨a, ha, e⟩ := hQ.surjective u 0 r
      (CommDGAlgCat.mem_degreeZeroDeg_zero (k := k) (A := u.alg) r)
    have hd : Q.universalAlg.1.obj.d a = 0 := by
      have h := Q.universalAlg.1.obj.d_mem ha
      rwa [deg_universalAlg_eq_bot _ (by omega), Submodule.mem_bot] at h
    exact ⟨Ideal.Quotient.mk _ ⟨a, ha, hd⟩, e⟩

/-- `H₀` of the model of `R` is `R`. -/
def zeroHomologyEquiv (hQ : Q.IsResolved) :
    CommDGAlgCat.zeroHomology Q.universalAlg.1 ≃+* R :=
  RingEquiv.ofBijective zeroHomologyAug (bijective_zeroHomologyAug hQ)

/-- The map to `R` is the projection to homology in degree zero. -/
theorem zeroHomologyAug_toZeroHomologyHom (a : Q.universalAlg.1.obj.carrier) :
    zeroHomologyAug ((toZeroHomologyHom deg_universalAlg_eq_bot).toAlgHom a) =
      (Q.aug (ClassicalPoint.universal k R)).toAlgHom a := by
  induction a using DirectSum.Decomposition.inductionOn Q.universalAlg.1.obj.deg with
  | zero =>
    exact ((congrArg zeroHomologyAug (map_zero _)).trans (map_zero _)).trans (map_zero _).symm
  | add x y hx hy =>
    exact ((congrArg zeroHomologyAug (map_add _ x y)).trans (map_add _ _ _)).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)
  | @homogeneous n a =>
    rcases eq_or_ne n 0 with rfl | hn
    · have hd : Q.universalAlg.1.obj.d a.1 = 0 := by
        have h := Q.universalAlg.1.obj.d_mem a.2
        rwa [deg_universalAlg_eq_bot _ (by omega), Submodule.mem_bot] at h
      exact congrArg zeroHomologyAug (toZeroHomology_coe deg_universalAlg_eq_bot ⟨a.1, a.2, hd⟩)
    · exact ((congrArg zeroHomologyAug (toZeroHomology_of_ne deg_universalAlg_eq_bot hn a.2)).trans
        (map_zero _)).trans (aug_eq_zero_of_ne hn a.2).symm

variable (Q) in
/-- `H₀` of the model acting through multiplication operators. -/
def zeroScalars : CommDGAlgCat.zeroHomology Q.universalAlg.1 →+* differentialOperators k R :=
  (functionsHom k R).comp zeroHomologyAug

variable (Q) in
/-- A complex of modules over the operators, with scalars restricted to `H₀` of the model, as a
chain complex. -/
def restrictedComplex :
    CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ ⥤
      ChainComplex (ModuleCat.{u} (CommDGAlgCat.zeroHomology Q.universalAlg.1)) ℤ :=
  (ModuleCat.restrictScalars.{u} Q.zeroScalars).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    (ChainComplex.cochainComplexEquivalence _).inverse

/-- The map of fibres at the universal point on a summand. -/
theorem ofComplexMap_fibreComplexMap_of
    {L L' : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ} (φ : L ⟶ L') (n : ℤ)
    (r : (ClassicalPoint.universal k R).alg) (m : L.X (-n)) :
    (DGModule.ofComplexMap k (fibreComplexMap (ClassicalPoint.universal k R) φ)).toLinearMap
        (DirectSum.of (fun n : ℤ => (fibreComplex (ClassicalPoint.universal k R) L).X (-n)) n
          (r ⊗ₜ[R] m)) =
      DirectSum.of (fun n : ℤ => (fibreComplex (ClassicalPoint.universal k R) L').X (-n)) n
        (r ⊗ₜ[R] (φ.f (-n)).hom m) := by
  refine (DGModule.ofComplexMap_apply _ _).trans ((DGModule.sumMap_of _ _ n _).trans ?_)
  rfl

/-- Maps out of the fibre sum agree if they agree on elementary tensors. -/
theorem fibreSum_hom_ext {L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ}
    {M : Type u} [AddCommGroup M]
    {f g : (⨁ n : ℤ, (fibreComplex (ClassicalPoint.universal k R) L).X (-n)) →+ M}
    (h : ∀ (n : ℤ) (r : (ClassicalPoint.universal k R).alg) (m : L.X (-n)),
      f (DirectSum.of (fun n : ℤ => (fibreComplex (ClassicalPoint.universal k R) L).X (-n)) n
          (r ⊗ₜ[R] m)) =
        g (DirectSum.of (fun n : ℤ => (fibreComplex (ClassicalPoint.universal k R) L).X (-n)) n
          (r ⊗ₜ[R] m))) : f = g := by
  refine DirectSum.addHom_ext fun n y => ?_
  let ι := DirectSum.of
    (fun n : ℤ => (fibreComplex (ClassicalPoint.universal k R) L).X (-n)) n
  change f (ι y) = g (ι y)
  induction y using TensorProduct.induction_on with
  | zero =>
    exact ((congrArg f (map_zero ι)).trans (map_zero f)).trans
      ((congrArg g (map_zero ι)).trans (map_zero g)).symm
  | add a b ha hb =>
    exact ((congrArg f (map_add ι a b)).trans (map_add f _ _)).trans
      ((congrArg₂ (· + ·) ha hb).trans ((congrArg g (map_add ι a b)).trans (map_add g _ _)).symm)
  | tmul r m => exact h n r m

variable (Q) in
/-- The module at the universal point of the crystal of a complex, before resolving. -/
def universalFibre :
    CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ ⥤
      DGModule Q.universalAlg.1.obj where
  obj L := (Q.crystalObj (ClassicalPoint.universal k R, L)).module
  map φ := DGModule.restrictHom (Q.aug (ClassicalPoint.universal k R))
    (DGModule.ofComplexMap k (fibreComplexMap (ClassicalPoint.universal k R) φ))
  map_id L := DGModule.hom_ext fun x => DFunLike.congr_fun (fibreSum_hom_ext
    (f := (DGModule.ofComplexMap k
      (fibreComplexMap (ClassicalPoint.universal k R) (𝟙 L))).toLinearMap.toAddMonoidHom)
    (g := AddMonoidHom.id _) fun n r m => ofComplexMap_fibreComplexMap_of _ n r m) x
  map_comp φ ψ := DGModule.hom_ext fun x => DFunLike.congr_fun (fibreSum_hom_ext
    (f := (DGModule.ofComplexMap k
      (fibreComplexMap (ClassicalPoint.universal k R) (φ ≫ ψ))).toLinearMap.toAddMonoidHom)
    (g := (DGModule.ofComplexMap k
      (fibreComplexMap (ClassicalPoint.universal k R) ψ)).toLinearMap.toAddMonoidHom.comp
        (DGModule.ofComplexMap k
          (fibreComplexMap (ClassicalPoint.universal k R) φ)).toLinearMap.toAddMonoidHom)
    fun n r m => (ofComplexMap_fibreComplexMap_of _ n r m).trans
      (((congrArg (DGModule.ofComplexMap k
        (fibreComplexMap (ClassicalPoint.universal k R) ψ)).toLinearMap
          (ofComplexMap_fibreComplexMap_of φ n r m)).trans
        (ofComplexMap_fibreComplexMap_of ψ n r ((φ.f (-n)).hom m))).trans rfl).symm) x

variable (Q) in
/-- The modules of the crystals at the universal point. -/
def universalModules :
    CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ ⥤
      SemifreeModuleCat Q.universalAlg.1.obj :=
  (CochainComplex.SemifreeResolution.functor (differentialOperators k R) ⋙ Q.universalFibre) ⋙
    DGModule.resolutionFunctor Q.universalAlg.1.obj

/-- The fibre at the universal point is the module. -/
theorem bijective_lid (M : ModuleCat.{u} (differentialOperators k R)) :
    Function.Bijective fun x : (ClassicalPoint.universal k R).alg ⊗[R] M =>
      TensorProduct.lid R M x :=
  (TensorProduct.lid R M).bijective

variable (Q) in
/-- The complexes with restricted scalars, as modules over the model. -/
abbrev restrictedSum :
    CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ ⥤
      DGModule Q.universalAlg.1.obj :=
  Q.restrictedComplex ⋙ sumComplexFunctor Q.universalAlg.1 ⋙
    DGModule.restrictFunctor (toZeroHomologyHom deg_universalAlg_eq_bot)

variable (Q) in
/-- The fibres at the universal point, to the complexes, on sums. -/
def fibreSumHom (L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) :
    (⨁ n : ℤ, (fibreComplex (ClassicalPoint.universal k R) L).X (-n)) →+
      ⨁ n : ℤ, (Q.restrictedComplex.obj L).X n :=
  DirectSum.map fun n : ℤ =>
    (show (fibreComplex (ClassicalPoint.universal k R) L).X (-n) →+
        (Q.restrictedComplex.obj L).X n from (TensorProduct.lid R (L.X (-n))).toAddMonoidHom)

/-- It is bijective. -/
theorem bijective_fibreSumHom
    (L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) :
    Function.Bijective (Q.fibreSumHom L) :=
  ⟨(DirectSum.map_injective _).2 fun n => (bijective_lid (L.X (-n))).1,
    (DirectSum.map_surjective _).2 fun n => (bijective_lid (L.X (-n))).2⟩

theorem fibreSumHom_of (L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) (n : ℤ)
    (r : (ClassicalPoint.universal k R).alg) (m : L.X (-n)) :
    Q.fibreSumHom L (DirectSum.of
        (fun n : ℤ => (fibreComplex (ClassicalPoint.universal k R) L).X (-n)) n (r ⊗ₜ[R] m)) =
      inSum (Q.restrictedComplex.obj L) n
        (show (Q.restrictedComplex.obj L).X n from (show R from r) • m) :=
  (DirectSum.map_of _ _ _).trans (congrArg (inSum (Q.restrictedComplex.obj L) n)
    (TensorProduct.lid_tmul m (show R from r)))

variable (Q) in
/-- Restricting scalars keeps quasi-isomorphisms. -/
theorem quasiIso_restrictedComplex_map
    {L L' : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ} (φ : L ⟶ L')
    [QuasiIso φ] : QuasiIso (Q.restrictedComplex.map φ) := by
  have := ModuleCat.quasiIso_mapHomologicalComplex_restrictScalars Q.zeroScalars φ
  exact InfinityCat.quasiIso_cochainComplexEquivalence_inverse_map _

variable (Q) in
/-- The comparison of sums is linear over the model. -/
theorem fibreSumHom_smul (L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ)
    (a : Q.universalAlg.1.obj.carrier)
    (x : (Q.crystalObj (ClassicalPoint.universal k R, L)).module.carrier) :
    Q.fibreSumHom L (a • x) =
      (show (Q.restrictedSum.obj L).carrier from
        a • (show (Q.restrictedSum.obj L).carrier from Q.fibreSumHom L x)) := by
  let u := ClassicalPoint.universal k R
  let b : R := (Q.aug u).toAlgHom a
  let c : CommDGAlgCat.zeroHomology Q.universalAlg.1 :=
    (toZeroHomologyHom deg_universalAlg_eq_bot).toAlgHom a
  let x' : ⨁ n : ℤ, (fibreComplex u L).X (-n) := x
  change Q.fibreSumHom L ((show u.alg from b) • x') =
    c • Q.fibreSumHom L x'
  refine DFunLike.congr_fun (fibreSum_hom_ext
    (f := (Q.fibreSumHom L).comp (DistribSMul.toAddMonoidHom
      (⨁ n : ℤ, (fibreComplex u L).X (-n)) (show u.alg from b)))
    (g := (DistribSMul.toAddMonoidHom (⨁ n : ℤ, (Q.restrictedComplex.obj L).X n) c).comp
      (Q.fibreSumHom L)) fun n r m => ?_) x
  let ι := DirectSum.lof u.alg ℤ (fun n : ℤ => (fibreComplex u L).X (-n)) n
  let j := inSum (Q.restrictedComplex.obj L) n
  have h₁ : (show u.alg from b) • ι (r ⊗ₜ[R] m) = ι (((show u.alg from b) * r) ⊗ₜ[R] m) :=
    (ι.map_smul _ _).symm.trans (congrArg ι rfl)
  refine (congrArg (Q.fibreSumHom L) h₁).trans ((fibreSumHom_of (Q := Q) L n _ m).trans ?_)
  refine Eq.trans ?_ (congrArg (c • ·) (fibreSumHom_of (Q := Q) L n r m)).symm
  refine Eq.trans (congrArg j ?_) (j.map_smul c _)
  have hc : zeroHomologyAug c = b := zeroHomologyAug_toZeroHomologyHom a
  refine (mul_smul b (show R from r) m).trans ?_
  exact congrArg (fun t : R => t • ((show R from r) • m)) hc.symm

variable (Q) in
/-- The fibres at the universal point, as modules over the model, are the restricted complexes. -/
def fibreToRestricted : Q.universalFibre ⟶ Q.restrictedSum where
  app L :=
    { toLinearMap :=
        { toFun := fun x => Q.fibreSumHom L x
          map_add' := (Q.fibreSumHom L).map_add
          map_smul' := fun a x => Q.fibreSumHom_smul L a x }
      map_mem := by
        rintro n _ ⟨y, rfl⟩
        exact ⟨_, (DirectSum.map_of _ _ _).symm⟩
      map_d := fun x => DFunLike.congr_fun (fibreSum_hom_ext
        (f := (Q.fibreSumHom L).comp
          (DGModule.sumDifferential (fibreComplex (ClassicalPoint.universal k R) L)).toAddMonoidHom)
        (g := (sumD (Q.restrictedComplex.obj L)).toAddMonoidHom.comp (Q.fibreSumHom L))
        fun n r m => by
          refine ((congrArg (Q.fibreSumHom L) ((DGModule.sumDifferential_of _ n _).trans
            (congrArg (DirectSum.of (fun n : ℤ =>
                (fibreComplex (ClassicalPoint.universal k R) L).X (-n)) (n - 1))
              (fibreDifferential_tmul _ L (-n) (-(n - 1)) r m)))).trans
            (fibreSumHom_of L (n - 1) r _)).trans ?_
          refine Eq.trans ?_
            ((congrArg (sumD (Q.restrictedComplex.obj L)) (fibreSumHom_of L n r m)).trans
              (sumD_inSum _ n _)).symm
          exact congrArg (inSum (Q.restrictedComplex.obj L) (n - 1))
            ((functionsMap (M := L.X (-n)) (N := L.X (-(n - 1)))
              (L.d (-n) (-(n - 1)))).map_smul r m).symm) x }
  naturality L L' φ := DGModule.hom_ext fun x => DFunLike.congr_fun (fibreSum_hom_ext
    (f := (Q.fibreSumHom L').comp (DGModule.ofComplexMap k
      (fibreComplexMap (ClassicalPoint.universal k R) φ)).toLinearMap.toAddMonoidHom)
    (g := (sumLinearMap (Q.restrictedComplex.map φ)).toAddMonoidHom.comp (Q.fibreSumHom L))
    fun n r m => by
      refine ((congrArg (Q.fibreSumHom L') (ofComplexMap_fibreComplexMap_of φ n r m)).trans
        (fibreSumHom_of L' n r _)).trans ?_
      refine Eq.trans ?_ ((congrArg (sumLinearMap (Q.restrictedComplex.map φ))
        (fibreSumHom_of L n r m)).trans (sumLinearMap_inSum _ n _)).symm
      exact congrArg (inSum (Q.restrictedComplex.obj L') n)
        ((functionsMap (φ.f (-n))).map_smul r m).symm) x

/-- It is a quasi-isomorphism. -/
theorem quasiIsomorphisms_fibreToRestricted
    (L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) :
    DGModule.quasiIsomorphisms Q.universalAlg.1.obj (Q.fibreToRestricted.app L) :=
  DGModule.quasiIsomorphisms_of_bijective (bijective_fibreSumHom L) fun n z hz => by
    obtain ⟨y, rfl⟩ := hz
    obtain ⟨x, hx⟩ := (bijective_lid (L.X (-n))).2 y
    exact ⟨DirectSum.of (fun n : ℤ => (fibreComplex (ClassicalPoint.universal k R) L).X (-n)) n x,
      ⟨x, rfl⟩, (DirectSum.map_of _ _ _).trans
        (congrArg (inSum (Q.restrictedComplex.obj L) n) hx)⟩

variable (Q) in
/-- The modules at the universal point map to the resolutions of the restricted complexes. -/
def toRestricted :
    Q.universalModules ⟶ Q.restrictedComplex ⋙ zeroResolution deg_universalAlg_eq_bot :=
  Functor.whiskerRight
    (Functor.whiskerLeft (CochainComplex.SemifreeResolution.functor (differentialOperators k R))
        Q.fibreToRestricted ≫
      Functor.whiskerRight
        (CochainComplex.SemifreeResolution.augmentation (differentialOperators k R))
        Q.restrictedSum)
    (DGModule.resolutionFunctor Q.universalAlg.1.obj)

/-- It is a quasi-isomorphism. -/
theorem quasiIsomorphisms_toRestricted
    (L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) :
    SemifreeModuleCat.quasiIsomorphisms Q.universalAlg.1.obj (Q.toRestricted.app L) := by
  let π := (CochainComplex.SemifreeResolution.augmentation (differentialOperators k R)).app L
  have : QuasiIso π :=
    CochainComplex.SemifreeResolution.quasiIso_augmentation_app (differentialOperators k R) L
  have : QuasiIso (Q.restrictedComplex.map π) := Q.quasiIso_restrictedComplex_map π
  exact DGModule.quasiIsomorphisms_resolutionFunctor_map
    ((DGModule.quasiIsomorphisms _).comp_mem _ _ (quasiIsomorphisms_fibreToRestricted _)
      (DGModule.quasiIsomorphisms_restrictHom _
        (quasiIsomorphisms_sumMap (Q.restrictedComplex.map π))))

end DerivedGeometry.SmoothCrystals.PointModels

end
