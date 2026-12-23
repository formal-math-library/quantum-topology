/-
Cap products with coefficients and the division by two, for the quadratic correction function.
-/
import Canon.CGP.QuadraticLinking
import Canon.Lemmas.AlgebraicTopology.CapChain
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.SingularHomology.CoefficientChain

/-!
# Lemmas on the parts of the quadratic correction function

* `CGP.IsQuadraticLinkingValue.sum_capChainWith`: the values of integral cochains on a cap
  product with coefficients are those of the cup products on the chain.
* `CGP.IsQuadraticLinkingValue.sum_d_eq_sum_singularCoboundary`: cochains on boundaries.
* `CGP.IsQuadraticLinkingValue.exists_isPoincareDual`: on a closed oriented 3-manifold every
  class of `H¹(M; A)` has a Poincaré dual.
* `CGP.IsQuadraticLinkingValue.sigmaConstLinearEquivFinsupp_changeCoefficients`: a change of
  coefficients acts on chains coefficient by coefficient.
* `CGP.IsQuadraticLinkingValue.exists_isPoincareDual_halfHomology`: the division by two commutes
  with Poincaré duality.
-/

universe u

open scoped Manifold ContDiff
open AlgebraicTopology CategoryTheory Opposite Simplicial

noncomputable section

namespace CGP.IsQuadraticLinkingValue

variable {M : Type u} [TopologicalSpace M] {A : Type} [AddCommGroup A]

/-- The value of an integral 2-cochain `φ` on the cap product `a ∩ μ` is the value of the cup
product of `φ` and `a` on `μ`. -/
theorem sum_capChainWith (a : singularCochain M A 1) (μ : singularChain M 3)
    (φ : singularCochain M ℤ 2) :
    (capChainWith a μ).sum (fun σ r => φ σ • r.down) =
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.lsmul ℤ A) 2 1 3 φ a) μ := by
  unfold capChainWith
  rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by simp [smul_add]),
    Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun s _ => ?_
  rw [Finsupp.sum_single_index (by simp), cochainCupAux_apply]
  rw [smul_comm]
  rfl

/-- The cap product is unchanged by a change of coefficients: the coefficients of `f ∘ a ∩ μ`
are the images of those of `a ∩ μ`. -/
theorem capChainWith_comp {B : Type} [AddCommGroup B] (f : A →+ B) (a : singularCochain M A 1)
    (μ : singularChain M 3) :
    capChainWith (fun s => f (a s)) μ =
      Finsupp.mapRange (fun r : ULift.{u} A => ULift.up (f r.down))
        (congrArg ULift.up (map_zero f)) (capChainWith a μ) := by
  classical
  let g : ((TopCat.toSSet.obj (TopCat.of M)) _⦋2⦌ →₀ ULift.{u} A) →+
      ((TopCat.toSSet.obj (TopCat.of M)) _⦋2⦌ →₀ ULift.{u} B) :=
    Finsupp.mapRange.addMonoidHom
      (AddEquiv.ulift.symm.toAddMonoidHom.comp (f.comp AddEquiv.ulift.toAddMonoidHom))
  change _ = g (capChainWith a μ)
  unfold capChainWith
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun s _ => ?_
  simp only [g, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
      AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom]
  exact congrArg _ (congrArg ULift.up (map_zsmul f _ _).symm)

/-- A change of coefficients acts on singular chains coefficient by coefficient. -/
theorem sigmaConstLinearEquivFinsupp_changeCoefficients {A B : ModuleCat.{u} ℤ} (f : A ⟶ B)
    (n : ℕ) (x : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj A).obj
      (TopCat.of M)).X n) :
    sigmaConstLinearEquivFinsupp.{u, 0, 0} ((TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌) B
        (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).map f).app (TopCat.of M)).f n).hom
          x) =
      Finsupp.mapRange f.hom (map_zero f.hom)
        (sigmaConstLinearEquivFinsupp.{u, 0, 0} ((TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌) A
          x) := by
  let : Module ℤ ((TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌ →₀ A) := Finsupp.module _ _
  let : Module ℤ ((TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌ →₀ B) := Finsupp.module _ _
  let e := sigmaConstLinearEquivFinsupp.{u, 0, 0} ((TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌) A
  let e' := sigmaConstLinearEquivFinsupp.{u, 0, 0} ((TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌) B
  let g : (∐ fun _ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌ => A) ⟶
      (∐ fun _ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌ => B) :=
    (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).map f).app (TopCat.of M)).f n
  have hι : ∀ σ, CategoryStruct.comp (Limits.Sigma.ι (fun _ => A) σ) g =
      CategoryStruct.comp f (Limits.Sigma.ι (fun _ => B) σ) := fun σ => by
    simp [g, singularChainComplexFunctor, SSet.chainComplexFunctor]
  have h : e'.toAddEquiv.toAddMonoidHom.comp g.hom.toAddMonoidHom =
      (Finsupp.mapRange.addMonoidHom f.hom.toAddMonoidHom).comp
        e.toAddEquiv.toAddMonoidHom := by
    refine AddMonoidHom.ext fun c => ?_
    obtain ⟨d, rfl⟩ := e.symm.surjective c
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add d d' hd hd' => rw [map_add, map_add, map_add, hd, hd']
    | single σ r =>
      have h0 : e.symm (Finsupp.single σ r) = (Limits.Sigma.ι (fun _ => A) σ).hom r := by
        rw [LinearEquiv.symm_apply_eq]
        exact (sigmaConstLinearEquivFinsupp_ι.{0, 0, u} _ A σ r).symm
      have h1 := congrArg (fun t => t.hom r) (hι σ)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
      show e' (g.hom (e.symm _)) = Finsupp.mapRange f.hom (map_zero f.hom) (e (e.symm _))
      rw [h0, h1, ← h0, LinearEquiv.apply_symm_apply, Finsupp.mapRange_single]
      exact sigmaConstLinearEquivFinsupp_ι.{0, 0, u} _ B σ _
  exact DFunLike.congr_fun h x

section Duality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold I 1 M]

/-- **The division by two commutes with Poincaré duality.**  If `y = D w` for a class `w` with
values in `ℂ/2ℤ`, there is a class `u` with values in `ℂ/ℤ`, half of `w` on every loop, with
`D u` the half of `y`. -/
theorem exists_isPoincareDual_halfHomology {o : Manifold.Orientation I M}
    {w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {y : SecondHomology M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))} (h : IsPoincareDual o w y) :
    ∃ u : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1,
      (∀ (x : M) (γ : Path x x),
        singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) γ u =
          half (singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w)) ∧
      IsPoincareDual o u (halfHomology M y) := by
  obtain ⟨μ, a, z, hμ, ha, hz, hy⟩ := h
  let a' : singularCocyclesB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1 :=
    ⟨fun s => half ((a : singularCochain M _ 1) s), by
      rw [singularCocyclesB, LinearMap.mem_ker]
      funext s
      have h0 := congrFun (LinearMap.mem_ker.1 a.2) s
      rw [singularCoboundary_apply] at h0 ⊢
      rw [Pi.zero_apply] at h0
      have h1 := congrArg half h0
      simpa [map_sum, map_zsmul] using h1⟩
  let F : ModuleCat.of ℤ (ULift.{u} (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ⟶
      ModuleCat.of ℤ (ULift.{u} (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))) :=
    ModuleCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp
      (half.comp AddEquiv.ulift.toAddMonoidHom)).toIntLinearMap
  let g := ((singularChainComplexFunctor (ModuleCat.{u} ℤ)).map F).app (TopCat.of M)
  refine ⟨Submodule.Quotient.mk a', fun x γ => ?_, μ, a',
    (HomologicalComplex.cyclesMap g 2).hom z, hμ, rfl, ?_, ?_⟩
  · rw [← ha]
    rfl
  · have h1 := congrArg (fun t => t.hom z) (HomologicalComplex.cyclesMap_i g 2)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    erw [h1, sigmaConstLinearEquivFinsupp_changeCoefficients, hz]
    exact (capChainWith_comp half _ μ).symm
  · have h1 := congrArg (fun t => t.hom z) (HomologicalComplex.homologyπ_naturality g 2)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    rw [← h1, hy]
    rfl

end Duality

/-- The values of an integral cochain, extended to the chains with coefficients in `A`, turn the
boundary into the coboundary. -/
theorem sum_d_eq_sum_singularCoboundary (p : ℕ) (φ : singularCochain M ℤ p)
    (c : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} A))).obj (TopCat.of M)).X (p + 1)) :
    (singularCoeffChainEquivFinsupp.{u, 0, 0} ℤ M (ULift.{u} A) p
        (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} A))).obj (TopCat.of M)).d (p + 1) p).hom c)).sum
        (fun σ r => φ σ • r.down) =
      (singularCoeffChainEquivFinsupp.{u, 0, 0} ℤ M (ULift.{u} A) (p + 1) c).sum
        (fun σ r => singularCoboundary ℤ M ℤ p φ σ • r.down) := by
  classical
  let K := ((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{u} A))).obj (TopCat.of M)
  let e : ∀ q, K.X q ≃+ ((TopCat.toSSet.obj (TopCat.of M)) _⦋q⦌ →₀ ULift.{u} A) := fun q =>
    (singularCoeffChainEquivFinsupp.{u, 0, 0} ℤ M (ULift.{u} A) q).toAddEquiv
  let ev : ∀ q, singularCochain M ℤ q → K.X q →+ A := fun q ψ =>
    (Finsupp.liftAddHom fun σ => ((ψ σ • AddMonoidHom.id A).comp
      AddEquiv.ulift.toAddMonoidHom)).comp (e q).toAddMonoidHom
  have hev : ∀ (q : ℕ) (ψ : singularCochain M ℤ q) (d : K.X q),
      ev q ψ d = (e q d).sum fun σ r => ψ σ • r.down := fun q ψ d => rfl
  have he : ∀ (q : ℕ) (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋q⦌) (r : ULift.{u} A),
      e q (singularCoeffChain.{u, 0, 0} ℤ (ULift.{u} A) σ r) = Finsupp.single σ r :=
    fun q σ r => singularCoeffChainEquivFinsupp_singularCoeffChain.{u, 0, 0} ℤ _ σ r
  show ev p φ ((K.d (p + 1) p).hom c) = ev (p + 1) (singularCoboundary ℤ M ℤ p φ) c
  have hc := eq_sum_singularCoeffChain.{u, 0, 0} ℤ (ULift.{u} A) c
  rw [hc]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  erw [d_singularCoeffChain]
  rw [map_sum, hev, he, Finsupp.sum_single_index (by simp), singularCoboundary_apply,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, hev]
  erw [he, Finsupp.sum_single_index (by simp)]
  rw [smul_smul]
  rfl

/-- **Every class has a Poincaré dual.**  On a 3-manifold without boundary the cap product of a
cocycle with a fundamental cycle is a cycle, so that with a fundamental cycle every class of
`H¹(M; A)` has a dual, in every universe. -/
theorem exists_isPoincareDual_of_isFundamentalCycle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [ChartedSpace H M] [IsManifold I 1 M] [BoundarylessManifold I M]
    {o : Manifold.Orientation I M} {μ : singularChain M 3}
    (hμ : Manifold.IsFundamentalCycle o μ) (u : singularCohomologyB ℤ M A 1) :
    ∃ y : SecondHomology M A, IsPoincareDual o u y := by
  classical
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  let K := ((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{u} A))).obj (TopCat.of M)
  let e : ∀ p, K.X p ≃+ ((TopCat.toSSet.obj (TopCat.of M)) _⦋p⦌ →₀ ULift.{u} A) := fun p =>
    (singularCoeffChainEquivFinsupp.{u, 0, 0} ℤ M (ULift.{u} A) p).toAddEquiv
  let c₀ : K.X 2 := (e 2).symm (capChainWith (a : singularCochain M A 1) μ)
  have hc₀ : (K.d 2 ((ComplexShape.down ℕ).next 2)).hom c₀ = 0 := by
    rw [ChainComplex.next_nat_succ]
    apply (e 1).injective
    rw [map_zero]
    refine Finsupp.ext fun τ => ?_
    let φ : singularCochain M ℤ 1 := fun σ => if σ = τ then 1 else 0
    have h1 : (e 1 ((K.d 2 1).hom c₀)).sum (fun σ r => φ σ • r.down) = 0 := by
      refine (sum_d_eq_sum_singularCoboundary 1 φ c₀).trans ?_
      show (e 2 c₀).sum _ = 0
      simp only [c₀, AddEquiv.apply_symm_apply]
      rw [sum_capChainWith]
      have h2 := singularCoboundary_cochainCupAux (R := ℤ) (LinearMap.lsmul ℤ A) 1 1 φ
        (a : singularCochain M A 1)
      have ha : singularCoboundary ℤ M A 1 (a : singularCochain M A 1) = 0 := a.2
      rw [ha, map_zero, smul_zero, add_zero] at h2
      rw [← h2, linearCombination_singularCoboundary_eq]
      erw [hμ.boundary_eq_zero]
      rw [map_zero]
    rw [Finsupp.coe_zero, Pi.zero_apply]
    apply ULift.ext
    refine Eq.trans ?_ h1
    rw [Finsupp.sum, Finset.sum_eq_single τ]
    · simp [φ]
    · intro σ _ hσ
      simp [φ, hσ]
    · intro hτ
      simp [φ, Finsupp.notMem_support_iff.1 hτ]
  obtain ⟨z, hz⟩ := HomologicalComplex.exists_iCycles_eq_of_d_eq_zero K 2 c₀ hc₀
  exact ⟨(K.homologyπ 2).hom z, μ, a, z, hμ, rfl,
    (congrArg (e 2) hz).trans ((e 2).apply_symm_apply _), rfl⟩

/-- Every class of a closed oriented 3-manifold of the lowest universe has a Poincaré dual. -/
theorem exists_isPoincareDual {M : Type} [TopologicalSpace M] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [ChartedSpace H M] [IsManifold I 1 M] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E]
    [BoundarylessManifold I M] (hE : Module.finrank ℝ E = 3) (o : Manifold.Orientation I M)
    (u : singularCohomologyB ℤ M A 1) : ∃ y : SecondHomology M A, IsPoincareDual o u y :=
  let ⟨_, hμ⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace o hE
  exists_isPoincareDual_of_isFundamentalCycle hμ u


end CGP.IsQuadraticLinkingValue
