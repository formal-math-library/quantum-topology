/-
Tests for the identification of the homology of a surface with the cohomology of the closure.
-/
import Canon.HomologyCylinder.Closure.Sanity
import Canon.HomologyCylinder.Johnson.Sanity
import Canon.Lemmas.CGP.SurfaceOfPeriods
import Canon.FurtherTheorems.TreeLevel.ClosureDuality

/-!
# Tests for `FurtherTheorems.TreeLevel.IsClosureDuality`

* The inclusion and Poincaré duality identify `H₁(Σ)` with `H¹` of the closure exactly for the
  cylinders that act trivially on `H₁(Σ)`, and in one way.  So a twist along a curve that is not
  zero in homology has no such identification.
* The dual class of `a` is, up to the sign of the convention, the class of a cocycle whose cap
  product with the fundamental class of the surface is `a`.
* It takes the value zero on `a` itself, and exchanging two classes changes the sign.
* On the trivial cylinder over the holed torus, the class dual to the second of two generators has
  on the first the value `k = ±1` with which the boundary runs along their commutator.
-/

namespace FurtherTheorems.TreeLevel.ClosureDualitySanity

open CategoryTheory AlgebraicTopology HomologyCylinder Surface Surface.OneBoundary.Sanity

variable {g : ℕ} {S : Surface.OneBoundary g} {N : HomologyCylinder S}
  {D : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) ≃ₗ[ℤ] singularCohomologyB ℤ N.Closure ℤ 1}

/-- **Existence and uniqueness** for every cylinder that acts trivially on `H₁(Σ)`. -/
theorem existsUnique_isClosureDuality (h1 : N.InJohnsonTerm 2) : ∃! D, IsClosureDuality N D := by
  obtain ⟨ω, hω, hb⟩ := S.exists_isIntersectionForm_bijective
  let e := LinearEquiv.ofBijective N.closurePlus (N.closurePlus_bijective h1)
  let K := LinearEquiv.ofBijective (singularCohomologyB.kronecker ℤ N.Closure ℤ 1)
    ⟨singularCohomologyB.kronecker_one_injective ℤ N.Closure ℤ,
      fun ψ => Checks.CGPState.exists_kronecker_eq ψ⟩
  refine ⟨(LinearEquiv.ofBijective ω.flip hb).trans ((e.congrLeft ℤ ℤ).trans K.symm),
    ⟨ω, hω, fun a h => ?_⟩, fun D' ⟨ω', hω', h'⟩ => ?_⟩
  · refine (LinearMap.congr_fun (K.apply_symm_apply _) (N.closurePlus h)).trans ?_
    exact congrArg (ω.flip a) (e.symm_apply_apply h)
  · refine LinearEquiv.ext fun a => K.injective (LinearMap.ext fun z => ?_)
    obtain ⟨h, rfl⟩ := N.closurePlus_surjective z
    refine (h' a h).trans (Eq.trans ?_
      (LinearMap.congr_fun (K.apply_symm_apply _) (N.closurePlus h)).symm)
    rw [hω.eq hω']
    exact (congrArg (ω.flip a) (e.symm_apply_apply h)).symm

/-- **Only these cylinders** have the identification. -/
theorem exists_isClosureDuality_iff : (∃ D, IsClosureDuality N D) ↔ N.InJohnsonTerm 2 := by
  refine ⟨fun ⟨D, ω, hω, hD⟩ => (JohnsonTests.inJohnsonTerm_two_iff N).2 fun x => ?_,
    fun h1 => (existsUnique_isClosureDuality h1).exists⟩
  have hinj : Function.Injective N.closurePlus := fun h h' e => by
    obtain ⟨ω', hω', hb⟩ := S.exists_isIntersectionForm_bijective
    obtain ⟨rfl, hanti⟩ := isIntersectionForm_unique S hω hω'
    refine hb.1 (LinearMap.ext fun a => ?_)
    exact (hanti h a).trans ((congrArg Neg.neg ((hD a h).symm.trans
      ((congrArg _ e).trans (hD a h')))).trans (hanti h' a).symm)
  let F := singularHomologyB ℤ 1
  have : IsIso (F.map (TopCat.ofHom N.minus)) := N.isIso_minus 1
  obtain ⟨y, hy⟩ := (ConcreteCategory.bijective_of_isIso (F.map (TopCat.ofHom N.minus))).2
    ((F.map (TopCat.ofHom N.plus)).hom (S.homologyClass x))
  have key : ∀ (f : C(S.carrier, N.carrier)) h, (F.map (TopCat.ofHom (N.toClosure.comp f))).hom h =
      (F.map (TopCat.ofHom N.toClosure)).hom ((F.map (TopCat.ofHom f)).hom h) := fun f h =>
    congrArg (fun φ => ModuleCat.Hom.hom φ h)
      (F.map_comp (TopCat.ofHom f) (TopCat.ofHom N.toClosure))
  have e : y = S.homologyClass x := hinj <| (ClosureTests.closurePlus_eq_map_minus N y).trans <|
    (key N.minus y).trans <| (congrArg _ hy).trans (key N.plus _).symm
  exact hy.symm.trans (congrArg _ e)

/-- Some cylinder over the holed torus has none. -/
theorem exists_forall_not_isClosureDuality :
    ∃ (S : Surface.OneBoundary 1) (N : HomologyCylinder S), ∀ D, ¬IsClosureDuality N D := by
  obtain ⟨S, N, h⟩ := JohnsonTests.exists_not_inJohnsonTerm_two
  exact ⟨S, N, fun D hD => h (exists_isClosureDuality_iff.1 ⟨D, hD⟩)⟩

/-- Exchanging two classes changes the sign. -/
theorem kronecker_swap (h : IsClosureDuality N D)
    (a b : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)) :
    singularCohomologyB.kronecker ℤ N.Closure ℤ 1 (D b) (N.closurePlus a) =
      -singularCohomologyB.kronecker ℤ N.Closure ℤ 1 (D a) (N.closurePlus b) := by
  obtain ⟨ω, hω, hD⟩ := h
  rw [hD, hD, ← (isIntersectionForm_unique S hω hω).2]

/-- The dual of a class vanishes on the class. -/
theorem kronecker_self (h : IsClosureDuality N D)
    (a : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)) :
    singularCohomologyB.kronecker ℤ N.Closure ℤ 1 (D a) (N.closurePlus a) = 0 := by
  have := kronecker_swap h a a
  omega

/-- **Poincaré duality on the surface.**  Every class is the cap product of a relative cocycle with
a fundamental chain, and its dual restricts on the surface to the class of the cocycle, with the
opposite sign as this cap product evaluates the cocycle on back faces. -/
theorem exists_relativeCocycle (h : IsClosureDuality N D) :
    ∃ μ : singularChain S.carrier 2, S.IsFundamentalChain μ ∧ ∀ a,
      ∃ α ∈ relativeCocycles ℤ S.carrier ℤ S.boundary 1,
        a = cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
          ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm (capChain 1 1 2 α μ)) ∧
        ∀ c : singularChain S.carrier 1, singularChainBoundary S.carrier 1 c = 0 →
          singularCohomologyB.kronecker ℤ N.Closure ℤ 1 (D a) (N.closurePlus
            (cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
              ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm c))) =
            -Finsupp.linearCombination ℤ α c := by
  obtain ⟨ω, hω, hD⟩ := h
  obtain ⟨μ, hμ, hcup⟩ := id hω
  obtain ⟨hμS, -⟩ := Surface.OneBoundary.IsFundamentalChain.spec S hμ
  refine ⟨μ, hμ, fun a => ?_⟩
  obtain ⟨α, -, hα, -, rfl, -⟩ := hcup a a
  refine ⟨α, hα, rfl, fun c hc => ?_⟩
  obtain ⟨-, β, -, hβ, -, hb, -⟩ := hcup 0 (cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
    ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm c))
  refine (hD _ _).trans ((congrArg (fun z => ω z _) hb).trans ((hω.apply_cup hμ hβ hα).trans ?_))
  rw [linearCombination_cochainCup_swap hα hβ hμS, ← linearCombination_capChain_one]
  exact congrArg Neg.neg (linearCombination_eq_of_cycleClass_eq (LinearMap.mem_ker.1 hα.2)
    (singularChainBoundary_capChain_relative hβ hμS) hc hb.symm)

/-- **The sign.**  On the trivial cylinder over the holed torus, let the boundary of a fundamental
chain run `k = ±1` times along the commutator of two generators.  The dual of the second generator
takes the value `k` on the first, and the dual of the first the value `-k` on the second. -/
theorem exists_isClosureDuality_oriented : ∃ (S : Surface.OneBoundary 1) (N : HomologyCylinder S)
    (D : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) ≃ₗ[ℤ]
      singularCohomologyB ℤ N.Closure ℤ 1)
    (γ : C(Circle, S.carrier)) (hx : γ 1 = S.basepoint)
    (e : FundamentalGroup S.carrier S.basepoint ≃* FreeGroup (Fin 1 ⊕ Fin 1))
    (μ : singularChain S.carrier 2) (k : ℤ),
    IsClosureDuality N D ∧ Set.range γ = S.boundary ∧ S.IsFundamentalChain μ ∧ k * k = 1 ∧
      e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((FundamentalGroup.circleLoop γ).cast hx.symm hx.symm))) = surfaceRelator 1 ∧
      singularChainBoundary S.carrier 2 μ =
        k • Finsupp.single (Hurewicz.pathSimplex (FundamentalGroup.circleLoop γ)) 1 ∧
      singularCohomologyB.kronecker ℤ N.Closure ℤ 1
        (D (S.homologyClass (e.symm (FreeGroup.of (Sum.inr 0)))))
          (N.closurePlus (S.homologyClass (e.symm (FreeGroup.of (Sum.inl 0))))) = k ∧
      singularCohomologyB.kronecker ℤ N.Closure ℤ 1
        (D (S.homologyClass (e.symm (FreeGroup.of (Sum.inl 0)))))
          (N.closurePlus (S.homologyClass (e.symm (FreeGroup.of (Sum.inr 0))))) = -k := by
  obtain ⟨S, ω, γ, hx, e, μ, k, hω, -, hγ, he, hμ, hk, hd, hxy⟩ :=
    exists_isIntersectionForm_oriented
  obtain ⟨N, hN⟩ := exists_isMappingCylinder (1 : S.homeoGroup)
  obtain ⟨D, hD⟩ := exists_isClosureDuality_iff.2 (JohnsonTests.inJohnsonTerm_trivial hN 2)
  obtain ⟨ω', hω', hD'⟩ := id hD
  obtain rfl := hω.eq hω'
  have hv := (hD' _ _).trans hxy
  exact ⟨S, N, D, γ, hx, e, μ, k, hD, hγ, hμ, hk, he, hd, hv,
    (kronecker_swap hD _ _).trans (congrArg Neg.neg hv)⟩

/-- The opposite of the identification is another isomorphism and no such identification. -/
theorem exists_not_isClosureDuality_neg : ∃ (S : Surface.OneBoundary 1) (N : HomologyCylinder S)
    (D : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) ≃ₗ[ℤ]
      singularCohomologyB ℤ N.Closure ℤ 1),
    IsClosureDuality N D ∧ ¬IsClosureDuality N (D.trans (LinearEquiv.neg ℤ)) := by
  obtain ⟨S, N, D, -, -, e, -, k, hD, -, -, hk, -, -, hv, -⟩ := exists_isClosureDuality_oriented
  refine ⟨S, N, D, hD, fun h => ?_⟩
  have h1 := LinearEquiv.congr_fun ((existsUnique_isClosureDuality
    (exists_isClosureDuality_iff.1 ⟨D, hD⟩)).unique hD h)
      (S.homologyClass (e.symm (FreeGroup.of (Sum.inr 0))))
  have h2 : k = -k := hv.symm.trans <| (congrArg (fun u => singularCohomologyB.kronecker ℤ N.Closure
    ℤ 1 u (N.closurePlus _)) h1).trans <| (LinearMap.congr_fun (map_neg _ _) _).trans <|
      congrArg Neg.neg hv
  obtain rfl : k = 0 := by omega
  omega

end FurtherTheorems.TreeLevel.ClosureDualitySanity
