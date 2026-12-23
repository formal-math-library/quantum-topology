import Canon.Lemmas.Links2.SingularHomology.SimplexClass

/-!
# The class of a singular simplex and its normalized chain

A singular simplex `τ` of `X` whose boundary lies in `A` has a class in the relative homology of
`(X, A)`.  It is the homology class of the relative cycle that the normalized chain of `τ` defines.
-/

universe u

open CategoryTheory Limits AlgebraicTopology Published2.PairHomotopy TopCat HomologicalComplex

noncomputable section

namespace ComplementaryLemmas

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}

/-- A chain map carries a cycle of the class `z` to a cycle of the class of its image. -/
theorem exists_cycles_map {K L : HomologicalComplex (ModuleCat.{u} R) c} (f : K ⟶ L) {i : ι}
    {x : K.X i} {z : K.homology i}
    (h : ∃ y : K.cycles i, (K.iCycles i).hom y = x ∧ (K.homologyπ i).hom y = z) :
    ∃ y : L.cycles i, (L.iCycles i).hom y = (f.f i).hom x ∧
      (L.homologyπ i).hom y = (homologyMap f i).hom z := by
  obtain ⟨y, rfl, rfl⟩ := h
  exact ⟨(cyclesMap f i).hom y, ConcreteCategory.congr_hom (cyclesMap_i f i) y,
    (ConcreteCategory.congr_hom (homologyπ_naturality f i) y).symm⟩

/-- The same for the extension of a complex by zero to more degrees. -/
theorem exists_cycles_extend {ι' : Type*} {c' : ComplexShape ι'} (e : c.Embedding c')
    {K : HomologicalComplex (ModuleCat.{u} R) c} {i : ι} {i' : ι'} (hi : e.f i = i')
    {x : K.X i} {z : K.homology i}
    (h : ∃ y : K.cycles i, (K.iCycles i).hom y = x ∧ (K.homologyπ i).hom y = z) :
    ∃ y : (K.extend e).cycles i', ((K.extend e).iCycles i').hom y = (K.extendXIso e hi).inv.hom x ∧
      ((K.extend e).homologyπ i').hom y = (K.extendHomologyIso e hi).inv.hom z := by
  obtain ⟨y, rfl, rfl⟩ := h
  exact ⟨(K.extendCyclesIso e hi).inv.hom y,
    ConcreteCategory.congr_hom (K.extendCyclesIso_inv_iCycles e hi) y,
    (ConcreteCategory.congr_hom (K.homologyπ_extendHomologyIso_inv e hi) y).symm⟩

/-- The extension of a complex by zero to more degrees commutes with quotients. -/
theorem extendXIso_inv_cokernel_π_f {ι' : Type*} {c' : ComplexShape ι'} (e : c.Embedding c')
    {K L : HomologicalComplex (ModuleCat.{u} R) c} (f : K ⟶ L) [Mono f] {i : ι} {i' : ι'}
    (hi : e.f i = i') : (L.extendXIso e hi).inv ≫ (cokernel.π (extendMap f e)).f i' =
      (cokernel.π f).f i ≫ ((cokernel f).extendXIso e hi).inv ≫
        (cokernelExtendMapIso e f).inv.f i' := by
  have h := congrArg (fun k => k.f i') ((Iso.eq_comp_inv _).2
    (cokernel_π_cokernelExtendMapIso_hom e f))
  rw [comp_f, extendMap_f _ e hi] at h
  rw [h]
  simp

variable (R) {X : TopCat.{u}} (A : Set X) {n : ℕ} (τ : C(stdSimplex ℝ (Fin (n + 1)), X))

/-- The chain `1 · τ` of a singular simplex `τ` of `X`, read in the subset `univ` of `X` and in `X`,
modulo the chains of `A`. -/
theorem relativeChainComplexUnivIso_hom_ofSimplex :
    ((relativeChainComplexUnivIso R X A).hom.f n).hom
      (((toRelativeChainComplex R Set.univ A (Set.subset_univ A)).f n).hom
        (singularChainComplexB.ofSimplex R n
          (⟨fun x => ⟨τ x, Set.mem_univ _⟩, by fun_prop⟩ : C(_, (Set.univ : Set X))))) =
      ((cokernel.π ((singularChainFunctor R).map (pair X A).hom)).f n).hom
        (((toSSet.obj X).ιChainComplex (R := ModuleCat.of R R)
          ((toSSetObjEquiv X (.op (.mk n))).symm τ)).hom 1) := by
  let f : of (Set.univ : Set X) ≅ X := isoOfHomeo (Homeomorph.Set.univ X)
  let σ := (toSSetObjEquiv (of (Set.univ : Set X)) (.op (.mk n))).symm
    ⟨fun x => ⟨τ x, Set.mem_univ _⟩, by fun_prop⟩
  have h1 : toRelativeChainComplex R Set.univ A (Set.subset_univ A) ≫
      (relativeChainComplexUnivIso R X A).hom =
      ((singularChainFunctorULiftIso R).hom.app (of (Set.univ : Set X)) ≫
        (singularChainFunctor R).map f.hom) ≫ cokernel.π _ := cokernel.π_desc _ _ _
  have h2 := Sigma.ι_map (fun _ : (toSSet.obj (of (Set.univ : Set X))).obj (.op (.mk n)) =>
    (ULift.moduleEquiv (R := R) (M := R)).toModuleIso.hom) σ
  have h3 := SSet.ι_chainComplexMap_f _ _ (toSSet.map f.hom) (ModuleCat.of R R) σ
  exact (ConcreteCategory.congr_hom (congrArg (fun k => k.f n) h1) _).trans
    (congrArg ((cokernel.π ((singularChainFunctor R).map (pair X A).hom)).f n).hom
      ((congrArg (((singularChainFunctor R).map f.hom).f n).hom
        (ConcreteCategory.congr_hom h2 (ULift.up 1))).trans (ConcreteCategory.congr_hom h3 1)))

variable {A τ} in
/-- **The class of a singular simplex is the class of its normalized chain.** -/
theorem exists_cycles_simplexClass
    (hτ : ∀ t : stdSimplex ℝ (Fin (n + 1)), (∃ i, t i = 0) → τ t ∈ A) :
    ∃ y : (cokernel ((normalizedSingularChainFunctor R).map (pair X A).hom)).cycles (n : ℤ),
      ((cokernel ((normalizedSingularChainFunctor R).map (pair X A).hom)).iCycles (n : ℤ)).hom y =
        ((cokernel.π ((normalizedSingularChainFunctor R).map (pair X A).hom)).f (n : ℤ)).hom
          (normalizedSimplexChain R X ((toSSetObjEquiv X (.op (.mk n))).symm τ)) ∧
      ((cokernel ((normalizedSingularChainFunctor R).map (pair X A).hom)).homologyπ (n : ℤ)).hom y =
        simplexClass R A τ := by
  let e := ComplexShape.embeddingDownNatToInt
  let f := (normalizedSingularChainFunctorNat R).map (pair X A).hom
  let p := cokernel.map ((singularChainFunctor R).map (pair X A).hom) f
    ((toNormalizedSingularChains R).app (of A)) ((toNormalizedSingularChains R).app X)
    ((toNormalizedSingularChains R).naturality (pair X A).hom)
  have h := isCycle_toRelativeChainComplex_ofSimplex_of_boundary R (Set.subset_univ A) n τ
    (fun _ => Set.mem_univ _) hτ
  obtain ⟨y, hy, hy'⟩ := exists_cycles_map (cokernelExtendMapIso e f).inv
    (exists_cycles_extend e (i' := (n : ℤ)) rfl (exists_cycles_map p
      (exists_cycles_map (relativeChainComplexUnivIso R X A).hom
        ⟨_, iCycles_moduleCatCyclesIso_inv R n _ h,
          ((relativeHomology.ofSimplex_of_mem R _ _ _ n τ fun _ => Set.mem_univ _).trans
            (cycleClass_of_isCycle R n _ h)).symm⟩)))
  refine ⟨y, hy.trans ?_, hy'⟩
  have h1 : cokernel.π ((singularChainFunctor R).map (pair X A).hom) ≫ p =
      (toNormalizedSingularChains R).app X ≫ cokernel.π f := cokernel.π_desc _ _ _
  have h2 := ConcreteCategory.congr_hom (extendXIso_inv_cokernel_π_f e f (i' := (n : ℤ)) rfl)
    (((toSSet.obj X).ιNormalizedChainComplex (R := ModuleCat.of R R)
      ((toSSetObjEquiv X (.op (.mk n))).symm τ)).hom 1)
  refine Eq.trans (congrArg (fun x => ((cokernelExtendMapIso e f).inv.f (n : ℤ)).hom
    (((cokernel f).extendXIso e (i' := (n : ℤ)) rfl).inv.hom x)) ?_) h2.symm
  exact (congrArg (p.f n).hom (relativeChainComplexUnivIso_hom_ofSimplex R A τ)).trans
    (ConcreteCategory.congr_hom (congrArg (fun k => k.f n) h1) _)

end ComplementaryLemmas
