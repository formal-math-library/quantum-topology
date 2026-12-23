import Canon.DerivedGeometry.DG.FaithfullyFlat
import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdgeMap
import Canon.Lemmas.DerivedGeometry.DGExamples.OddClosedGenerator

/-!
# A map that is the identity on components and zero on the first homotopy group

The endomorphism `a + bε ↦ a` of the dual numbers with a closed `ε` of degree one gives an edge of
animated algebras: a bijection on components, zero on a nonzero homotopy group of degree one.

* `DerivedGeometry.DGExamples.collapseEdge`: the edge.
* `DerivedGeometry.DGExamples.bijective_piZeroMap_collapseEdge`,
  `DerivedGeometry.DGExamples.not_injective_homotopyGroupMap_collapseEdge`.
-/

noncomputable section

namespace DerivedGeometry.DGExamples

open CategoryTheory Simplicial Opposite CommDGAlgCat animatedAlgebras TensorProduct

/-- The map `a + bε ↦ a`. -/
def collapse : closedOddDual ⟶ closedOddDual :=
  ObjectProperty.homMk
    { toAlgHom := (TrivSqZeroExt.inlAlgHom ℚ ℚ ℚ).comp (TrivSqZeroExt.fstHom ℚ ℚ ℚ)
      map_mem := fun {i x} hx => by
        show (TrivSqZeroExt.inl (x : DualNumber ℚ).fst : DualNumber ℚ) ∈ oddGrading i
        by_cases h0 : i = 0
        · subst h0
          exact mem_oddGrading_zero.2 (TrivSqZeroExt.snd_inl ..)
        · by_cases h1 : i = 1
          · subst h1
            rw [mem_oddGrading_one.1 hx, TrivSqZeroExt.inl_zero]
            exact zero_mem _
          · have h := (Submodule.mem_bot ℚ).1 ((oddGrading_eq_bot h0 h1).le hx)
            rw [(congrArg TrivSqZeroExt.fst h).trans (TrivSqZeroExt.fst_zero ..),
              TrivSqZeroExt.inl_zero]
            exact zero_mem _
      map_d := fun _ => (map_zero _).trans rfl }

/-- The map gives an edge of animated algebras. -/
theorem exists_eq_edge_collapse : ∃ e : (animatedAlgebras ℚ) _⦋1⦌,
    e = (toAnimated ℚ).app (op ⦋1⦌) (algebraEdge (R := ⟨closedOddDual, isSemifree_closedOddDual⟩)
      (S := ⟨closedOddDual, isSemifree_closedOddDual⟩) collapse).edge :=
  ⟨_, rfl⟩

/-- The edge of animated algebras of the map, under a name that does not unfold: its term is
long. -/
def collapseEdge : (animatedAlgebras ℚ) _⦋1⦌ := exists_eq_edge_collapse.choose

/-- A semilinear map over a bijection that exhibits a base change is injective. -/
theorem injective_of_isSemilinearBaseChange {R S M N : Type*} [CommRing R] [CommRing S]
    {φ : R →+* S} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] (g : M →ₛₗ[φ] N)
    (hφ : Function.Bijective φ) (hg : g.IsSemilinearBaseChange) : Function.Injective g := by
  refine (injective_iff_map_eq_zero g).2 fun c h0 => ?_
  let := φ.toAlgebra
  let := Module.compHom N φ
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hb : IsBaseChange S
      ({ toFun := g, map_add' := map_add g, map_smul' := fun a x => g.map_smulₛₗ a x } :
        M →ₗ[R] N) := hg
  let e : R ≃ₗ[R] S := LinearEquiv.ofBijective (Algebra.linearMap R S) hφ
  have h1 : (1 : S) ⊗ₜ[R] c = 0 := hb.equiv.injective
    (((hb.equiv_tmul 1 c).trans (one_smul _ _)).trans (h0.trans (map_zero _).symm))
  have := congrArg (fun t => TensorProduct.lid R M (LinearEquiv.rTensor M e.symm t)) h1
  simpa [show e.symm (1 : S) = 1 from
    e.symm_apply_eq.2 (map_one (algebraMap R S)).symm] using this

section Simplex

variable {k : Type} [CommRing k] [Algebra ℚ k] {σ : (DGAlgebra k) _⦋1⦌}
  {φ : (simplexAlgebra σ (0 : Fin 2)).1 ⟶ (simplexAlgebra σ (1 : Fin 2)).1}

/-- An edge whose map is bijective on the homology of degree zero is bijective on components. -/
theorem bijective_piZeroMap_of_simplexMap
    (hφ : simplexMap σ (Fin.zero_le (1 : Fin 2)) = φ)
    (h : Function.Bijective (homologyZeroMap φ)) :
    Function.Bijective ((piZeroChain ((toAnimated k).app (op ⦋1⦌) σ)).map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom := by
  subst hφ
  have e : ⇑((piZeroChain ((toAnimated k).app (op ⦋1⦌) σ)).map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom ∘ ⇑(piZeroEquiv σ (0 : Fin 2)) =
      ⇑(piZeroEquiv σ (1 : Fin 2)) ∘
        ⇑(homologyZeroMap (simplexMap σ (Fin.zero_le (1 : Fin 2)))) :=
    funext fun r => (piZeroEquiv_map σ (Fin.zero_le (1 : Fin 2)) r).symm
  exact (Function.Bijective.of_comp_iff _ (piZeroEquiv σ (0 : Fin 2)).bijective).1
    (e.symm ▸ (piZeroEquiv σ (1 : Fin 2)).bijective.comp h)

set_option synthInstance.maxHeartbeats 100000 in
/-- An edge whose map kills a nonzero homology class is not injective on homotopy groups. -/
theorem not_injective_homotopyGroupMap_of_simplexMap
    (hφ : simplexMap σ (Fin.zero_le (1 : Fin 2)) = φ) (n : ℕ)
    (x : (simplexAlgebra σ (0 : Fin 2)).1.homologyModule (n : ℤ)) (hx : x ≠ 0)
    (h : homologyModuleMap φ (n : ℤ) x = 0) :
    ¬ Function.Injective
      (homotopyGroupMap n ((toAnimated k).app (op ⦋1⦌) σ) (Fin.zero_le (1 : Fin 2))) := by
  subst hφ
  intro hi
  let e₀ := homotopyGroupEquiv σ (0 : Fin 2) n
  have h0 : e₀ x = 0 := hi
    (((homotopyGroupEquiv_map σ n (Fin.zero_le (1 : Fin 2)) x).symm.trans
      ((congrArg _ h).trans (AddEquiv.map_zero _))).trans (map_zero _).symm)
  exact hx (e₀.injective (h0.trans e₀.map_zero.symm))

end Simplex

section AlgebraEdge

variable {k : Type} [CommRing k] [Algebra ℚ k] {R S : {R : CommDGAlgCat.{0} k // IsSemifree R}}
  (φ : R.1 ⟶ S.1)

/-- A map of semifree algebras that kills a nonzero homology class is not injective on homotopy
groups. -/
theorem not_injective_homotopyGroupMap_algebraEdge (n : ℕ)
    (x : R.1.homologyModule (n : ℤ)) (hx : x ≠ 0) (h : homologyModuleMap φ (n : ℤ) x = 0) :
    ¬ Function.Injective (homotopyGroupMap n ((toAnimated k).app (op ⦋1⦌) (algebraEdge φ).edge)
      (Fin.zero_le (1 : Fin 2))) :=
  not_injective_homotopyGroupMap_of_simplexMap (σ := (algebraEdge φ).edge) (φ := φ)
    (simplexMap_algebraEdge φ) n x hx h

end AlgebraEdge

/-- The map fixes the cycles of degree zero. -/
theorem bijective_homologyZeroMap_collapse : Function.Bijective (homologyZeroMap collapse) := by
  have h : ∀ r, homologyZeroMap collapse r = r := fun r => by
    obtain ⟨a, rfl⟩ := zeroCycleClass_surjective r
    rw [homologyZeroMap_zeroCycleClass]
    refine congrArg _ (Subtype.ext ?_)
    exact TrivSqZeroExt.ext (TrivSqZeroExt.fst_inl ..)
      ((TrivSqZeroExt.snd_inl ..).trans (mem_oddGrading_zero.1 a.2.1).symm)
  exact ⟨fun x y hxy => (h x).symm.trans (hxy.trans (h y)), fun y => ⟨y, h y⟩⟩

/-- The class of `ε` is not zero and the map kills it. -/
theorem exists_ne_zero_homologyModuleMap_collapse :
    ∃ x : closedOddDual.homologyModule ((1 : ℕ) : ℤ),
      x ≠ 0 ∧ homologyModuleMap collapse ((1 : ℕ) : ℤ) x = 0 := by
  let z : homogeneousCycles closedOddDual ((1 : ℕ) : ℤ) :=
    ⟨(DualNumber.eps : DualNumber ℚ), oddEps_mem, rfl⟩
  refine ⟨toHomologyModule closedOddDual ((1 : ℕ) : ℤ) z, fun h => ?_, ?_⟩
  · obtain ⟨w, -, hw⟩ := (toHomologyModule_eq_zero_iff z).1 h
    exact one_ne_zero ((congrArg TrivSqZeroExt.snd hw).symm : (1 : ℚ) = 0)
  · rw [homologyModuleMap_toHomologyModule]
    refine (congrArg _ (Subtype.ext ?_)).trans (map_zero _)
    exact (congrArg TrivSqZeroExt.inl DualNumber.fst_eps).trans (TrivSqZeroExt.inl_zero ..)

/-- On components the edge is a bijection. -/
theorem bijective_piZeroMap_collapseEdge : Function.Bijective
    ((piZeroChain collapseEdge).map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom := by
  rw [collapseEdge, exists_eq_edge_collapse.choose_spec]
  exact bijective_piZeroMap_of_simplexMap
    (simplexMap_algebraEdge (R := ⟨closedOddDual, isSemifree_closedOddDual⟩)
      (S := ⟨closedOddDual, isSemifree_closedOddDual⟩) collapse) bijective_homologyZeroMap_collapse

/-- A class of degree one that the map kills gives one that the edge kills. -/
theorem not_injective_of_class (x : closedOddDual.homologyModule ((1 : ℕ) : ℤ)) (hx : x ≠ 0)
    (h0 : homologyModuleMap collapse ((1 : ℕ) : ℤ) x = 0) :
    ¬ Function.Injective (homotopyGroupMap 1 collapseEdge (Fin.zero_le (1 : Fin 2))) := by
  have h := not_injective_homotopyGroupMap_algebraEdge
    (R := ⟨closedOddDual, isSemifree_closedOddDual⟩)
    (S := ⟨closedOddDual, isSemifree_closedOddDual⟩) collapse 1 x hx h0
  rwa [collapseEdge, exists_eq_edge_collapse.choose_spec]

/-- On the homotopy groups of degree one it is not injective. -/
theorem not_injective_homotopyGroupMap_collapseEdge :
    ¬ Function.Injective (homotopyGroupMap 1 collapseEdge (Fin.zero_le (1 : Fin 2))) :=
  exists_ne_zero_homologyModuleMap_collapse.elim fun x h => not_injective_of_class x h.1 h.2

end DerivedGeometry.DGExamples

end
