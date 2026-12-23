/-
The complex that Khovanov's field theory makes of the bracket of a link diagram, over any ring.
-/
import Canon.BarNatan.KobLift
import Canon.Khovanov.GradedComplex
import Canon.Lemmas.BarNatan.BracketOrders
import Canon.Lemmas.BarNatan.CodeHomology
import Canon.Lemmas.BarNatan.DottedKhovanov
import Canon.Lemmas.Khovanov.RankTwoHomologyPart
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# The Khovanov complex of a link diagram over any ring, from its bracket

Khovanov's topological field theory with its values extended from `ℤ` to a commutative ring `R`
makes a complex of `R`-modules of the Khovanov bracket of a link diagram.  This is the complex of
the enhanced states of the code of the diagram.

## Main results

* `BarNatan.OrientedTangleDiagram.exists_enhancedStateEquiv`: the chains over the integers and their
  differential in terms of the enhanced states.
* `BarNatan.OrientedTangleDiagram.nonempty_kobLift_khovanovBracket_iso`: the complex over `R` is
  the Khovanov complex over `R` of the code.
-/

open CategoryTheory

namespace BarNatan

noncomputable section

namespace OrientedTangleDiagram

open Diagram

variable (D : OrientedTangleDiagram [])

/-- The chains of the complex of abelian groups of the cube of a diagram are the functions on the
enhanced states of its code of the right height, and the differential is that of the code. -/
theorem exists_enhancedStateEquiv (so : LinearOrder D.State)
    (h : IsCommCube D.cubeEdgeMap) (n : ℤ) :
    ∃ E : ∀ m : ℤ, (tqftComplex ⟨cubeComplex D.cubeEdgeMap h Fin.instLinearOrder so n,
        finiteLength_cubeComplex _ h _ so n⟩).X m ≃ₗ[ℤ]
          ({x : KhovanovB.EnhancedState (toPD D) // x.height = m + n} → ℤ),
      ∀ m z y, E (m + 1) (((tqftComplex ⟨cubeComplex D.cubeEdgeMap h Fin.instLinearOrder so n,
          finiteLength_cubeComplex _ h _ so n⟩).d m (m + 1)).hom z) y =
        ∑ x, E m z x * KhovanovB.differentialCoeff (toPD D) y.1 x.1 := by
  classical
  obtain ⟨L, -, hedge⟩ := D.exists_labelEquiv
  let f : ∀ m : ℤ, (tqftComplex ⟨cubeComplex D.cubeEdgeMap h Fin.instLinearOrder so n,
      finiteLength_cubeComplex _ h _ so n⟩).X m →ₗ[ℤ]
        ({x : KhovanovB.EnhancedState (toPD D) // x.height = m + n} → ℤ) := fun m =>
    (LinearMap.funLeft ℤ ℤ Subtype.val).comp (cubeChain D L so h n m)
  have hf : ∀ m, Function.Bijective (f m) := by
    intro m
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun g => ?_⟩
    · refine cubeChain_injective D L so h n m ((funext fun y => ?_).trans (map_zero _).symm)
      by_cases hy : (cubeHeight y.state : ℤ) = m + n
      · exact congrFun hz ⟨y, hy⟩
      · exact cubeChain_apply_of_notMem D L so h n m z hy
    · obtain ⟨z, hz⟩ := exists_π_eq (fun a => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
          (Cob3l.of (D.smoothing (cubeVertex so n m a))))
        (fun a => (fun S => g ⟨⟨cubeVertex so n m a, (L _).symm S⟩,
          (mem_cubeLayer_iff _ _ _).1 (cubeVertex_mem so n m a)⟩ :
            Finset (D.smoothing (cubeVertex so n m a)).Loop → ℤ))
      refine ⟨z, funext ?_⟩
      rintro ⟨⟨s, ℓ⟩, hs⟩
      obtain ⟨a, rfl⟩ := exists_cubeVertex_eq so n m s ((mem_cubeLayer_iff _ _ _).2 hs)
      refine (cubeChain_apply_cubeVertex D L so h n m z a ℓ).trans ?_
      refine (congrFun (hz a) _).trans ?_
      exact congrArg g (Subtype.ext (congrArg (KhovanovB.EnhancedState.mk _)
        ((L _).symm_apply_apply ℓ)))
  refine ⟨fun m => LinearEquiv.ofBijective (f m) (hf m), fun m z y => ?_⟩
  refine (congrFun (differential_cubeChain D L hedge so h n m z) y.1).symm.trans ?_
  show ∑ x, cubeChain D L so h n m z x * KhovanovB.differentialCoeff (toPD D) y.1 x = _
  refine Eq.trans ?_ (Finset.sum_subtype
    (Finset.univ.filter fun x : KhovanovB.EnhancedState (toPD D) => x.height = m + n) (by simp)
    fun x => cubeChain D L so h n m z x * KhovanovB.differentialCoeff (toPD D) y.1 x)
  refine (Finset.sum_filter_of_ne fun x _ hx => ?_).symm
  by_contra hh
  exact hx (mul_eq_zero_of_left (cubeChain_apply_of_notMem D L so h n m z hh) _)

/-- **The Khovanov complex over every ring from the bracket.**  For a commutative ring `R`,
Khovanov's field theory with its values extended from `ℤ` to `R` makes of the Khovanov bracket of
a link diagram, whatever the orders of the crossings and of the states, the Khovanov complex over
`R` of the code of the diagram, with its degrees forgotten. -/
theorem nonempty_kobLift_khovanovBracket_iso (R : Type) [CommRing R] {σ : Type*} [SetLike σ R]
    [AddSubgroupClass σ R] (𝒜 : ℤ → σ) [GradedRing 𝒜] (lo : LinearOrder D.Crossing)
    (so : LinearOrder D.State) :
    Nonempty ((toKob 0 ⋙ kobLift ((khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) ⋙
        ModuleCat.extendScalars (Int.castRingHom R)) ⋙ (finiteLength (ModuleCat R)).ι).obj
          (khovanovBracket D lo so) ≅
      ((_root_.GradedModuleCatB.forgetDegrees 𝒜).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (KhovanovB.gradedComplex 𝒜 D.toCode.1 D.toCode.2)) := by
  have : Limits.HasFiniteBiproducts (ModuleCat.{0} R) := Abelian.hasFiniteBiproducts
  let F := khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier
  let G := ModuleCat.extendScalars (Int.castRingHom R)
  obtain ⟨φ⟩ := nonempty_khovanovBracket_iso D lo Fin.instLinearOrder so so
  obtain ⟨h, hΩ⟩ := exists_toKob_obj_khovanovBracket D Fin.instLinearOrder so
  obtain ⟨E, hE⟩ := D.exists_enhancedStateEquiv so h D.numNegative
  let α : Mat_.lift F ⋙ G ≅ Mat_.lift (F ⋙ G) := Mat_.liftUnique (F ⋙ G) (Mat_.lift F ⋙ G)
    (Functor.isoWhiskerRight (Mat_.embeddingLiftIso F) G)
  let K := tqftComplex ⟨cubeComplex D.cubeEdgeMap h Fin.instLinearOrder so D.numNegative,
    finiteLength_cubeComplex _ h _ so D.numNegative⟩
  have β : (toKob 0 ⋙ kobLift (F ⋙ G) ⋙ (finiteLength (ModuleCat R)).ι).obj
      (khovanovBracket D Fin.instLinearOrder so) ≅
        (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K :=
    ((Mat_.lift (F ⋙ G)).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
      (eqToIso (congrArg (fun Ω : Kom (Mat_ (Cob3l 0)) => Ω.obj) hΩ)) ≪≫
        ((Functor.mapHomologicalComplexCompIso α (ComplexShape.up ℤ)).app _).symm
  have hg : KhovanovB.gradedComplex 𝒜 D.toCode.1 D.toCode.2 =
      KhovanovB.gradedComplex.shifted 𝒜 (toPD D) D.numNegative
        (2 * D.numNegative - D.numPositive) :=
    congrArg₂ (fun a b : ℕ => KhovanovB.gradedComplex.shifted 𝒜 (toPD D) a (2 * a - b))
      D.numNegative_toPD D.numPositive_toPD
  refine ⟨(toKob 0 ⋙ kobLift (F ⋙ G) ⋙ (finiteLength (ModuleCat R)).ι).mapIso φ ≪≫ β ≪≫ ?_⟩
  rw [hg]
  refine HomologicalComplex.Hom.isoOfComponents (fun i =>
    G.mapIso (E i).toModuleIso ≪≫ ModuleCat.extendScalarsPiIso R _) ?_
  rintro i j rfl
  apply ((ModuleCat.extendRestrictScalarsAdj (Int.castRingHom R)).homEquiv _ _).injective
  refine ModuleCat.hom_ext (LinearMap.ext fun z => funext fun y => ?_)
  simp only [KhovanovB.gradedComplex.shifted, Functor.mapHomologicalComplex_obj_d,
    CochainComplex.of_d]
  change ∑ x, (1 * ((E i z x : ℤ) : R)) * ((KhovanovB.differentialCoeff (toPD D) y.1 x.1 : ℤ) : R) =
    1 * ((E (i + 1) ((K.d i (i + 1)).hom z) y : ℤ) : R)
  rw [hE, Int.cast_sum, one_mul]
  exact Finset.sum_congr rfl fun x _ => by rw [one_mul, Int.cast_mul]

end OrientedTangleDiagram

end

end BarNatan
