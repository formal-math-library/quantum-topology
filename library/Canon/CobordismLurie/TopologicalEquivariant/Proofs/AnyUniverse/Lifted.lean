import Canon.CobordismLurie.AnyUniverse
import Canon.CobordismLurie.TopologicalEquivariant.Proofs.AnyUniverse
import Canon.CobordismLurie.TopologicalEquivariant.Proofs.AnyUniverse.Congr

/-!
# Continuous equivariant maps against lifted singular complexes

The singular complex of a lifted small space is the lifted singular complex, so passage to
singular complexes may be read with values in the maps that are equivariant for the lifted
singular group.

## Main definitions

* `CobordismLurie.TopEq.liftedExtIso`: the two complexes of a small space in a larger universe.
* `CobordismLurie.TopEq.liftedTarget`: the two simplicial sets of equivariant maps.

## Main results

* `CobordismLurie.TopEq.isWeakEquivalence_liftedTarget`
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

open HigherBord (ExtSimplex)

noncomputable section

namespace CobordismLurie.TopEq

/-- The lifted extended singular complex of a small space is that of the lifted space. -/
def liftedExtIso (P : Type) [TopologicalSpace P] :
    liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop P) ≅
      ContinuousMap.yonedaPresheaf extSimplexTop (ULift.{w} P) :=
  NatIso.ofComponents (fun n => Equiv.toIso
    { toFun := fun σ => (⟨ULift.up, continuous_uliftUp⟩ : C(P, ULift.{w} P)).comp
        (ULift.down σ : C(ExtSimplex n.unop.len, P))
      invFun := fun σ => ULift.up ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{w} P, P)).comp
        (σ : C(ExtSimplex n.unop.len, ULift.{w} P)))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) fun _ => rfl

variable (G P : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace P]
  [MulAction G P] [ContinuousSMul G P] (Y : Type w) [TopologicalSpace Y]
  [MulAction (ULift.{w} G) Y] [ContinuousSMul (ULift.{w} G) Y]

attribute [local instance] continuousSMul_ulift

variable [ModObj (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
  (ContinuousMap.yonedaPresheaf extSimplexTop Y)]

/-- Equivariance for the singular complex of the lifted group and for the lifted singular group
agree when the latter acts by the pointwise formula. -/
def liftedTarget
    (hY : ∀ (c : SimplexCategoryᵒᵖ)
      (g : (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G)).obj c)
      (y : C(ExtSimplex c.unop.len, Y)) (t : ExtSimplex c.unop.len),
      (show C(ExtSimplex c.unop.len, Y) from
        smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
          (ContinuousMap.yonedaPresheaf extSimplexTop Y) g y) t =
        ULift.up.{w} ((ULift.down g : C(ExtSimplex c.unop.len, G)) t) • y t) :
    (equivariantHom (ContinuousMap.yonedaPresheaf extSimplexTop (ULift.{w} G))
        (ContinuousMap.yonedaPresheaf extSimplexTop (ULift.{w} P))
        (ContinuousMap.yonedaPresheaf extSimplexTop Y)).toSSet ≅
      (equivariantHom (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
        (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop P))
        (ContinuousMap.yonedaPresheaf extSimplexTop Y)).toSSet :=
  equivariantHomCongr (fun c => (liftedExtIso.{w} G).hom.app c) (liftedExtIso.{w} P)
    (fun c x => ⟨(liftedExtIso.{w} G).inv.app c x,
      ConcreteCategory.congr_hom ((liftedExtIso.{w} G).inv_hom_id_app c) x⟩)
    (fun _ _ _ => ContinuousMap.ext fun _ => rfl)
    fun c g y => ContinuousMap.ext fun t => hY c g y t

variable {G P Y}

/-- **Passage to singular complexes with values in maps equivariant for the lifted singular group
is a weak equivalence**, out of a principal bundle over a small CW complex. -/
theorem isWeakEquivalence_liftedTarget {X : Type} [TopologicalSpace X] [T2Space X]
    [Topology.CWComplex (Set.univ : Set X)] {π : P → X} (h : IsPrincipalBundle G π)
    (hY : ∀ (c : SimplexCategoryᵒᵖ)
      (g : (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G)).obj c)
      (y : C(ExtSimplex c.unop.len, Y)) (t : ExtSimplex c.unop.len),
      (show C(ExtSimplex c.unop.len, Y) from
        smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
          (ContinuousMap.yonedaPresheaf extSimplexTop Y) g y) t =
        ULift.up.{w} ((ULift.down g : C(ExtSimplex c.unop.len, G)) t) • y t) :
    IsWeakEquivalence
      (singularEquivariantMap (ULift.{w} G) (ULift.{w} P) Y ≫ (liftedTarget G P Y hY).hom) :=
  (isWeakEquivalence_singularEquivariantMap_ulift_of_isPrincipalBundle h Y).comp
    (isWeakEquivalence_of_isIso (liftedTarget G P Y hY).hom)

end CobordismLurie.TopEq
