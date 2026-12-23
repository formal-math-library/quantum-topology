/-
Vertical composition on composable pairs of sectors.
-/
import Canon.FieldTheoryResults.ConformalNets.Functors
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Vertical
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalSectors

/-!
# Vertical composition on composable pairs

Two sectors of which the lower defect of the first is the upper defect of the second have a
vertical composite, and so do morphisms of the two that agree on the middle defect: it lies over
the outer morphisms of defects and its operator is the fusion of the two. It is the only such
morphism, so composition is a functor on the pairs, the vertical composition of the 3-category.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.vertObj`, `FieldTheoryResults.ConformalNets.Operations.vertMap`: the
  composites.
* `FieldTheoryResults.ConformalNets.Operations.vertFunctor`: vertical composition as a functor.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.vertMap_spec`: the defects and the operator of a composite.
* `FieldTheoryResults.ConformalNets.Operations.vertMap_eq`: it is the only morphism with these.
* `FieldTheoryResults.ConformalNets.Operations.isVerticalFusionFunctor_vertFunctor`: it is vertical fusion.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

namespace Operations

variable (O : Operations)

/-- The vertical composite of two sectors, the first on top. -/
def vertObj {H K : SectorObj} (e : lowerFunctor.obj H = upperFunctor.obj K) : SectorObj := by
  obtain ⟨A, B, D, E, H⟩ := H
  obtain ⟨A', B', E', F, K⟩ := K
  cases e
  exact ⟨A, B, D, F, O.vertical H K⟩

/-- Its upper defect is that of the first sector. -/
theorem upper_vertObj {H K : SectorObj} (e : lowerFunctor.obj H = upperFunctor.obj K) :
    upperFunctor.obj (O.vertObj e) = upperFunctor.obj H := by
  obtain ⟨_, _, _, _, _⟩ := H
  obtain ⟨_, _, _, _, _⟩ := K
  cases e
  rfl

/-- Its lower defect is that of the second sector. -/
theorem lower_vertObj {H K : SectorObj} (e : lowerFunctor.obj H = upperFunctor.obj K) :
    lowerFunctor.obj (O.vertObj e) = lowerFunctor.obj K := by
  obtain ⟨_, _, _, _, _⟩ := H
  obtain ⟨_, _, _, _, _⟩ := K
  cases e
  rfl

variable {A B A' B' : FiniteNet} {D E F : Defect A B} {D' E' F' : Defect A' B'}
  {H : DefectSector D E} {K : DefectSector E F} {H' : DefectSector D' E'}
  {K' : DefectSector E' F'}

/-- Morphisms that agree on the middle defect induce a morphism of vertical composites. -/
theorem exists_vertMap (f : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A', B', D', E', H'⟩)
    (g : (⟨A, B, E, F, K⟩ : SectorObj) ⟶ ⟨A', B', E', F', K'⟩)
    (w : lowerFunctor.map f = upperFunctor.map g) :
    ∃ k : (⟨A, B, D, F, O.vertical H K⟩ : SectorObj) ⟶ ⟨A', B', D', F', O.vertical H' K'⟩,
      upperFunctor.map k = upperFunctor.map f ∧ lowerFunctor.map k = lowerFunctor.map g ∧
        O.IsVerticalValue f g k.toCLM := by
  obtain ⟨k, hs, ht, hu, hl, hk⟩ := O.exists_verticalHom f g (congrArg DefectHom.src w)
    (congrArg DefectHom.tgt w) fun I x => congrArg (fun q : DefectHom _ _ => q.iso.hom I x) w
  exact ⟨k, DefectHom.ext hs ht hu, DefectHom.ext (hs.trans (congrArg DefectHom.src w :))
    (ht.trans (congrArg DefectHom.tgt w :)) hl, hk⟩

/-- The vertical composite of two morphisms that agree on the middle defect. -/
def vertMap {H K H' K' : SectorObj} (e : lowerFunctor.obj H = upperFunctor.obj K)
    (e' : lowerFunctor.obj H' = upperFunctor.obj K') (f : H ⟶ H') (g : K ⟶ K')
    (w : lowerFunctor.map f ≫ eqToHom e' = eqToHom e ≫ upperFunctor.map g) :
    O.vertObj e ⟶ O.vertObj e' := by
  obtain ⟨A, B, D, E, H⟩ := H
  obtain ⟨A₀, B₀, E₀, F, K⟩ := K
  obtain ⟨A', B', D', E', H'⟩ := H'
  obtain ⟨A₀', B₀', E₀', F', K'⟩ := K'
  cases e
  cases e'
  exact
    (O.exists_vertMap f g ((Category.comp_id _).symm.trans (w.trans (Category.id_comp _)))).choose

/-- **The defects and the operator of a vertical composite of morphisms.** -/
theorem vertMap_spec (f : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A', B', D', E', H'⟩)
    (g : (⟨A, B, E, F, K⟩ : SectorObj) ⟶ ⟨A', B', E', F', K'⟩)
    (w : lowerFunctor.map f ≫ eqToHom (rfl : (⟨A', B', E'⟩ : DefectObj) = ⟨A', B', E'⟩) =
      eqToHom (rfl : (⟨A, B, E⟩ : DefectObj) = ⟨A, B, E⟩) ≫ upperFunctor.map g) :
    upperFunctor.map (O.vertMap (H := ⟨A, B, D, E, H⟩) (K := ⟨A, B, E, F, K⟩)
        (H' := ⟨A', B', D', E', H'⟩) (K' := ⟨A', B', E', F', K'⟩) rfl rfl f g w) =
        upperFunctor.map f ∧
      lowerFunctor.map (O.vertMap (H := ⟨A, B, D, E, H⟩) (K := ⟨A, B, E, F, K⟩)
        (H' := ⟨A', B', D', E', H'⟩) (K' := ⟨A', B', E', F', K'⟩) rfl rfl f g w) =
        lowerFunctor.map g ∧
      O.IsVerticalValue f g (SectorHom.toCLM (O.vertMap (H := ⟨A, B, D, E, H⟩)
        (K := ⟨A, B, E, F, K⟩) (H' := ⟨A', B', D', E', H'⟩) (K' := ⟨A', B', E', F', K'⟩)
        rfl rfl f g w)) :=
  (O.exists_vertMap f g
    ((Category.comp_id _).symm.trans (w.trans (Category.id_comp _)))).choose_spec

/-- **A vertical composite is the only morphism with its properties.** -/
theorem vertMap_eq (f : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A', B', D', E', H'⟩)
    (g : (⟨A, B, E, F, K⟩ : SectorObj) ⟶ ⟨A', B', E', F', K'⟩)
    (w : lowerFunctor.map f ≫ eqToHom (rfl : (⟨A', B', E'⟩ : DefectObj) = ⟨A', B', E'⟩) =
      eqToHom (rfl : (⟨A, B, E⟩ : DefectObj) = ⟨A, B, E⟩) ≫ upperFunctor.map g)
    {k : (⟨A, B, D, F, O.vertical H K⟩ : SectorObj) ⟶ ⟨A', B', D', F', O.vertical H' K'⟩}
    (hu : upperFunctor.map k = upperFunctor.map f) (hl : lowerFunctor.map k = lowerFunctor.map g)
    (hk : O.IsVerticalValue f g k.toCLM) :
    O.vertMap (H := ⟨A, B, D, E, H⟩) (K := ⟨A, B, E, F, K⟩) (H' := ⟨A', B', D', E', H'⟩)
      (K' := ⟨A', B', E', F', K'⟩) rfl rfl f g w = k := by
  obtain ⟨hu', hl', hk'⟩ := O.vertMap_spec f g w
  have hm : lowerFunctor.map f = upperFunctor.map g :=
    (Category.comp_id _).symm.trans (w.trans (Category.id_comp _))
  exact O.verticalHom_unique
    (congrArg DefectHom.src (hu'.trans hu.symm) :) (congrArg DefectHom.tgt (hu'.trans hu.symm) :)
    (fun I x => (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) (hu'.trans hu.symm) :))
    (fun I x => (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) (hl'.trans hl.symm) :)) hk' hk

/-- Vertical composition preserves identities. -/
theorem vertMap_id {H K : SectorObj} (e : lowerFunctor.obj H = upperFunctor.obj K)
    (w : lowerFunctor.map (𝟙 H) ≫ eqToHom e = eqToHom e ≫ upperFunctor.map (𝟙 K)) :
    O.vertMap e e (𝟙 H) (𝟙 K) w = 𝟙 (O.vertObj e) := by
  obtain ⟨_, _, _, _, H⟩ := H
  obtain ⟨_, _, _, _, K⟩ := K
  cases e
  exact O.vertMap_eq (H := H) (H' := H) (K := K) (K' := K) _ _ w rfl rfl O.isVerticalValue_id

/-- Vertical composition preserves composites. -/
theorem vertMap_comp {H K H' K' H'' K'' : SectorObj}
    (e : lowerFunctor.obj H = upperFunctor.obj K) (e' : lowerFunctor.obj H' = upperFunctor.obj K')
    (e'' : lowerFunctor.obj H'' = upperFunctor.obj K'') (f : H ⟶ H') (g : K ⟶ K')
    (f' : H' ⟶ H'') (g' : K' ⟶ K'')
    (w : lowerFunctor.map f ≫ eqToHom e' = eqToHom e ≫ upperFunctor.map g)
    (w' : lowerFunctor.map f' ≫ eqToHom e'' = eqToHom e' ≫ upperFunctor.map g')
    (w'' : lowerFunctor.map (f ≫ f') ≫ eqToHom e'' = eqToHom e ≫ upperFunctor.map (g ≫ g')) :
    O.vertMap e e'' (f ≫ f') (g ≫ g') w'' = O.vertMap e e' f g w ≫ O.vertMap e' e'' f' g' w' := by
  obtain ⟨A, B, D, E, H⟩ := H
  obtain ⟨A₀, B₀, E₀, F, K⟩ := K
  obtain ⟨A', B', D', E', H'⟩ := H'
  obtain ⟨A₀', B₀', E₀', F', K'⟩ := K'
  obtain ⟨A'', B'', D'', E'', H''⟩ := H''
  obtain ⟨A₀'', B₀'', E₀'', F'', K''⟩ := K''
  cases e
  cases e'
  cases e''
  obtain ⟨u₁, l₁, v₁⟩ := O.vertMap_spec f g w
  obtain ⟨u₂, l₂, v₂⟩ := O.vertMap_spec f' g' w'
  have hm : lowerFunctor.map f = upperFunctor.map g :=
    (Category.comp_id _).symm.trans (w.trans (Category.id_comp _))
  exact O.vertMap_eq _ _ w''
    ((upperFunctor.map_comp _ _).trans ((congr_arg₂ (fun p q => p ≫ q) u₁ u₂).trans
      (upperFunctor.map_comp _ _).symm))
    ((lowerFunctor.map_comp _ _).trans ((congr_arg₂ (fun p q => p ≫ q) l₁ l₂).trans
      (lowerFunctor.map_comp _ _).symm))
    (O.isVerticalValue_comp
      v₁ v₂)

/-- Vertical composition as a functor on the composable pairs of sectors. -/
def vertFunctor : SectorPairs ⥤ SectorObj where
  obj x := O.vertObj x.eq
  map {x y} f := O.vertMap x.eq y.eq f.fst f.snd f.w
  map_id x := O.vertMap_id x.eq _
  map_comp {x y z} _ _ := O.vertMap_comp x.eq y.eq z.eq _ _ _ _ _ _ _

/-- **It is vertical fusion.** -/
theorem isVerticalFusionFunctor_vertFunctor : IsVerticalFusionFunctor O O.vertFunctor :=
  ⟨fun {A A' B B' D E G D' E' G' H K H' K'} f g w => by
    have w' : lowerFunctor.map f ≫ eqToHom (rfl : (⟨A', B', E'⟩ : DefectObj) = ⟨A', B', E'⟩) =
        eqToHom (rfl : (⟨A, B, E⟩ : DefectObj) = ⟨A, B, E⟩) ≫ upperFunctor.map g :=
      (Category.comp_id _).trans (w.trans (Category.id_comp _).symm)
    obtain ⟨hu, hl, hk⟩ := O.vertMap_spec f g w'
    refine ⟨_, rfl, rfl, (Category.comp_id _).trans (Category.id_comp _).symm, hu, hl, ?_⟩
    have hσ : f.lower.hom BiInterval.standard = g.upper.hom BiInterval.standard :=
      congrArg (fun q : (⟨A, B, E⟩ : DefectObj) ⟶ ⟨A', B', E'⟩ => q.iso.hom BiInterval.standard) w
    exact (congrArg (fun σ => IsConnesFusionMap σ _ _ _ _ _ _ _) hσ).mpr hk⟩

end Operations

end FieldTheoryResults.ConformalNets
