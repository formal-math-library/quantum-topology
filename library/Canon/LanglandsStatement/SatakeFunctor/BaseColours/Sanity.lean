import Canon.Lemmas.ClassicalLanglands.Semistable.ProjectiveLineCurve
import Canon.Lemmas.LanglandsTheory.BaseColourCrystals
import Canon.Lemmas.LanglandsTheory.TuplePullback
import Canon.Lemmas.SatakeTheory.Tori.Fibres.CrystalValues
import Canon.Lemmas.SatakeTheory.TrivialGroupSatake.UnitRootSection

/-!
# Tests for the sheaves on tuples in the families over the operations

* The tuple of a point is the tuple of its chain.
* Over base colours each sheaf on the local Hecke spaces is the pullback of exactly one crystal on
  tuples, and crystals compose as their pullbacks do.  Over a colour of Hecke kind there is none.
* A crystal on a power of the curve pulls back to the sheaf whose value at a point is that of the
  crystal at the tuple of the point.
* The pullback lies over the operators and in the half-twisted crystals, and takes the sheaf of any
  section of modules over the algebras to the sheaf of that section; so it takes the structure sheaf
  of a power of the projective line to that of the local Hecke space of the multiplicative group.
* For the trivial group restriction along the chains with unit roots gives the crystals back.
-/

noncomputable section

namespace LanglandsStatement.BaseColoursSanity

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat AlgebraicGeometry FactorisationOperation SSet
open GrassmannianValueFixtures TupleSheafFixtures

section Points

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- The tuple of a point is that of its chain. -/
theorem toTuples_chain (v : (automorphicPoints k H X).left _⦋0⦌) :
    let A : RootedChainPoint.{u, u + 1} k H X :=
      ((automorphicPoints.toChains k H X).app _ v : ComposableArrows _ 0).left
    let t : (operationTupleFunctor X).Elements :=
      ((pullback.snd (reducedChains (k := k))
        (nerveMap (CategoryOfElements.π (operationTupleFunctor X)))).app _
          ((automorphicPoints.toTuples k H X).app _ v) : ComposableArrows _ 0).left
    t = ⟨(A.chain.operation, A.chain.algebra), ⟨⟨A.chain.points, A.chain.disjoint⟩⟩⟩ := by
  have h : automorphicPoints.toTuples k H X ≫ pullback.snd (reducedChains (k := k))
      (nerveMap (CategoryOfElements.π (operationTupleFunctor X))) =
      automorphicPoints.toChains k H X ≫
        nerveMap (RootedChainPoint.toChain k H X ⋙ ChainPoint.toTuples X (hopfGroup k H)) :=
    pullback.lift_snd _ _ _
  exact congrArg ComposableArrows.left (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) v)

variable [CharZero k]

/-- The algebras as modules pull back to the algebras as modules on the local Hecke spaces. -/
theorem automorphicPullback_unitObject (σ : ComposableArrows FactorisationOperad.{u + 1} 0)
    (h : tupleObject X (unitModules k) σ ∈ (tupleSheaves X).obj _) :
    (automorphicPullback H X).app _ ⟨tupleObject X (unitModules k) σ, h⟩ =
      sectionObject H X (unitModules k) σ :=
  LanglandsTheory.automorphicPullback_tupleObject _ σ h

end Points

section Curve

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]

/-- The colours of a pulled back sheaf are of base kind. -/
theorem colour_automorphicPullback {d : SimplexCategoryᵒᵖ}
    (x : (tupleSheaves X : SSet.{u + 1}).obj d) (i : Fin (d.unop.len + 1)) (a) :
    ((((automorphicPullback H X).app d x).1.obj i).colour a).isHecke = false :=
  x.2 (SimplexCategory.const ⦋0⦌ d.unop i) a

/-- **Over base colours the sheaves on the local Hecke spaces are the crystals on tuples**: in every
degree the pullback is a bijection onto the sheaves over colours of base kind. -/
theorem bijOn_automorphicPullback (n : ℕ) :
    Set.BijOn (fun x => (automorphicPullback H X).app (op ⦋n⦌) x) Set.univ
      {y | ∀ i a, ((y.1.obj i).colour a).isHecke = false} := by
  refine ⟨fun x _ => colour_automorphicPullback X x, fun x _ y _ h => ?_, fun y hy => ?_⟩
  · exact (LanglandsTheory.existsUnique_automorphicPullback_eq _
      (colour_automorphicPullback X y)).unique h rfl
  · exact (LanglandsTheory.existsUnique_automorphicPullback_eq y hy).exists.imp fun _ h => ⟨trivial, h⟩

variable {X}

/-- **Composition**: a triangle of crystals on tuples commutes exactly when its pullback does. -/
theorem nonempty_compStruct_automorphicPullback_iff
    {x y z : (tupleSheaves X : SSet.{u + 1}) _⦋0⦌} (f : Edge x y) (g : Edge y z) (h : Edge x z) :
    Nonempty (Edge.CompStruct (f.map (automorphicPullback H X)) (g.map (automorphicPullback H X))
      (h.map (automorphicPullback H X))) ↔ Nonempty (Edge.CompStruct f g h) := by
  refine ⟨fun ⟨c⟩ => ?_, fun ⟨c⟩ => ⟨c.map _⟩⟩
  have h₁ := bijOn_automorphicPullback (H := H) X 1
  have hf := Set.mem_of_eq_of_mem c.d₂ (h₁.mapsTo (x := f.edge) trivial)
  have hg := Set.mem_of_eq_of_mem c.d₀ (h₁.mapsTo (x := g.edge) trivial)
  obtain ⟨s, -, hs⟩ := (bijOn_automorphicPullback (H := H) X 2).surjOn (a := c.simplex) fun i =>
    match i with
    | 0 => hf 0
    | 1 => hf 1
    | 2 => hg 1
  have hδ (i : Fin 3) (e : (tupleSheaves X : SSet.{u + 1}) _⦋1⦌)
      (he : (localHeckeSheaves k H X).δ i c.simplex = (automorphicPullback H X).app _ e) :
      (tupleSheaves X : SSet.{u + 1}).δ i s = e :=
    h₁.injOn trivial trivial
      ((NatTrans.naturality_apply (automorphicPullback H X) (SimplexCategory.δ i).op s).trans
        ((congrArg _ hs).trans he))
  exact ⟨.mk s (hδ 2 _ c.d₂) (hδ 0 _ c.d₀) (hδ 1 _ c.d₁)⟩

/-- **The crystals on the powers of the curve**: the pullback of a crystal `M` on the power with
`n + 1` factors has at each point `w` of the local Hecke space over this colour the value of `M` at
the tuple `y` of `w`. -/
theorem exists_automorphicPullback_crystal {n : ℕ}
    (M : (Prestack.QCoh (tuplesDeRham X (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1}) _⦋0⦌)
    (w : (partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
        ((automorphicPullback H X).app _ ((SatakeTheory.crystalTuples X n).app _ M)).1) _⦋0⦌) :
    ∃ y : (Prestack.dgPoints (tuplesDeRham X (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1}) _⦋0⦌,
      (SatakeTheory.oneColourTuples X n false).app _
          (((Prestack.dgPoints _).ι ≫ fst _ _).app _ y) =
        (pullback.snd _ _ ≫ pullback.fst _ _ ≫ automorphicPoints.toTuples k H X).app _ w ∧
      ((automorphicPullback H X).app _ ((SatakeTheory.crystalTuples X n).app _ M)).2.1.app _ w =
        Prestack.sectionValue _ M y :=
  SatakeTheory.exists_crystalObjects_value _
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ fst _ _) (automorphicPoints.toTuples_hom k H X)))
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ snd _ _) (automorphicPoints.toTuples_hom k H X))) M w

variable (H) in
/-- The pullback of a crystal on the power of the curve with `n + 1` factors. -/
def crystalPullback {n : ℕ}
    (M : (Prestack.QCoh (tuplesDeRham X (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1}) _⦋0⦌) :
    (localHeckeSheaves k H X) _⦋0⦌ :=
  (automorphicPullback H X).app _ ((SatakeTheory.crystalTuples X n).app _ M)

/-- The points of the local Hecke space over the colours of a sheaf. -/
def PointOver (N : (localHeckeSheaves k H X) _⦋0⦌) : Type (u + 1) :=
  (partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X) N.1) _⦋0⦌

/-- The tuple of the point `w` is `y`. -/
def PointOver.HasTuple {N : (localHeckeSheaves k H X) _⦋0⦌} (w : PointOver N) {n : ℕ}
    (y : (Prestack.dgPoints (tuplesDeRham X (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1}) _⦋0⦌) :
    Prop :=
  (SatakeTheory.oneColourTuples X n false).app _ (((Prestack.dgPoints _).ι ≫ fst _ _).app _ y) =
    (pullback.snd _ _ ≫ pullback.fst _ _ ≫ automorphicPoints.toTuples k H X).app _ w

/-- So its value at a point is that of the crystal at the tuple of the point. -/
theorem exists_hasTuple_and_value_eq {n : ℕ}
    (M : (Prestack.QCoh (tuplesDeRham X (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1}) _⦋0⦌)
    (w : PointOver (crystalPullback H M)) :
    ∃ y, w.HasTuple y ∧ (crystalPullback H M).2.1.app _ w = Prestack.sectionValue _ M y :=
  exists_automorphicPullback_crystal M w

variable (X)

/-- On any curve the sheaf of a section of modules is in the domain over a tuple of base colours,
out of it over one with a colour of Hecke kind, and pulls back to the sheaf of that section. -/
theorem automorphicPullback_section (s : AlgebraSection k)
    (σ : ComposableArrows FactorisationOperad.{u + 1} 0) :
    ((∃ a, ((σ.obj 0).colour a).isHecke = true) → tupleObject X s σ ∉ (tupleSheaves X).obj _) ∧
      ((∀ a, ((σ.obj 0).colour a).isHecke = false) →
        ∃ h, (automorphicPullback H X).app _ ⟨tupleObject X s σ, h⟩ = sectionObject H X s σ) :=
  ⟨fun ⟨_, ha⟩ => LanglandsTheory.tupleObject_not_mem s σ ha,
    fun hσ => ⟨LanglandsTheory.tupleObject_mem s σ hσ,
      LanglandsTheory.automorphicPullback_tupleObject s σ _⟩⟩

/-- In every degree the pullback keeps the operators and lands in the half-twisted crystals. -/
theorem automorphicPullback_natural :
    automorphicPullback H X ≫
          sheafFamily.proj (automorphicPoints.toOperation k H X)
            (automorphicPoints.toAlgebras k H X) =
        (tupleSheaves X).ι ≫
          sheafFamily.proj (operationTuples.toOperation X) (operationTuples.toAlgebras X) ∧
      ∀ Δ x, (automorphicPullback H X).app Δ x ∈ (automorphicFamily k H X).obj Δ :=
  ⟨LanglandsTheory.automorphicPullback_proj (H := H), fun Δ x =>
    LanglandsTheory.automorphicPullback_mem Δ x⟩

/-- The pullback reads the tuple: for the trivial group its restriction along the chains with
unit roots gives every crystal on tuples back, so it loses none. -/
theorem automorphicPullback_retraction :
    automorphicPullback k X ≫ SatakeTheory.TrivialGroup.unitRestriction X = (tupleSheaves X).ι :=
  SatakeTheory.TrivialGroup.automorphicPullback_unitRestriction X

end Curve

/-- **The projective line and the multiplicative group**: the structure sheaf of each power of the
line pulls back to that of the local Hecke space over the base colour, and is outside the domain
over the colour of Hecke kind. -/
theorem automorphicPullback_projectiveLine (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    ∃ h : IsSmoothProjectiveCurve (projectiveLine K).hom,
      have := h.toIsProper
      (∃ h, (automorphicPullback (LaurentPolynomial K) (projectiveLine K)).app _
          ⟨tupleObject (projectiveLine K) (unitModules K)
            (ComposableArrows.mk₀ (SatakeTheory.oneColour n false)), h⟩ =
        sectionObject (LaurentPolynomial K) (projectiveLine K) (unitModules K)
          (ComposableArrows.mk₀ (SatakeTheory.oneColour n false))) ∧
      tupleObject (projectiveLine K) (unitModules K)
        (ComposableArrows.mk₀ (SatakeTheory.oneColour n true)) ∉
          (tupleSheaves (projectiveLine K)).obj _ := by
  have h := projectiveLine.isSmoothProjectiveCurve_hom K
  have := h.toIsProper
  exact ⟨h, (automorphicPullback_section _ _ _).2 fun _ => rfl,
    (automorphicPullback_section (H := K) _ _ _).1 ⟨(0 : Fin 1), rfl⟩⟩

end LanglandsStatement.BaseColoursSanity

end
