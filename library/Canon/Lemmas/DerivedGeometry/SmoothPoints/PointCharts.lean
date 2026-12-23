import Canon.DerivedGeometry.ArtinStack
import Canon.Lemmas.DerivedGeometry.SmoothPoints.FiniteType
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SmoothPushforward
import Canon.Lemmas.RingTheory.OpenOrbit

/-!
# Smooth charts at the points of a stack

Every point of an Artin stack over an algebraically closed field has a smooth chart, and the charts
may be made smaller.

## Main results

* `DerivedGeometry.Prestack.exists_isSmoothPoint_isUnit`: smaller charts.
* `DerivedGeometry.Prestack.exists_isSmoothPoint_edge`: charts at a point.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

section

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- **Smaller charts**: a function on a smooth chart can be inverted, and the points of the chart at
which it is invertible are points of the new chart. -/
theorem exists_isSmoothPoint_isUnit (hT : InfinityCat.IsEquivalence (toAnimated k))
    {y : Y.points _⦋0⦌} (hy : IsSmoothPoint Y y)
    (r : pointRing (animatedAlgebras.piZero k) Y.proj y) :
    ∃ (y' : Y.points _⦋0⦌) (l : Edge y y'), IsSmoothPoint Y y' ∧
      IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj l).hom r) ∧
        ∀ z (e : Edge y z), IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj e).hom r) →
          Nonempty (Edge y' z) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Y.points := quasicategory_of_leftFibrations Y.2
  have : InnerFibration (animatedAlgebras.piZero k) := innerFibration_of_quasicategory_nerve _
  obtain ⟨A, p, a, hp, ha, rfl⟩ : ∃ (A : SSet.{u + 1}) (p : A ⟶ Y.points) (a : A _⦋0⦌),
      leftFibrations p ∧ IsStronglyInitial a ∧ p.app _ a = y :=
    ⟨_, altSlice.forget (SSet.const y : Δ[0] ⟶ Y.points), _, altSlice.leftFibrations_forget _,
      HomInitial.isStronglyInitial_identity y, SSet.yonedaEquiv_const y⟩
  have hpA : leftFibrations (p ≫ Y.proj) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hp Y.2
  have := quasicategory_of_leftFibrations hpA
  obtain ⟨t, ε, hεc, hεu, -⟩ := exists_smooth_localisation hT ((p ≫ Y.proj).app _ a) r
  obtain ⟨a', l, ha', hl⟩ := hpA.exists_edge_lift a ε
  have hr : InvertsUniversally (pointMap (animatedAlgebras.piZero k) (p ≫ Y.proj) l) r := by
    subst ha'
    obtain rfl : l.map (p ≫ Y.proj) = ε := SSet.Edge.ext hl
    exact hεu
  have hl' := hl.symm ▸ hεc
  refine ⟨p.app _ a', l.map p, isSmoothPoint_localisation hT hp ha hy l hl' hr, hr.1,
    fun z e he => ?_⟩
  obtain ⟨z', e', rfl, he'⟩ := hp.exists_edge_lift a e
  obtain rfl : e'.map p = e := SSet.Edge.ext he'
  obtain ⟨h, hi⟩ := exists_isStronglyInitial_unitLocus _ hpA ha l hl' hr.1 hr.2
  obtain ⟨j⟩ := hi.nonempty_edge ⟨z', (vertex_mem_fullSubcomplex_iff _).2 fun e'' => by
    rw [pointMap_eq_of_isStronglyInitial _ ha e'' e']
    exact he⟩
  exact ⟨j.map ((InfinityCat.fullSubcomplex _ _).ι ≫ p)⟩

end

variable {k : Type u} [Field k] [IsAlgClosed k] {Y : Prestack k}

/-- **Charts at a point** of an Artin stack over an algebraically closed field. -/
theorem exists_isSmoothPoint_edge (hY : IsArtinStack Y) {x : DiscretePoint Y.proj}
    (hx : x.R = .of k k) : ∃ y, IsSmoothPoint Y y ∧ Nonempty (Edge y x.pt) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Y.points := quasicategory_of_leftFibrations Y.2
  obtain ⟨-, -, ι, -, v, hv⟩ := hY
  obtain ⟨x, R, hR⟩ := x
  obtain rfl : R = .of k k := hx
  let X : DiscretePoint Y.proj := ⟨x, .of k k, hR⟩
  obtain ⟨i, z, e, d, Q, -⟩ := hv.2 x
    (PrimeSpectrum.comap X.ringIso.hom.hom.toRingHom ⟨(⊥ : Ideal k), Ideal.isPrime_bot⟩)
  obtain ⟨c, η, γ, σ, hγ, -⟩ := exists_factor_of_isSmoothPoint (hv.1 i) d e
  -- the fibre of the chart over the point has a point
  have hsm : (pointMap (animatedAlgebras.piZero k) Y.proj γ).hom.toRingHom.Smooth :=
    nerve_homEquiv_of_edge (C := CommAlgCat.{u} k)
      (P := fun {R S : CommAlgCat.{u} k} (f : R ⟶ S) ↦ f.hom.toRingHom.Smooth)
      (γ.map (Y.proj ≫ animatedAlgebras.piZero k)) hγ.2
  have hft : Algebra.FiniteType k (pointRing (animatedAlgebras.piZero k) Y.proj c) := by
    have h : Algebra.FiniteType k (pointRing (animatedAlgebras.piZero k) Y.proj x) :=
      (inferInstance : Algebra.FiniteType k k).equiv (CommAlgCat.algEquivOfIso X.ringIso.symm)
    exact RingHom.finiteType_algebraMap.1 ((pointMap (animatedAlgebras.piZero k) Y.proj
      γ).hom.comp_algebraMap ▸ (RingHom.FiniteType.of_finitePresentation
        hsm.finitePresentation).comp (RingHom.finiteType_algebraMap.2 h))
  obtain ⟨M, hM, -⟩ := Ideal.exists_le_maximal _ (PrimeSpectrum.comap
    (pointMap (animatedAlgebras.piZero k) Y.proj σ).hom.toRingHom Q).2.ne_top
  obtain ⟨ψ, -⟩ := OpenOrbit.exists_ker_eq (k := k) M
  obtain ⟨b, hb, f, -⟩ := exists_edge_discretePoint Y.2 c (CommAlgCat.ofHom ψ)
  let B : DiscretePoint Y.proj := ⟨b, _, hb⟩
  obtain ⟨g, -⟩ := InfinityCat.exists_compStruct γ f
  have hg : DiscretePoint.hom (x := X) (y := B) g = 𝟙 _ :=
    CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] k) _ _)
  have : IsIso (DiscretePoint.hom (x := X) (y := B) g) := hg ▸ inferInstance
  obtain ⟨j, -, -⟩ := exists_inverse_edge (DiscretePoint.isInvertibleEdge Y.2 (x := X) (y := B) g)
  obtain ⟨s, -⟩ := InfinityCat.exists_compStruct η f
  obtain ⟨s', -⟩ := InfinityCat.exists_compStruct s j
  exact ⟨v i, hv.1 i, ⟨s'⟩⟩

end DerivedGeometry.Prestack
