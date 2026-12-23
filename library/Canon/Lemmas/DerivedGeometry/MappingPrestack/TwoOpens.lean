import Canon.Lemmas.DerivedGeometry.MappingPrestack.FieldPoints
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UnionComparison
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UniversalPullbackTriples
import Canon.Lemmas.DerivedGeometry.MappingPrestack.ZariskiGluing
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.BasicCovers
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Diagrams of two affine opens and their intersection

Let a prestack be covered by two Zariski opens that, like their intersection, have initial points.
A diagram of points covered by two parts with the same three initial points has the same maps into
every derived stack.

## Main results

* `DerivedGeometry.isLocalAlong_of_two_opens`
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat InfinityCat.LeftLocalization
open SSet hiding fullSubcomplex

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {V N : Over (animatedAlgebras k)}

/-- **A prestack covered by two opens with initial points** has the same maps into derived stacks
as every diagram of its points with two parts that share these initial points. -/
theorem isLocalAlong_of_two_opens (hV : IsDerivedStack V) (hN : leftFibrations N.hom)
    {K : SSet.{u + 1}} (σ : K ⟶ N.left) {P₁ P₂ : Set (N.left _⦋0⦌)} {Q₁ Q₂ : Set (K _⦋0⦌)}
    (h₁ : IsZariskiOpen (animatedAlgebras.piZero k) N.hom P₁)
    (h₂ : IsZariskiOpen (animatedAlgebras.piZero k) N.hom P₂)
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) N.hom x) → x ∈ P₁ ∨ x ∈ P₂)
    (h₁' : ∀ {a b : K _⦋0⦌}, Edge a b → a ∈ Q₁ → b ∈ Q₁)
    (h₂' : ∀ {a b : K _⦋0⦌}, Edge a b → a ∈ Q₂ → b ∈ Q₂) (hQ : ∀ z, z ∈ Q₁ ∨ z ∈ Q₂)
    (hQ₁ : ∀ z ∈ Q₁, σ.app _ z ∈ P₁) (hQ₂ : ∀ z ∈ Q₂, σ.app _ z ∈ P₂)
    {z₁ : (InfinityCat.fullSubcomplex K Q₁ : SSet.{u + 1}) _⦋0⦌} (hz₁ : IsStronglyInitial z₁)
    (hσ₁ : IsStronglyInitial ((fullMap σ hQ₁).app _ z₁))
    {z₂ : (InfinityCat.fullSubcomplex K Q₂ : SSet.{u + 1}) _⦋0⦌} (hz₂ : IsStronglyInitial z₂)
    (hσ₂ : IsStronglyInitial ((fullMap σ hQ₂).app _ z₂))
    {z₀ : (InfinityCat.fullSubcomplex K (Q₁ ∩ Q₂) : SSet.{u + 1}) _⦋0⦌}
    (hz₀ : IsStronglyInitial z₀)
    (hσ₀ : IsStronglyInitial ((fullMap (P := Q₁ ∩ Q₂) (Q := P₁ ∩ P₂) σ
      fun z hz => ⟨hQ₁ z hz.1, hQ₂ z hz.2⟩).app _ z₀)) :
    IsLocalAlong (Over.homMk σ rfl : Over.mk (σ ≫ N.hom) ⟶ N) V := by
  have := animatedAlgebras.quasicategory k
  have hu := isWeakEquivalence_precomp_union hV.1 N.hom σ (fun e => h₁.mem_of_edge e)
    (fun e => h₂.mem_of_edge e) h₁' h₂' hQ₁ hQ₂
    (isWeakEquivalence_precomp_of_isStronglyInitial hV.1 _ _ hz₁ hσ₁)
    (isWeakEquivalence_precomp_of_isStronglyInitial hV.1 _ _ hz₂ hσ₂)
    (isWeakEquivalence_precomp_of_isStronglyInitial hV.1 _ _ hz₀ hσ₀)
  let P : Bool → Set (N.left _⦋0⦌) := fun i => if i then P₁ else P₂
  have hP : ⋃ i, P i = P₁ ∪ P₂ := by
    ext x
    rw [Set.mem_iUnion, Bool.exists_bool]
    exact Or.comm
  have hr := restricts_iUnion_of_isZariskiOpen (animatedAlgebras.piZero k) hV.1
    (restricts_unitArrows_of_isDerivedStack
      (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) hV) exists_edge_field hN P
    (fun i => by cases i; exacts [h₂, h₁])
    fun x hx => (hcov x hx).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
  rw [hP] at hr
  have hσ : ∀ z ∈ Q₁ ∪ Q₂, σ.app _ z ∈ P₁ ∪ P₂ := fun z hz => hz.imp (hQ₁ z) (hQ₂ z)
  let c : Over.mk ((InfinityCat.fullSubcomplex K (Q₁ ∪ Q₂)).ι ≫ σ ≫ N.hom) ⟶
    Over.mk ((InfinityCat.fullSubcomplex N.left (P₁ ∪ P₂)).ι ≫ N.hom) :=
    Over.homMk (fullMap σ hσ) rfl
  have hc : IsLocalAlong c V := isLocalAlong_of_isWeakEquivalence c hV.1 hu
  have hd : IsLocalAlong (subι N.hom (InfinityCat.fullSubcomplex N.left (P₁ ∪ P₂))) V :=
    isLocalAlong_of_restricts hV.1 hr
  have hj : IsLocalAlong (subι (σ ≫ N.hom) (InfinityCat.fullSubcomplex K (Q₁ ∪ Q₂))) V :=
    isLocalAlong_of_restricts hV.1 (restricts_subι_of_univ (σ ≫ N.hom) (P := Q₁ ∪ Q₂) hQ)
  have e : c ≫ subι N.hom (InfinityCat.fullSubcomplex N.left (P₁ ∪ P₂)) =
      subι (σ ≫ N.hom) (InfinityCat.fullSubcomplex K (Q₁ ∪ Q₂)) ≫
        (Over.homMk σ rfl : Over.mk (σ ≫ N.hom) ⟶ Over.mk N.hom) :=
    Over.OverMorphism.ext (fullMap_ι σ hσ)
  exact hj.of_comp_left (e ▸ hc.comp hd)

end DerivedGeometry

end
