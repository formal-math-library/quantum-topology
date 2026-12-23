import Canon.Lemmas.DerivedGeometry.AffineMorphism.Calculus
import Canon.Lemmas.DerivedGeometry.AffineStack.Products
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.QuotientFibre
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.QuotientFibre.Model
import Canon.Lemmas.DerivedGeometry.LocallyTrivialPoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.InfinityCat.ColimitSkeleta.LeftFibrationSlices
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial

/-!
# Affineness of a map of derived stacks is local for étale coverings

Assume effective étale descent of affines: a derived stack over an affine one is affine once its
base change along an étale covering of the affine is.  Then a left fibration of derived stacks is
affine if every vertex of its target has an étale covering over whose end it is affine.

## Main results

* `DerivedGeometry.exists_isStronglyInitial_underObjects_of_covering`: descent at one point.
* `DerivedGeometry.isAffineMorphism_of_locally`: affineness is étale local.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The base change of a map of derived stacks to the slice under a point of the target is a
derived stack. -/
theorem isDerivedStack_pullback_slice [Algebra ℚ k]
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    {D : Over (animatedAlgebras k : SSet.{u + 1})} (hD : IsDerivedStack D) {Y : SSet.{u + 1}}
    (φ : Y ⟶ D.left) (hφ : leftFibrations φ) (hY : IsDerivedStack (Over.mk (φ ≫ D.hom)))
    (z : D.left _⦋0⦌) :
    IsDerivedStack (Over.mk (pullback.snd φ (altSlice.forget (SSet.const z : Δ[0] ⟶ D.left)) ≫
      altSlice.forget (SSet.const z : Δ[0] ⟶ D.left) ≫ D.hom)) := by
  have := animatedAlgebras.quasicategory k
  have : InnerFibration D.hom := hD.1.innerFibration
  have : Quasicategory D.left := quasicategory_of_innerFibration D.hom
  let σ := altSlice.forget (SSet.const z : Δ[0] ⟶ D.left)
  -- the slice is the stack of points of an algebra
  have hx : (SSet.const z : Δ[0] ⟶ D.left) ≫ D.hom = SSet.const (D.hom.app _ z) :=
    SSet.const_comp _ _
  let r : Over.mk (σ ≫ D.hom) ⟶ (Prestack.Spec (D.hom.app _ z)).obj :=
    Over.homMk (altSlice.postcomp D.hom hx) (altSlice.postcomp_forget D.hom hx)
  have hL : IsDerivedStack (Over.mk (σ ≫ D.hom)) :=
    isDerivedStack_of_rlp r (altSlice.trivialFibrations_postcomp_vertex hD.1 z hx)
      (Prestack.isDerivedStack_spec hT _)
  exact isDerivedStack_pullback (W := Over.mk (φ ≫ D.hom)) (Over.homMk φ rfl) hφ hY hD σ
    (altSlice.leftFibrations_forget _) hL

/-- **Affineness descends along an étale covering of a point**, given effective étale descent of
affines. -/
theorem exists_isStronglyInitial_underObjects_of_covering [Algebra ℚ k]
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hdesc : ∀ {T L : SSet.{u + 1}} (p : T ⟶ L) (r : L ⟶ animatedAlgebras k),
      leftFibrations p → leftFibrations r → IsDerivedStack (Over.mk (p ≫ r)) →
      ∀ (l₀ b : L _⦋0⦌) (e : SSet.Edge l₀ b), IsStronglyInitial l₀ →
        r.app _ e.edge ∈ etaleCoverings k →
        (∃ u : (pullback (altSlice.forget (SSet.const b : Δ[0] ⟶ L)) p : SSet.{u + 1}) _⦋0⦌,
          IsStronglyInitial u) →
        ∃ t : T _⦋0⦌, IsStronglyInitial t)
    {D : Over (animatedAlgebras k : SSet.{u + 1})} (hD : IsDerivedStack D) {Y : SSet.{u + 1}}
    (φ : Y ⟶ D.left) (hφ : leftFibrations φ) (hY : IsDerivedStack (Over.mk (φ ≫ D.hom)))
    {z z' : D.left _⦋0⦌} (e : SSet.Edge z z') (he : D.hom.app _ e.edge ∈ etaleCoverings k)
    (hc : ∃ c : (underObjects φ z') _⦋0⦌, IsStronglyInitial c) :
    ∃ c : (underObjects φ z) _⦋0⦌, IsStronglyInitial c := by
  have := animatedAlgebras.quasicategory k
  have : InnerFibration D.hom := hD.1.innerFibration
  have : Quasicategory D.left := quasicategory_of_innerFibration D.hom
  let σ := altSlice.forget (SSet.const z : Δ[0] ⟶ D.left)
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  have : InnerFibration σ := hσ.innerFibration
  have : Quasicategory (altSlice (SSet.const z : Δ[0] ⟶ D.left)) :=
    quasicategory_of_innerFibration σ
  obtain ⟨l₀, hl₀, hlz⟩ := exists_slice_vertex z
  obtain ⟨b, d, hb, hd⟩ :=
    SSet.leftFibrations.exists_edge_lift (q := σ) hσ l₀ (e.ofEq hlz.symm rfl)
  have hp : leftFibrations (pullback.snd φ σ) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) _ _ hφ
  have hstack := isDerivedStack_pullback_slice hT hD φ hφ hY z
  obtain ⟨t, ht⟩ := hdesc (pullback.snd φ σ) (σ ≫ D.hom) hp
    (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hσ hD.1) hstack l₀ b d hl₀
    (by rw [NatTrans.comp_app_apply, hd]; exact he) (by
      obtain ⟨s, hs, hsb⟩ := exists_slice_vertex b
      refine (exists_isStronglyInitial_pullback_iff (altSlice.leftFibrations_forget _) hs _).2 ?_
      rw [hsb]
      refine (exists_isStronglyInitial_underObjects_iff_of_isPullback
        (IsPullback.of_hasPullback φ σ) hσ b).2 ?_
      rw [hb]
      exact hc)
  have h := (exists_isStronglyInitial_pullback_iff hσ hl₀ φ).1
    ((exists_isStronglyInitial_iff_of_iso (pullbackSymmetry φ σ)).1 ⟨t, ht⟩)
  rwa [hlz] at h

/-- **Affineness is étale local**, given effective étale descent of affines. -/
theorem isAffineMorphism_of_locally [Algebra ℚ k]
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hdesc : ∀ {T L : SSet.{u + 1}} (p : T ⟶ L) (r : L ⟶ animatedAlgebras k),
      leftFibrations p → leftFibrations r → IsDerivedStack (Over.mk (p ≫ r)) →
      ∀ (l₀ b : L _⦋0⦌) (e : SSet.Edge l₀ b), IsStronglyInitial l₀ →
        r.app _ e.edge ∈ etaleCoverings k →
        (∃ u : (pullback (altSlice.forget (SSet.const b : Δ[0] ⟶ L)) p : SSet.{u + 1}) _⦋0⦌,
          IsStronglyInitial u) →
        ∃ t : T _⦋0⦌, IsStronglyInitial t)
    {D : Over (animatedAlgebras k : SSet.{u + 1})} (hD : IsDerivedStack D) {Y : SSet.{u + 1}}
    (φ : Y ⟶ D.left) (hφ : leftFibrations φ) (hY : IsDerivedStack (Over.mk (φ ≫ D.hom)))
    (hloc : ∀ z : D.left _⦋0⦌, ∃ (z' : D.left _⦋0⦌) (e : SSet.Edge z z'),
      D.hom.app _ e.edge ∈ etaleCoverings k ∧
        ∃ c : (underObjects φ z') _⦋0⦌, IsStronglyInitial c) :
    IsAffineMorphism φ := by
  have := animatedAlgebras.quasicategory k
  have : InnerFibration D.hom := hD.1.innerFibration
  have : Quasicategory D.left := quasicategory_of_innerFibration D.hom
  refine isAffineMorphism_iff_forall_underObjects.2 fun z => ?_
  obtain ⟨z', e, he, hc⟩ := hloc z
  exact exists_isStronglyInitial_underObjects_of_covering hT hdesc hD φ hφ hY e he hc

end DerivedGeometry

end
