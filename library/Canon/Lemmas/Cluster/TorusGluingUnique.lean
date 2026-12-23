import Canon.Lemmas.Cluster.TorusGluingExists

/-!
# Uniqueness of the scheme glued from copies of the torus along positive birational maps

Two schemes glued from copies of the torus `(G_m)^I` along the birational maps of the same
family of positive birational automorphisms of the torus are isomorphic, by exactly one
isomorphism that carries the charts of the first to the charts of the second.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Cluster

namespace CoordinateSeed

variable {I : Type} [Fintype I] [DecidableEq I] {V : Type}

variable {root : V} {P : V → PositiveBirationalIso (positiveTorus I) (positiveTorus I)}
  {c : V → I → (torus I).functionField} {X : Scheme.{0}} {ι : V → (torus I ⟶ X)}

/-- In a scheme glued from copies of the torus along the birational maps of a family `P`, a
rational function on the copy of `v` pulled back along `P v` is the same rational function on
the copy of the root. -/
theorem pullback_functionFieldPullback_eq [IsIntegral X] [∀ v, IsOpenImmersion (ι v)]
    (hc : ∀ v i, latticeTorus.functionFieldEquiv (I → ℤ) (c v i) =
      (P v).pullback (rationalCoordinate i))
    (hcoord : ∀ v i, ∃ F : X.functionField,
      (ι v).functionFieldPullback.hom F = torus.coordinate i ∧
        (ι root).functionFieldPullback.hom F = c v i)
    (v : V) (F : X.functionField) :
    (P v).pullback (latticeTorus.functionFieldEquiv (I → ℤ)
      ((ι v).functionFieldPullback.hom F)) =
      latticeTorus.functionFieldEquiv (I → ℤ) ((ι root).functionFieldPullback.hom F) := by
  let E : X.functionField ≃+* (torus I).functionField :=
    RingEquiv.ofBijective (ι v).functionFieldPullback.hom
      ⟨(ι v).functionFieldPullback.hom.injective,
        GluedComparison.functionFieldPullback_surjective (ι v)⟩
  let f : (torus I).functionField →+* (torusScheme ℚ (I → ℤ)).functionField :=
    (P v).pullback.toRingHom.comp (latticeTorus.functionFieldEquiv (I → ℤ)).toRingHom
  let g : (torus I).functionField →+* (torusScheme ℚ (I → ℤ)).functionField :=
    (latticeTorus.functionFieldEquiv (I → ℤ)).toRingHom.comp
      ((ι root).functionFieldPullback.hom.comp E.symm.toRingHom)
  have hfg : f = g := torus.ringHom_ext fun i => by
    obtain ⟨Fi, h1, h2⟩ := hcoord v i
    have hE : E.symm (torus.coordinate i) = Fi := by
      rw [RingEquiv.symm_apply_eq]
      exact h1.symm
    show (P v).pullback (latticeTorus.functionFieldEquiv (I → ℤ) (torus.coordinate i)) =
      latticeTorus.functionFieldEquiv (I → ℤ)
        ((ι root).functionFieldPullback.hom (E.symm (torus.coordinate i)))
    rw [hE, h2, hc, functionFieldEquiv_coordinate]
  have h := RingHom.congr_fun hfg (E F)
  have hE : E.symm (E F) = F := E.symm_apply_apply F
  show f (E F) = _
  rw [h]
  show latticeTorus.functionFieldEquiv (I → ℤ)
    ((ι root).functionFieldPullback.hom (E.symm (E F))) = _
  rw [hE]

/-- A scheme glued from copies of the torus along the birational maps of a family `P` is a
gluing of the positive space of the family. -/
def gluedSchemeOfFamily (root : V)
    (P : V → PositiveBirationalIso (positiveTorus I) (positiveTorus I)) (X : Scheme.{0})
    (ι : V → (torus I ⟶ X)) [IsIntegral X] [hι : ∀ v, IsOpenImmersion (ι v)]
    (hcover : ⨆ v, (ι v).opensRange = ⊤)
    (hrel : ∀ (v : V) (F : X.functionField),
      (P v).pullback (latticeTorus.functionFieldEquiv (I → ℤ)
        ((ι v).functionFieldPullback.hom F)) =
        latticeTorus.functionFieldEquiv (I → ℤ) ((ι root).functionFieldPullback.hom F))
    (hmax : ∀ (v w : V) (U : (torus I).Opens) [Nonempty U] (φ : U.toScheme ⟶ torus I)
      [IsOpenImmersion φ],
      (∀ F : X.functionField,
        φ.functionFieldPullback.hom ((ι w).functionFieldPullback.hom F) =
          U.ι.functionFieldPullback.hom ((ι v).functionFieldPullback.hom F)) →
      U.ι ≫ ι v = φ ≫ ι w) :
    (familySpace root P).GluedScheme (familySpace.base root P) where
  toScheme := X
  chart := fun c => ι c.1.as
  isOpenImmersion := fun c => hι c.1.as
  iSup_opensRange := by
    refine le_antisymm le_top ?_
    rw [← hcover]
    exact iSup_le fun v => le_iSup (fun c : Σ α : (familySpace root P).G,
      α ⟶ familySpace.base root P => (ι c.1.as).opensRange) (familySpace.index root P v)
  pullback_chart := fun c d F => by
    show latticeTorus.functionFieldEquiv (I → ℤ) ((ι d.1.as).functionFieldPullback.hom F) =
      (P d.1.as).pullback.symm ((P c.1.as).pullback
        (latticeTorus.functionFieldEquiv (I → ℤ) ((ι c.1.as).functionFieldPullback.hom F)))
    rw [hrel c.1.as F, ← hrel d.1.as F, RingEquiv.symm_apply_apply]
  maximal := fun c d U hU φ hφ h => by
    refine @hmax d.1.as c.1.as U hU φ hφ fun F => ?_
    refine (h ((ι c.1.as).functionFieldPullback.hom F)).trans (congrArg _ ?_)
    refine ((latticeTorus.functionFieldEquiv (I → ℤ)).symm_apply_eq).2 ?_
    show (P d.1.as).pullback.symm ((P c.1.as).pullback
        (latticeTorus.functionFieldEquiv (I → ℤ) ((ι c.1.as).functionFieldPullback.hom F))) =
      latticeTorus.functionFieldEquiv (I → ℤ) ((ι d.1.as).functionFieldPullback.hom F)
    rw [hrel c.1.as F, ← hrel d.1.as F, RingEquiv.symm_apply_apply]

/-- Two schemes glued from copies of the torus along the birational maps of the same family of
positive birational automorphisms of the torus are isomorphic by exactly one isomorphism that
carries the charts of the first to the charts of the second. -/
theorem IsTorusGluing.exists_iso_of_family
    (hc : ∀ v i, latticeTorus.functionFieldEquiv (I → ℤ) (c v i) =
      (P v).pullback (rationalCoordinate i))
    {X' : Scheme.{0}} {ι' : V → (torus I ⟶ X')} (h : IsTorusGluing root c X ι)
    (h' : IsTorusGluing root c X' ι') :
    ∃ e : X ≅ X', (∀ v, ι v ≫ e.hom = ι' v) ∧
      ∀ f : X ⟶ X', (∀ v, ι v ≫ f = ι' v) → f = e.hom := by
  obtain ⟨_, _, hcover, hcoord, hmax⟩ := h
  obtain ⟨_, _, hcover', hcoord', hmax'⟩ := h'
  let G := gluedSchemeOfFamily root P X ι hcover
    (pullback_functionFieldPullback_eq hc hcoord) hmax
  let G' := gluedSchemeOfFamily root P X' ι' hcover'
    (pullback_functionFieldPullback_eq hc hcoord') hmax'
  refine ⟨G.iso G', fun v => G.chart_iso_hom G' (familySpace.index root P v), fun f hf => ?_⟩
  exact G.eq_iso_hom G' f fun c => hf c.1.as

end CoordinateSeed

end Cluster
