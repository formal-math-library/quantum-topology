/-
The small copy of a surface with an embedded disc and the complement of its centre.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Basic
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SurfaceCharts
import Canon.Bridge.Proofs.FactorizationHomology.Stack.Punctured
import Canon.FactorizationHomology.PunctureLoop
import Canon.Other.Proofs.Manifold.SurfaceOrientationRestrict
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OrientationGerms

/-!
# Moving a surface and its puncture to a small copy

A homeomorphism of surfaces that keeps and reflects positivity identifies their systems of discs.
Along a homeomorphism to a small space an oriented surface is an oriented topological surface
there, a chart is an embedded disc, and the complement of the centre of the chart is that of the
centre of the disc.

## Main definitions

* `FactorizationHomology.Bridge.discsHomeomorph`, `discsSystemMap`: discs carried along a
  homeomorphism.
* `FactorizationHomology.Bridge.copyOrientation`, `chartDisc`: the copy and its disc.
* `FactorizationHomology.Bridge.punctureHomeomorph`: the punctured surface in the copy.

## Main results

* `FactorizationHomology.Bridge.isPositiveAt_punctureHomeomorph_iff`: positivity.
* `FactorizationHomology.Bridge.exists_homeomorph_small`: the copy of a compact surface.
-/

open Set Filter CategoryTheory Topology

noncomputable section

namespace FactorizationHomology.Bridge

universe u uX uY

section Homeomorph

variable {X : Type uX} {Y : Type uY} [TopologicalSpace X] [TopologicalSpace Y]
  {oX : Canon.SurfaceOrientation X} {oY : Canon.SurfaceOrientation Y} (φ : X ≃ₜ Y)
  (hφ : ∀ (k : ℂ → X) (p : ℂ), oX.IsPositiveAt k p ↔ oY.IsPositiveAt (φ ∘ k) p)

include hφ in
theorem isPositiveEmbedding_homeomorph_comp_iff {r : ℕ} (f : C(Fin r × Canon.PlaneDisc, X)) :
    Canon.IsPositiveEmbedding oY ((φ : C(X, Y)).comp f) ↔ Canon.IsPositiveEmbedding oX f := by
  refine and_congr ?_ (forall_congr' fun i => forall₂_congr fun z hz => ?_)
  · exact φ.isOpenEmbedding.of_comp_iff f
  · rw [hφ]
    have e : Canon.discToPlane (fun w => ((φ : C(X, Y)).comp f) (i, w)) =
        φ ∘ Canon.discToPlane fun w => f (i, w) :=
      funext fun w => by
        unfold Function.comp Canon.discToPlane
        split_ifs <;> rfl
    rw [e]

/-- Families of discs carried along a homeomorphism that keeps and reflects positivity. -/
def discsHomeomorph (r : ℕ) : Canon.DiscEmbeddings oX r ≃ₜ Canon.DiscEmbeddings oY r where
  toFun d :=
    ⟨(φ : C(X, Y)).comp d.1, (isPositiveEmbedding_homeomorph_comp_iff φ hφ d.1).2 d.2⟩
  invFun d := ⟨(φ.symm : C(Y, X)).comp d.1,
    (isPositiveEmbedding_homeomorph_comp_iff φ hφ _).1 (by
      convert d.2 using 1
      exact ContinuousMap.ext fun q => φ.apply_symm_apply _)⟩
  left_inv d := Subtype.ext (ContinuousMap.ext fun q => φ.symm_apply_apply _)
  right_inv d := Subtype.ext (ContinuousMap.ext fun q => φ.apply_symm_apply _)
  continuous_toFun :=
    ((ContinuousMap.continuous_postcomp (φ : C(X, Y))).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((ContinuousMap.continuous_postcomp (φ.symm : C(Y, X))).comp
      continuous_subtype_val).subtype_mk _

/-- The families of discs carried along, as a map of systems. -/
def discsSystemMap : DiscSystem.Map (DiscSystem.disc oX) (DiscSystem.disc oY) where
  toMap r := (discsHomeomorph φ hφ r : C(_, _))
  toMap_pre _ _ := rfl

/-- The families of discs carried back, as a map of systems. -/
def discsSystemMapSymm : DiscSystem.Map (DiscSystem.disc oY) (DiscSystem.disc oX) where
  toMap r := ((discsHomeomorph φ hφ r).symm : C(_, _))
  toMap_pre _ _ := rfl

instance isEquivalence_discsSystemMap (r : ℕ) :
    (FundamentalGroupoid.map ((discsSystemMap φ hφ).toMap r)).IsEquivalence :=
  (FundamentalGroupoidFunctor.equivOfHomotopyEquiv
    (discsHomeomorph φ hφ r).toHomotopyEquiv).isEquivalence_functor

instance isEquivalence_discsSystemMapSymm (r : ℕ) :
    (FundamentalGroupoid.map ((discsSystemMapSymm φ hφ).toMap r)).IsEquivalence :=
  (FundamentalGroupoidFunctor.equivOfHomotopyEquiv
    (discsHomeomorph φ hφ r).symm.toHomotopyEquiv).isEquivalence_functor

end Homeomorph

theorem spreadDisc_centre : spreadDisc Canon.planeDiscCentre = 0 := by
  refine (Homeomorph.symm_apply_eq _).2 (Subtype.ext ?_)
  simp [Canon.planeDiscCentre]

section Copy

variable (M : Surface.{u} false) [BoundarylessManifold M.corners M] {M₀ : Type}
  [TopologicalSpace M₀] (h : M ≃ₜ M₀)

/-- The orientation of a copy of an oriented surface. -/
def copyOrientation : Canon.SurfaceOrientation M₀ :=
  (surfaceOrientation M).comap h.symm

theorem isPositiveAt_copy_iff (k : ℂ → M) (p : ℂ) :
    (surfaceOrientation M).IsPositiveAt k p ↔ (copyOrientation M h).IsPositiveAt (h ∘ k) p := by
  rw [copyOrientation, Canon.SurfaceOrientation.isPositiveAt_comap_iff,
    ← Function.comp_assoc, h.symm_comp_self, Function.id_comp]

include h in
theorem manifoldInterior_copy : Canon.manifoldInterior 2 M₀ = univ := by
  rw [← Canon.image_manifoldInterior h, manifoldInterior_eq_univ, image_univ,
    h.surjective.range_eq]

variable {M}

/-- The embedded disc of a chart, in the copy. -/
def chartDisc (e : Surface.plane.{u} false ⟶ M) : Canon.DiscEmbeddings (copyOrientation M h) 1 :=
  discsHomeomorph h (isPositiveAt_copy_iff M h) 1 (embeddedDiscs M 1 (singlePlane e))

theorem chartDisc_apply (e : Surface.plane.{u} false ⟶ M) (z : Canon.PlaneDisc) :
    (chartDisc h e).1 (0, z) = h (embeddedPlane e (spreadDisc z)) :=
  rfl

theorem centrePoint_chartDisc (e : Surface.plane.{u} false ⟶ M) :
    (chartDisc h e).centrePoint = h (Surface.Hom.toContinuousMap e (ModelDisk.ofPlane 0)) :=
  (chartDisc_apply h e _).trans (congrArg h (by rw [spreadDisc_centre, embeddedPlane, map_zero]))

section Puncture

variable {M' : Surface.{u} false} {e : Surface.plane.{u} false ⟶ M} {j : M' ⟶ M}
  (hj : range (Surface.Hom.toContinuousMap j) =
    {Surface.Hom.toContinuousMap e (ModelDisk.ofPlane 0)}ᶜ)

include hj in
theorem range_copy_puncture :
    range (h ∘ Surface.Hom.toContinuousMap j) = {(chartDisc h e).centrePoint}ᶜ := by
  rw [range_comp, hj, centrePoint_chartDisc, image_compl_eq h.bijective, image_singleton]

/-- The punctured surface as the complement of the centre of the disc in the copy. -/
def punctureHomeomorph : M' ≃ₜ ({(chartDisc h e).centrePoint}ᶜ : Set M₀) :=
  (h.isOpenEmbedding.comp (Surface.Hom.isOpenEmbedding j)).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_copy_puncture h hj))

theorem isPositiveAt_punctureHomeomorph_iff [T2Space M₀] [BoundarylessManifold M'.corners M']
    (k : ℂ → M') (p : ℂ) : (surfaceOrientation M').IsPositiveAt k p ↔
      ((copyOrientation M h).restrict (U := {(chartDisc h e).centrePoint}ᶜ)
        isClosed_singleton.isOpen_compl).IsPositiveAt (punctureHomeomorph h hj ∘ k) p :=
  ((isPositiveAt_hom_comp_iff j).trans (isPositiveAt_copy_iff M h _ p)).trans
    ⟨fun hk => Canon.SurfaceOrientation.isPositiveAt_restrict hk,
      fun hk => Canon.SurfaceOrientation.isPositiveAt_coe hk⟩

end Puncture

end Copy

/-- The hypothesis of a plane beside a puncture on the inclusion of the complement. -/
theorem range_eq_of_isPlaneBesidePuncture {S S' : Surface.{u} false}
    {e : Surface.plane.{u} false ⟶ S} {j : S' ⟶ S} {c : Surface.plane.{u} false ⟶ S'}
    (hc : Surface.IsPlaneBesidePuncture e j c) :
    range (Surface.Hom.toContinuousMap j) =
      {Surface.Hom.toContinuousMap e (ModelDisk.ofPlane 0)}ᶜ :=
  hc.1

/-- A compact connected surface without boundary has a small copy, which is a closed connected
topological surface. -/
theorem exists_homeomorph_small (M : Surface.{u} false) [CompactSpace M] [ConnectedSpace M]
    [BoundarylessManifold M.corners M] :
    ∃ (M₀ : Type) (_ : TopologicalSpace M₀) (_ : M ≃ₜ M₀),
      T2Space M₀ ∧ CompactSpace M₀ ∧ ConnectedSpace M₀ ∧
        Canon.manifoldInterior 2 M₀ = univ := by
  have := Stack.small_of_compactSpace M
  let h := Shrink.homeomorph.{0} M
  exact ⟨Shrink.{0} M, inferInstance, h, h.t2Space, h.compactSpace,
    h.surjective.connectedSpace h.continuous, manifoldInterior_copy M h⟩

end FactorizationHomology.Bridge

end
