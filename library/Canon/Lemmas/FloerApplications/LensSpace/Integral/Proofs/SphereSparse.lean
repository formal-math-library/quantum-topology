/-
The integral knot Floer groups of a knot with a surgery of slope one that is a lens space.
-/
import Canon.Grid.Homology.Witnesses.UnknotTwo
import Canon.KnotFloer.Proofs.Fibred.SheetGenus
import Canon.Lemmas.FloerApplications.LensSpace.LSpaceKnot.Proofs.Bounds
import Canon.Lemmas.FloerApplications.LensSpace.UnknotSurgery
import Canon.Lemmas.FloerAnalysis.SURG.LSpaceEndgame
import Canon.Lemmas.Grid.TileSurface.Exists
import Canon.Lemmas.KnotFloer.HatInvariance
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Manifold3.TunnelModels
import Canon.Surgery.UnknotCharacterisation.Proofs.Endgame
import Canon.Surgery.UnknotCharacterisation.Proofs.Gamma
import Canon.Surgery.UnknotCharacterisation.Proofs.LensLSpace

/-!
# Slope one

A knot with a surgery of slope one that is the oriented `L(1, q)`, the sphere, is the unknot, so by
invariance its hat grid groups are those of the two by two diagram: none has torsion.  This is
the case `p = 1` of the count for lens space surgeries, whose frame needs `2 ≤ p`.

## Main results

* `FarFloer.LensSpace.isAddTorsionFree_gridHomology_of_genus_eq_zero`: genus zero.
* `FarFloer.LensSpace.isotopicB_unknot_of_surgery_one`: the knot is the unknot;
* `FarFloer.LensSpace.isAddTorsionFree_gridHomology_of_surgery_one`: slope one.
-/

open Metric
open scoped Manifold ContDiff
open Grid Grid.Diagram

noncomputable section

namespace FarFloer.LensSpace

open Knot
open Knot.SphereTunnel (S3)

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

/-- The integral hat grid groups of a knot of genus zero have no torsion. -/
theorem isAddTorsionFree_gridHomology_of_genus_eq_zero {K : Link (𝓡 3) S3 1}
    (h0 : Knot.genus K = 0) {m : ℕ} {G : Diagram m} (hG : G.Presents K) (S : SignAssignment m)
    (i : Fin m) (s d : ℤ) :
    IsAddTorsionFree (G.gridHomology ℤ S.sign {i} d fun _ => (s : ℚ)) := by
  classical
  have hU := Knot.presents_unknotTwo_of_genus_eq_zero K h0 hG
  have : Subsingleton G.Component := Fintype.card_le_one_iff_subsingleton.1 hG.card_eq.le
  have : Subsingleton unknotTwo.Component := Fintype.card_le_one_iff_subsingleton.1 hU.card_eq.le
  obtain ⟨T⟩ := nonempty_signAssignment 2
  obtain ⟨e'⟩ := nonempty_hatHomology_addEquiv_gridHomology_singleton
    (fun j k => Subsingleton.elim (G.comp j) (G.comp k)) S i d s
  obtain ⟨e⟩ := nonempty_hatHomology_addEquiv_gridHomology_singleton
    (fun j k => Subsingleton.elim (unknotTwo.comp j) (unknotTwo.comp k)) T 0 d s
  obtain ⟨f⟩ := KnotFloer.nonempty_hatHomology_addEquiv_of_presents K G unknotTwo hG hU S T
    ⟨fun _ => i, fun c => Subsingleton.elim _ _⟩ ⟨fun _ => 0, fun c => Subsingleton.elim _ _⟩
    (d : ℚ) s
  have g := (e'.symm.trans f).trans e
  suffices IsAddTorsionFree (unknotTwo.gridHomology ℤ T.sign {0} d fun _ => (s : ℚ)) from
    Function.Injective.isAddTorsionFree g.toAddMonoidHom g.injective
  rw [gridHomology_eq _ ℤ T.sign _ (T.isSignFunction ℤ)]
  rcases eq_or_ne (d, fun _ : unknotTwo.Component => (s : ℚ)) (0, fun _ => 0) with hds | hds
  · obtain ⟨rfl, hs⟩ := Prod.ext_iff.1 hds
    obtain ⟨u⟩ := unknotTwo_blockedHomology_hat ℤ T.sign
    simp only at hs ⊢
    rw [hs]
    exact Function.Injective.isAddTorsionFree u.toAddMonoidHom u.injective
  · have := unknotTwo_blockedHomology_hat_subsingleton ℤ T.sign d _ hds
    exact ⟨fun n _ x y _ => Subsingleton.elim x y⟩

/-- A knot with a surgery of slope one that is the oriented sphere `L(1, q)` is the unknot.

Route: the sphere is also the surgery of slope one on the unknot, so Walker's formula gives
`Γ = 0`; the surgery is an L-space, so a staircase gives the Alexander polynomial `1` and rank
at most one in each grading, and the detection of the genus gives genus zero. -/
theorem isotopicB_unknot_of_surgery_one {K : Link (𝓡 3) S3 1} {T : Tube K} (hT : T.IsZeroFramed)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![1] ![1] oM)
    {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
    [IsManifold (𝓡 3) ∞ L] {oL : Manifold.Orientation (𝓡 3) L} {q : ℤ}
    (hL : Manifold3.IsOrientedLensSpace 1 q oL) {h : M ≃ₜ L}
    (hh : oM.HomeomorphPreserves oL h) : K.IsotopicB unknot.toSphere := by
  obtain ⟨U, hU, hN⟩ : ∃ U : Tube unknot.toSphere, U.IsZeroFramed ∧
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![1] ![1] oL :=
    SphereTube.greatCircle_eq_unknot_toSphere ▸
      ⟨SphereTube.tube 0, (SphereTube.tube_isZeroFramed_iff 0).2 rfl,
        by simpa using isOrientedDehnSurgery_tube_zero
            (isOrientedLensSpace_of_modEq hL (q' := -1) Int.modEq_one)⟩
  obtain ⟨Δ, hΔ, -⟩ := Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement K
  have hgamma := gamma_eq_zero_of_surgery_homeomorphPreserves_unknot hT hU one_ne_zero one_ne_zero
    hM hN hh hΔ.1
  -- the surgery is an L-space
  obtain ⟨hn, π, hπ, -⟩ := hL
  obtain ⟨e, -⟩ := hπ.exists_homeomorph_lensSpace
  have := hπ.compactSpace
  have := hπ.connectedSpace
  have := hM.1
  have := h.symm.compactSpace
  have : ConnectedSpace M := h.symm.surjective.connectedSpace h.symm.continuous
  have hc : (![1] : Fin 1 → ℤ) = fun _ => ((1 : ℕ) : ℤ) := funext fun i => by fin_cases i; rfl
  rw [hc] at hM
  obtain ⟨_, _, C, hC, -⟩ := exists_staircase_of_isLSpace hT le_rfl hM
    (isLSpace_lensSpace_of_homeomorph one_pos (hπ.isCoprime hn) (e.trans h.symm))
  obtain ⟨hmem, halt, htop⟩ := hC.alexander_shape hΔ
  exact isotopicB_unknot_of_lSpace_of_gamma_eq_zero K hC.finrank_gridHomology_le_one hΔ hmem halt
    htop hgamma (FibredDetection.nontrivial_gridHomology_genus K)

/-- The integral hat grid groups of a knot whose surgery of slope one is an oriented lens space
`L(1, q)` have no torsion.

Route: the surgery is the sphere, so the knot is the unknot. -/
theorem isAddTorsionFree_gridHomology_of_surgery_one {K : Link (𝓡 3) S3 1} {T : Tube K}
    (hT : T.IsZeroFramed)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![1] ![1] oM)
    {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
    [IsManifold (𝓡 3) ∞ L] {oL : Manifold.Orientation (𝓡 3) L} {q : ℤ}
    (hL : Manifold3.IsOrientedLensSpace 1 q oL) {h : M ≃ₜ L}
    (hh : oM.HomeomorphPreserves oL h) {m : ℕ} {G : Diagram m} (hG : G.Presents K)
    (S : SignAssignment m) (i : Fin m) (s d : ℤ) :
    IsAddTorsionFree (G.gridHomology ℤ S.sign {i} d fun _ => (s : ℚ)) :=
  isAddTorsionFree_gridHomology_of_genus_eq_zero ((genus_eq_of_isotopic_sphere
    (isotopicB_unknot_of_surgery_one hT hM hL hh)).trans OpenBook.genus_unknot_toSphere) hG S i s d

end FarFloer.LensSpace
