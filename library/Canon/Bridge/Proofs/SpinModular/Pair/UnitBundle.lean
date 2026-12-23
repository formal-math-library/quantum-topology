import Canon.Bridge.Proofs.SpinModular.Pair.Motion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.DiscBundleExistence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.DiscBundleFraming
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.TwistedBundle

/-!
# Unit bundles in place of coloured graphs

A coloured graph off the wall of the unit cylinder is isotopic, beside loops on the horizontal
unit circle, to a bundle through the disc with unit framing, compatibly with full twists.

## Main results

* `Canon.RibbonValue.exists_unit_bundle`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.RibbonValue

open Skein Skein.Encircled Skein.RibbonLevel

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Pictures with the same part off the open cube have the same part off the closed one. -/
lemma restrict_closedBox_compl_congr {P Q : SpacePicture (C)
    (CouponColour C)}
    (h : P.restrict modelBoxᶜ = Q.restrict modelBoxᶜ) :
    P.restrict closedBoxᶜ = Q.restrict closedBoxᶜ := by
  have key : ∀ A : SpacePicture (C) (CouponColour C),
      (A.restrict modelBoxᶜ).restrict closedBoxᶜ = A.restrict closedBoxᶜ := fun A =>
    Prod.ext (Set.ext fun x => ⟨fun hx => ⟨hx.1.1, hx.2⟩,
      fun hx => ⟨⟨hx.1, fun hm => hx.2 (RibbonTangle.modelBox_subset_closedBox hm)⟩, hx.2⟩⟩)
      (Set.ext fun x => ⟨fun hx => ⟨hx.1.1, hx.2⟩,
        fun hx => ⟨⟨hx.1,
          hx.2.imp fun _ hp hm => hp (RibbonTangle.modelBox_subset_closedBox hm)⟩, hx.2⟩⟩)
  rw [← key P, h, key Q]

/-- **A bundle in place of a graph.** A graph off the wall is isotopic beside the loops on the
horizontal unit circle to a bundle with unit framing, and what the twist makes of it is isotopic
to what the twist makes of the bundle. -/
theorem exists_unit_bundle {R R' : ClosedGraph C} (hR : Disjoint R.1.image twistWall) (k : ℤ)
    (hc : EmbeddedRibbonGraph.IsCarriedBy (fullTwist k) R.1 R'.1) :
    ∃ (s : List (TangleEnd (C))) (T T' : ClosedGraph C),
      T.1.IsDiscBundle 2 s ∧
      (∀ a, ∀ u ∈ T.1.domain a, T.1.curve a u ∈ bundleCylinder 2 →
        ∃ b : ℝ, |b| = 1 ∧
          ((T.1.band a u).2 : EuclideanSpace ℝ (Fin 3)) = b • EuclideanSpace.single 0 1) ∧
      EmbeddedRibbonGraph.IsCarriedBy (fullTwist k) T.1 T'.1 ∧ R'.IsIsotopic T' ∧
      (∃ (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ h) (hi : Injective h)
        (hm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) h x)),
        IsIsotopicToIdIn (𝓡 3) twistWallᶜ h ∧ (R.1.map hs hi hm).IsDiscBundle 2 s ∧
          EmbeddedRibbonGraph.IsCarriedBy id (R.1.map hs hi hm) T.1) ∧
      ∀ L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)), L.image ⊆ horizontalUnitCircle →
        ∀ (c : Fin L.numComponents → C) (hd : Disjoint L.image R.1.image)
          (hd' : Disjoint L.image T.1.image),
          (withLoops R L c hd).IsIsotopic (withLoops T L c hd') := by
  obtain ⟨h, hs, hi, hm, s, hh, hb⟩ :=
    ClosedEmbeddedRibbonGraph.exists_isDiscBundle R hR (R := 2) one_lt_two
  let R₁ : ClosedGraph C := R.map hs hi hm
  obtain ⟨T, himg, hcar, hT, hu, hunion⟩ :=
    ClosedEmbeddedRibbonGraph.exists_unitFramed R₁ (R := 2) hb
  obtain ⟨T', -, hcT, -⟩ := T.exists_fullTwisted hT.disjoint_twistWall k
  obtain ⟨T₂, -, -, huniq⟩ :=
    ClosedEmbeddedRibbonGraph.exists_fullTwisted R₁ hb.disjoint_twistWall k
  have hWo : IsOpen twistWallᶜ :=
    ((isClosed_eq
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 0 ^ 2 + x 1 ^ 2)
      continuous_const).inter (isClosed_le
        (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) => |x 2|)
        continuous_const)).isOpen_compl
  have hTW : ∀ x ∈ R.1.image, x ∈ twistWallᶜ := fun x hx => disjoint_left.1 hR hx
  have hsm : ∀ x ∈ twistWallᶜ, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fullTwist k) x :=
    fun x hx => (contDiffAt_fullTwist k hx).contMDiffAt
  -- the moved image of the twisted graph
  obtain ⟨H, hH, hHh⟩ := exists_isIsotopicToIdIn_fullTwist k hh
  have hHm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) H x) := fun x => by
    obtain ⟨Φ, hΦ⟩ := hH.exists_diffeomorph
    rw [← hΦ]
    exact (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective
  let R'' : ClosedGraph C := R'.map hH.contMDiff hH.bijective.injective hHm
  have hiso : R'.IsIsotopic R'' := by
    obtain ⟨Θ, hΘ, -, hΘ0, hΘ1, -⟩ := hH
    have h' := ClosedEmbeddedRibbonGraph.isIsotopic_map (g := fun s x => Θ s x) R' hΘ
      (fun s => (Θ s).injective)
      (fun s x => ((Θ s).mfderivToContinuousLinearEquiv (by simp) x).injective) hΘ0
    have key : ∀ (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (hv : ContMDiff (𝓡 3) (𝓡 3) ∞ v) (hvi : Injective v)
        (hvm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) v x)), v = H →
        R'.IsIsotopic (R'.map hv hvi hvm) → R'.IsIsotopic R'' := by
      rintro v hv hvi hvm rfl h'
      exact h'
    exact key _ _ _ _ hΘ1 h'
  have h₁ : EmbeddedRibbonGraph.IsCarriedBy (fullTwist k) R₁.1 R''.1 :=
    ((hc.comp_map hH.contMDiff hH.bijective.injective hHm fun x hx =>
      (hsm x (hTW x hx)).mdifferentiableAt (by simp)).congr fun x hx =>
        eventually_of_mem (hWo.mem_nhds (hTW x hx)) fun y hy => (hHh y hy).symm).map_source hs hi
      hm fun x hx => (hsm _ (hh.mapsTo (hTW x hx))).mdifferentiableAt (by simp)
  have h₂ : EmbeddedRibbonGraph.IsCarriedBy (fullTwist k) R₁.1 T'.1 :=
    hcar.trans_of_contMDiffOn (g := fullTwist k) (fun _ _ => mdifferentiableAt_id) hWo
      (fun x hx => disjoint_left.1 hT.disjoint_twistWall hx)
      (fun x hx => (hsm x hx).contMDiffWithinAt)
      (fun y hy => by
        rw [differential, mfderiv_eq_fderiv]
        exact fderiv_fullTwist_injective k (disjoint_left.1 hT.disjoint_twistWall hy)) hcT
  refine ⟨s, T, T', hT, hu, hcT, Relation.EqvGen.trans _ _ _ hiso (Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (huniq R'' h₁)) (huniq T' h₂)), ⟨h, hs, hi, hm, hh, hb, hcar⟩,
    fun L hL c hd hd' => ?_⟩
  have hLW : Disjoint L.image twistWallᶜ := disjoint_left.2 fun x hx hxW =>
    hxW ⟨(hL hx).1, by rw [(hL hx).2, abs_zero]; exact zero_le_one⟩
  have hd₁ : Disjoint L.image R₁.1.image := himg ▸ hd'
  refine Relation.EqvGen.trans _ _ _
    (isIsotopic_withLoops_map R L hLW hh hs hi hm c hd hd₁) ?_
  exact (hunion (L.toRibbonGraph c) (by rw [FramedLink.image_toRibbonGraph]; exact hd₁.symm)
    (by rw [FramedLink.image_toRibbonGraph]; exact hd'.symm)).2

end Canon.RibbonValue

end
