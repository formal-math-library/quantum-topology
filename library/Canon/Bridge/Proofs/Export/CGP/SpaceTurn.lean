import Canon.Bridge.Proofs.Export.CGP.SpaceBundle
import Canon.Export.CGP.TwistWall
import Canon.Lemmas.Skein.OrientedBall

/-!
# Straight bundles in the lanes of the second axis

A quarter turn about the vertical axis keeps the twist wall and carries the straight image of a
ribbon graph, with its lanes on the first axis and its normals along the negative second one, to a
straight bundle with lanes on the second axis and normals along the first.

## Main results

* `Export.exists_bundle_image`
-/

universe v u

open CategoryTheory MonoidalCategory Set Function Filter RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace Export

open Canon (IsIsotopicToIdIn bundleCylinder)
open Skein (quarterTurn quarterTurn_apply quarterTurn_symm_apply)

/-- Euclidean space of dimension three. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)
/-- The standard orientation of space. -/
private abbrev o₃ : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  Manifold.Orientation.euclidean 3

/-- The turn and its inverse keep the orientation of space. -/
theorem preserves_quarterTurn :
    Manifold.Orientation.Preserves o₃ o₃ quarterTurn.toDiffeomorph ∧
      Manifold.Orientation.Preserves o₃ o₃ quarterTurn.symm.toDiffeomorph := by
  have key : ∀ e : Space ≃L[ℝ] Space, 0 < (e : Space →L[ℝ] Space).det →
      Manifold.Orientation.Preserves o₃ o₃ e.toDiffeomorph := fun e he x => by
    rw [Manifold.Orientation.preservesAt_iff_other]
    have ho : ∀ y, (o₃).toFun y = Canon.euclideanOrientation 3 := fun y =>
      congrArg (fun O : Canon.ManifoldOrientation (𝓡 3) Space => O.orient y)
        (Manifold.Orientation.toOther_euclidean 3)
    rw [ho, ho]
    have hd : Canon.differential (𝓡 3) (𝓡 3) (⇑e.toDiffeomorph) x = (e : Space →L[ℝ] Space) :=
      mfderiv_eq_fderiv.trans e.fderiv
    rw [hd]
    exact (Canon.preservesOrientation_self_iff_det_pos _ _).2 he
  constructor <;> refine key _ ?_ <;>
    · show 0 < LinearMap.det _
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
        Matrix.det_fin_three]
      simp [LinearMap.toMatrix_apply, quarterTurn_apply, quarterTurn_symm_apply]

/-- The turn keeps the twist wall. -/
theorem quarterTurn_mem_twistWall (p : Space) :
    quarterTurn p ∈ twistWall ↔ p ∈ twistWall := by
  simp [twistWall, quarterTurn_apply, add_comm]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The bundle.** A ribbon graph off the twist wall is moved off the wall to a straight bundle in
the lanes of the second axis, framed by the first. -/
theorem exists_bundle_image {R : InManifold C o₃} (hR : Disjoint R.support twistWall) :
    ∃ (h : Space → Space) (s : List (C × Bool)) (T : InManifold C o₃),
      IsIsotopicToIdIn (𝓡 3) twistWallᶜ h ∧ InManifold.IsImage h R T ∧
        Disjoint T.support twistWall ∧
        IsStraightBundle T s {p | p.1 ^ 2 + p.2 ^ 2 ≤ 2 ^ 2} 1 (-2) 2 := by
  obtain ⟨hq, hq'⟩ := preserves_quarterTurn
  let R₀ := R.mapDiffeomorph quarterTurn.symm.toDiffeomorph hq'
  have hR₀ : Disjoint R₀.support Canon.twistWall := by
    rw [InManifold.mapDiffeomorph_support, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hw
    refine disjoint_left.1 hR hx ?_
    have h1 := (quarterTurn_mem_twistWall (quarterTurn.symm x)).2 hw
    rwa [quarterTurn.apply_symm_apply] at h1
  obtain ⟨h₀, s, hh₀, hs⟩ := exists_straight_image hR₀
  obtain ⟨T₀, hT₀, -⟩ := SpaceImages.exists_isImage hh₀ R₀
  obtain ⟨hc, hst, hex⟩ := hs T₀ hT₀
  let T := T₀.mapDiffeomorph quarterTurn.toDiffeomorph hq
  have hh : IsIsotopicToIdIn (𝓡 3) twistWallᶜ
      (quarterTurn ∘ h₀ ∘ quarterTurn.symm) := by
    obtain ⟨Φ, hΦ, hΦ', h0, h1, K, hK, hKw, hfix⟩ := hh₀
    refine ⟨fun t => (quarterTurn.symm.toDiffeomorph.trans (Φ t)).trans quarterTurn.toDiffeomorph,
      quarterTurn.toDiffeomorph.contMDiff.comp (hΦ.comp
        (contMDiff_fst.prodMk (quarterTurn.symm.toDiffeomorph.contMDiff.comp contMDiff_snd))),
      quarterTurn.toDiffeomorph.contMDiff.comp (hΦ'.comp
        (contMDiff_fst.prodMk (quarterTurn.symm.toDiffeomorph.contMDiff.comp contMDiff_snd))),
      fun x => ?_, ?_, quarterTurn '' K, hK.image quarterTurn.continuous, ?_, fun t x hx => ?_⟩
    · show quarterTurn (Φ 0 (quarterTurn.symm x)) = x
      rw [h0, quarterTurn.apply_symm_apply]
    · subst h1
      rfl
    · rintro _ ⟨x, hx, rfl⟩ hw
      exact hKw hx ((quarterTurn_mem_twistWall x).1 hw)
    · show quarterTurn (Φ t (quarterTurn.symm x)) = x
      rw [hfix t _ fun hmem => hx ⟨_, hmem, quarterTurn.apply_symm_apply x⟩,
        quarterTurn.apply_symm_apply]
  have hsm : ∀ (e : Space ≃L[ℝ] Space) x, MDifferentiableAt (𝓡 3) (𝓡 3) (⇑e) x := fun e x =>
    e.toDiffeomorph.mdifferentiable (by simp) x
  have hd : ∀ x v : Space, (mfderiv (𝓡 3) (𝓡 3) quarterTurn x v : Space) = quarterTurn v :=
    fun x v => (mfderiv_space_apply _ x v).trans (by rw [quarterTurn.fderiv]; rfl)
  have hT : InManifold.IsImage (quarterTurn ∘ h₀ ∘ quarterTurn.symm) R T :=
    SpaceImages.isImage_comp (f := h₀ ∘ quarterTurn.symm)
      (SpaceImages.isImage_comp (T := R) (T' := R₀) ⟨rfl, rfl⟩ hT₀ (fun x _ => hsm _ x)
        fun x _ => hh₀.contMDiff.mdifferentiable (by simp) _)
      ⟨rfl, rfl⟩
      (fun x _ => (hh₀.contMDiff.mdifferentiable (by simp) _).comp x (hsm _ x))
      fun x _ => hsm _ _
  obtain ⟨T', hT', hTs⟩ := SpaceImages.exists_isImage hh R
  obtain rfl := SpaceImages.isImage_unique hT hT'
  have hvert : ∀ a : ℝ, quarterTurn (a • EuclideanSpace.single 2 1 : Space) =
      (a • EuclideanSpace.single 2 1 : Space) := fun a => by
    ext i
    fin_cases i <;> simp [quarterTurn_apply]
  have hnormal : ∀ w : Space, w 0 = 0 → quarterTurn w =
      ((-w 1) • EuclideanSpace.single 0 1 + w 2 • EuclideanSpace.single 2 1 : Space) :=
    fun w hw => by
      ext i
      fin_cases i <;> simp [quarterTurn_apply, hw]
  refine ⟨_, s, T, hh, hT, ?_, ?_, fun j t ht => ?_, ?_⟩
  · rw [hTs, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hw
    exact hh.mapsTo (fun hxw => disjoint_left.1 hR hx hxw) hw
  · rintro _ ⟨z, hz, rfl⟩ hD hI
    have hzC : z.1 ∈ bundleCylinder 2 := by
      have e : quarterTurn z.1 = !₂[-z.1 1, z.1 0, z.1 2] := quarterTurn_apply _
      refine ⟨?_, ?_⟩
      · simpa [e, add_comm] using hD
      · simpa [e, abs_le] using hI
    obtain ⟨j, h0, h1, hcol, ⟨v, hv, hτ⟩, hn0, hn1⟩ := hst z hz hzC
    refine ⟨j, ?_, ?_, hcol, ⟨v, hv, ?_⟩, -(WithLp.ofLp (z.2.2.1 : Space) 1),
      neg_pos.2 hn1, WithLp.ofLp (z.2.2.1 : Space) 2, ?_⟩
    · show quarterTurn z.1 0 = 0
      simp [quarterTurn_apply, h1]
    · show quarterTurn z.1 1 = bundleLane 1 s.length j
      simp [quarterTurn_apply, h0, bundleLane, Canon.Skein.lanePlace]
    · refine (hd z.1 z.2.1).trans ?_
      refine ((congrArg (fun w : Space => quarterTurn w) hτ).trans (hvert _)).trans ?_
      cases (s.get j).2 <;> simp [outward]
    · exact (hd z.1 z.2.2.1).trans (hnormal _ hn0)
  · obtain ⟨z, hz, hz1, -⟩ := hex j t ht
    refine ⟨_, mem_image_of_mem _ hz, ?_⟩
    show quarterTurn z.1 = _
    rw [hz1]
    ext i
    fin_cases i <;> simp [quarterTurn_apply, bundleLane, Canon.Skein.lanePlace]
  · rintro _ ⟨w, hw, rfl⟩ q ⟨hD, hI⟩
    refine hc w hw q ⟨?_, ?_⟩
    · simpa [quarterTurn_apply, add_comm] using hD
    · simpa [quarterTurn_apply, abs_le] using hI

end Export

end
