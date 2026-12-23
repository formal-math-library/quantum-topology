import Canon.Bridge.Proofs.ShadowStateSum.RowSurgery.CutMap
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Glued
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.StarPieces
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.TopologicalGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Closed
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingFramedSurgery

/-!
# Surgery on the picture of a manifold in stars

A closed oriented three-manifold pictured in stars along an arch system, orientation kept, is
joined by surgery on the link to the three-sphere along one sphere for each region. So the result
of surgery is presented by any link of the manifold and one split unknot framed zero for each
region but one.

## Main results

* `Canon.CraneYetter.StarPicture.exists_sphereGluingData`: the manifold and the sphere as pieces;
* `Canon.CraneYetter.StarPicture.exists_presents_surgery`: a link presenting the result.
-/

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A continuous injective map of a connected open set of an oriented manifold into a connected
one preserves one of the two orientations at all points of the set. -/
theorem forall_isTopologicallyOrientationPreservingAt_or_neg {M N : ClosedOrientedManifold 3}
    [ConnectedSpace N.carrier] {U : Set M.carrier} (hU : IsOpen U) (hUc : IsPreconnected U)
    {f : M.carrier → N.carrier} (hf : ContinuousOn f U) (hi : InjOn f U) :
    (∀ x ∈ U, IsTopologicallyOrientationPreservingAt M.orientation N.orientation f x) ∨
      ∀ x ∈ U, IsTopologicallyOrientationPreservingAt (-M.orientation) N.orientation f x := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact .inl fun x hx => absurd hx (notMem_empty x)
  obtain ⟨j, hj, hjU, hjo⟩ := exists_disc_subset M.orientation hU hx
  rw [range_subset_iff] at hjU
  have hc : Continuous (f ∘ j) := hf.comp_continuous hj.continuous hjU
  have hinj : Injective (f ∘ j) := fun a b e => hj.injective (hi (hjU a) (hjU b) e)
  have he : IsOpenEmbedding (f ∘ j) := .of_continuous_injective_isOpenMap hc hinj
    (isOpenMap_of_injective_interior
      (fun _ => (manifoldInterior_eq_univ_of_chartedSpace (n := 3)).superset (mem_univ _))
      (fun _ => (manifoldInterior_eq_univ_of_chartedSpace (n := 3)).superset (mem_univ _)) hc hinj)
  rcases isTopologicallyOrientationPreserving_or_neg N.orientation he with h | h
  · exact .inl fun y hy => .of_isPreconnected hU hUc hf hi (hjU 0) hy
      ((isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ 0)
        hj.continuous.continuousOn hj.injective.injOn hU (hjU 0) hf hi (hjo.at 0)).1 (h.at 0))
  · exact .inr fun y hy => .of_isPreconnected hU hUc hf hi (hjU 0) hy
      ((isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ 0)
        hj.continuous.continuousOn hj.injective.injOn hU (hjU 0) hf hi (hjo.at 0).neg).1 (h.at 0))

/-- An open embedding of space into a connected oriented manifold preserves or reverses either
orientation of space. -/
theorem isTopologicallyOrientationPreserving_or_neg_of_mem {M : ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier] {θ : ManifoldOrientation (𝓡 3) E}
    (hθ : θ = standardOrientation 3 ∨ θ = -standardOrientation 3)
    {p : E → M.carrier} (hp : IsOpenEmbedding p) :
    IsTopologicallyOrientationPreserving θ M.orientation p ∨
      IsTopologicallyOrientationPreserving (-θ) M.orientation p := by
  rcases hθ with rfl | rfl
  · exact isTopologicallyOrientationPreserving_or_neg _ hp
  · simpa [or_comm] using isTopologicallyOrientationPreserving_or_neg M.orientation hp

namespace CraneYetter.StarPicture

variable {L : Link} {κ ι τ : Type} {A : ArchSystem L κ} {M : ClosedOrientedManifold 3}

/-- The chart of the outside of a star reverses orientation where the star preserves it. -/
theorem isTopologicallyOrientationPreserving_neg_outer {Y : Type} [TopologicalSpace Y]
    (P : StarPicture A ι τ Y) (i : ι) {θ : ManifoldOrientation (𝓡 3) E}
    (hθ : θ = standardOrientation 3 ∨ θ = -standardOrientation 3)
    (h : IsTopologicallyOrientationPreserving θ orientedSphereThree.orientation (P.star i)) :
    IsTopologicallyOrientationPreserving (-θ) orientedSphereThree.orientation (P.outer i) := by
  have : ConnectedSpace orientedSphereThree.carrier := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  refine (isTopologicallyOrientationPreserving_or_neg_of_mem (M := orientedSphereThree) hθ
    (P.isOpenEmbedding_outer i)).resolve_left fun ho => ?_
  obtain ⟨v, hv⟩ : ∃ v : E, ‖v‖ = 3 / 2 :=
    ⟨(3 / 2 : ℝ) • EuclideanSpace.single 0 1, by simp [norm_smul]⟩
  refine not_isTopologicallyOrientationPreservingAt_of_collars (N := orientedSphereThree)
    (g := P.outer i) (h := P.star i) one_pos (P.isOpenEmbedding_outer i).continuous.continuousOn
    (P.isOpenEmbedding_star i).continuous.continuousOn
    (P.isOpenEmbedding_outer i).injective.injOn (P.isOpenEmbedding_star i).injective.injOn
    (P.outer_eq_star i) (fun a w ha _ hw _ e => ?_) hθ (v := v) (by linarith) (by linarith)
    (ho.at v) (h.at v)
  have hns : P.star i w ∉ P.star i '' closedBall 0 1 := by
    rintro ⟨u, hu, eu⟩
    rw [(P.isOpenEmbedding_star i).injective eu, mem_closedBall_zero_iff] at hu
    linarith
  obtain ⟨u, hu, eu⟩ : P.star i w ∈ P.outer i '' ball 0 1 := by rw [P.image_outer]; exact hns
  rw [(P.isOpenEmbedding_outer i).injective (eu.trans e.symm), mem_ball_zero_iff] at hu
  linarith

variable (P : StarPicture A ι τ M.carrier) [Finite ι] [Finite τ] [Finite κ]
  [ConnectedSpace M.carrier]

/-- **Surgery joins the pictured manifold to the sphere.** If a picture of a region keeps the
orientation at one point outside its star, and one point of the sphere lies off all stars and
arches, the result of surgery is glued in the oriented sense from the manifold and the sphere
along one pair of discs for each region. -/
theorem exists_sphereGluingData {N : ClosedOrientedManifold 3} {ψ : SphereThree → N.carrier}
    {σ : Fin L.numComponents → ℝ × ℂ → N.carrier}
    (g : L.IsSurgeryGluing N.orientation A.tube ψ σ)
    {i₀ : ι} {y₀ : M.carrier} (hy₀ : y₀ ∈ P.region i₀)
    (hy₀' : P.picture i₀ y₀ ∉ P.star i₀ '' closedBall 0 1)
    (hor : IsTopologicallyOrientationPreservingAt M.orientation orientedSphereThree.orientation
      (P.picture i₀) y₀)
    {q₀ : SphereThree} (hq₀ : ∀ i, q₀ ∉ P.star i '' closedBall 0 1)
    (hq₀' : ∀ t, q₀ ∉ A.archMap t '' archWindow) :
    ∃ D : SphereGluingData (Fin 2) ι, (∀ i, D.piece i true = 0 ∧ D.piece i false = 1) ∧
      AreOrientedHomeomorphic M.orientation (D.part 0).orientation ∧
      AreOrientedHomeomorphic (D.part 1).orientation (ManifoldOrientation.sphere 3) ∧
      D.IsGlued N := by
  classical
  have := g.connectedSpace
  have : ConnectedSpace SphereThree := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  set χ := A.cutMap ψ σ
  have hχ : IsCutMap A χ ψ σ := ArchSystem.isCutMap_cutMap g
  obtain ⟨F, hFc, hFi, hcov, hFeq⟩ := P.exists_gluedMap g hχ
  set extM : Set M.carrier := (⋃ i, P.cap i '' ball 0 1)ᶜ
  set extS : Set SphereThree := (⋃ i, P.star i '' ball 0 1)ᶜ
  set UM : Set M.carrier := (⋃ i, P.cap i '' closedBall 0 1)ᶜ
  set US : Set SphereThree := (⋃ i, P.star i '' closedBall 0 1)ᶜ
  have hdisjM : Pairwise fun i j =>
      Disjoint (P.cap i '' closedBall 0 1) (P.cap j '' closedBall 0 1) := fun i j hij =>
    disjoint_left.2 fun y ⟨v, _, hv⟩ ⟨w, _, hw⟩ => hij
      (P.eq_of_cap_mem (i := i) (v := v) (j := j) (hv.trans hw.symm ▸ P.cap_mem j w))
  have hUMo : IsOpen UM := (isClosed_iUnion_of_finite fun i =>
    ((isCompact_closedBall _ _).image (P.continuous_cap i)).isClosed).isOpen_compl
  have hUSo : IsOpen US := (isClosed_iUnion_of_finite fun i =>
    ((isCompact_closedBall _ _).image (P.isOpenEmbedding_star i).continuous).isClosed).isOpen_compl
  have hUMc : IsPreconnected UM := isPreconnected_compl_balls P.isOpenEmbedding_cap hdisjM
  have hUSc : IsPreconnected US :=
    isPreconnected_compl_balls P.isOpenEmbedding_star P.disjoint_star
  have hUM : UM ⊆ extM := compl_subset_compl.2
    (iUnion_mono fun i => image_mono ball_subset_closedBall)
  have hUS : US ⊆ extS := compl_subset_compl.2
    (iUnion_mono fun i => image_mono ball_subset_closedBall)
  have hχc : ContinuousOn χ extS :=
    hχ.continuousOn.mono fun q hq => P.mem_cutExterior_of_notMem_stars hq
  have hχi : InjOn χ extS := P.injOn_cutMap hχ
  -- the cut keeps the orientation of the sphere
  have hχor : ∀ q ∈ US,
      IsTopologicallyOrientationPreservingAt (ManifoldOrientation.sphere 3) N.orientation χ q := by
    have hq₀U : q₀ ∈ US := fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hq₀ i hi
    have hq₀L : q₀ ∉ L.sphereImage := ArchSystem.notMem_sphereImage g.tubes <|
      ArchSystem.notMem_openTubes_of_mem_cutExterior
        (P.mem_cutExterior_of_notMem_stars (hUS hq₀U))
        fun t ⟨x, hx, e⟩ => hq₀' t ⟨x, ⟨hx.1.le, hx.2.le⟩, e⟩
    have hwin : IsOpen (⋃ t, A.archMap t '' archWindow)ᶜ :=
      (isClosed_iUnion_of_finite fun t => (((isCompact_closedBall (0 : ℂ × ℝ) 2).of_isClosed_subset
        ((isClosed_le continuous_fst.norm continuous_const).inter
          (isClosed_le continuous_snd.abs continuous_const))
        fun x hx => mem_closedBall_zero_iff.2
          (norm_prod_le_iff.2 ⟨hx.1, (Real.norm_eq_abs x.2).trans_le hx.2⟩)).image
        (continuous_toSphereThree.comp
          (A.isOpenEmbedding_arch t).continuous)).isClosed).isOpen_compl
    have hLc : IsClosed L.sphereImage := L.isClosed_sphereImage
    have hψ : IsTopologicallyOrientationPreservingAt (ManifoldOrientation.sphere 3) N.orientation
        ψ q₀ := isTopologicallyOrientationPreservingAt_of_preservesOrientation hLc.isOpen_compl
      hq₀L
      (fun p hp => (g.exterior_localDiffeomorph p hp).contMDiffAt.continuousAt.continuousWithinAt)
      g.exterior_injective ((g.exterior_localDiffeomorph q₀ hq₀L).mdifferentiableAt (by simp))
      (g.preservesOrientationAt_exterior hq₀L hLc)
    have h0 := hψ.congr (g := χ) (eventuallyEq_of_mem
      (hwin.mem_nhds (show q₀ ∈ (⋃ t, A.archMap t '' archWindow)ᶜ by simpa using hq₀'))
      fun q hq => (ArchSystem.cutMap_of_notMem_window A fun t h =>
        hq (mem_iUnion.2 ⟨t, h⟩)).symm)
    exact fun q hq => .of_isPreconnected hUSo hUSc (hχc.mono hUS) (hχi.mono hUS) hq₀U hq h0
  -- collars of the caps and stars
  have hcapM : ∀ i (w : E), 1 ≤ ‖w‖ → P.cap i w ∈ extM := fun i w hw h => by
    obtain ⟨j, u, hu, e⟩ := mem_iUnion.1 h
    obtain rfl : j = i := P.eq_of_cap_mem (e ▸ P.cap_mem i w)
    rw [P.injective_cap j e, mem_ball_zero_iff] at hu
    linarith
  have hcapU : ∀ i (w : E), 1 < ‖w‖ → P.cap i w ∈ UM := fun i w hw h => by
    obtain ⟨j, u, hu, e⟩ := mem_iUnion.1 h
    obtain rfl : j = i := P.eq_of_cap_mem (e ▸ P.cap_mem i w)
    rw [P.injective_cap j e, mem_closedBall_zero_iff] at hu
    linarith
  have hshell : ∀ i, ∃ ε > 0, ∀ w : E, ‖w‖ < 1 + ε →
      (1 ≤ ‖w‖ → P.star i w ∈ extS) ∧ (1 < ‖w‖ → P.star i w ∈ US) := fun i => by
    have ho : IsOpen (P.star i ⁻¹' (⋃ (j) (_ : j ≠ i), P.star j '' closedBall 0 1)ᶜ) :=
      (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ =>
        ((isCompact_closedBall _ _).image (P.isOpenEmbedding_star j).continuous).isClosed)
        |>.isOpen_compl.preimage (P.isOpenEmbedding_star i).continuous
    obtain ⟨ε, hε, hsub⟩ := (isCompact_closedBall (0 : E) 1).exists_thickening_subset_open ho
      fun v hv h => by
        obtain ⟨j, hji, hj⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (P.disjoint_star hji) hj (mem_image_of_mem _ hv)
    rw [thickening_closedBall hε zero_le_one] at hsub
    refine ⟨ε, hε, fun w hw => ?_⟩
    have hoff : ∀ j ≠ i, P.star i w ∉ P.star j '' closedBall 0 1 := fun j hj h =>
      hsub (mem_ball_zero_iff.2 (hw.trans_eq (add_comm 1 ε))) (mem_iUnion₂.2 ⟨j, hj, h⟩)
    refine ⟨fun hw1 h => ?_, fun hw1 h => ?_⟩ <;>
      obtain ⟨j, hj⟩ := mem_iUnion.1 h <;> rcases eq_or_ne j i with rfl | hne
    · obtain ⟨u, hu, e⟩ := hj
      rw [(P.isOpenEmbedding_star j).injective e, mem_ball_zero_iff] at hu
      linarith
    · exact hoff j hne (image_mono ball_subset_closedBall hj)
    · obtain ⟨u, hu, e⟩ := hj
      rw [(P.isOpenEmbedding_star j).injective e, mem_closedBall_zero_iff] at hu
      linarith
    · exact hoff j hne hj
  choose ε hε hstar using hshell
  -- in a collar the two composites have opposite orientations
  have hcol : ∀ i (θ : ManifoldOrientation (𝓡 3) E),
      (θ = standardOrientation 3 ∨ θ = -standardOrientation 3) →
      ∀ v : E, 1 < ‖v‖ → ‖v‖ < 1 + ε i →
      IsTopologicallyOrientationPreservingAt θ N.orientation (F ∘ P.cap i) v →
      IsTopologicallyOrientationPreservingAt θ N.orientation (χ ∘ P.star i) v → False :=
    fun i θ hθ v hv hv' h1 h2 => by
    refine not_isTopologicallyOrientationPreservingAt_of_collars (hε i)
      (hFc.comp (P.continuous_cap i).continuousOn fun w hw => hcapM i w hw.1)
      (hχc.comp (P.isOpenEmbedding_star i).continuous.continuousOn
        fun w hw => (hstar i w hw.2).1 hw.1)
      (fun w hw z hz e => P.injective_cap i (hFi (hcapM i w hw.1) (hcapM i z hz.1) e))
      (fun w hw z hz e => (P.isOpenEmbedding_star i).injective
        (hχi ((hstar i w hw.2).1 hw.1) ((hstar i z hz.2).1 hz.1) e))
      (fun w hw => ?_) (fun w z hw hw' hz hz' e => ?_) hθ hv hv' h1 h2
    · have hw' := mem_sphere_zero_iff_norm.1 hw
      exact (hFeq _ (hcapM i w hw'.ge) _ ((hstar i w (by linarith [hε i])).1 hw'.ge)).2
        ⟨i, w, hw, rfl, rfl⟩
    · obtain ⟨j, u, hu, -, e2⟩ :=
        (hFeq _ (hcapM i w hw) _ ((hstar i z hz').1 hz.le)).1 e
      exact (hstar i z hz').2 hz (mem_iUnion.2 ⟨j, u, sphere_subset_closedBall hu, e2.symm⟩)
  have hv : ∀ i, ∃ v : E, 1 < ‖v‖ ∧ ‖v‖ < 1 + ε i := fun i =>
    ⟨(1 + ε i / 2) • EuclideanSpace.single 0 1,
      by simp [norm_smul, abs_of_pos (by linarith [hε i] : 0 < 1 + ε i / 2), hε i],
      by simp [norm_smul, abs_of_pos (by linarith [hε i] : 0 < 1 + ε i / 2)]; linarith [hε i]⟩
  choose v hv hv' using hv
  have hcompS : ∀ i (θ : ManifoldOrientation (𝓡 3) E),
      IsTopologicallyOrientationPreserving θ (ManifoldOrientation.sphere 3) (P.star i) →
      IsTopologicallyOrientationPreservingAt θ N.orientation (χ ∘ P.star i) (v i) := fun i θ h =>
    (isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ _)
      (P.isOpenEmbedding_star i).continuous.continuousOn
      (P.isOpenEmbedding_star i).injective.injOn hUSo ((hstar i _ (hv' i)).2 (hv i))
      (hχc.mono hUS) (hχi.mono hUS) (h.at _)).2 (hχor _ ((hstar i _ (hv' i)).2 (hv i)))
  -- the glued map keeps the orientation of the manifold
  have hFor : ∀ y ∈ UM,
      IsTopologicallyOrientationPreservingAt M.orientation N.orientation F y := by
    refine (forall_isTopologicallyOrientationPreservingAt_or_neg hUMo hUMc (hFc.mono hUM)
      (hFi.mono hUM)).resolve_right fun hneg => ?_
    obtain ⟨θ, hθ, hx⟩ : ∃ θ : ManifoldOrientation (𝓡 3) E,
        (θ = standardOrientation 3 ∨ θ = -standardOrientation 3) ∧
        IsTopologicallyOrientationPreserving θ (ManifoldOrientation.sphere 3) (P.star i₀) := by
      rcases isTopologicallyOrientationPreserving_or_neg (ManifoldOrientation.sphere 3)
        (P.isOpenEmbedding_star i₀) with h | h
      exacts [⟨_, .inl rfl, h⟩, ⟨_, .inr rfl, h⟩]
    have hout := P.isTopologicallyOrientationPreserving_neg_outer i₀ hθ hx
    obtain ⟨u, -, hu⟩ : P.picture i₀ y₀ ∈ P.outer i₀ '' ball 0 1 := by
      rw [P.image_outer]; exact hy₀'
    have hrange : range (P.cap i₀) ⊆ P.region i₀ := range_subset_iff.2 (P.cap_mem i₀)
    have hpic : IsTopologicallyOrientationPreservingAt M.orientation
        (ManifoldOrientation.sphere 3) (P.picture i₀) (P.cap i₀ (v i₀)) :=
      .of_isPreconnected (P.isOpenEmbedding_cap i₀).isOpen_range
        (isPreconnected_range (P.continuous_cap i₀))
        ((P.continuousOn_picture i₀).mono hrange) ((P.injOn_picture i₀).mono hrange)
        ⟨u, P.cap_eq hy₀ hu.symm⟩ (mem_range_self _) hor
    have hcap : IsTopologicallyOrientationPreserving (-θ) M.orientation (P.cap i₀) := by
      refine (isTopologicallyOrientationPreserving_or_neg_of_mem hθ
        (P.isOpenEmbedding_cap i₀)).resolve_left fun hc => ?_
      have h1 : IsTopologicallyOrientationPreservingAt θ (ManifoldOrientation.sphere 3)
          (P.outer i₀) (v i₀) :=
        ((isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ _)
          (P.continuous_cap i₀).continuousOn (P.injective_cap i₀).injOn
          (P.isOpenEmbedding_cap i₀).isOpen_range (mem_range_self _)
          ((P.continuousOn_picture i₀).mono hrange) ((P.injOn_picture i₀).mono hrange)
          (hc.at _)).2 hpic).congr (Eventually.of_forall fun w => P.picture_cap i₀ w)
      exact h1.not_neg_left (P.isOpenEmbedding_outer i₀).continuous.continuousAt (hout.at _)
    refine hcol i₀ θ hθ _ (hv i₀) (hv' i₀) ?_ (hcompS i₀ θ hx)
    have hc' : IsTopologicallyOrientationPreservingAt θ (-M.orientation) (P.cap i₀) (v i₀) := by
      simpa using (hcap.at (v i₀)).neg
    exact (isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ _)
      (P.continuous_cap i₀).continuousOn (P.injective_cap i₀).injOn hUMo (hcapU _ _ (hv i₀))
      (hFc.mono hUM) (hFi.mono hUM) hc').2 (hneg _ (hcapU _ _ (hv i₀)))
  -- the discs
  have hR : ∀ i, ∃ (R : E ≃ₗᵢ[ℝ] E) (θ : ManifoldOrientation (𝓡 3) E),
      (θ = standardOrientation 3 ∨ θ = -standardOrientation 3) ∧
      IsTopologicallyOrientationPreserving (standardOrientation 3) θ R ∧
      IsTopologicallyOrientationPreserving θ M.orientation (P.cap i) := fun i => by
    rcases isTopologicallyOrientationPreserving_or_neg M.orientation (P.isOpenEmbedding_cap i)
      with h | h
    · exact ⟨LinearIsometryEquiv.refl ℝ E, _, .inl rfl,
        isTopologicallyOrientationPreserving_of_mdifferentiable mdifferentiable_id
          (isOrientationPreserving_id _), h⟩
    · exact ⟨PuncturedSum.reflect 2, _, .inr rfl,
        isTopologicallyOrientationPreserving_of_mdifferentiable
          (fun v => ((PuncturedSum.reflect 2).toContinuousLinearEquiv.toDiffeomorph
            |>.isLocalDiffeomorph v).mdifferentiableAt (by simp))
          (isOrientationPreserving_reflect 2), h⟩
  choose R θ hθ hRo hcap using hR
  have : ConnectedSpace orientedSphereThree.carrier := ‹ConnectedSpace SphereThree›
  have hstarneg : ∀ i, IsTopologicallyOrientationPreserving (θ i)
      (-ManifoldOrientation.sphere 3) (P.star i) := fun i => by
    have h : IsTopologicallyOrientationPreserving (-θ i) (ManifoldOrientation.sphere 3)
        (P.star i) :=
      (isTopologicallyOrientationPreserving_or_neg_of_mem (M := orientedSphereThree) (hθ i)
        (P.isOpenEmbedding_star i)).resolve_left fun hs => hcol i (θ i) (hθ i) _ (hv i) (hv' i)
          ((isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ _)
            (P.continuous_cap i).continuousOn (P.injective_cap i).injOn hUMo
            (hcapU _ _ (hv i)) (hFc.mono hUM) (hFi.mono hUM) ((hcap i).at _)).2
            (hFor _ (hcapU _ _ (hv i))))
          (hcompS i (θ i) hs)
    exact isTopologicallyOrientationPreserving_iff_forall_at.2
      ⟨(P.isOpenEmbedding_star i).continuous, fun w => by simpa using (h.at w).neg⟩
  have hturn : ∀ i {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold (𝓡 3) ∞ X]
      {T : ManifoldOrientation (𝓡 3) X} {d : E → X}, IsOpenEmbedding d →
      IsTopologicallyOrientationPreserving (θ i) T d →
      IsTopologicallyOrientationPreserving (standardOrientation 3) T (d ∘ R i) :=
    fun i {X} _ _ _ {T d} hd h => isTopologicallyOrientationPreserving_iff_forall_at.2
      ⟨hd.continuous.comp (R i).continuous, fun w =>
        (isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ w)
          (R i).continuous.continuousOn (R i).injective.injOn isOpen_univ (mem_univ _)
          hd.continuous.continuousOn hd.injective.injOn ((hRo i).at w)).2 (h.at _)⟩
  let D : SphereGluingData (Fin 2) ι :=
    { part := ![M, orientedSphereThree]
      piece := fun _ b => cond b 0 1
      disc := fun i b => match b with
        | true => P.cap i ∘ R i
        | false => P.star i ∘ R i
      isOpenEmbedding := fun i b => match b with
        | true => (P.isOpenEmbedding_cap i).comp (R i).toHomeomorph.isOpenEmbedding
        | false => (P.isOpenEmbedding_star i).comp (R i).toHomeomorph.isOpenEmbedding
      orientation_true := fun i => hturn i (P.isOpenEmbedding_cap i) (hcap i)
      orientation_false := fun i => hturn i (P.isOpenEmbedding_star i) (hstarneg i)
      disjoint := fun u w huw => disjoint_left.2 fun z hu hw => by
        obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hu
        obtain ⟨_, ⟨q, hq, rfl⟩, e⟩ := hw
        obtain ⟨i, b⟩ := u
        obtain ⟨j, c⟩ := w
        cases b <;> cases c
        · obtain ⟨-, e₂⟩ := Sigma.mk.inj e
          exact disjoint_left.1 (P.disjoint_star fun h : i = j => huw (h ▸ rfl))
            ⟨R i p, by simpa using hp, rfl⟩ ⟨R j q, by simpa using hq, eq_of_heq e₂⟩
        · exact absurd (congrArg Sigma.fst e) (by simp)
        · exact absurd (congrArg Sigma.fst e) (by simp)
        · obtain ⟨-, e₂⟩ := Sigma.mk.inj e
          exact disjoint_left.1 (hdisjM fun h : i = j => huw (h ▸ rfl))
            ⟨R i p, by simpa using hp, rfl⟩ ⟨R j q, by simpa using hq, eq_of_heq e₂⟩ }
  refine ⟨D, fun i => ⟨rfl, rfl⟩, .refl _, .refl _, fun a => match a with | 0 => F | 1 => χ, ?_⟩
  have hmem0 : ∀ y, (⟨0, y⟩ : D.Parts) ∈ D.exterior ↔ y ∈ extM := fun y => by
    refine SphereGluingData.mem_exterior_iff.trans ⟨fun h hy => ?_, fun h s b w hw e => ?_⟩
    · obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hy
      exact h i true ((R i).symm u) (by simpa using hu)
        (Sigma.ext rfl (heq_of_eq (congrArg (P.cap i) ((R i).apply_symm_apply u)).symm))
    · cases b
      · exact absurd (congrArg Sigma.fst e) (by simp [D, SphereGluingData.discIn])
      · obtain ⟨-, e₂⟩ := Sigma.mk.inj e
        exact h (mem_iUnion.2 ⟨s, R s w, by simpa using hw, (eq_of_heq e₂).symm⟩)
  have hmem1 : ∀ q, (⟨1, q⟩ : D.Parts) ∈ D.exterior ↔ q ∈ extS := fun q => by
    refine SphereGluingData.mem_exterior_iff.trans ⟨fun h hy => ?_, fun h s b w hw e => ?_⟩
    · obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hy
      exact h i false ((R i).symm u) (by simpa using hu)
        (Sigma.ext rfl (heq_of_eq (congrArg (P.star i) ((R i).apply_symm_apply u)).symm))
    · cases b
      · obtain ⟨-, e₂⟩ := Sigma.mk.inj e
        exact h (mem_iUnion.2 ⟨s, R s w, by simpa using hw, (eq_of_heq e₂).symm⟩)
      · exact absurd (congrArg Sigma.fst e) (by simp [D, SphereGluingData.discIn])
  have hglue : ∀ y ∈ extM, ∀ q ∈ extS, F y = χ q ↔ ∃ s, ∃ w ∈ sphere (0 : E) 1,
      (⟨0, y⟩ : D.Parts) = D.discIn s true w ∧ (⟨1, q⟩ : D.Parts) = D.discIn s false w := by
    intro y hy q hq
    rw [hFeq y hy q hq]
    constructor
    · rintro ⟨i, u, hu, rfl, rfl⟩
      exact ⟨i, (R i).symm u, by simpa using hu,
        Sigma.ext rfl (heq_of_eq (congrArg (P.cap i) ((R i).apply_symm_apply u)).symm),
        Sigma.ext rfl (heq_of_eq (congrArg (P.star i) ((R i).apply_symm_apply u)).symm)⟩
    · rintro ⟨i, w, hw, e₁, e₂⟩
      exact ⟨i, R i w, by simpa using hw, eq_of_heq (Sigma.mk.inj e₁).2,
        eq_of_heq (Sigma.mk.inj e₂).2⟩
  refine ⟨?_, ?_, ?_, fun a => ?_⟩
  · rintro ⟨a, z⟩ hz
    rw [ContinuousWithinAt, nhdsWithin, Sigma.nhds_mk, ← Filter.map_inf_principal_preimage,
      Filter.tendsto_map'_iff]
    refine ((continuous_sigmaMk (σ := fun _ : Unit => N.carrier) (i := ())).tendsto _).comp ?_
    rcases (show a = 0 ∨ a = 1 by fin_cases a <;> simp) with rfl | rfl
    · exact (hFc z ((hmem0 z).1 hz)).mono fun w hw => (hmem0 w).1 hw
    · exact (hχc z ((hmem1 z).1 hz)).mono fun w hw => (hmem1 w).1 hw
  · rintro ⟨⟨⟩, y⟩ -
    rcases hcov.symm.subset (mem_univ y) with ⟨x, hx, e⟩ | ⟨x, hx, e⟩
    · exact ⟨⟨0, x⟩, (hmem0 x).2 hx, Sigma.ext rfl (heq_of_eq e)⟩
    · exact ⟨⟨1, x⟩, (hmem1 x).2 hx, Sigma.ext rfl (heq_of_eq e)⟩
  · rintro ⟨a, z⟩ hz ⟨b, w⟩ hw
    refine Iff.trans ⟨fun e => eq_of_heq (Sigma.mk.inj e).2,
      fun e => Sigma.ext rfl (heq_of_eq e)⟩ ?_
    rcases (show a = 0 ∨ a = 1 by fin_cases a <;> simp) with rfl | rfl <;>
      rcases (show b = 0 ∨ b = 1 by fin_cases b <;> simp) with rfl | rfl
    · refine ⟨fun e => .inl (congrArg _ (hFi ((hmem0 z).1 hz) ((hmem0 w).1 hw) e)), ?_⟩
      rintro (e | ⟨s, c, u, -, e₁, e₂⟩)
      · exact congrArg F (eq_of_heq (Sigma.mk.inj e).2)
      · have h₁ : 0 = D.piece s c := congrArg Sigma.fst e₁
        have h₂ : 0 = D.piece s !c := congrArg Sigma.fst e₂
        cases c <;> simp [D] at h₁ h₂
    · refine (hglue z ((hmem0 z).1 hz) w ((hmem1 w).1 hw)).trans ⟨?_, ?_⟩
      · rintro ⟨s, u, hu, e₁, e₂⟩
        exact .inr ⟨s, true, u, hu, e₁, e₂⟩
      · rintro (e | ⟨s, c, u, hu, e₁, e₂⟩)
        · exact absurd (congrArg Sigma.fst e) (by simp)
        · cases c
          · exact absurd (congrArg Sigma.fst e₁) (by simp [D, SphereGluingData.discIn])
          · exact ⟨s, u, hu, e₁, e₂⟩
    · refine (eq_comm.trans (hglue w ((hmem0 w).1 hw) z ((hmem1 z).1 hz))).trans ⟨?_, ?_⟩
      · rintro ⟨s, u, hu, e₁, e₂⟩
        exact .inr ⟨s, false, u, hu, e₂, e₁⟩
      · rintro (e | ⟨s, c, u, hu, e₁, e₂⟩)
        · exact absurd (congrArg Sigma.fst e) (by simp)
        · cases c
          · exact ⟨s, u, hu, e₂, e₁⟩
          · exact absurd (congrArg Sigma.fst e₁) (by simp [D, SphereGluingData.discIn])
    · refine ⟨fun e => .inl (congrArg _ (hχi ((hmem1 z).1 hz) ((hmem1 w).1 hw) e)), ?_⟩
      rintro (e | ⟨s, c, u, -, e₁, e₂⟩)
      · exact congrArg χ (eq_of_heq (Sigma.mk.inj e).2)
      · have h₁ : 1 = D.piece s c := congrArg Sigma.fst e₁
        have h₂ : 1 = D.piece s !c := congrArg Sigma.fst e₂
        cases c <;> simp [D] at h₁ h₂
  · rcases (show a = 0 ∨ a = 1 by fin_cases a <;> simp) with rfl | rfl
    · refine isTopologicallyOrientationPreserving_iff_forall_at.2 ⟨?_, fun z => ?_⟩
      · exact hFc.comp_continuous continuous_subtype_val fun z =>
          (hmem0 z).1 (SphereGluingData.mk_mem_exterior_of_mem_interior z.2)
      · refine (isTopologicallyOrientationPreservingAt_restrict_iff z).2 (hFor _ fun h => ?_)
        obtain ⟨i, u, hu, e⟩ := mem_iUnion.1 h
        exact SphereGluingData.notMem_interior_of_eq_discIn (D := D) (a := 0) (x := z.1) (s := i)
          (b := true) (v := (R i).symm u) (by simpa using hu)
          (Sigma.ext rfl (heq_of_eq (e.symm.trans
            (congrArg (P.cap i) ((R i).apply_symm_apply u)).symm))) z.2
    · refine isTopologicallyOrientationPreserving_iff_forall_at.2 ⟨?_, fun z => ?_⟩
      · exact hχc.comp_continuous continuous_subtype_val fun z =>
          (hmem1 z).1 (SphereGluingData.mk_mem_exterior_of_mem_interior z.2)
      · refine (isTopologicallyOrientationPreservingAt_restrict_iff z).2 (hχor _ fun h => ?_)
        obtain ⟨i, u, hu, e⟩ := mem_iUnion.1 h
        exact SphereGluingData.notMem_interior_of_eq_discIn (D := D) (a := 1) (x := z.1) (s := i)
          (b := false) (v := (R i).symm u) (by simpa using hu)
          (Sigma.ext rfl (heq_of_eq (e.symm.trans
            (congrArg (P.star i) ((R i).apply_symm_apply u)).symm))) z.2

/-- **Surgery on the picture of a manifold.** The result of surgery on the link is presented by
the split union of any link of the manifold with one unknot framed zero for each region but
one. -/
theorem exists_presents_surgery {N : ClosedOrientedManifold 3} {ψ : SphereThree → N.carrier}
    {σ : Fin L.numComponents → ℝ × ℂ → N.carrier}
    (g : L.IsSurgeryGluing N.orientation A.tube ψ σ)
    {i₀ : ι} {y₀ : M.carrier} (hy₀ : y₀ ∈ P.region i₀)
    (hy₀' : P.picture i₀ y₀ ∉ P.star i₀ '' closedBall 0 1)
    (hor : IsTopologicallyOrientationPreservingAt M.orientation orientedSphereThree.orientation
      (P.picture i₀) y₀)
    {q₀ : SphereThree} (hq₀ : ∀ i, q₀ ∉ P.star i '' closedBall 0 1)
    (hq₀' : ∀ t, q₀ ∉ A.archMap t '' archWindow)
    {Q₀ : SpatialFramedLink} (hQ₀ : Q₀.IsSurgeryPresentation M.orientation) :
    ∃ Q : ℕ → SpatialFramedLink, Q 0 = Q₀ ∧
      (∀ i < Nat.card ι - 1, (Q i).IsSplitUnion CircleFraming.flatUnknot (Q (i + 1))) ∧
      ∀ L' : SpatialFramedLink, L'.IsSurgeryPresentation N.orientation →
        L'.IsKirbyEquivalent (Q (Nat.card ι - 1)) := by
  obtain ⟨D, hD, hM, hS, hN⟩ := P.exists_sphereGluingData g hy₀ hy₀' hor hq₀ hq₀'
  obtain ⟨Q, hQ0, hQ, hall⟩ := SphereGluingData.exists_presents_isGlued_two
    Smoothing.handleStraightens_zero D (hD i₀).1 (hD i₀).2 hQ₀ hM hS hN
  refine ⟨Q, hQ0, hQ, fun L' hL' => ?_⟩
  obtain ⟨N', hN'⟩ := (Q (Nat.card ι - 1)).exists_isSurgeryPresentation
  exact (SpatialFramedLink.IsSurgeryPresentation.areOrientedHomeomorphic_iff_isKirbyEquivalent
    hL' hN').1 (hall N' hN').symm

end CraneYetter.StarPicture

end Canon

end
