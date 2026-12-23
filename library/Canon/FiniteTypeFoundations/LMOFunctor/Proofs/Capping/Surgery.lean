/-
A cobordism presented by surgery in the cube, capped with a ball, is the surgery on the framed
link of the presentation.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Capping
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Capping.SurgeryGluing
import Canon.Lemmas.FiniteTypeFoundations.Capping.CubeGluing
import Canon.Lemmas.FiniteTypeFoundations.Topology.BoundaryOrientation
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear

/-!
# Capping a presented cube is surgery

The manifold of a bottom-top tangle without components that has a surgery presentation is the
cube filled along the parallels of the tubes.  So it embeds in the surgery on the framed circles,
the cube being seen in the 3-sphere; what remains is the outside of the cube, a ball.  The
embedding is positive, as it is smooth and positive near the top face.

## Main results

* `FiniteTypeFoundations.IsSurgeryOn.exists_isCappedBy_isSurgery`.
-/

open Set Metric Topology Function AlgebraicTopology TopManifold
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

open LocalDegree

/-- The largest modulus of the coordinates. -/
private def cubeNorm (x : Space) : ℝ :=
  ‖EuclideanSpace.equiv (Fin 3) ℝ x‖

private theorem cubeNorm_le_iff {x : Space} {r : ℝ} (hr : 0 ≤ r) :
    cubeNorm x ≤ r ↔ |x 0| ≤ r ∧ |x 1| ≤ r ∧ |x 2| ≤ r := by
  rw [cubeNorm, pi_norm_le_iff_of_nonneg hr]
  simp [Fin.forall_fin_succ, Real.norm_eq_abs]

private theorem cubeNorm_lt_iff {x : Space} {r : ℝ} (hr : 0 < r) :
    cubeNorm x < r ↔ |x 0| < r ∧ |x 1| < r ∧ |x 2| < r := by
  rw [cubeNorm, pi_norm_lt_iff hr]
  simp [Fin.forall_fin_succ, Real.norm_eq_abs]

private theorem cubeNorm_smul (c : ℝ) (x : Space) : cubeNorm (c • x) = |c| * cubeNorm x := by
  rw [cubeNorm, map_smul, norm_smul, Real.norm_eq_abs, cubeNorm]

private theorem mem_standardCube_iff {x : Space} : x ∈ standardCube ↔ cubeNorm x ≤ 1 :=
  (cubeNorm_le_iff zero_le_one).symm

private theorem mem_openCube_iff {x : Space} : x ∈ openCube ↔ cubeNorm x < 1 :=
  (cubeNorm_lt_iff one_pos).symm

private theorem continuous_cubeNorm : Continuous cubeNorm :=
  ((EuclideanSpace.equiv (Fin 3) ℝ).continuous).norm

private theorem cubeNorm_eq_zero {x : Space} : cubeNorm x = 0 ↔ x = 0 := by
  rw [cubeNorm, norm_eq_zero, map_eq_zero_iff _ (EuclideanSpace.equiv (Fin 3) ℝ).injective]

private theorem cubeNorm_nonneg (x : Space) : 0 ≤ cubeNorm x :=
  norm_nonneg _

/-- The outside of the cube, as the image of the cube under the inversion in its boundary. -/
private def outside {k : ℕ} {a : ℕ} (S : TangleB a k) (x : Space) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  open scoped Classical in
  if x = 0 then Knot.spherePole
  else Knot.stereoInv (cubeToBox S ((cubeNorm x ^ 2)⁻¹ • x))

private theorem continuous_outside {k a : ℕ} (S : TangleB a k) : Continuous (outside S) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [continuousAt_def]
    intro A hA
    obtain ⟨V, hVA, hV, hpV⟩ := _root_.mem_nhds_iff.1 hA
    rw [outside, if_pos rfl] at hpV
    have hC : IsCompact ((Knot.stereoInv ∘ cubeToBox S) ⁻¹' Vᶜ) := by
      refine (Knot.isOpenEmbedding_stereoInv.comp
        (cubeToBox S).isOpenEmbedding).isInducing.isCompact_preimage' hV.isClosed_compl.isCompact ?_
      rw [(cubeToBox S).surjective.range_comp, Knot.range_stereoInv_eq_compl_pole]
      intro y hy h
      exact hy (mem_singleton_iff.1 h ▸ hpV)
    obtain ⟨M, hM⟩ := (hC.image continuous_cubeNorm).bddAbove
    refine Filter.mem_of_superset ((isOpen_lt continuous_cubeNorm continuous_const).mem_nhds
      (show cubeNorm 0 < (|M| + 1)⁻¹ by rw [cubeNorm_eq_zero.2 rfl]; positivity))
      fun y hy => hVA ?_
    rcases eq_or_ne y 0 with rfl | hy0
    · rwa [outside, if_pos rfl]
    rw [outside, if_neg hy0]
    by_contra hn
    have hpos : 0 < cubeNorm y :=
      lt_of_le_of_ne (cubeNorm_nonneg y) fun e => hy0 (cubeNorm_eq_zero.1 e.symm)
    have h1 := hM ⟨(cubeNorm y ^ 2)⁻¹ • y, hn, rfl⟩
    rw [cubeNorm_smul, abs_inv, abs_of_nonneg (sq_nonneg _), pow_two, mul_inv, mul_assoc,
      inv_mul_cancel₀ hpos.ne', mul_one] at h1
    have h2 : |M| + 1 < (cubeNorm y)⁻¹ := by
      rw [lt_inv_comm₀ (by positivity) hpos]
      exact hy
    linarith [le_abs_self M]
  · have h : ContinuousAt (fun y => Knot.stereoInv (cubeToBox S ((cubeNorm y ^ 2)⁻¹ • y))) x := by
      refine (Knot.continuous_stereoInv.comp (cubeToBox S).continuous).continuousAt.comp
        (f := fun y : Space => (cubeNorm y ^ 2)⁻¹ • y) ?_
      exact ((continuous_cubeNorm.pow 2).continuousAt.inv₀
        (pow_ne_zero _ fun e => hx (cubeNorm_eq_zero.1 e))).smul continuousAt_id
    refine h.congr (Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hx) fun y hy => ?_)
    exact (if_neg hy).symm

/-- An affine map with a positive linear part is positive. -/
private theorem preservesAt_affine (A : Space ≃L[ℝ] Space) (c : Space)
    (hA : 0 < LinearMap.det (A.toLinearEquiv : Space →ₗ[ℝ] Space)) (x : Space) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (fun y => A y + c) x := by
  obtain ⟨B, hB, hBo⟩ := Manifold.Orientation.preserves_iff_forall_preservesAt.1
    (Manifold.Orientation.euclidean_preserves_of_det_pos A hA) x
  refine ⟨B, fun v => (hB v).trans ?_, hBo⟩
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, fderiv_add_const]
  rfl

variable {k : ℕ} {T : BottomTopTangle 0 0} {S : FramedTangleB (0 + 0) k}
  {Lk : Matrix (Fin k) (Fin k) ℤ}

/-- **Capping a presented cube gives the surgery on the framed circles.** -/
theorem IsSurgeryOn.exists_isCappedBy_isSurgery (hS : IsSurgeryOn S T)
    (hLk : IsCircleLinkingMatrix S Lk) :
    ∃ N : BordismB.ClosedOrientedManifold 3,
      Kirby.IsSurgery (circleFramedLink3 S Lk).toSphere N.carrier N.orientation ∧
      T.toCobordism.IsCappedBy N := by
  classical
  obtain ⟨K, J, hJ, h, ν, hh, hν, hcov, hmeet, hparam, -, hglue⟩ := hS
  obtain ⟨N, hN, j, η, c, hc, hgl, g₁, hg₁, hjg⟩ :=
    exists_isSurgery_sphereTube_gluing S Lk hLk hJ
  refine ⟨N, hN, ?_⟩
  have hM := T.isTopologicalManifold
  have := hM.t2Space
  have := T.compactSpace
  have := T.connectedSpace
  let S₀ := S.toTangleB
  let G : Fin k → Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun i => sphereTube S₀ (J i)
  -- the cube in the sphere
  let sig : Space → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := Knot.stereoInv ∘ cubeToBox S₀
  have hsig : sig = Knot.stereoInv ∘ cubeToBox S₀ := rfl
  have hsige : IsOpenEmbedding sig :=
    Knot.isOpenEmbedding_stereoInv.comp (cubeToBox S₀).isOpenEmbedding
  have hGsig : ∀ i z w, G i (z, w) = sig (J i (Complex.arg (z : ℂ) / (2 * Real.pi),
      discShrink w)) := fun _ _ _ => rfl
  have hGmem : ∀ i t v, ‖v‖ < 2 → ∀ S' : Set ℂ, (∀ w, discShrink w = v → w ∈ S') →
      sig (J i (t, v)) ∈ G i '' (univ ×ˢ S') := fun i t v hv S' hS' => by
    obtain ⟨w, hw⟩ := exists_discShrink_eq hv
    refine ⟨(Circle.exp (2 * Real.pi * t), w), ⟨mem_univ _, hS' w hw⟩, ?_⟩
    refine (hJ.sphereTube_exp i _ w).trans ?_
    rw [boxTube, mul_div_cancel_left₀ t Real.two_pi_pos.ne', hw]
    rfl
  have hGinv : ∀ i (S' : Set ℂ) x, sig x ∈ G i '' (univ ×ˢ S') →
      ∃ t w, w ∈ S' ∧ x = J i (t, discShrink w) := fun i S' x ⟨p, hp, e⟩ =>
    ⟨_, p.2, hp.2, (hsige.injective ((hGsig i p.1 p.2).symm.trans e)).symm⟩
  have hGopen : ∀ i x, sig x ∈ G i '' (univ ×ˢ closedBall 0 2) → x ∈ openCube := fun i x hx => by
    obtain ⟨t, w, -, rfl⟩ := hGinv i _ x hx
    exact (hJ.2.2.2.2.1 i t _ (norm_discShrink_lt w).le).1
  -- the exterior in the cube
  let X : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := (⋃ i, G i '' (univ ×ˢ ball 0 1))ᶜ
  have hext : ∀ x : Space, x ∈ cubeExterior J ↔ x ∈ standardCube ∧ sig x ∈ X := fun x => by
    refine and_congr_right fun _ => not_congr ?_
    simp only [mem_iUnion]
    refine exists_congr fun i => ⟨?_, fun hx => ?_⟩
    · rintro ⟨⟨t, v⟩, hv, rfl⟩
      exact hGmem i t v (lt_trans (show ‖v‖ < 1 from hv) one_lt_two) _ fun w hw =>
        mem_ball_zero_iff.2 ((norm_discShrink_lt_one_iff w).1 (hw ▸ hv))
    · obtain ⟨t, w, hw, rfl⟩ := hGinv i _ x hx
      exact ⟨(t, _), (norm_discShrink_lt_one_iff w).2 (mem_ball_zero_iff.1 hw), rfl⟩
  have hXc : IsClosed X :=
    (isOpen_iUnion fun i => (hJ.isOpenEmbedding_sphereTube.1 i).isOpenMap _
      (isOpen_univ.prod isOpen_ball)).isClosed_compl
  have : CompactSpace X := isCompact_iff_compactSpace.1 hXc.isCompact
  have : CompactSpace (cubeExterior J) := by
    refine isCompact_iff_compactSpace.1 ?_
    rw [show cubeExterior J = standardCube ∩ sig ⁻¹' X from Set.ext hext]
    exact (isCompact_iff_compactSpace.2 inferInstance).inter_right
      (hXc.preimage hsige.continuous)
  let sE : cubeExterior J → X := fun x => ⟨sig x, ((hext x).1 x.2).2⟩
  have hsEc : Continuous sE := (hsige.continuous.comp continuous_subtype_val).subtype_mk _
  have hsEi : Injective sE := fun x y e =>
    Subtype.ext (hsige.injective (congrArg Subtype.val e))
  -- the slopes and the boundary tori in the cube
  have hJmem : ∀ i t v, ‖v‖ = 1 → J i (t, v) ∈ cubeExterior J := fun i t v hv => by
    have hv2 : ‖v‖ < 2 := by rw [hv]; norm_num
    refine (hext _).2 ⟨?_, fun hx => ?_⟩
    · have := mem_openCube_iff.1 (hJ.2.2.2.2.1 i t v hv2.le).1
      exact mem_standardCube_iff.2 this.le
    obtain ⟨i', hi'⟩ := mem_iUnion.1 hx
    obtain ⟨p, hp, e⟩ := hi'
    obtain ⟨w, hw⟩ := exists_discShrink_eq hv2
    obtain ⟨q, hq, e'⟩ := hGmem i t v hv2 {w | discShrink w = v} fun _ h => h
    obtain rfl : i' = i := by
      by_contra hne
      exact disjoint_left.1 (hJ.isOpenEmbedding_sphereTube.2 hne) ⟨p, e⟩ ⟨q, e'⟩
    rw [← (hJ.isOpenEmbedding_sphereTube.1 i').injective (e'.trans e.symm)] at hp
    have h1 := (norm_discShrink_lt_one_iff q.2).2 (mem_ball_zero_iff.1 hp.2)
    rw [show discShrink q.2 = v from hq.2, hv] at h1
    exact lt_irrefl _ h1
  let cT : Fin k → Circle → cubeExterior J := fun i u =>
    ⟨_, hJmem i (Complex.arg (u : ℂ) / (2 * Real.pi)) ((1 : Circle) : ℂ) (Circle.norm_coe 1)⟩
  let TT : Fin k → Set (cubeExterior J) := fun i =>
    Subtype.val ⁻¹' (J i '' {p | ‖p.2‖ = 1})
  have hTT : ∀ i x, x ∈ TT i ↔ (sE x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
      G i '' (univ ×ˢ sphere 0 1) := fun i x => by
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨⟨t, v⟩, hv, e⟩
      show sig x ∈ _
      rw [← e]
      refine hGmem i t v ((show ‖v‖ = 1 from hv).trans_lt one_lt_two) _ fun w hw =>
        mem_sphere_zero_iff_norm.2 ?_
      have h1 : ‖discShrink w‖ = 1 := hw ▸ hv
      exact le_antisymm ((norm_discShrink_le_one_iff w).1 h1.le)
        (not_lt.1 fun h => ((norm_discShrink_lt_one_iff w).2 h).ne h1)
    · obtain ⟨t, w, hw, e⟩ := hGinv i _ x hx
      have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
      exact ⟨(t, discShrink w), by rw [mem_ofPred_eq, discShrink_of_norm_eq_one hw1, hw1], e.symm⟩
  -- the cobordism as a filling
  have hbd : ∀ i, (fun p : closedBall (0 : ℂ) 1 × Circle => ν i (p.2, p.1)) ''
      {p | ‖(p.1 : ℂ)‖ = 1} = h '' TT i := by
    intro i
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨⟨w, hw⟩, z⟩, hw1, rfl⟩
      have hw1' : ‖w‖ = 1 := hw1
      let u : Circle := ⟨w, mem_sphere_zero_iff_norm.2 hw1'⟩
      have hmem := hJmem i (Complex.arg (u : ℂ) / (2 * Real.pi))
        (Circle.exp (Complex.arg (z : ℂ))) (Circle.norm_coe _)
      refine ⟨⟨_, hmem⟩, ⟨_, Circle.norm_coe _, rfl⟩, (hglue ⟨_, hmem⟩ i _ _ rfl).trans ?_⟩
      refine congrArg (ν i) (Prod.ext (Circle.exp_arg z) (Subtype.ext ?_))
      show ((Circle.exp _ : Circle) : ℂ) = w
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
    · rintro _ ⟨x, ⟨⟨t, v⟩, hv, e⟩, rfl⟩
      let z : Circle := ⟨v, mem_sphere_zero_iff_norm.2 hv⟩
      refine ⟨(⟨Circle.exp (2 * Real.pi * t),
        mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩, Circle.exp (Complex.arg (z : ℂ))),
        Circle.norm_coe _, (hglue x i t _ ?_).symm⟩
      rw [Circle.exp_arg]
      exact e.symm
  have hT : Manifold3.IsDehnFillingGluing h
      (fun i (p : closedBall (0 : ℂ) 1 × Circle) => ν i (p.2, p.1)) TT cT := by
    have hi : ∀ i, Injective fun p : closedBall (0 : ℂ) 1 × Circle => ν i (p.2, p.1) :=
      fun i p q e => by
      have := hν (a₁ := (i, p.2, p.1)) (a₂ := (i, q.2, q.1)) e
      exact Prod.ext (Prod.ext_iff.1 (Prod.ext_iff.1 this).2).2
        (Prod.ext_iff.1 (Prod.ext_iff.1 this).2).1
    have hrange : ∀ i, range (fun p : closedBall (0 : ℂ) 1 × Circle => ν i (p.2, p.1)) =
        range (ν i) := fun i => Prod.swap_surjective.range_comp (ν i)
    refine ⟨h.continuous.isClosedEmbedding hh, fun i => Continuous.isClosedEmbedding
      ((ν i).continuous.comp continuous_swap) (hi i), fun i i' hne => ?_, ?_, fun i => ?_, hbd,
      fun i u => ?_⟩
    · rw [hrange, hrange, disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨q, e⟩
      exact hne (Prod.ext_iff.1 (hν (a₁ := (i, p)) (a₂ := (i', q)) e.symm)).1
    · simpa only [hrange] using hcov
    · refine Subset.antisymm ?_ (subset_inter (image_subset_range _ _)
        (hbd i ▸ image_subset_range _ _))
      rintro _ ⟨⟨q, rfl⟩, p, hp⟩
      rw [← hbd i]
      exact ⟨p, hmeet q i (p.2, p.1) hp.symm, hp⟩
    · refine Eq.trans ?_ (hglue (cT i u) i _ 0 (by rw [Circle.exp_zero])).symm
      refine congrArg (ν i) (Prod.ext Circle.exp_zero.symm (Subtype.ext ?_))
      show (u : ℂ) = ((Circle.exp _ : Circle) : ℂ)
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
  -- the same filling inside the surgery
  obtain ⟨hje, hηe, hηd, hηcov, hηint, hηbd, hηm⟩ := hgl
  let W₀ : Set N.carrier := range (j ∘ sE) ∪ ⋃ i, range (η i)
  have hsurj : ∀ i (y : X), (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
      G i '' (univ ×ˢ sphere 0 1) → ∃ x, x ∈ TT i ∧ sE x = y := by
    rintro i y ⟨⟨z, w⟩, ⟨-, hw⟩, e⟩
    have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
    have hmem := hJmem i (Complex.arg (z : ℂ) / (2 * Real.pi)) (discShrink w)
      (by rw [discShrink_of_norm_eq_one hw1, hw1])
    refine ⟨⟨_, hmem⟩, (hTT i _).2 ?_, Subtype.ext ((hGsig i z w).symm.trans e)⟩
    exact ⟨(z, w), ⟨mem_univ _, hw⟩, hGsig i z w⟩
  have hW : Manifold3.IsDehnFillingGluing (fun x => (⟨j (sE x), Or.inl ⟨x, rfl⟩⟩ : W₀))
      (fun i p => (⟨η i p, Or.inr (mem_iUnion.2 ⟨i, p, rfl⟩)⟩ : W₀)) TT cT := by
    refine ⟨Continuous.isClosedEmbedding ((hje.continuous.comp hsEc).subtype_mk _)
        fun x y e => hsEi (hje.injective (congrArg Subtype.val e)),
      fun i => Continuous.isClosedEmbedding ((hηe i).continuous.subtype_mk _)
        fun p q e => (hηe i).injective (congrArg Subtype.val e),
      fun i i' hne => ?_, ?_, fun i => ?_, fun i => ?_, fun i u => Subtype.ext ?_⟩
    · rw [disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨q, e⟩
      exact disjoint_left.1 (hηd i i' hne) ⟨p, rfl⟩ ⟨q, congrArg Subtype.val e⟩
    · refine eq_univ_of_forall fun ⟨y, hy⟩ => ?_
      rcases hy with ⟨x, rfl⟩ | hy
      · exact Or.inl ⟨x, rfl⟩
      · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hy
        exact Or.inr (mem_iUnion.2 ⟨i, p, rfl⟩)
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨x, rfl⟩, p, hp⟩
        obtain ⟨y, hy, hyx⟩ := (hηint i).subset
          ⟨mem_range_self (sE x), p, congrArg Subtype.val hp⟩
        exact ⟨x, (hTT i x).2 (hje.injective hyx ▸ hy), rfl⟩
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨-, p, hp⟩ := (hηint i).ge ⟨sE x, (hTT i x).1 hx, rfl⟩
        exact ⟨⟨x, rfl⟩, p, Subtype.ext hp⟩
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨p, hp, rfl⟩
        obtain ⟨y, hy, e⟩ := (hηbd i).subset ⟨p, hp, rfl⟩
        obtain ⟨x, hx, rfl⟩ := hsurj i y hy
        exact ⟨x, hx, Subtype.ext e⟩
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨p, hp, e⟩ := (hηbd i).ge ⟨sE x, (hTT i x).1 hx, rfl⟩
        exact ⟨p, hp, Subtype.ext e⟩
    · show η i (Manifold3.solidTorusMeridian u) = j (sE (cT i u))
      rw [hηm]
      refine congrArg j (Subtype.ext ((hc i u).trans ?_))
      show G i (u, ((1 : Circle) : ℂ)) = _
      rw [hGsig, discShrink_of_norm_eq_one (Circle.norm_coe 1)]
  obtain ⟨e, he, -⟩ := hT.exists_homeomorph hW
  let i₀ : C(T.carrier, N.carrier) := ⟨fun u => (e u : N.carrier), by fun_prop⟩
  have hi₀ : ∀ x, i₀ (h x) = j (sE x) := fun x => congrArg Subtype.val (he x)
  have hi₀i : Injective i₀ := Subtype.val_injective.comp e.injective
  have hi₀r : range i₀ = W₀ :=
    (e.surjective.range_comp (Subtype.val : W₀ → N.carrier)).trans Subtype.range_coe
  -- the outside of the cube
  have hout : ∀ x : standardCube, outside S₀ x ∉ ⋃ i, G i '' (univ ×ˢ closedBall 0 2) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [outside] at hi
    split_ifs at hi with h0
    · obtain ⟨p, -, e⟩ := hi
      have : Knot.spherePole ∈ range Knot.stereoInv := ⟨_, e⟩
      rw [Knot.range_stereoInv_eq_compl_pole] at this
      exact this rfl
    · have hlt := mem_openCube_iff.1 (hGopen i _ hi)
      have hpos : 0 < cubeNorm (x : Space) :=
        lt_of_le_of_ne (cubeNorm_nonneg _) fun e => h0 (cubeNorm_eq_zero.1 e.symm)
      rw [cubeNorm_smul, abs_inv, abs_of_nonneg (sq_nonneg _), pow_two, mul_inv, mul_assoc,
        inv_mul_cancel₀ hpos.ne', mul_one, inv_lt_one_iff₀] at hlt
      exact (mem_standardCube_iff.1 x.2).not_gt (hlt.resolve_left hpos.not_ge)
  have houtX : ∀ x : standardCube, outside S₀ x ∈ X := fun x hx => hout x (by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨i, image_mono (prod_mono_right (ball_subset_closedBall.trans
      (closedBall_subset_closedBall one_le_two))) hi⟩)
  let J₀ : C(standardCube, N.carrier) := ⟨fun x => j ⟨outside S₀ x, houtX x⟩,
    hje.continuous.comp (((continuous_outside S₀).comp continuous_subtype_val).subtype_mk _)⟩
  have hsurf : ∀ p : modelSurface 0 0, (p : Space) ∈ cubeExterior J ∧
      cubeNorm (p : Space) = 1 := fun p => by
    obtain ⟨hp, hnot⟩ := mem_modelSurface_zero.1 p.2
    refine ⟨(hext _).2 ⟨hp, fun hx => ?_⟩, le_antisymm (mem_standardCube_iff.1 hp)
      (not_lt.1 fun h => hnot ((cubeNorm_lt_iff one_pos).1 h))⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact hnot (hGopen i _ (image_mono (prod_mono_right (ball_subset_closedBall.trans
      (closedBall_subset_closedBall one_le_two))) hi))
  have houtsurf : ∀ x : Space, cubeNorm x = 1 → outside S₀ x = sig x := fun x hx => by
    have h0 : x ≠ 0 := fun e => by simp [cubeNorm_eq_zero.2 e] at hx
    simp [outside, h0, hx, hsig]
  have hseam : IsSeamGluing T.param cubeParam i₀ J₀ := by
    refine ⟨T.toCobordism.isSeamSide_param_zero, cubeCobordism.isSeamSide_param_zero,
      inferInstance, hi₀i, fun x y e => ?_, ?_, fun p => ?_, fun u v e => ?_⟩
    · have e' : outside S₀ x = outside S₀ y := congrArg Subtype.val (hje.injective e)
      have hinv : ∀ z : Space, z ≠ 0 → outside S₀ z ≠ Knot.spherePole := fun z hz h' => by
        have : Knot.spherePole ∈ range Knot.stereoInv := ⟨_, (if_neg hz).symm.trans h'⟩
        rw [Knot.range_stereoInv_eq_compl_pole] at this
        exact this rfl
      refine Subtype.ext ?_
      by_cases hx : (x : Space) = 0
      · by_contra hne
        exact hinv _ (fun h' => hne (hx.trans h'.symm)) (e'.symm.trans (if_pos hx))
      · by_cases hy : (y : Space) = 0
        · exact absurd (e'.trans (if_pos hy)) (hinv _ hx)
        rw [outside, if_neg hx, outside, if_neg hy] at e'
        have e2 := (cubeToBox S₀).injective (Knot.stereoInv_injective e')
        have e3 := congrArg cubeNorm e2
        have hxp : cubeNorm (x : Space) ≠ 0 := fun h' => hx (cubeNorm_eq_zero.1 h')
        have hyp : cubeNorm (y : Space) ≠ 0 := fun h' => hy (cubeNorm_eq_zero.1 h')
        rw [cubeNorm_smul, cubeNorm_smul, abs_inv, abs_inv, abs_of_nonneg (sq_nonneg _),
          abs_of_nonneg (sq_nonneg _), pow_two, pow_two, mul_inv, mul_inv, mul_assoc, mul_assoc,
          inv_mul_cancel₀ hxp, inv_mul_cancel₀ hyp, mul_one, mul_one, inv_inj] at e3
        rw [← e3] at e2
        exact smul_right_injective Space (inv_ne_zero (pow_ne_zero 2 hxp)) e2
    · refine eq_univ_of_forall fun y => ?_
      rw [hi₀r]
      have hy : y ∈ range j ∪ ⋃ i, range (η i) := hηcov ▸ mem_univ y
      rcases hy with ⟨⟨x, hx⟩, rfl⟩ | hy
      swap
      · exact Or.inl (Or.inr hy)
      by_cases hp : x = Knot.spherePole
      · refine Or.inr ⟨⟨0, by simp [standardCube]⟩, congrArg j (Subtype.ext ?_)⟩
        exact (if_pos rfl).trans hp.symm
      have hxr : x ∈ range sig := by
        rw [hsig, (cubeToBox S₀).surjective.range_comp, Knot.range_stereoInv_eq_compl_pole]
        exact hp
      obtain ⟨z, rfl⟩ := hxr
      rcases le_or_gt (cubeNorm z) 1 with hz | hz
      · exact Or.inl (Or.inl ⟨⟨z, (hext z).2 ⟨mem_standardCube_iff.2 hz, hx⟩⟩, rfl⟩)
      · refine Or.inr ⟨⟨(cubeNorm z ^ 2)⁻¹ • z, mem_standardCube_iff.2 ?_⟩,
          congrArg j (Subtype.ext ?_)⟩
        · rw [cubeNorm_smul, abs_inv, abs_of_nonneg (sq_nonneg _), pow_two, mul_inv, mul_assoc,
            inv_mul_cancel₀ (one_pos.trans hz).ne', mul_one]
          exact inv_le_one_of_one_le₀ hz.le
        · have hz0 : cubeNorm z ≠ 0 := (one_pos.trans hz).ne'
          have hne : (cubeNorm z ^ 2)⁻¹ • z ≠ 0 :=
            smul_ne_zero (by positivity) fun e => hz0 (cubeNorm_eq_zero.2 e)
          show outside S₀ ((cubeNorm z ^ 2)⁻¹ • z) = sig z
          rw [outside, if_neg hne, cubeNorm_smul, smul_smul, abs_inv,
            abs_of_nonneg (sq_nonneg _)]
          show Knot.stereoInv _ = Knot.stereoInv _
          congr 2
          convert one_smul ℝ z using 2
          field_simp
    · rw [← hparam ⟨p, (hsurf p).1⟩ p rfl, hi₀]
      exact congrArg j (Subtype.ext (houtsurf _ (hsurf p).2).symm)
    · obtain ⟨x, hux⟩ : ∃ x, i₀ u = j (sE x) := by
        have hu : i₀ u ∈ W₀ := hi₀r ▸ mem_range_self u
        rcases hu with ⟨x, hx⟩ | hu
        · exact ⟨x, hx.symm⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 hu
        obtain ⟨y, hy, hye⟩ := (hηint i).subset ⟨⟨_, e.symm⟩, hi⟩
        obtain ⟨x, -, rfl⟩ := hsurj i y hy
        exact ⟨x, hye.symm⟩
      have hu : u = h x := hi₀i (hux.trans (hi₀ x).symm)
      have e' : sig x = outside S₀ v := congrArg Subtype.val (hje.injective (hux.symm.trans e))
      have hv0 : (v : Space) ≠ 0 := fun h0 => by
        have : Knot.spherePole ∈ range Knot.stereoInv := ⟨_, e'.trans (if_pos h0)⟩
        rw [Knot.range_stereoInv_eq_compl_pole] at this
        exact this rfl
      rw [outside, if_neg hv0] at e'
      have e2 : (x : Space) = (cubeNorm (v : Space) ^ 2)⁻¹ • (v : Space) :=
        (cubeToBox S₀).injective (Knot.stereoInv_injective e')
      have hvp : 0 < cubeNorm (v : Space) :=
        lt_of_le_of_ne (cubeNorm_nonneg _) fun h' => hv0 (cubeNorm_eq_zero.1 h'.symm)
      have hv1 := mem_standardCube_iff.1 v.2
      have hx1 : cubeNorm (x : Space) ≤ 1 := mem_standardCube_iff.1 ((hext x).1 x.2).1
      rw [e2, cubeNorm_smul, abs_inv, abs_of_nonneg (sq_nonneg _), pow_two, mul_inv, mul_assoc,
        inv_mul_cancel₀ hvp.ne', mul_one, inv_le_one₀ hvp] at hx1
      have hn : cubeNorm (v : Space) = 1 := le_antisymm hv1 hx1
      have hxv : (x : Space) = v := by rw [e2, hn]; simp
      have hvm : (v : Space) ∈ modelSurface 0 0 :=
        mem_modelSurface_zero.2 ⟨v.2, fun h' => ((cubeNorm_lt_iff one_pos).2 h').ne hn⟩
      exact ⟨⟨v, hvm⟩, hu.trans (hparam x ⟨v, hvm⟩ hxv), Subtype.ext rfl⟩
  obtain ⟨jb, hi₀e, hjb, hu, hb, hs⟩ := exists_ball_of_isSeamGluing hseam
  -- a squeezed patch which avoids the tubes
  set C := sig ⁻¹' (⋃ i, G i '' (univ ×ˢ closedBall 0 2)) with hC
  have hCc : IsCompact C := by
    refine hsige.isInducing.isCompact_preimage' (isCompact_iUnion fun i =>
      (isCompact_univ.prod (isCompact_closedBall _ _)).image
        (hJ.isOpenEmbedding_sphereTube.1 i).continuous) ?_
    exact iUnion_subset fun i => by
      rintro _ ⟨p, -, rfl⟩
      exact ⟨_, (hGsig i p.1 p.2).symm⟩
  obtain ⟨m, hm, hmax⟩ := (hCc.insert 0).exists_isMaxOn (insert_nonempty _ _)
    (continuous_coord 2).continuousOn
  have hm1 : m 2 < 1 := by
    rcases hm with rfl | hm
    · simp
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact (abs_lt.1 (hGopen i m hi).2.2).2
  have hm0 : 0 ≤ m 2 := by simpa using hmax (mem_insert 0 C)
  set η₀ := 1 - m 2 with hη₀
  have hη₀pos : 0 < η₀ := by linarith
  let A : Space ≃L[ℝ] Space := coordScale ![1, 1, η₀] fun i => by
    fin_cases i <;> simp [hη₀pos.ne']
  let κ : Space ≃ₜ Space := A.toHomeomorph.trans (Homeomorph.addRight !₂[0, 0, m 2])
  have hκ : ∀ q, κ q 0 = q 0 ∧ κ q 1 = q 1 ∧ κ q 2 = η₀ * q 2 + m 2 := fun q => by
    refine ⟨?_, ?_, ?_⟩ <;> simp [κ, A]
  have hκbox : ∀ q ∈ patchBox, κ q ∈ cubeExterior J ∧
      sig (κ q) ∉ ⋃ i, G i '' (univ ×ˢ closedBall 0 2) := by
    intro q hq
    obtain ⟨h0, h1, h2⟩ := hκ q
    have hnot : sig (κ q) ∉ ⋃ i, G i '' (univ ×ˢ closedBall 0 2) := fun h => by
      have := hmax (mem_insert_of_mem 0 h)
      simp only [h2, mem_ofPred_eq] at this
      nlinarith [hq.2.2.1]
    refine ⟨(hext _).2 ⟨?_, fun h => hnot ?_⟩, hnot⟩
    · refine ⟨?_, ?_, ?_⟩
      · rw [h0]; exact abs_le.2 ⟨hq.1.1.le, hq.1.2.le⟩
      · rw [h1]; exact abs_le.2 ⟨by linarith [hq.2.1.1], hq.2.1.2.le⟩
      · rw [h2]
        exact abs_le.2 ⟨by nlinarith [hq.2.2.1], by nlinarith [hq.2.2.2]⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨i, image_mono (prod_mono_right (ball_subset_closedBall.trans
        (closedBall_subset_closedBall one_le_two))) hi⟩
  let ψ : Space → T.carrier := fun q =>
    if hq : κ q ∈ cubeExterior J then h ⟨κ q, hq⟩ else Classical.arbitrary _
  have hψ : ∀ q (hq : q ∈ patchBox), ψ q = h ⟨κ q, (hκbox q hq).1⟩ := fun q hq =>
    dif_pos (hκbox q hq).1
  have hψc : ContinuousOn ψ patchBox := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (h.continuous.comp ((κ.continuous.comp continuous_subtype_val).subtype_mk
      fun q => (hκbox q q.2).1)).congr fun q => (hψ q q.2).symm
  have hψi : Injective (patchBox.domRestrict ψ) := fun p q e => by
    have e' : h ⟨κ p, _⟩ = h ⟨κ q, _⟩ := (hψ p p.2).symm.trans (e.trans (hψ q q.2))
    exact Subtype.ext (κ.injective (congrArg Subtype.val (hh e')))
  have hψo : IsOpenMap (patchBox.domRestrict ψ) := by
    rintro _ ⟨O, hO, rfl⟩
    let V : Set (cubeExterior J) := {x | κ.symm x ∈ O ∧ κ.symm x 0 ∈ Ioo (-1 : ℝ) 1 ∧
      κ.symm x 1 ∈ Ioo (1 / 2 : ℝ) 1 ∧ 0 < κ.symm x 2}
    have hV : IsOpen V := by
      have hc : Continuous fun x : cubeExterior J => κ.symm x := by fun_prop
      exact (hO.preimage hc).inter ((isOpen_Ioo.preimage ((continuous_coord 0).comp hc)).inter
        ((isOpen_Ioo.preimage ((continuous_coord 1).comp hc)).inter
          (isOpen_lt continuous_const ((continuous_coord 2).comp hc))))
    have hVbox : ∀ x ∈ V, κ.symm (x : Space) ∈ patchBox := fun x hx => by
      refine ⟨hx.2.1, hx.2.2.1, hx.2.2.2, ?_⟩
      have hx2 := (abs_le.1 ((hext x).1 x.2).1.2.2).2
      rw [← κ.apply_symm_apply (x : Space), (hκ _).2.2] at hx2
      nlinarith
    have himg : patchBox.domRestrict ψ '' (Subtype.val ⁻¹' O) = h '' V := by
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        refine ⟨⟨κ q, (hκbox q q.2).1⟩, ?_, (hψ q q.2).symm⟩
        simp only [V, mem_ofPred_eq, κ.symm_apply_apply]
        exact ⟨hq, q.2.1, q.2.2.1, q.2.2.2.1⟩
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨_, hVbox x hx⟩, hx.1, (hψ _ (hVbox x hx)).trans ?_⟩
        exact congrArg h (Subtype.ext (κ.apply_symm_apply _))
    rw [himg, ← isClosed_compl_iff]
    have hcompl : (h '' V)ᶜ = h '' Vᶜ ∪ ⋃ i, range (ν i) := by
      ext y
      constructor
      · intro hy
        rcases (hcov.symm ▸ mem_univ y : y ∈ range h ∪ ⋃ i, range (ν i)) with ⟨x, rfl⟩ | hy'
        · exact Or.inl ⟨x, fun hx => hy ⟨x, hx, rfl⟩, rfl⟩
        · exact Or.inr hy'
      · rintro (⟨x, hx, rfl⟩ | hy) ⟨z, hz, e⟩
        · exact hx (hh e ▸ hz)
        · obtain ⟨i, p, hp⟩ := mem_iUnion.1 hy
          have hzT : h z ∈ h '' TT i := by
            rw [← hbd i]
            exact ⟨(p.2, p.1), hmeet z i p (e.trans hp.symm), hp.trans e.symm⟩
          obtain ⟨z', hz', e'⟩ := hzT
          obtain rfl := hh e'
          refine (hκbox _ (hVbox z' hz)).2 (mem_iUnion.2 ⟨i, ?_⟩)
          rw [κ.apply_symm_apply]
          exact image_mono (prod_mono_right (sphere_subset_closedBall.trans
            (closedBall_subset_closedBall one_le_two))) ((hTT i z').1 hz')
    rw [hcompl]
    exact ((h.continuous.isClosedEmbedding hh).isClosedMap _ hV.isClosed_compl).union
      (isClosed_iUnion_of_finite fun i => (isCompact_range (ν i).continuous).isClosed)
  have hpatch : IsPatch T.param ψ := ⟨hψc,
    .of_continuous_injective_isOpenMap hψc.domRestrict hψi hψo, fun p q hq2 hpq => by
      refine (hparam ⟨κ q, (hκbox q q.2).1⟩ p ?_).symm.trans (hψ q q.2).symm
      rw [hpq]
      obtain ⟨h0, h1, h2⟩ := hκ q
      ext i
      fin_cases i
      · exact h0
      · exact h1
      · show κ q 2 = (q : Space) 2
        rw [h2, hq2, hη₀]
        ring⟩
  obtain ⟨ψ', hψ', hc'⟩ := preservesBoundaryOrientation_iff.1 T.preservesBoundaryOrientation
  -- the embedding is positive there
  set Φ : Space → N.carrier := fun q => g₁ (sig (κ q))
  have hfar : ∀ q ∈ patchInterior,
      sig (κ q) ∈ (⋃ i, G i '' (univ ×ˢ closedBall 0 2))ᶜ := fun q hq =>
    (hκbox q (patchInterior_subset hq)).2
  have heq : EqOn (i₀ ∘ ψ) Φ patchInterior := fun q hq => by
    have hq' := patchInterior_subset hq
    rw [Function.comp_apply, hψ q hq', hi₀]
    exact (hjg (sE ⟨κ q, (hκbox q hq').1⟩) (hκbox q hq').2).1
  let B : Space ≃L[ℝ] Space := A.trans (cubeToBoxLinear S₀)
  have hB : ∀ q, cubeToBox S₀ (κ q) =
      B q + (cubeToBoxLinear S₀ !₂[0, 0, m 2] + !₂[S₀.width / 2, 0, S₀.height / 2]) := fun q => by
    rw [cubeToBox_apply, ← add_assoc]
    congr 1
    exact map_add (cubeToBoxLinear S₀) (A q) _
  have hBdet : 0 < LinearMap.det (B.toLinearEquiv : Space →ₗ[ℝ] Space) := by
    rw [show (B.toLinearEquiv : Space →ₗ[ℝ] Space) =
      ((cubeToBoxLinear S₀).toLinearEquiv : Space →ₗ[ℝ] Space).comp
        (A.toLinearEquiv : Space →ₗ[ℝ] Space) from rfl, LinearMap.det_comp, cubeToBoxLinear,
      det_coordScale, det_coordScale]
    have := S₀.width_pos
    have := S₀.height_pos
    simp
    positivity
  have hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ fun q => sig (κ q) := by
    refine Knot.contMDiff_stereoInv.comp (ContDiff.contMDiff ?_)
    simp only [hB]
    exact B.contDiff.add contDiff_const
  refine ⟨i₀, jb, hi₀e, hjb, hu, hb, hs, patchInterior, ψ, hψc.mono patchInterior_subset,
    isOpen_patchInterior, ⟨_, patchInterior_nonempty⟩, hpatch.isOpenEmbedding_interior,
    (hg₁.comp hsm.contMDiffOn hfar).congr heq, fun q hq => ?_, fun q hq =>
      ⟨hpatch.mapsTo_interior hq, ?_⟩⟩
  · refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_
      (Filter.eventuallyEq_of_mem (isOpen_patchInterior.mem_nhds hq) fun q hq => (heq hq)).symm
    have hop : IsClosed (⋃ i, G i '' (univ ×ˢ closedBall (0 : ℂ) 2)) := isClosed_iUnion_of_finite
      fun i => ((isCompact_univ.prod (isCompact_closedBall _ _)).image
        (hJ.isOpenEmbedding_sphereTube.1 i).continuous).isClosed
    refine Manifold.Orientation.PreservesAt.comp
      (hjg (sE ⟨κ q, (hκbox q (patchInterior_subset hq)).1⟩)
        (hκbox q (patchInterior_subset hq)).2).2 ?_
      ((hg₁.contMDiffAt (hop.isOpen_compl.mem_nhds (hfar q hq))).mdifferentiableAt (by simp))
      (hsm.mdifferentiableAt (by simp))
    have haff := preservesAt_affine B
      (cubeToBoxLinear S₀ !₂[0, 0, m 2] + !₂[S₀.width / 2, 0, S₀.height / 2]) hBdet q
    rw [show (fun q => sig (κ q)) = Knot.stereoInv ∘ fun q =>
      B q + (cubeToBoxLinear S₀ !₂[0, 0, m 2] + !₂[S₀.width / 2, 0, S₀.height / 2]) from
      funext fun q => congrArg Knot.stereoInv (hB q)]
    exact Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 Knot.preserves_stereoInv _) haff
      (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
      ((B.contDiff.add contDiff_const).contMDiff.mdifferentiableAt (n := ∞) (by simp))
  · rw [localClass_eq T.orientation ⟨ψ q, hpatch.mapsTo_interior hq⟩]
    exact (hasSimplexClass_iff_carries (hψc.mono patchInterior_subset)
      (hpatch.injOn.mono patchInterior_subset) isOpen_patchInterior Subset.rfl hq _).2
        (hpatch.carries_of_carries hψ' hM (isFamilyOn_localClass T.orientation hM) hc' hq)

end FiniteTypeFoundations

end
