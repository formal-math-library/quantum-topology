/-
Surgery on bordisms of surfaces, read in the copies of the bordisms in the other part of the library.
-/
import Canon.Bridge.Proofs.Bordism.CollarModel
import Canon.Bridge.Proofs.Export.TQFT.SurgeryCoordinates
import Canon.Export.TQFT.BordismSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgerySymm
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists

/-!
# Surgery on bordisms, read in their copies

Tubes in a bordism, new solid tori and a map of the complements of their cores that keeps
orientation and collars exhibit surgery inside the copies of the bordisms in the other part of the library.
Surgery relative to the boundary and surgery inside the copies have the same results: the closed
solid tori have open tubes, and the new solid tori are run backwards.

## Main results

* `Export.isSurgeryAlong_toOther`
* `Export.IsSurgeryRelBoundary.isSurgeryAlong_openTube`
* `Export.exists_isSurgeryRelBoundary_of_toOther`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology

noncomputable section

namespace Export

variable {X Y : BordismB.ClosedOrientedManifold 2} {W W' : BordismB X Y} {ι : Type} [Finite ι]
  {τ : ι → Circle × ℂ → W.carrier} {σ : ι → Circle × ℂ → W'.carrier}
  {ψ : W.carrier → W'.carrier}

/-- A collar read in the copies has the factors exchanged. -/
theorem eventuallyEq_swap {S : BordismB.ClosedOrientedManifold 2} {c : EuclideanHalfSpace 1 ×
    S.carrier → W.carrier} {c' : EuclideanHalfSpace 1 × S.carrier → W'.carrier} {x : S.carrier}
    (h : ψ ∘ c =ᶠ[𝓝 (0, x)] c') :
    (W'.toOtherDiffeomorph ∘ ψ ∘ W.toOtherDiffeomorph.symm) ∘
        (W.toOtherDiffeomorph ∘ c ∘ Prod.swap) =ᶠ[𝓝 (x, 0)]
      W'.toOtherDiffeomorph ∘ c' ∘ Prod.swap :=
  ((continuous_swap.tendsto (x, (0 : EuclideanHalfSpace 1))).eventually h).mono fun q hq => by
    simp only [comp_apply, Diffeomorph.symm_apply_apply]
    exact congrArg W'.toOtherDiffeomorph hq

/-- The copy of a map that is a collar near a boundary point is open there. -/
theorem nhds_le_map_collar {S : Canon.ClosedOrientedManifold 2}
    {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {f : A → B}
    {c : S.Collar → A} {c' : S.Collar → B} (hc : IsOpenEmbedding c) (hc' : IsOpenEmbedding c')
    {q : S.Collar} (h : f ∘ c =ᶠ[𝓝 q] c') : 𝓝 (f (c q)) ≤ (𝓝 (c q)).map f := by
  rw [show f (c q) = c' q from h.eq_of_nhds, ← hc.map_nhds_eq q, Filter.map_map,
    Filter.map_congr h, hc'.map_nhds_eq]

/-- Tubes, new solid tori and a map of the complements of their cores that keeps orientation and
agrees with the collars near the boundary are surgery inside the copies of the bordisms. -/
theorem isSurgeryAlong_toOther (hτe : ∀ i, IsOpenEmbedding (τ i))
    (hτd : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ (2 + 1)) ∞ (τ i))
    (hτi : ∀ i, range (τ i) ⊆ (𝓡∂ (2 + 1)).interior W.carrier)
    (hτo : ∀ i v, (Manifold.Orientation.euclidean 3).PreservesAt W.orientation
      (τ i ∘ Canon.solidTorusCoord) v)
    (hτj : Pairwise fun i j => Disjoint (range (τ i)) (range (τ j)))
    (hσe : ∀ i, IsOpenEmbedding (σ i))
    (hσd : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ (2 + 1)) ∞ (σ i))
    (hσi : ∀ i, range (σ i) ⊆ (𝓡∂ (2 + 1)).interior W'.carrier)
    (hσj : Pairwise fun i j => Disjoint (range fun z : Circle => σ i (z, 0))
      (range fun z : Circle => σ j (z, 0)))
    (hψ : ContMDiffOn (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ ψ
      (⋃ i, range fun z : Circle => τ i (z, 0))ᶜ)
    (hψi : InjOn ψ (⋃ i, range fun z : Circle => τ i (z, 0))ᶜ)
    (hψe : ψ '' (⋃ i, range fun z : Circle => τ i (z, 0))ᶜ =
      (⋃ i, range fun z : Circle => σ i (z, 0))ᶜ)
    (hψo : ∀ p ∈ (⋃ i, range fun z : Circle => τ i (z, 0))ᶜ,
      W.orientation.PreservesAt W'.orientation ψ p)
    (hψg : ∀ (i : ι) (z : Circle) (x : ℂ), x ≠ 0 →
      ψ (τ i (z, x)) = σ i (Canon.exchangeCircles (z, x)))
    (hin : ∀ x, ψ ∘ W.inCollar =ᶠ[𝓝 (0, x)] W'.inCollar)
    (hout : ∀ y, ψ ∘ W.outCollar =ᶠ[𝓝 (0, y)] W'.outCollar) :
    W.toOther.IsSurgeryAlong W'.toOther (fun i => W.toOtherDiffeomorph ∘ τ i)
      (fun i => W'.toOtherDiffeomorph ∘ σ i)
      (W'.toOtherDiffeomorph ∘ ψ ∘ W.toOtherDiffeomorph.symm) := by
  let Φ := W.toOtherDiffeomorph
  let Φ' := W'.toOtherDiffeomorph
  have hC : ∀ p, Φ p ∈ (⋃ i, Canon.coreCircle (Φ ∘ τ i))ᶜ ↔
      p ∈ (⋃ i, range fun z : Circle => τ i (z, 0))ᶜ := fun p => by
    simp only [mem_compl_iff, mem_iUnion, Canon.coreCircle, mem_range, comp_apply]
    exact not_congr (exists_congr fun i => exists_congr fun z => Φ.injective.eq_iff)
  have hCs : ∀ y, y ∈ (⋃ i, Canon.coreCircle (Φ ∘ τ i))ᶜ ↔
      Φ.symm y ∈ (⋃ i, range fun z : Circle => τ i (z, 0))ᶜ := fun y => by
    rw [← hC, Φ.apply_symm_apply]
  have hint : ∀ (V : BordismB X Y) (r : V.carrier), (𝓡∂ (2 + 1)).IsInteriorPoint r →
      (Canon.collarModel 2).IsInteriorPoint (V.toOtherDiffeomorph r) := fun V r hr =>
    ((V.toOtherDiffeomorph.isLocalDiffeomorph r).isInteriorPoint_iff (by simp)).1 hr
  have hin' : ∀ x, (Φ' ∘ ψ ∘ Φ.symm) ∘ W.toOther.inCollar =ᶠ[𝓝 (x, 0)] W'.toOther.inCollar :=
    fun x => eventuallyEq_swap (hin x)
  have hout' : ∀ y, (Φ' ∘ ψ ∘ Φ.symm) ∘ W.toOther.outCollar =ᶠ[𝓝 (y, 0)]
      W'.toOther.outCollar := fun y => eventuallyEq_swap (hout y)
  refine ⟨⟨⟨fun i => ?_, fun i j hij => ?_, inferInstance⟩, fun i => ?_, fun i => ?_,
    fun i j hij => ?_, fun y hy => ?_, fun y hy y' hy' e => ?_, ?_, fun y hy => ?_,
    fun i z x hx => ?_, fun y _ hb => ?_⟩, fun i => ?_, fun i => ?_, hin', hout'⟩
  · refine Canon.IsOrientedTube.of_preservesOrientationAt
      (Φ.toHomeomorph.isOpenEmbedding.comp (hτe i))
      (fun q => (hτd i q).comp _ _ (Φ.isLocalDiffeomorph _)) rfl fun v => ?_
    rw [← Manifold.Orientation.toOther_euclidean]
    refine (Manifold.Orientation.preservesAt_iff_other (Manifold.Orientation.euclidean 3)
      (BordismB.OverCollarModel.orientation W.carrier W.orientation) _ v).1 ?_
    exact (Manifold.ModelChange.preservesAt_equiv_comp_iff _ _
      (((hτd i _).mdifferentiableAt (by simp)).comp v
        ((Canon.SolidTorus.contMDiff_cover.comp
          Canon.UnknotTube.splitEquiv.contDiff.contMDiff).mdifferentiable (by simp) v))).2
      (hτo i v)
  · exact disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ => disjoint_left.1 (hτj hij)
      ⟨p, rfl⟩ ⟨q, Φ.injective (hq.trans hp.symm)⟩
  · exact Φ'.toHomeomorph.isOpenEmbedding.comp (hσe i)
  · exact fun q => (hσd i q).comp _ _ (Φ'.isLocalDiffeomorph _)
  · exact disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ => disjoint_left.1 (hσj hij)
      ⟨p, rfl⟩ ⟨q, Φ'.injective (hq.trans hp.symm)⟩
  · exact Φ'.contMDiff.contMDiffAt.comp_contMDiffWithinAt y
      ((hψ _ ((hCs y).1 hy)).comp y Φ.symm.contMDiff.contMDiffAt.contMDiffWithinAt fun w hw => (hCs w).1 hw)
  · exact Φ.symm.injective (hψi ((hCs y).1 hy) ((hCs y').1 hy') (Φ'.injective e))
  · ext w
    constructor
    · rintro ⟨y, hy, rfl⟩ hw
      obtain ⟨j, z, hz⟩ := mem_iUnion.1 hw
      exact (hψe.subset ⟨_, (hCs y).1 hy, rfl⟩ :) (mem_iUnion.2 ⟨j, z, Φ'.injective hz⟩)
    · intro hw
      obtain ⟨p, hp, hpw⟩ := hψe.superset (show Φ'.symm w ∈ _ from fun hm => by
        obtain ⟨j, z, hz⟩ := mem_iUnion.1 hm
        exact hw (mem_iUnion.2 ⟨j, z, (congrArg Φ' hz).trans (Φ'.apply_symm_apply w)⟩))
      refine ⟨Φ p, (hC p).2 hp, ?_⟩
      simp only [comp_apply]
      rw [show W.toOtherDiffeomorph.symm (Φ p) = p from Φ.symm_apply_apply p, hpw]
      exact Φ'.apply_symm_apply w
  · obtain ⟨p, rfl⟩ : ∃ p, Φ p = y := ⟨Φ.symm y, Φ.apply_symm_apply y⟩
    have hp : p ∈ (⋃ i, range fun z : Circle => τ i (z, 0))ᶜ :=
      (hC p).1 fun hm => (mem_iUnion.1 hm).elim hy
    have hd : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ p :=
      ((hψ p hp).contMDiffAt ((isClosed_iUnion_of_finite fun i =>
        (isCompact_range ((hτe i).continuous.comp (by fun_prop))).isClosed).isOpen_compl.mem_nhds
          hp)).mdifferentiableAt (by simp)
    refine (Manifold.Orientation.preservesAt_iff_other
      (BordismB.OverCollarModel.orientation W.carrier W.orientation)
      (BordismB.OverCollarModel.orientation W'.carrier W'.orientation) _ _).1 ?_
    refine (Manifold.ModelChange.preservesAt_comp_equiv_symm_iff _ _
      ((Φ'.mdifferentiable (by simp) _).comp p hd)).2 ?_
    exact (Manifold.ModelChange.preservesAt_equiv_comp_iff _ _ hd).2 (hψo p hp)
  · simp only [comp_apply, Diffeomorph.symm_apply_apply]
    exact congrArg Φ' (hψg i z x hx)
  · have hb' : y ∈ (Canon.collarModel 2).boundary W.toOther.carrier := hb
    rw [W.toOther.boundary_eq] at hb'
    rcases hb' with ⟨⟨x, t⟩, ht, rfl⟩ | ⟨⟨x, t⟩, ht, rfl⟩
    · obtain rfl : t = 0 := ht
      exact nhds_le_map_collar W.toOther.isOpenEmbedding_inCollar
        W'.toOther.isOpenEmbedding_inCollar (hin' x)
    · obtain rfl : t = 0 := ht
      exact nhds_le_map_collar W.toOther.isOpenEmbedding_outCollar
        W'.toOther.isOpenEmbedding_outCollar (hout' x)
  · rintro _ ⟨q, rfl⟩
    exact hint W _ (hτi i (mem_range_self q))
  · rintro _ ⟨q, rfl⟩
    exact hint W' _ (hσi i (mem_range_self q))

omit [Finite ι] in
/-- Two angles give one point of the circle when they give one exponential. -/
theorem cexp_eq_of_circleExp_eq {t t' : ℝ} (h : Circle.exp t = Circle.exp t') :
    Complex.exp ((t : ℂ) * Complex.I) = Complex.exp ((t' : ℂ) * Complex.I) :=
  (Canon.circleExp_eq_iff_cexp t t').1 h

omit [Finite ι] in
/-- A smooth orientation preserving map of the open solid torus is a local diffeomorphism into
the interior. -/
theorem isLocalDiffeomorphAt_solidTorus {g : ℝ × ℂ → W.carrier}
    (hs : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) ∞ g (univ ×ˢ Metric.ball (0 : ℂ) 1))
    (ho : ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1,
      coverOrientation.PreservesAt W.orientation g q)
    {q : ℝ × ℂ} (hq : q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) ∞ g q ∧
      (𝓡∂ (2 + 1)).IsInteriorPoint (g q) := by
  have hU : IsOpen ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) :=
    isOpen_univ.prod Metric.isOpen_ball
  obtain ⟨B, hB, -⟩ := ho q hq
  refine ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (by filter_upwards [hU.mem_nhds hq] with y hy using hs.contMDiffAt (hU.mem_nhds hy))
    ⟨fun v w h => B.injective ((hB v).trans (h.trans (hB w).symm)),
      fun w => (B.surjective w).imp fun v hv => (hB v).symm.trans hv⟩,
    ((hs.contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt
      (by simp)).isInteriorPoint_of_surjective_mfderiv
      (fun w => (B.surjective w).imp fun v hv => (hB v).symm.trans hv)
      BoundarylessManifold.isInteriorPoint⟩

omit [Finite ι] in
/-- The open tube of a solid torus is injective. -/
theorem openTube_eq_iff {g : ι → ℝ × ℂ → W.carrier}
    (hg : ∀ i j, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1,
      ∀ q' ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1,
      g i q = g j q' ↔ i = j ∧ q.2 = q'.2 ∧
        Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I))
    (i j : ι) (p p' : Circle × ℂ) :
    openTube (g i) p = openTube (g j) p' ↔ i = j ∧ p = p' := by
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => by rw [h, h']⟩
  obtain ⟨h1, h2, h3⟩ := (hg i j _ (squeeze_mem_ball _ _) _ (squeeze_mem_ball _ _)).1 h
  refine ⟨h1, Prod.ext ?_ (Canon.BorromeanTubes.injective_squeeze one_half_pos.ne' h2)⟩
  rw [← Circle.exp_arg p.1, ← Circle.exp_arg p'.1]
  exact (Canon.circleExp_eq_iff_cexp _ _).2 h3

omit [Finite ι] in
/-- The core of a periodic solid torus is the core circle of its open tube. -/
theorem range_openTube_core {g : ℝ × ℂ → W.carrier}
    (hg : ∀ (t t' : ℝ) (w : ℂ), ‖w‖ < 1 → Circle.exp t = Circle.exp t' → g (t, w) = g (t', w)) :
    (range fun z : Circle => openTube g (z, 0)) = range fun t : ℝ => g (t, 0) := by
  refine Subset.antisymm (range_subset_iff.2 fun z => ⟨Complex.arg (z : ℂ), ?_⟩)
    (range_subset_iff.2 fun t => ⟨Circle.exp t, ?_⟩)
  · simp [openTube, Canon.BorromeanTubes.squeeze_zero]
  · show openTube g (Circle.exp t, 0) = g (t, 0)
    rw [openTube_exp hg, Canon.BorromeanTubes.squeeze_zero]

/-- A point of the plane in polar coordinates. -/
theorem exists_eq_mul_exp {x : ℂ} (hx : x ≠ 0) :
    ∃ r φ : ℝ, 0 < r ∧ r = ‖x‖ ∧ φ = Complex.arg x ∧
      x = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) :=
  ⟨‖x‖, x.arg, norm_pos_iff.2 hx, rfl, rfl, (Complex.norm_mul_exp_arg_mul_I x).symm⟩

omit [Finite ι] in
/-- **Surgery relative to the boundary is surgery inside the copies**, along the open tubes of the
solid tori. -/
theorem IsSurgeryRelBoundary.isSurgeryAlong_openTube {κ : ι → ℝ × ℂ → W.carrier}
    {f : W.carrier → W'.carrier} {ν : ι → ℝ × ℂ → W'.carrier}
    (h : IsSurgeryRelBoundary W W' κ f ν) :
    W.toOther.IsSurgeryAlong W'.toOther (fun i => W.toOtherDiffeomorph ∘ openTube (κ i))
      (fun i => W'.toOtherDiffeomorph ∘ openTube fun q => ν i (-q.1, q.2))
      (W'.toOtherDiffeomorph ∘ f ∘ W.toOtherDiffeomorph.symm) := by
  obtain ⟨⟨⟨hfin, hκs, hκo, hκi⟩, hf, hinj, hor, hνs, hνo, hνi, hcore, hcover, hswap⟩, hint,
    ⟨ε, hε, hin⟩, ⟨ε', hε', hout⟩⟩ := h
  have hball : (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1 ⊆ univ ×ˢ Metric.closedBall (0 : ℂ) 1 :=
    prod_mono le_rfl Metric.ball_subset_closedBall
  have hκi' : ∀ i j, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1,
      ∀ q' ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1,
      κ i q = κ j q' ↔ i = j ∧ q.2 = q'.2 ∧
        Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I) :=
    fun i j q hq q' hq' => hκi i j q (hball hq) q' (hball hq')
  have hmem : ∀ (t : ℝ) (w : ℂ), ‖w‖ < 1 →
      (t, w) ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1 :=
    fun t w hw => ⟨trivial, mem_ball_zero_iff.2 hw⟩
  have hκp : ∀ i (t t' : ℝ) (w : ℂ), ‖w‖ < 1 → Circle.exp t = Circle.exp t' →
      κ i (t, w) = κ i (t', w) := fun i t t' w hw he =>
    (hκi' i i _ (hmem t w hw) _ (hmem t' w hw)).2 ⟨rfl, rfl, cexp_eq_of_circleExp_eq he⟩
  -- the new solid tori run backwards
  let g : ι → ℝ × ℂ → W'.carrier := fun i q => ν i (-q.1, q.2)
  have hgp : ∀ i (t t' : ℝ) (w : ℂ), ‖w‖ < 1 → Circle.exp t = Circle.exp t' →
      g i (t, w) = g i (t', w) := fun i t t' w hw he =>
    (hνi i i _ (hmem _ w hw) _ (hmem _ w hw)).2
      ⟨rfl, rfl, cexp_eq_of_circleExp_eq (by rw [Circle.exp_neg, Circle.exp_neg, he])⟩
  have hgi : ∀ i j, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1,
      ∀ q' ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1,
      g i q = g j q' ↔ i = j ∧ q.2 = q'.2 ∧
        Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I) := by
    intro i j q hq q' hq'
    have hexp : Complex.exp (((-q.1 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-q'.1 : ℝ) : ℂ) * Complex.I) ↔
        Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I) := by
      rw [← Canon.circleExp_eq_iff_cexp, ← Canon.circleExp_eq_iff_cexp, Circle.exp_neg,
        Circle.exp_neg, inv_inj]
    exact (hνi i j (-q.1, q.2) ⟨trivial, hq.2⟩ (-q'.1, q'.2) ⟨trivial, hq'.2⟩).trans
      (and_congr_right fun _ => and_congr_right fun _ => hexp)
  have hκl := fun i (q : ℝ × ℂ) (hq : q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) =>
    isLocalDiffeomorphAt_solidTorus ((hκs i).mono hball) (hκo i) hq
  have hgl : ∀ i, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) ∞ (g i) q ∧
        (𝓡∂ (2 + 1)).IsInteriorPoint (g i q) := fun i q hq =>
    ⟨(((ContinuousLinearEquiv.neg ℝ (M := ℝ)).prodCongr
        (ContinuousLinearEquiv.refl ℝ ℂ)).toDiffeomorph.isLocalDiffeomorph q).comp _ _
        (isLocalDiffeomorphAt_solidTorus (hνs i) (hνo i) (q := (-q.1, q.2))
          ⟨trivial, hq.2⟩).1,
      (isLocalDiffeomorphAt_solidTorus (hνs i) (hνo i) (q := (-q.1, q.2)) ⟨trivial, hq.2⟩).2⟩
  have hτd := fun i => isLocalDiffeomorph_openTube (hκp i) fun q hq => (hκl i q hq).1
  have hσd := fun i => isLocalDiffeomorph_openTube (hgp i) fun q hq => (hgl i q hq).1
  have hC : (⋃ i, range fun z : Circle => openTube (κ i) (z, 0)) =
      Clasper.GraphClasper.tubeCores κ := iUnion_congr fun i => range_openTube_core (hκp i)
  refine isSurgeryAlong_toOther
    (fun i => (hτd i).isLocalHomeomorph.isOpenEmbedding_of_injective
      fun p p' e => ((openTube_eq_iff hκi' i i p p').1 e).2)
    hτd (fun i => range_subset_iff.2 fun p => (hκl i _ (squeeze_mem_ball _ p.2)).2)
    (fun i v => preservesAt_openTube_solidTorusCoord (hκp i) (fun q hq => (hκl i q hq).1)
      (hκo i) v)
    (fun i j hij => disjoint_left.2 fun _ ⟨p, hp⟩ ⟨p', hp'⟩ =>
      hij ((openTube_eq_iff hκi' i j p p').1 (hp.trans hp'.symm)).1)
    (fun i => (hσd i).isLocalHomeomorph.isOpenEmbedding_of_injective
      fun p p' e => ((openTube_eq_iff hgi i i p p').1 e).2)
    hσd (fun i => range_subset_iff.2 fun p => (hgl i _ (squeeze_mem_ball _ p.2)).2)
    (fun i j hij => disjoint_left.2 fun _ ⟨p, hp⟩ ⟨p', hp'⟩ =>
      hij ((openTube_eq_iff hgi i j _ _).1 (hp.trans hp'.symm)).1)
    (hC ▸ hf) (hC ▸ hinj) ?_ (hC ▸ hor) (fun i z x hx => ?_) (fun x => ?_) fun y => ?_
  · rw [hC]
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨p, hp, rfl⟩ hm
      obtain ⟨j, z, hz⟩ := mem_iUnion.1 hm
      refine hcore j (-Complex.arg (z : ℂ)) ?_
      refine ⟨p, hp, ?_⟩
      simpa [openTube, Canon.BorromeanTubes.squeeze_zero] using hz.symm
    · rcases hcover.ge (mem_univ y) with hy' | hy'
      · exact hy'
      obtain ⟨j, ⟨s, w⟩, hw, rfl⟩ := mem_iUnion.1 hy'
      by_cases hw0 : w = 0
      · subst hw0
        refine (hy (mem_iUnion.2 ⟨j, Circle.exp (-s), ?_⟩)).elim
        show openTube (g j) (Circle.exp (-s), 0) = _
        rw [openTube_exp (hgp j), Canon.BorromeanTubes.squeeze_zero]
        simp [g]
      · obtain ⟨r, t, hr, hrn, -, rfl⟩ := exists_eq_mul_exp hw0
        have hr1 : r < 1 := hrn ▸ mem_ball_zero_iff.1 hw.2
        have hr' : ‖(r : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)‖ = r := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hr, mul_one]
        refine ⟨κ j (t, (r : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)), fun hm => ?_, ?_⟩
        · obtain ⟨l, u, hu⟩ := mem_iUnion.1 hm
          have h2 := ((hκi' l j _ (hmem u 0 (by simp)) _ (hmem t _ (hr'.trans_lt hr1))).1 hu).2.1
          exact hr.ne' (by simpa [hr'] using (congrArg (‖·‖) h2).symm)
        · rw [hswap j t (-s) r ⟨hr, hr1⟩, neg_neg]
  · obtain ⟨r, φ, hr, hrn, hφ, hxe⟩ := exists_eq_mul_exp hx
    set c : ℝ := 1 / 2 * (√(1 + r ^ 2))⁻¹ with hc
    have hc0 : 0 < c := by positivity
    have hsx : ∀ u : ℂ, ‖u‖ = r → Canon.BorromeanTubes.squeeze (1 / 2) u = (c : ℂ) * u :=
      fun u hu => by
        simp [Canon.BorromeanTubes.squeeze, OpenPartialHomeomorph.univUnitBall_apply, hc, hu,
          Complex.real_smul, mul_assoc]
    have hr1 : c * r < 1 := by
      have := norm_squeeze_lt_one x
      rwa [hsx x hrn.symm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0,
        ← hrn] at this
    obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
    show f (openTube (κ i) (Circle.exp t, x)) = openTube (g i) (_, _)
    rw [openTube_exp (hκp i), hsx x hrn.symm]
    show _ = openTube (g i) (Circle.exp x.arg, (‖x‖ : ℂ) * Circle.exp t)
    rw [openTube_exp (hgp i), ← hrn, ← hφ, hsx _ (by simp [abs_of_pos hr])]
    have e1 : (c : ℂ) * x = ((c * r : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
      rw [hxe]; push_cast; ring
    rw [e1, hswap i t φ (c * r) ⟨by positivity, hr1⟩]
    refine congrArg (fun w => ν i (-φ, w)) ?_
    push_cast
    ring
  · have hc : Continuous fun q : EuclideanHalfSpace 1 × X.carrier => q.1.1 0 := by fun_prop
    filter_upwards [hc.continuousAt (Iio_mem_nhds (show ((0 : EuclideanHalfSpace 1).1 0) < ε from
      hε))] with q hq using hin q hq
  · have hc : Continuous fun q : EuclideanHalfSpace 1 × Y.carrier => q.1.1 0 := by fun_prop
    filter_upwards [hc.continuousAt (Iio_mem_nhds (show ((0 : EuclideanHalfSpace 1).1 0) < ε' from
      hε'))] with q hq using hout q hq

omit [Finite ι] in
/-- The collars that agree near every point of the end agree in a band about it. -/
theorem exists_pos_forall_lt {S : BordismB.ClosedOrientedManifold 2}
    {c : EuclideanHalfSpace 1 × S.carrier → W.carrier}
    {c' : EuclideanHalfSpace 1 × S.carrier → W'.carrier}
    (h : ∀ x, ψ ∘ c =ᶠ[𝓝 (0, x)] c') :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × S.carrier, q.1.1 0 < ε → ψ (c q) = c' q := by
  have hev : ∀ᶠ a in 𝓝 (0 : EuclideanHalfSpace 1), ∀ x ∈ (univ : Set S.carrier),
      ψ (c (a, x)) = c' (a, x) :=
    isCompact_univ.eventually_forall_of_forall_eventually fun x _ => h x
  obtain ⟨u, hu, hsub⟩ := (mem_nhds_induced _ _ _).1 hev
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hu
  refine ⟨ε, hε, fun q hq => hsub (show q.1.1 ∈ u from hball ?_) q.2 (mem_univ _)⟩
  have h0 : (0 : ℝ) ≤ q.1.1 0 := q.1.2
  rw [Metric.mem_ball, dist_eq_norm, show ((0 : EuclideanHalfSpace 1).1) = 0 from rfl, sub_zero]
  calc ‖q.1.1‖ = ‖q.1.1‖ := rfl
    _ = q.1.1 0 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
          Real.sqrt_sq h0]
    _ < ε := hq

/-- **Surgery inside the copies is surgery relative to the boundary**, along the tubes read on
`ℝ × ℂ`. -/
theorem exists_isSurgeryRelBoundary_of_toOther {τ : ι → Circle × ℂ → W.toOther.carrier}
    {σ : ι → Circle × ℂ → W'.toOther.carrier} {ψ : W.toOther.carrier → W'.toOther.carrier}
    (h : W.toOther.IsSurgeryAlong W'.toOther τ σ ψ) :
    ∃ (κ : ι → ℝ × ℂ → W.carrier) (f : W.carrier → W'.carrier) (ν : ι → ℝ × ℂ → W'.carrier),
      IsSurgeryRelBoundary W W' κ f ν := by
  let Φ := W.toOtherDiffeomorph
  let Φ' := W'.toOtherDiffeomorph
  have hg := h.gluing
  have hloc : ∀ (V : BordismB X Y) (χ : Circle × ℂ → V.toOther.carrier),
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Canon.collarModel 2) ∞ χ → ∀ q : ℝ × ℂ,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (Canon.collarModel 2) ∞
        (fun y : ℝ × ℂ => χ (Circle.exp y.1, y.2)) q := fun V χ hχ q => by
    have h' := ((Knot.isLocalDiffeomorphAt_circleExp q.1).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph q.2)).comp (Canon.collarModel 2)
        V.toOther.carrier (f := Prod.map Circle.exp id) (hχ _)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h'
    exact h'
  have hori : ∀ (V : BordismB X Y) (χ : Circle × ℂ → V.toOther.carrier) (K : Set V.toOther.carrier),
      Canon.IsOrientedTube V.toOther.orientation K χ → ∀ q : ℝ × ℂ,
      coverOrientation.PreservesAt V.orientation
        (fun y : ℝ × ℂ => V.toOtherDiffeomorph.symm (χ (Circle.exp y.1, y.2))) q :=
    fun V χ K hχ q => by
    have h1 : coverOrientation.PreservesAt
        (BordismB.OverCollarModel.orientation V.carrier V.orientation)
        (fun y : ℝ × ℂ => χ (Circle.exp y.1, y.2)) q := by
      refine preservesAt_comp_cover (P := V.toOther.carrier) hχ.isLocalDiffeomorph (fun v => ?_) q
      have h2 := hχ.preservesOrientationAt_coord v
      rw [← Manifold.Orientation.toOther_euclidean] at h2
      exact (Manifold.Orientation.preservesAt_iff_other _ _ _ v).2 h2
    refine (Manifold.ModelChange.preservesAt_equiv_comp_iff (M := V.carrier)
      (BordismB.contMDiffOn_collarHomeomorph_symm 1)
      (BordismB.contMDiffOn_collarHomeomorph_symm_symm 1)
      (h := BordismB.chartAt_mem_collarHomeomorph_source V.carrier) ?_).1 ?_
    · exact ((V.toOtherDiffeomorph.symm.mdifferentiable (by simp) _).comp q
        ((hloc V χ hχ.isLocalDiffeomorph q).mdifferentiableAt (by simp)))
    · exact h1.congr_of_eventuallyEq (Eventually.of_forall fun y =>
        (V.toOtherDiffeomorph.apply_symm_apply _))
  have hC : ∀ p, p ∈ (Clasper.GraphClasper.tubeCores
      fun i (q : ℝ × ℂ) => Φ.symm (τ i (Circle.exp q.1, q.2)))ᶜ ↔
      Φ p ∈ (⋃ i, Canon.coreCircle (τ i))ᶜ := fun p => by
    simp only [mem_compl_iff, Clasper.GraphClasper.tubeCores, mem_iUnion, Canon.coreCircle,
      mem_range]
    refine not_congr (exists_congr fun i => ⟨fun ⟨t, ht⟩ => ⟨Circle.exp t, ?_⟩,
      fun ⟨z, hz⟩ => ⟨Complex.arg (z : ℂ), ?_⟩⟩)
    · rw [← ht, Φ.apply_symm_apply]
    · rw [Circle.exp_arg, hz, Φ.symm_apply_apply]
  refine ⟨fun i q => Φ.symm (τ i (Circle.exp q.1, q.2)), Φ'.symm ∘ ψ ∘ Φ,
    fun i q => Φ'.symm (σ i (Circle.exp (-q.1), q.2)), ⟨?_, ?_⟩, fun i t => ?_, ?_, ?_⟩
  · refine ⟨inferInstance, fun i q _ => ?_, fun i q _ => hori W (τ i) _ (hg.link.tube i) q,
      fun i j q _ q' _ => ?_⟩
    · exact (Φ.symm.contMDiff.contMDiffAt.comp q
        (hloc W (τ i) (hg.link.tube i).isLocalDiffeomorph q).contMDiffAt).contMDiffWithinAt
    · constructor
      · intro hq
        have hq' := Φ.symm.injective hq
        have hij : i = j := by
          by_contra hne
          exact disjoint_left.1 (hg.link.disjoint hne) ⟨_, rfl⟩ ⟨_, hq'.symm⟩
        subst hij
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hg.link.tube i).isOpenEmbedding.injective hq')
        exact ⟨rfl, h2, cexp_eq_of_circleExp_eq h1⟩
      · rintro ⟨rfl, h2, h3⟩
        exact congrArg (fun p => Φ.symm (τ i p))
          (Prod.ext ((Canon.circleExp_eq_iff_cexp _ _).2 h3) h2)
  · have hσ := h.isFramedLinkTubes_newTube
    have hν : ∀ i (q : ℝ × ℂ),
        Φ'.symm (σ i (Circle.exp (-q.1), q.2)) =
          Φ'.symm ((σ i ∘ Canon.discConj) (Circle.exp (cylinderFlip q).1, (cylinderFlip q).2)) :=
      fun i q => congrArg Φ'.symm (congrArg (σ i)
        (Prod.ext rfl (Complex.conj_conj q.2).symm))
    refine ⟨fun p hp => ?_, fun p hp p' hp' e => ?_, fun p hp => ?_, fun i q _ => ?_,
      fun i q _ => ?_, fun i j q _ q' _ => ?_, fun i s => ?_, ?_, fun i t φ r hr => ?_⟩
    · exact (Φ'.symm.contMDiff.contMDiffAt.comp_contMDiffWithinAt p
        ((hg.contMDiffOn _ ((hC p).1 hp)).comp p Φ.contMDiff.contMDiffAt.contMDiffWithinAt
          fun w hw => (hC w).1 hw))
    · exact Φ.injective (hg.injOn ((hC p).1 hp) ((hC p').1 hp') (Φ'.symm.injective e))
    · have hp' := (hC p).1 hp
      have hd : MDifferentiableAt (Canon.collarModel 2) (Canon.collarModel 2) ψ (Φ p) :=
        (h.isLocalDiffeomorphAt hp').mdifferentiableAt (by simp)
      have h1 : (BordismB.OverCollarModel.orientation W.carrier W.orientation).PreservesAt
          (BordismB.OverCollarModel.orientation W'.carrier W'.orientation) ψ (Φ p) :=
        (Manifold.Orientation.preservesAt_iff_other _ _ _ _).2
          (hg.orientation _ fun i hi => hp' (mem_iUnion.2 ⟨i, hi⟩))
      have hd' : MDifferentiableAt (𝓡∂ (2 + 1)) (Canon.collarModel 2) (ψ ∘ Φ) p :=
        hd.comp p (Φ.mdifferentiable (by simp) p)
      refine (Manifold.ModelChange.preservesAt_equiv_comp_iff (M := W'.carrier)
        (BordismB.contMDiffOn_collarHomeomorph_symm 1)
        (BordismB.contMDiffOn_collarHomeomorph_symm_symm 1)
        (h := BordismB.chartAt_mem_collarHomeomorph_source W'.carrier)
        ((Φ'.symm.mdifferentiable (by simp) _).comp p hd')).1 ?_
      refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq (f := ψ ∘ Φ) ?_
        (Eventually.of_forall fun w => Φ'.apply_symm_apply _)
      exact Manifold.Orientation.PreservesAt.comp (g := ψ) (f := Φ) h1
        (Manifold.ModelChange.preserves_equiv _ _ _ p) hd (Φ.mdifferentiable (by simp) p)
    · exact (((Φ'.symm.contMDiff.contMDiffAt.comp _
        ((hloc W' (σ i) (hg.newTube_isLocalDiffeomorph i) (-q.1, q.2)).contMDiffAt)).comp q
        ((contDiff_fst.neg.prodMk contDiff_snd).contMDiff (x := q)))).contMDiffWithinAt
    · refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq
        (Manifold.Orientation.PreservesAt.comp (f := cylinderFlip)
          (hori W' (σ i ∘ Canon.discConj) _ (hσ.tube i) (cylinderFlip q))
          (preservesAt_cylinderFlip q)
          (((Φ'.symm.mdifferentiable (by simp) _).comp _
            ((hloc W' _ (hσ.tube i).isLocalDiffeomorph (cylinderFlip q)).mdifferentiableAt
              (by simp))))
          cylinderFlip.differentiableAt.mdifferentiableAt)
        (Eventually.of_forall fun y => (hν i y).symm)
    · constructor
      · intro hq
        have hq' := Φ'.symm.injective hq
        have hij : i = j := by
          by_contra hne
          refine disjoint_left.1 (hσ.disjoint hne)
            ⟨Canon.discConj (Circle.exp (-q.1), q.2), rfl⟩
            ⟨Canon.discConj (Circle.exp (-q'.1), q'.2), ?_⟩
          simp only [comp_apply]
          rw [show ∀ y, Canon.discConj (Canon.discConj y) = y from fun y =>
            Prod.ext rfl (Complex.conj_conj y.2),
            show ∀ y, Canon.discConj (Canon.discConj y) = y from fun y =>
            Prod.ext rfl (Complex.conj_conj y.2)]
          exact hq'.symm
        subst hij
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hg.newTube_isOpenEmbedding i).injective hq')
        refine ⟨rfl, h2, cexp_eq_of_circleExp_eq ?_⟩
        simpa [Circle.exp_neg] using h1
      · rintro ⟨rfl, h2, h3⟩
        refine congrArg (fun p => Φ'.symm (σ i p)) (Prod.ext ?_ h2)
        rw [Circle.exp_neg, Circle.exp_neg, (Canon.circleExp_eq_iff_cexp _ _).2 h3]
    · rintro ⟨p, hp, e⟩
      exact (hg.image_compl.subset ⟨Φ p, (hC p).1 hp, Φ'.symm.injective e⟩)
        (mem_iUnion.2 ⟨i, Circle.exp (-s), rfl⟩)
    · refine eq_univ_of_forall fun y => ?_
      by_cases hy : Φ' y ∈ ⋃ i, Canon.coreCircle (σ i)
      · obtain ⟨i, z, hz⟩ := mem_iUnion.1 hy
        refine Or.inr (mem_iUnion.2 ⟨i, (-Complex.arg (z : ℂ), 0),
          ⟨trivial, Metric.mem_ball_self one_pos⟩, ?_⟩)
        simp only [neg_neg, Circle.exp_arg]
        exact (congrArg Φ'.symm hz).trans (Φ'.symm_apply_apply y)
      · obtain ⟨p, hp, hp'⟩ := hg.image_compl.superset hy
        refine Or.inl ⟨Φ.symm p, (hC _).2 (by rwa [Φ.apply_symm_apply]), ?_⟩
        simp only [comp_apply, Φ.apply_symm_apply, hp', Φ'.symm_apply_apply]
    · simp only [comp_apply, Φ.apply_symm_apply, neg_neg]
      rw [hg.gluing i _ _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.1.ne') (Complex.exp_ne_zero _)),
        Canon.exchangeCircles_exp t φ r hr.1]
  · have hi : (Canon.collarModel 2).IsInteriorPoint (τ i (Circle.exp t, 0)) :=
      h.range_subset i (mem_range_self _)
    exact ((Φ.symm.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).1 hi
  · refine exists_pos_forall_lt fun x => ?_
    filter_upwards [(continuous_swap.tendsto ((0 : EuclideanHalfSpace 1), x)).eventually
      (h.comp_inCollar x)] with q hq
    exact (congrArg Φ'.symm hq).trans (Φ'.symm_apply_apply _)
  · refine exists_pos_forall_lt fun x => ?_
    filter_upwards [(continuous_swap.tendsto ((0 : EuclideanHalfSpace 1), x)).eventually
      (h.comp_outCollar x)] with q hq
    exact (congrArg Φ'.symm hq).trans (Φ'.symm_apply_apply _)

end Export
