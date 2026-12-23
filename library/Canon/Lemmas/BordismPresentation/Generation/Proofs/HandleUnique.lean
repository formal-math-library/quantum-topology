/-
Handles of index zero and one are unique up to diffeomorphisms of the ends.
-/
import Canon.Lemmas.BordismPresentation.Generation.Assembly.HandleClasses
import Canon.Lemmas.BordismPresentation.Generation.Handle.FootSigns
import Canon.Lemmas.BordismPresentation.Generation.Handle.ZeroBall
import Canon.Lemmas.BordismPresentation.Generation.Proofs.HandleEnds
import Canon.Lemmas.BordismPresentation.Generation.Proofs.SurfaceDiscPairs

/-!
# Uniqueness of handles

Two handles of index zero on one surface differ by a diffeomorphism of the outgoing end; two
handles of index one whose feet lie in the same components differ by diffeomorphisms of both
ends.  The feet are first made equal by a diffeomorphism of the surface, which is possible as the
feet of each handle have opposite signs; then the handles are homeomorphic relative to the
incoming end and the homeomorphism is smoothed.  On the ball of a handle of index zero, which
does not meet that end, the orientation is adjusted by a reflection of the parameters.

## Main results

* `BordismPresentation.Handle.exists_eq_comp_of_isZeroHandle`: index zero.
* `BordismPresentation.Handle.exists_eq_comp_of_isOneHandle`: index one.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric CategoryTheory BordismB Filter
open BordismPresentation.Generation
open Manifold (halfLineMk halfLineCoord)

noncomputable section

namespace BordismPresentation.Handle

variable {L M M' : ClosedOrientedManifold 2}

/-- The reflection of space keeps the norm. -/
theorem norm_boxFlip (x : EuclideanSpace ℝ (Fin 3)) : ‖boxFlip x‖ = ‖x‖ := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, boxFlip, boxPoint, boxTail]

/-- Feet parameters can be chosen so that the first foot is positive and the second is not. -/
theorem IsOneHandle.exists_oriented {W : BordismB L M}
    {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier} (hW : IsOneHandle W d) :
    ∃ d₁ : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier, IsOneHandle W d₁ ∧
      (∀ i, d₁ i 0 = d i 0) ∧
      ∀ i, (Manifold.Orientation.euclidean 2).Preserves L.orientation (d₁ i) ↔ i = false := by
  suffices key : ∀ d₁, IsOneHandle W d₁ →
      (Manifold.Orientation.euclidean 2).Preserves L.orientation (d₁ false) →
      ∀ i, (Manifold.Orientation.euclidean 2).Preserves L.orientation (d₁ i) ↔ i = false by
    rcases preserves_or_preserves_comp_reflectPlane L.orientation
      (hW.1.isLocalDiffeomorph false) with h | h
    · exact ⟨d, hW, fun _ => rfl, key d hW h⟩
    · have hW₁ := hW.comp_equiv Canon.Cone.reflectPlane norm_reflectPlane
      exact ⟨_, hW₁, fun i => congrArg (d i) (map_zero _), key _ hW₁ h⟩
  intro d₁ h₁ h i
  cases i
  · simpa using h
  · simp only [Bool.true_eq_false, iff_false]
    exact fun h' => h₁.not_preservesAt_both
      ⟨Manifold.Orientation.preserves_iff_forall_preservesAt.1 h 0,
        Manifold.Orientation.preserves_iff_forall_preservesAt.1 h' 0⟩

/-- **Uniqueness of handles of index one.**  Two handles of index one on one surface with the
centres of corresponding feet in one component differ by classes of diffeomorphisms of the
ends. -/
theorem exists_eq_comp_of_isOneHandle (W : BordismB L M) (W' : BordismB L M')
    (d d' : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier) (hW : IsOneHandle W d)
    (hW' : IsOneHandle W' d') (hcomp : ∀ i, d' i 0 ∈ connectedComponent (d i 0)) :
    ∃ (p : L ⟶ L) (q : M ⟶ M'), diffeoClasses 2 p ∧ diffeoClasses 2 q ∧
      (Hom.mk W' : L ⟶ M') = p ≫ (Hom.mk W : L ⟶ M) ≫ q := by
  obtain ⟨d₁, h₁, hd₁, hs₁⟩ := hW.exists_oriented
  obtain ⟨d₂, h₂, hd₂, hs₂⟩ := hW'.exists_oriented
  obtain ⟨a, ha, hae⟩ := exists_diffeomorph_eqOn_discPairs h₁.1 h₂.1
    (Diffeomorph.refl (𝓡 2) L.carrier ∞) (preserves_refl L)
    (fun i => by simpa [hd₁, hd₂] using hcomp i) fun i => (hs₁ i).trans (hs₂ i).symm
  set W'' := (W'.relabelOut (Diffeomorph.refl (𝓡 2) M'.carrier ∞)
    (preserves_refl M')).relabelIn a ha with hW''
  have h₂' := h₂.relabel a ha (Diffeomorph.refl (𝓡 2) M'.carrier ∞) (preserves_refl M')
  obtain ⟨ψ, hψ⟩ := h₁.exists_homeomorph h₂' fun i v hv => by
    rw [comp_apply, ← hae i v hv, a.symm_apply_apply]
  obtain ⟨q, hq, e⟩ := exists_eq_comp_of_homeomorph ψ hψ h₁.exists_inEnd_mem_connectedComponent
  have e' : @Eq (L ⟶ M') (Hom.mk W'')
      ((Hom.ofDiffeo a ha : L ⟶ L) ≫ (Hom.mk W' : L ⟶ M')) := by
    rw [hW'', ← Hom.ofDiffeo_comp_mk, ← Hom.mk_comp_ofDiffeo, Hom.ofDiffeo_refl]
    exact congrArg (fun x : L ⟶ M' => (Hom.ofDiffeo a ha : L ⟶ L) ≫ x)
      (Category.comp_id (Hom.mk W' : L ⟶ M'))
  refine ⟨Hom.ofDiffeo a.symm (preserves_symm a ha), q, diffeoClasses.ofDiffeo _ _, hq, ?_⟩
  rw [← e, e', ← Category.assoc]
  rw [show (Hom.ofDiffeo a.symm (preserves_symm a ha) : L ⟶ L) ≫ Hom.ofDiffeo a ha = 𝟙 L from
    (Hom.ofDiffeo_comp_ofDiffeo _ _ _ _).trans (by simp only [Diffeomorph.symm_trans_self]; rfl),
    Category.id_comp]

/-- **Uniqueness of handles of index zero.**  Two handles of index zero on one surface differ by
the class of a diffeomorphism of the outgoing ends. -/
theorem exists_eq_comp_of_isZeroHandle (W : BordismB L M) (W' : BordismB L M')
    (hW : IsZeroHandle W) (hW' : IsZeroHandle W') :
    ∃ q : M ⟶ M', diffeoClasses 2 q ∧ (Hom.mk W' : L ⟶ M') = (Hom.mk W : L ⟶ M) ≫ q := by
  obtain ⟨c, b, hc, hb, hbi, hcb⟩ := hW
  obtain ⟨c', b', hc', hb', hbi', hcb'⟩ := hW'
  -- the two parametrisations of the balls on the open ball
  let v₀ : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  let f : EuclideanSpace ℝ (Fin 3) → W.carrier := extend Subtype.val b fun _ => b v₀
  let f' : EuclideanSpace ℝ (Fin 3) → W'.carrier := extend Subtype.val b' fun _ => b' v₀
  have hf : ∀ y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, f y = b y :=
    fun y => Subtype.val_injective.extend_apply _ _ y
  have hf' : ∀ y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, f' y = b' y :=
    fun y => Subtype.val_injective.extend_apply _ _ y
  have hfc : ContinuousOn f (ball 0 1) := by
    refine ContinuousOn.mono ?_ ball_subset_closedBall
    rw [continuousOn_iff_continuous_domRestrict]
    exact hb.congr fun y => (hf y).symm
  have hfc' : ContinuousOn f' (ball 0 1) := by
    refine ContinuousOn.mono ?_ ball_subset_closedBall
    rw [continuousOn_iff_continuous_domRestrict]
    exact hb'.congr fun y => (hf' y).symm
  have hfi : InjOn f (ball 0 1) := fun y hy y' hy' h => by
    rw [hf ⟨y, ball_subset_closedBall hy⟩, hf ⟨y', ball_subset_closedBall hy'⟩] at h
    exact congrArg Subtype.val (hbi h)
  have hfi' : InjOn f' (ball 0 1) := fun y hy y' hy' h => by
    rw [hf' ⟨y, ball_subset_closedBall hy⟩, hf' ⟨y', ball_subset_closedBall hy'⟩] at h
    exact congrArg Subtype.val (hbi' h)
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    mem_ball_self one_pos
  obtain ⟨s, hs⟩ := Manifold.Orientation.exists_hasLocalSign (by norm_num) W.orientation
    isOpen_ball hfc hfi h0
  obtain ⟨s', hs'⟩ := Manifold.Orientation.exists_hasLocalSign (by norm_num) W'.orientation
    isOpen_ball hfc' hfi' h0
  -- parameters of the second ball with the sign of the first
  obtain ⟨ρ, hρ, hsρ⟩ : ∃ ρ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ y, ‖ρ y‖ = ‖y‖) ∧ W'.orientation.HasLocalSign (f' ∘ ρ) 0 s := by
    by_cases hss : s' = s
    · exact ⟨ContinuousLinearEquiv.refl ℝ _, fun _ => rfl, hss ▸ hs'⟩
    · refine ⟨boxFlip, norm_boxFlip, ?_⟩
      have h := Manifold.Orientation.HasLocalSign.comp_linear_add (f := f') (y := 0) (s := s')
        boxFlip 0 (d := -1) (Or.inr ⟨rfl, det_boxFlip_neg⟩) (by simpa using hs')
      have hs1 : -1 * s' = s := by
        rcases hs.eq_one_or_neg_one with h1 | h1 <;>
          rcases hs'.eq_one_or_neg_one with h2 | h2 <;> omega
      simpa [Function.comp_def, hs1] using h
  let r : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ρ.toHomeomorph.subtype fun y => by simp [hρ]
  obtain ⟨ψ, hψ, hψb⟩ := exists_homeomorph_of_isCompl hc hb hbi hcb hc' hb' hbi' hcb' r
  let K : Set W.carrier := b '' {y | ‖(y : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 / 2}
  have hK : IsClosed K := (((isClosed_le (continuous_subtype_val.norm) continuous_const).isCompact
    ).image hb).isClosed
  obtain ⟨g, Φ, ψ₁, ε, hε, hψK, hin, hout⟩ := exists_diffeomorph_of_homeomorph ψ hψ hK
    (by
      rintro _ ⟨y, hy, rfl⟩
      exact (isInteriorPoint_ball_iff hc hb hbi hcb y).2
        (lt_of_le_of_lt (show ‖(y : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 / 2 from hy) (by norm_num)))
  have hloc : ∀ w, IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ Φ w := Φ.isLocalDiffeomorph
  -- near the centre the straightened homeomorphism is the second parametrisation
  have hs₁ : W'.orientation.HasLocalSign (ψ₁ ∘ f) 0 s := by
    refine hsρ.congr ?_
    filter_upwards [ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 3))
      (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy
    have hy1 : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall hy)
    show f' (ρ y) = ψ₁ (f y)
    rw [hf ⟨y, hy1⟩, hψK ⟨⟨y, hy1⟩, (mem_ball_zero_iff.1 hy).le, rfl⟩, hψb]
    exact hf' (r ⟨y, hy1⟩)
  have hc₁ : ContinuousOn (ψ₁ ∘ f) (ball 0 1) := ψ₁.continuous.comp_continuousOn hfc
  have hi₁ : InjOn (ψ₁ ∘ f) (ball 0 1) := ψ₁.injective.comp_injOn hfi
  -- a point of the ball near the outgoing end
  obtain ⟨y, hy⟩ := exists_outCollar_mem_ball hc hb hbi hcb
  let t : EuclideanHalfSpace 1 := halfLineMk (ε / 2)
  have ht : halfLineCoord t = ε / 2 := Manifold.halfLineCoord_mk_of_nonneg (by linarith)
  obtain ⟨v, hv⟩ := hy t
  have hvint : (𝓡∂ 3).IsInteriorPoint (b v) := by
    rw [hv, (𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint]
    intro hbd
    have hbd' : W.outCollar (t, y) ∈ (𝓡∂ 3).boundary W.carrier := hbd
    rw [W.boundary_eq] at hbd'
    rcases hbd' with ⟨p, -, hp⟩ | ⟨p, hp0, hp⟩
    · exact Set.disjoint_left.1 W.disjoint_range ⟨p, hp⟩ ⟨_, rfl⟩
    · rw [W.injective_outCollar hp] at hp0
      have : halfLineCoord t = 0 := hp0
      linarith
  have hv1 : ‖(v : EuclideanSpace ℝ (Fin 3))‖ < 1 :=
    (isInteriorPoint_ball_iff hc hb hbi hcb v).1 hvint
  have hv' : (v : EuclideanSpace ℝ (Fin 3)) ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    mem_ball_zero_iff.2 hv1
  have hball : IsPreconnected (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_ball _ _).isPreconnected
  have hsv : W.orientation.HasLocalSign f v s :=
    hs.of_isPreconnected (by norm_num) isOpen_ball hfc hfi hball subset_rfl h0 hv'
  have hsv₁ : W'.orientation.HasLocalSign (Φ ∘ f) v s := by
    refine (hs₁.of_isPreconnected (by norm_num) isOpen_ball hc₁ hi₁ hball subset_rfl h0 hv'
      ).congr ?_
    have hN : W.outCollar '' {p | halfLineCoord p.1 < ε} ∈ 𝓝 (f v) := by
      refine (W.isOpenEmbedding_outCollar.isOpenMap _ (isOpen_lt
        (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const)).mem_nhds ?_
      rw [hf, hv]
      exact ⟨(t, y), show halfLineCoord t < ε by linarith, rfl⟩
    filter_upwards [(hfc.continuousAt (isOpen_ball.mem_nhds hv')).eventually hN] with z hz
    obtain ⟨p, hp, hpz⟩ := hz
    show ψ₁ (f z) = Φ (f z)
    rw [← hpz, (hout p hp).2, (hout p hp).1]
  have hpres : W.orientation.PreservesAt W'.orientation Φ (b v) := by
    rcases Manifold.Orientation.preservesAt_or_neg W.orientation W'.orientation
      ((hloc (b v)).mfderivToContinuousLinearEquiv (by simp)).bijective with h | h
    · exact h
    · have h₂ : (-W'.orientation).HasLocalSign (Φ ∘ f) v s :=
        hsv.comp_preservesAt isOpen_ball hfc hfi hv' (hloc _) (by rwa [hf])
      have h₃ := h₂.neg
      rw [Manifold.Orientation.neg_neg] at h₃
      have := hsv₁.unique isOpen_ball (Φ.continuous.comp_continuousOn hfc)
        (Φ.injective.comp_injOn hfi) hv' h₃
      rcases hs.eq_one_or_neg_one with h1 | h1 <;> omega
  have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  have hrange : IsPreconnected (range b) := isPreconnected_range hb
  have hΦ : W.orientation.Preserves W'.orientation Φ :=
    Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun w => by
      have hw : w ∈ range c ∪ range b := by
        rw [show range c ∪ range b = univ from hcb.sup_eq_top]
        exact mem_univ w
      rcases hw with ⟨p, rfl⟩ | ⟨u, rfl⟩
      · exact preservesAt_of_inEnd_mem_connectedComponent hε (fun p hp => (hin p hp).1)
          (hc.inEnd_mem_connectedComponent p)
      · exact hpres.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
          hrange (fun w _ => hloc w) (mem_range_self v) (mem_range_self u)
  obtain ⟨hg, e⟩ := mk_eq_comp_ofDiffeo hε (fun p hp => (hin p hp).1)
    (fun p hp => (hout p hp).1) hΦ
  exact ⟨_, diffeoClasses.ofDiffeo g hg, e⟩

end BordismPresentation.Handle

end
