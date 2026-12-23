/-
The belt of a separating handle is the only circle of its surface which bounds in the handle.
-/
import Canon.Bridge.Proofs.Surface.CurveGraph.MinimalPosition
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.BeltUnique.Apart
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.BeltUnique.Arcs
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.BeltUnique.Flip
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.BeltUnique.Height
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardAction.Homotopy
import Canon.Lemmas.Surface.LoopHomotopicCircle
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover

/-!
# The uniqueness of the belt

When the feet of a handle of index one lie in distinct components of the incoming surface, an
embedded circle in the component of the belt in the outgoing surface which is null-homotopic in
the handle is null-homotopic in the surface or it is the belt, up to homotopy and reversal.  Among
curves in minimal position with the belt, such a curve has an arc on one side which is homotopic in
the handle into the middle disc; with an arc of the belt it makes a circle apart from the belt,
hence the belt, and this crosses the curve less often.

## Main results

* `BordismPresentation.Handle.IsHandlePieces.nullhomotopic_or_sameCircle_of_outEnd`: the
  uniqueness.
-/

open scoped Manifold ContDiff unitInterval Topology Real
open Set Function Metric Topology BordismB Surface
open BordismPresentation.Surgery (SameCircle Apart)
open Canon (SimpleClosedCurve)

noncomputable section

namespace BordismPresentation

/-- Circles whose readings on the line are freely homotopic up to direction are the same. -/
theorem Surgery.sameCircle_of_loopHomotopic {X : Type*} [TopologicalSpace X]
    {γ δ : C(Circle, X)} {f g : ℝ → X} (hf : ∀ t, γ (Circle.exp (2 * π * t)) = f t)
    (hg : ∀ t, δ (Circle.exp (2 * π * t)) = g t)
    (h : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic f fun t => g (ε * t)) : SameCircle γ δ := by
  obtain ⟨ε, rfl | rfl, h⟩ := h
  · exact .inl (h.homotopic hf fun t => by simpa using hg t)
  · exact .inr (h.homotopic hf fun t => by
      simpa [Circle.exp_neg, mul_neg] using hg (-1 * t))

/-- The reading of the circle on the line of the same circle. -/
theorem Surgery.SameCircle.exists_loopHomotopic {X : Type*} [TopologicalSpace X]
    {γ δ : C(Circle, X)} (h : SameCircle γ δ) :
    ∃ δ' : C(Circle, X), range δ' = range δ ∧ (Injective δ → Injective δ') ∧ γ.Homotopic δ' := by
  rcases h with h | h
  · exact ⟨δ, rfl, id, h⟩
  · exact ⟨δ.comp (Homeomorph.inv Circle : C(Circle, Circle)),
      (Homeomorph.inv Circle).surjective.range_comp δ,
      fun hi => hi.comp (Homeomorph.inv Circle).injective, h⟩

/-- Above the component of each point of a bordism lies a simply connected covering. -/
theorem Handle.exists_covering_component {L M : ClosedOrientedManifold 2} (W : BordismB L M)
    (w : W.carrier) :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : E → W.carrier), IsCoveringMap p ∧
      connectedComponent w ⊆ range p ∧ SimplyConnectedSpace E ∧ LocallyPathConnectedSpace E := by
  have : LocallyPathConnectedSpace W.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) W.carrier
  let U : TopologicalSpace.Opens W.carrier := ⟨connectedComponent w, isOpen_connectedComponent⟩
  have : LocallyPathConnectedSpace U :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) U
  have : ConnectedSpace U := Subtype.connectedSpace isConnected_connectedComponent
  have : PathConnectedSpace U := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨E, _, p, hp, hps, h₁, h₂⟩ := Canon.exists_simplyConnected_covering (X := U)
    (Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) (M := U))
  refine ⟨E, _, Subtype.val ∘ p, fun x => ?_, fun x hx => ?_, h₁, h₂⟩
  · by_cases hx : x ∈ connectedComponent w
    · exact (IsEvenlyCovered.subtypeVal_comp _ U.isOpen (hp ⟨x, hx⟩)).to_isEvenlyCovered_preimage
    · have : IsEmpty ((Subtype.val ∘ p) ⁻¹' {x}) :=
        ⟨fun ⟨y, hy⟩ => hx (by rw [← (show ((p y : U) : W.carrier) = x from hy)]; exact (p y).2)⟩
      exact .of_preimage_eq_empty _
        (isClosed_connectedComponent.isOpen_compl.mem_nhds hx)
        (eq_empty_of_forall_notMem fun y hy => hy (p y).2)
  · obtain ⟨y, hy⟩ := hps ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩

namespace Handle.IsHandlePieces

variable {L M : ClosedOrientedManifold 2} {W : BordismB L M}
  {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier} {e : L.carrier × I → W.carrier}
  {h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier}
  (H : IsHandlePieces W d e h)
include H

/-- A parallel of the belt at any height of the solid cylinder. -/
theorem exists_parallel_belt {b : C(Circle, M.carrier)}
    (hb : ∀ u, W.outEnd (b u) = h (middle, Surgery.discBoundary u)) (t : I) :
    ∃ b' : C(Circle, M.carrier), IsEmbedding b' ∧ SameCircle b b' ∧
      ∀ u, W.outEnd (b' u) = h (t, Surgery.discBoundary u) := by
  let G : C(I × Circle, W.carrier) := ⟨fun p => h (projIcc 0 1 zero_le_one
      ((1 - p.1) * (middle : ℝ) + p.1 * t), Surgery.discBoundary p.2),
    H.continuous.comp ((continuous_projIcc.comp (by fun_prop)).prodMk
      (((Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val).comp
        continuous_snd).subtype_mk _))⟩
  have hG : ∀ p, G p ∈ range W.outEnd := fun p => (H.mem_range_outEnd_iff _).2
    ((LinearIsometryEquiv.norm_map _ _).trans (Circle.norm_coe _))
  let o := (W.outEnd.continuous.isClosedEmbedding (injective_outEnd W)).isEmbedding.toHomeomorph
  let b' : C(Circle, M.carrier) := ⟨fun u => o.symm ⟨G (1, u), hG _⟩,
    o.symm.continuous.comp ((G.continuous.comp (Continuous.prodMk_right 1)).subtype_mk _)⟩
  have hG1 : ∀ u, G (1, u) = h (t, Surgery.discBoundary u) := fun u => by simp [G]
  have hb' : ∀ u, W.outEnd (b' u) = h (t, Surgery.discBoundary u) := fun u =>
    (congrArg Subtype.val (o.apply_symm_apply ⟨G (1, u), hG _⟩)).trans (hG1 u)
  refine ⟨b', (b'.continuous.isClosedEmbedding fun u v huv => Subtype.ext
    (Complex.orthonormalBasisOneI.repr.injective (congrArg Subtype.val (congrArg Prod.snd
      (H.injective (((hb' u).symm.trans (congrArg W.outEnd huv)).trans (hb' v))))))).isEmbedding,
    .inl (homotopic_of_outEnd G hG (fun u => ?_) fun u => ?_), hb'⟩
  · simp [G, hb]
  · rw [hG1, hb']

/-- A point of the belt is a limit of points of the outgoing surface of lower and of higher
height. -/
theorem range_belt_subset_closure {b : C(Circle, M.carrier)}
    (hb : ∀ u, W.outEnd (b u) = h (middle, Surgery.discBoundary u)) {Φ : C(W.carrier, ℝ)}
    (hΦ : ∀ q, Φ (h q) = q.1) :
    range b ⊆ closure {y | Φ (W.outEnd y) < 1 / 2} ∧
      range b ⊆ closure {y | 1 / 2 < Φ (W.outEnd y)} := by
  have hemb := W.outEnd.continuous.isClosedEmbedding (injective_outEnd W)
  have hkey : ∀ (S : Set ℝ) (T : Set ℝ), T ⊆ Icc 0 1 ∩ S → (1 / 2 : ℝ) ∈ closure T →
      range b ⊆ closure ((fun y => Φ (W.outEnd y)) ⁻¹' S) := by
    rintro S T hTS hT _ ⟨u, rfl⟩
    rw [hemb.isInducing.closure_eq_preimage_closure_image, mem_preimage, hb,
      show (middle : I) = projIcc 0 1 zero_le_one (1 / 2) from
        (projIcc_of_mem zero_le_one middle.2).symm]
    refine map_mem_closure (f := fun r => h (projIcc 0 1 zero_le_one r, Surgery.discBoundary u))
      (H.continuous.comp (continuous_projIcc.prodMk continuous_const)) hT fun r hr => ?_
    obtain ⟨y, hy⟩ := (H.mem_range_outEnd_iff (projIcc 0 1 zero_le_one r,
      Surgery.discBoundary u)).2 ((LinearIsometryEquiv.norm_map _ _).trans (Circle.norm_coe _))
    refine ⟨y, ?_, hy⟩
    show Φ (W.outEnd y) ∈ S
    rw [hy, hΦ]
    show ((projIcc 0 1 zero_le_one r : I) : ℝ) ∈ S
    rw [projIcc_of_mem _ (hTS hr).1]
    exact (hTS hr).2
  refine ⟨hkey (Iio (1 / 2)) (Ioo 0 (1 / 2))
      (fun r hr => ⟨⟨hr.1.le, by linarith [hr.2]⟩, hr.2⟩) ?_,
    hkey (Ioi (1 / 2)) (Ioo (1 / 2) 1) (fun r hr => ⟨⟨by linarith [hr.1], hr.2.le⟩, hr.1⟩) ?_⟩ <;>
  · rw [closure_Ioo (by norm_num)]
    norm_num

/-- A circle made of an arc of which the inside lies on one side of the belt and of an arc of the
belt is apart from it, and the circle is the belt unless it is null-homotopic. -/
theorem nullhomotopic_or_sameCircle_of_oneSided
    (hd : d true 0 ∉ connectedComponent (d false 0)) {b : C(Circle, M.carrier)}
    (hb : ∀ u, W.outEnd (b u) = h (middle, Surgery.discBoundary u)) {Φ : C(W.carrier, ℝ)}
    (hΦ : ∀ q, Φ (h q) = q.1) {c : C(Circle, M.carrier)} (hc : IsEmbedding c)
    (hside : (∀ z, Φ (W.outEnd (c z)) ≤ 1 / 2) ∨ ∀ z, 1 / 2 ≤ Φ (W.outEnd (c z)))
    (hn : (W.outEnd.comp c).Nullhomotopic) : c.Nullhomotopic ∨ SameCircle c b := by
  refine H.nullhomotopic_or_sameCircle_of_apart hd hb ?_ hn
  intro a' ha' b₀ hb₀
  obtain rfl : c = a' := Option.some.inj ha'
  obtain rfl : b = b₀ := Option.some.inj hb₀
  rcases hside with hle | hge
  · obtain ⟨b', hb'e, hbb', hb'h⟩ :=
      H.exists_parallel_belt hb ⟨3 / 4, by norm_num, by norm_num⟩
    refine ⟨c, b', .refl c, hbb', hc, hb'e, disjoint_left.2 ?_⟩
    rintro _ ⟨z, rfl⟩ ⟨u, hu⟩
    have h1 := hle z
    rw [← hu, hb'h, hΦ] at h1
    norm_num at h1
  · obtain ⟨b', hb'e, hbb', hb'h⟩ :=
      H.exists_parallel_belt hb ⟨1 / 4, by norm_num, by norm_num⟩
    refine ⟨c, b', .refl c, hbb', hc, hb'e, disjoint_left.2 ?_⟩
    rintro _ ⟨z, rfl⟩ ⟨u, hu⟩
    have h1 := hge z
    rw [← hu, hb'h, hΦ] at h1
    norm_num at h1

end Handle.IsHandlePieces

/-- A circle with fewer points on a parallel of a curve than there are crossings contradicts
minimal position. -/
theorem Handle.ncard_inter_le_of_isMinimalWith {X : ClosedOrientedManifold 2}
    {a b : SimpleClosedCurve (𝓡 2) X.carrier} (hmin : a.IsMinimalWith b)
    {f : ℝ × ℝ → X.carrier} (hf : Canon.IsAnnularBand (𝓡 2) f) (hfa : hf.parallel 0 = a) (r : ℝ)
    {c : C(Circle, X.carrier)} (hc : Injective c) {cb : C(Circle, X.carrier)}
    (hcb : ∀ t, cb (Circle.exp (2 * π * t)) = b t) (hsame : SameCircle cb c)
    (hfin : (range c ∩ (hf.parallel r).range).Finite) :
    (a.range ∩ b.range).ncard ≤ (range c ∩ (hf.parallel r).range).ncard := by
  obtain ⟨c', hc'r, hc'i, hhom⟩ := hsame.exists_loopHomotopic
  obtain ⟨hmove, hh, hmove'⟩ := Canon.exists_isIsotopicToIdIn_parallel X.orientation.toOther
    isOpen_univ hf (subset_univ _) r 0
  obtain ⟨Φ, hΦ, -, hΦ0, rfl, -⟩ := hh.isCompactlyIsotopicToId
  have hwall : ∀ z, Φ 1 z ∈ a.range → z ∈ (hf.parallel r).range := by
    rintro z ⟨t, ht⟩
    exact ⟨t, (Φ 1).injective ((hmove' t).trans (by rw [hfa]; exact ht))⟩
  have hψ : LoopHomotopic b.toFun fun t => Φ 1 (c' (Circle.exp (2 * π * t))) :=
    (LoopHomotopic.of_homotopic hhom hcb fun _ => rfl).trans
      ⟨fun q => Φ q.1 (c' (Circle.exp (2 * π * q.2))),
        hΦ.continuous.comp (continuous_fst.prodMk (c'.continuous.comp (by fun_prop))),
        fun t => hΦ0 _, fun t => rfl, fun u t => by
          show Φ u _ = Φ u _
          rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]⟩
  have hle := hmin _ hψ
  have hinj : InjOn (fun t => c' (Circle.exp (2 * π * t))) (Ico (0 : ℝ) 1) :=
    fun u hu v hv huv => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hc'i hc) huv)
    have hm' : u = v + m := mul_left_cancel₀ Real.two_pi_pos.ne' (by rw [hm]; ring)
    have h1 : |(m : ℝ)| < 1 := abs_lt.2 ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
    have h2 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    rw [hm', h2, Int.cast_zero, add_zero]
  have hsub : (fun t => c' (Circle.exp (2 * π * t))) ''
      (Ico 0 1 ∩ (fun t => Φ 1 (c' (Circle.exp (2 * π * t)))) ⁻¹' a.range) ⊆
      range c ∩ (hf.parallel r).range := by
    rintro _ ⟨t, ⟨-, ht⟩, rfl⟩
    exact ⟨hc'r ▸ mem_range_self _, hwall _ ht⟩
  have := hle.trans ((hinj.mono inter_subset_left).encard_image.symm.trans_le
    (encard_le_encard hsub))
  rwa [← hfin.cast_ncard_eq, Nat.cast_le] at this

/-- A null-homotopic circle of a connected surface is the same as one which misses a given
curve. -/
theorem Handle.exists_sameCircle_disjoint {X : ClosedOrientedManifold 2} [ConnectedSpace X.carrier]
    (x : SimpleClosedCurve (𝓡 2) X.carrier) {b : C(Circle, X.carrier)} (hb : b.Nullhomotopic) :
    ∃ c : C(Circle, X.carrier), IsEmbedding c ∧ SameCircle b c ∧ Disjoint x.range (range c) := by
  obtain ⟨g, hg, hgx, -⟩ :=
    Canon.exists_annularBand_subset X.orientation.toOther isOpen_univ (subset_univ x.range)
  obtain ⟨y, hy⟩ : ∃ y, y ∉ x.range := ⟨hg.parallel 1 0,
    disjoint_right.1 (hgx ▸ hg.disjoint_parallel zero_ne_one) (mem_range_self 0)⟩
  let φ := chartAt (EuclideanSpace ℝ (Fin 2)) y
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (φ.isOpen_inter_preimage_symm x.isCompact_range.isClosed.isOpen_compl) (φ y)
    ⟨φ.map_source (mem_chart_source _ y),
      show φ.symm (φ y) ∈ x.rangeᶜ by rwa [φ.left_inv (mem_chart_source _ y)]⟩
  let v : I × Circle → EuclideanSpace ℝ (Fin 2) := fun p =>
    φ y + ((1 - (p.1 : ℝ)) * (r / 2)) • Complex.orthonormalBasisOneI.repr p.2
  have hv : ∀ p, v p ∈ φ.target ∩ φ.symm ⁻¹' x.rangeᶜ := fun p => hball <| by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, LinearIsometryEquiv.norm_map,
      Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (mul_nonneg (by linarith [p.1.2.2]) (by linarith))]
    nlinarith [p.1.2.1]
  have hvc : Continuous v := continuous_const.add
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).smul
      ((Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val).comp
        continuous_snd))
  have hG : Continuous fun p => φ.symm (v p) :=
    φ.continuousOn_symm.comp_continuous hvc fun p => (hv p).1
  let c : C(Circle, X.carrier) := ⟨fun u => φ.symm (v (0, u)), hG.comp (Continuous.prodMk_right 0)⟩
  have hcn : c.Nullhomotopic := ⟨φ.symm (φ y), ⟨{
    toFun := fun p => φ.symm (v p)
    continuous_toFun := hG
    map_zero_left := fun u => rfl
    map_one_left := fun u => by simp [v] }⟩⟩
  refine ⟨c, (c.continuous.isClosedEmbedding fun u w huw => ?_).isEmbedding,
    Surgery.sameCircle_of_nullhomotopic hb hcn
      (PreconnectedSpace.connectedComponent_eq_univ (b 1) ▸ mem_univ (c 1)),
    disjoint_right.2 (by rintro _ ⟨u, rfl⟩; exact (hv (0, u)).2)⟩
  have e := add_left_cancel (φ.symm.injOn (hv (0, u)).1 (hv (0, w)).1 huw)
  exact Subtype.ext (Complex.orthonormalBasisOneI.repr.injective
    (smul_right_injective _ (by simp [hr.ne']) e))

namespace Handle.IsHandlePieces

variable {L M : ClosedOrientedManifold 2} {W : BordismB L M}
  {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier} {e : L.carrier × I → W.carrier}
  {h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier}
  (H : IsHandlePieces W d e h)
include H

/-- **The uniqueness of the belt.** -/
theorem nullhomotopic_or_sameCircle_of_outEnd {S : ClosedOrientedManifold 2}
    [ConnectedSpace S.carrier] {ι : C(S.carrier, M.carrier)} (hι : IsEmbedding ι)
    (hιr : IsClopen (range ι)) (hd : d true 0 ∉ connectedComponent (d false 0))
    {b : C(Circle, S.carrier)}
    (hb : ∀ u, W.outEnd (ι (b u)) = h (middle, Surgery.discBoundary u))
    {a : C(Circle, S.carrier)} (ha : IsEmbedding a)
    (han : (W.outEnd.comp (ι.comp a)).Nullhomotopic) : a.Nullhomotopic ∨ SameCircle a b := by
  refine or_iff_not_imp_left.2 fun hn => ?_
  obtain ⟨xa, -, -, -, hax⟩ := Nonseparating.exists_smooth_homotopic ha
  have hbMe := Surgery.isEmbedding_of_belt H (b := ι.comp b) hb
  have hbe : IsEmbedding b := (b.continuous.isClosedEmbedding
    (Injective.of_comp (f := ι) hbMe.injective)).isEmbedding
  -- what happens in the component happens in the surface
  have hsame : ∀ {γ δ : C(Circle, S.carrier)}, SameCircle (ι.comp γ) (ι.comp δ) →
      SameCircle γ δ := fun {γ δ} hh => hh.imp (homotopic_of_comp_embedding hι hιr) fun h' =>
    homotopic_of_comp_embedding hι hιr (by rwa [ContinuousMap.comp_assoc] at h')
  have hdown : ∀ {γ : C(Circle, S.carrier)}, (ι.comp γ).Nullhomotopic → γ.Nullhomotopic :=
    fun {γ} ⟨y, hy⟩ => by
      obtain ⟨y', rfl⟩ := hιr.connectedComponent_subset (mem_range_self (γ 1))
        (Surgery.mem_connectedComponent_of_sameCircle (.inl hy) : y ∈ connectedComponent (ι (γ 1)))
      exact ⟨y', homotopic_of_comp_embedding hι hιr hy⟩
  have hline : ∀ x : SimpleClosedCurve (𝓡 2) S.carrier, ∃ γ : C(Circle, S.carrier),
      IsEmbedding γ ∧ (∀ t, γ (Circle.exp (2 * π * t)) = x t) ∧ range γ = x.range := fun x => by
    obtain ⟨γ, hγ⟩ := exists_circleMap_of_periodic x.contMDiff_toFun.continuous x.periodic
    refine ⟨γ, (γ.continuous.isClosedEmbedding fun u v huv => ?_).isEmbedding, hγ,
      Subset.antisymm (range_subset_iff.2 fun u => ?_)
        (range_subset_iff.2 fun t => ⟨_, hγ t⟩)⟩
    · obtain ⟨s, rfl⟩ := Canon.surjective_exp_two_pi u
      obtain ⟨t, rfl⟩ := Canon.surjective_exp_two_pi v
      rw [hγ, hγ] at huv
      obtain ⟨m, hm⟩ := x.injective_mod _ _ huv
      refine Circle.exp_eq_exp.2 ⟨-m, ?_⟩
      push_cast
      rw [hm]
      ring
    · obtain ⟨s, rfl⟩ := Canon.surjective_exp_two_pi u
      exact ⟨s, (hγ _).symm⟩
  by_cases hbn : b.Nullhomotopic
  · -- a belt which bounds in the surface is apart from every circle
    obtain ⟨cA, hcAe, hcA, hcAr⟩ := hline xa
    obtain ⟨c, hce, hbc, hdisj⟩ := exists_sameCircle_disjoint xa hbn
    refine hsame ((H.nullhomotopic_or_sameCircle_of_apart hd (b := ι.comp b) hb
      (fun a' ha' b' hb' => ?_) han).resolve_left fun h' => hn (hdown h'))
    obtain rfl : ι.comp a = a' := Option.some.inj ha'
    obtain rfl : ι.comp b = b' := Option.some.inj hb'
    refine ⟨ι.comp cA, ι.comp c,
      (Surgery.sameCircle_of_loopHomotopic (fun _ => rfl) hcA hax).map ι, hbc.map ι, hι.comp hcAe,
        hι.comp hce, ?_⟩
    rw [ContinuousMap.coe_comp, ContinuousMap.coe_comp, range_comp, range_comp,
      disjoint_image_iff hι.injective, hcAr]
    exact hdisj
  obtain ⟨xb, -, -, -, hbx⟩ := Nonseparating.exists_smooth_homotopic hbe
  have hnot : ∀ {γ : C(Circle, S.carrier)} {x : SimpleClosedCurve (𝓡 2) S.carrier},
      ¬ γ.Nullhomotopic → (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        LoopHomotopic (fun t => γ (Circle.exp (2 * π * t))) fun t => x (ε * t)) →
      ∀ z, ¬ LoopHomotopic x.toFun fun _ => z := fun hγ ⟨ε, hε, hh⟩ z hz =>
    hγ ⟨z, (hh.trans (hz.comp_mul hε)).homotopic (fun _ => rfl) fun _ => rfl⟩
  let o := S.orientation.toOther
  obtain ⟨D, hD, hDh⟩ := SimpleClosedCurve.exists_isMinimalFamily o ![xa, xb] fun i z => by
    fin_cases i
    exacts [hnot hn hax z, hnot hbn hbx z]
  set A := D 0
  set B := D 1
  have hAB : A.IsTransverse B := hD.transverse (by decide)
  have hminAB : A.IsMinimalWith B := hD.minimal (by decide)
  obtain ⟨cA, hcAe, hcA, -⟩ := hline A
  obtain ⟨cB, hcBe, hcB, hcBr⟩ := hline B
  have hsa : SameCircle a cA := Surgery.sameCircle_of_loopHomotopic (fun _ => rfl) hcA
    (exists_sign_loopHomotopic_trans hax (exists_sign_loopHomotopic_symm (hDh 0)))
  have hsb : SameCircle b cB := Surgery.sameCircle_of_loopHomotopic (fun _ => rfl) hcB
    (exists_sign_loopHomotopic_trans hbx (exists_sign_loopHomotopic_symm (hDh 1)))
  -- the belt moved onto the curve of minimal position
  obtain ⟨K, hK, hK0, -, hKb⟩ := Surgery.isotopic_of_sameCircle hcBe hbe hsb.symm
  let k : C(S.carrier, M.carrier) := ι.comp (K 1)
  have hkh : ∀ γ : C(Circle, S.carrier), SameCircle (ι.comp γ) (k.comp γ) :=
    fun γ => (Surgery.sameCircle_comp_family hK hK0 1 γ).map ι
  have hbM : range (ι.comp b) = ι '' range b := range_comp ι b
  obtain ⟨Φ, hΦ, hΦm⟩ := H.exists_height hd
  have hlevel : ∀ y, Φ (W.outEnd (k y)) = 1 / 2 ↔ y ∈ B.range := fun y => by
    have e1 : k y ∈ range (ι.comp b) ↔ Φ (W.outEnd (k y)) = 1 / 2 := by
      rw [H.range_belt (b := ι.comp b) hb hΦ hΦm]
      rfl
    rw [← e1, hbM, ← hKb, hcBr]
    exact (hι.injective.mem_set_image.trans (K 1).injective.mem_set_image)
  obtain ⟨hlow, hhigh⟩ := H.range_belt_subset_closure (b := ι.comp b) hb hΦ
  have hko : IsOpenMap k :=
    (IsOpenEmbedding.mk hι hιr.isOpen).isOpenMap.comp (K 1).isOpenMap
  have hpre : ∀ T : Set M.carrier, range (ι.comp b) ⊆ closure T → B.range ⊆ closure (k ⁻¹' T) :=
    fun T hT y hy => by
      rw [← hko.preimage_closure_eq_closure_preimage k.continuous]
      exact hT (hbM ▸ mem_image_of_mem ι (hKb ▸ mem_image_of_mem (K 1) (hcBr.symm ▸ hy)))
  let f : C(S.carrier, W.carrier) := W.outEnd.comp k
  let Ac : C(ℝ, S.carrier) := ⟨A.toFun, A.contMDiff_toFun.continuous⟩
  let Bc : C(ℝ, S.carrier) := ⟨B.toFun, B.contMDiff_toFun.continuous⟩
  have hvisit : ∀ u, f (Ac u) ∈ middleDisc h ↔ A u ∈ B.range := fun u => by
    rw [← hlevel]
    refine ⟨fun ⟨z, hz⟩ => ?_, fun hu => hΦm _ hu⟩
    exact (congrArg Φ hz.symm).trans (hΦ (middle, z))
  have hflipA : ∀ u, A u ∈ B.range →
      ChangesSign (fun t => Φ (f (Ac t)) - 1 / 2) u := fun u ⟨φ, hφ⟩ =>
    changesSign_of_isTransverse o hAB
      (g := fun y => Φ (W.outEnd (k y))) (by fun_prop) hlevel
      (hpre _ hlow) (hpre _ hhigh) hφ.symm
  by_cases hdisj : Disjoint A.range B.range
  · refine hsame ((H.nullhomotopic_or_sameCircle_of_apart hd (b := ι.comp b) hb
      (fun a' ha' b' hb' => ?_) han).resolve_left fun h' => hn (hdown h'))
    obtain rfl : ι.comp a = a' := Option.some.inj ha'
    obtain rfl : ι.comp b = b' := Option.some.inj hb'
    refine ⟨ι.comp cA, ι.comp cB, hsa.map ι, hsb.map ι, hι.comp hcAe, hι.comp hcBe, ?_⟩
    rw [ContinuousMap.coe_comp, ContinuousMap.coe_comp, range_comp, range_comp,
      disjoint_image_iff hι.injective, hcBr]
    refine hdisj.mono_left (range_subset_iff.2 fun u => ?_)
    obtain ⟨s, rfl⟩ := Canon.surjective_exp_two_pi u
    exact ⟨s, (hcA _).symm⟩
  exfalso
  -- the return
  obtain ⟨E, _, p, hp, hps, _, _⟩ := exists_covering_component W (f (Ac 0))
  have hanA : (f.comp cA).Nullhomotopic :=
    (((hsa.map ι).trans (hkh cA)).map W.outEnd).nullhomotopic han
  obtain ⟨s, t, γ, hst, hts, hsm, htm, hfree, hγ, hhom⟩ :=
    H.exists_return hp (A := f.comp Ac) hps (a := f.comp cA) (fun u => congrArg f (hcA u).symm)
      hanA (fun x y => (Canon.finite_crossings o hAB.symm x y).subset fun u hu =>
        ⟨hu.1, (hvisit u).1 hu.2⟩)
      (by
        obtain ⟨_, ⟨u, rfl⟩, hu⟩ := not_disjoint_iff.1 hdisj
        exact ⟨u, (hvisit u).2 hu⟩)
      fun Ã φ κ u hÃ hκ hφ hφr hu => by
        obtain ⟨z, hz⟩ := hu
        have hAu : A u ∈ B.range := (hvisit u).1
          ⟨z, ((hκ _).symm.trans (congrArg p hz)).trans (hÃ u)⟩
        have hφu : φ (Ã u) = 1 / 2 := by rw [← hz, hφ]; rfl
        have hev : ∀ᶠ v in 𝓝 u, φ (Ã v) = Φ (f (Ac v)) := by
          filter_upwards [(φ.continuous.comp Ã.continuous).continuousAt.preimage_mem_nhds
            (Ioo_mem_nhds (show (0 : ℝ) < φ (Ã u) by rw [hφu]; norm_num)
              (show φ (Ã u) < 1 by rw [hφu]; norm_num))] with v hv
          obtain ⟨q, hq⟩ := hφr _ hv
          rw [← hq, hφ, ← hΦ, ← hκ, hq, hÃ]
          rfl
        have ht₁ : Filter.Tendsto (fun v : ℝ => u - v) (𝓝[>] 0) (𝓝 u) :=
          ((continuous_const.sub continuous_id).tendsto' (0 : ℝ) u (by simp)).mono_left
            nhdsWithin_le_nhds
        have ht₂ : Filter.Tendsto (fun v : ℝ => u + v) (𝓝[>] 0) (𝓝 u) :=
          ((continuous_const.add continuous_id).tendsto' (0 : ℝ) u (by simp)).mono_left
            nhdsWithin_le_nhds
        filter_upwards [hflipA u hAu, ht₁.eventually hev, ht₂.eventually hev] with v hv h1 h2
        simp only [h1, h2]
        exact hv
  obtain ⟨x, hx⟩ := (hvisit s).1 hsm
  obtain ⟨y₀, hy₀⟩ := (hvisit t).1 htm
  obtain ⟨y, hy, hyt⟩ : ∃ y ∈ Ico x (x + 1), B y = A t := by
    obtain ⟨y, hy, e⟩ := B.periodic.exists_mem_Ico one_pos y₀ x
    exact ⟨y, hy, e.symm.trans hy₀⟩
  have hxy : x < y := hy.1.lt_of_ne fun e => by
    have := A.injOn_Ico s ⟨le_rfl, by linarith⟩ ⟨hst.le, hts⟩ (hx.symm.trans (e ▸ hyt))
    linarith
  have hxA : B.toFun (x + 1) = A s := (B.periodic x).trans hx
  -- the arc of the curve lies on one side
  have hfree' : ∀ u ∈ Ioo s t, A u ∉ B.range := fun u hu hm => hfree u hu ((hvisit u).2 hm)
  have hside : (∀ u ∈ Icc s t, Φ (f (Ac u)) ≤ 1 / 2) ∨ ∀ u ∈ Icc s t, 1 / 2 ≤ Φ (f (Ac u)) := by
    have hval : ∀ {u}, A u ∈ B.range → Φ (f (Ac u)) = 1 / 2 := fun hu => (hlevel _).2 hu
    have hbd : ∀ u ∈ Icc s t, u ∉ Ioo s t → Φ (f (Ac u)) = 1 / 2 := fun u hu hu' => by
      rcases hu.1.eq_or_lt with rfl | h1
      · exact hval ⟨x, hx⟩
      · obtain rfl : u = t := hu.2.eq_or_lt.resolve_right fun h2 => hu' ⟨h1, h2⟩
        exact hval ⟨y₀, hy₀⟩
    have hsub : (fun u => Φ (f (Ac u))) '' Ioo s t ⊆ Iio (1 / 2) ∪ Ioi (1 / 2) := by
      rintro _ ⟨u, hu, rfl⟩
      exact lt_or_gt_of_ne fun e => hfree' u hu ((hlevel _).1 e)
    rcases (isPreconnected_Ioo.image _ (by fun_prop : Continuous fun u => Φ (f (Ac u))
      ).continuousOn).subset_or_subset isOpen_Iio isOpen_Ioi Iio_disjoint_Ioi_same hsub with h | h
    · refine .inl fun u hu => ?_
      by_cases hu' : u ∈ Ioo s t
      exacts [le_of_lt (h ⟨u, hu', rfl⟩ :), (hbd u hu hu').le]
    · refine .inr fun u hu => ?_
      by_cases hu' : u ∈ Ioo s t
      exacts [le_of_lt (h ⟨u, hu', rfl⟩ :), (hbd u hu hu').ge]
  let P : Path (Ac s) (Ac t) := arcPath Ac s t
  let Q : ∀ w, B.toFun w = A s → Path (Ac t) (Ac s) := fun w hw =>
    (arcPath Bc y w).cast hyt.symm hw.symm
  have hPmem : ∀ u : I, s + u * (t - s) ∈ Icc s t := fun u =>
    ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
  -- the circles with the two arcs of the belt are null-homotopic
  have hnull : ∀ w (hw : B.toFun w = A s), w ≠ y → |w - y| < 1 →
      (P.trans (Q w hw)).circleCurve.Nullhomotopic := by
    intro w hw hne hlen
    let c := (P.trans (Q w hw)).circleCurve
    have hPi : Injective P := injective_arcPath hst.ne (by rw [abs_of_pos] <;> linarith)
      A.injective_mod
    have hQi : Injective (Q w hw) := injective_arcPath (A := Bc) hne.symm hlen B.injective_mod
    have hce : IsEmbedding c := isEmbedding_circleCurve_trans hPi hQi fun u v huv => by
      have hm : A (s + (u : ℝ) * (t - s)) ∈ B.range := ⟨_, huv.symm⟩
      by_cases hu0 : u = 0
      · subst hu0
        exact .inl ⟨rfl, hQi (huv.symm.trans (P.source.trans (Q w hw).target.symm))⟩
      by_cases hu1 : u = 1
      · subst hu1
        exact .inr ⟨rfl, hQi (huv.symm.trans (P.target.trans (Q w hw).source.symm))⟩
      have h0 : (0 : ℝ) < u := u.2.1.lt_of_ne fun e => hu0 (Subtype.ext e.symm)
      have h1 : (u : ℝ) < 1 := u.2.2.lt_of_ne fun e => hu1 (Subtype.ext e)
      exact absurd hm (hfree' _ ⟨by nlinarith, by nlinarith⟩)
    have hcr : range c = range P ∪ range (Q w hw) := range_circleCurve_trans _ _
    have hQb : ∀ v, Φ (f (Q w hw v)) = 1 / 2 := fun v => (hlevel _).2 ⟨_, rfl⟩
    -- it bounds in the handle
    have hWn : (f.comp c).Nullhomotopic := by
      rw [comp_circleCurve, Path.map_trans]
      have h1 : (P.map f.continuous).Homotopic γ := hhom
      refine Surgery.SameCircle.nullhomotopic
        (.inl (Canon.homotopic_circleCurve (h1.hcomp (.refl _))).symm) ?_
      have hh : Continuous fun z => h (middle, z) := H.continuous.comp (Continuous.prodMk_right _)
      refine nullhomotopic_circleCurve_of_subset hh
        (fun z z' e => congrArg Prod.snd (H.injective e)) _ ?_
      rw [Path.trans_range]
      exact union_subset hγ (range_subset_iff.2 fun v => hΦm _ (hQb v))
    -- it is apart from the belt, so it is the belt or null
    have hcs : SameCircle (ι.comp c) (k.comp c) := hkh c
    have hside' : (∀ z, Φ (f (c z)) ≤ 1 / 2) ∨ ∀ z, 1 / 2 ≤ Φ (f (c z)) :=
      hside.imp (fun hl z => (hcr.subset (mem_range_self z)).elim
          (fun ⟨u, hu⟩ => hu ▸ hl _ (hPmem u)) fun ⟨v, hv⟩ => hv ▸ (hQb v).le)
        fun hg z => (hcr.subset (mem_range_self z)).elim
          (fun ⟨u, hu⟩ => hu ▸ hg _ (hPmem u)) fun ⟨v, hv⟩ => hv ▸ (hQb v).ge
    rcases H.nullhomotopic_or_sameCircle_of_oneSided hd (b := ι.comp b) hb hΦ
      (c := k.comp c) ((hι.comp (K 1).isEmbedding).comp hce) hside' hWn with hcn | hcb
    · exact hdown (hcs.symm.nullhomotopic hcn)
    -- the belt with fewer crossings
    exfalso
    obtain ⟨g, hg, hgA, -⟩ :=
      Canon.exists_annularBand_subset o isOpen_univ (subset_univ A.range)
    obtain ⟨t₀, t₁, ht₀₁, ht₀₁', ht₀A, ht₁A, hQr⟩ : ∃ t₀ t₁, t₀ < t₁ ∧ t₁ < t₀ + 1 ∧
        B t₀ ∈ A.range ∧ B t₁ ∈ A.range ∧ range (Q w hw) ⊆ B.toFun '' Icc t₀ t₁ := by
      have hwA : B w ∈ A.range := ⟨s, hw.symm⟩
      have hyA : B y ∈ A.range := ⟨t, hyt.symm⟩
      obtain ⟨hlo, hhi⟩ := abs_lt.1 hlen
      rcases hne.lt_or_gt with hlt | hgt
      · exact ⟨w, y, hlt, by linarith, hwA, hyA, range_subset_iff.2 fun v =>
          ⟨_, ⟨by nlinarith [v.2.2], by nlinarith [v.2.1]⟩, rfl⟩⟩
      · exact ⟨y, w, hgt, by linarith, hyA, hwA, range_subset_iff.2 fun v =>
          ⟨_, ⟨by nlinarith [v.2.1], by nlinarith [v.2.2]⟩, rfl⟩⟩
    obtain ⟨r, hr, -, hrt, hcard⟩ := hg.exists_parallel_arc o (g := B) (by rw [hgA]; exact hAB)
      ht₀₁ ht₀₁' (by rw [hgA]; exact ht₀A) one_pos
    have hoff : Disjoint A.range (hg.parallel r).range := hgA ▸ hg.disjoint_parallel hr.symm
    have hsub : range c ∩ (hg.parallel r).range ⊆
        (hg.parallel r).range ∩ B.toFun '' Ioo t₀ t₁ := by
      rintro z ⟨hz, hzr⟩
      rcases hcr.subset hz with ⟨u, hu⟩ | hz
      · exact absurd hzr (disjoint_left.1 hoff ⟨_, hu⟩)
      obtain ⟨v, hv, rfl⟩ := hQr hz
      refine ⟨hzr, v, ⟨hv.1.lt_of_ne ?_, hv.2.lt_of_ne ?_⟩, rfl⟩ <;> rintro rfl
      exacts [disjoint_left.1 hoff ht₀A hzr, disjoint_left.1 hoff ht₁A hzr]
    have hfinAB : (A.range ∩ B.range).Finite := Canon.finite_inter_range o hAB
    have hlt : (A.range ∩ B.toFun '' Ioc t₀ t₁).ncard < (A.range ∩ B.range).ncard := by
      refine ncard_lt_ncard ⟨inter_subset_inter_right _ (image_subset_range _ _), fun hh => ?_⟩
        hfinAB
      obtain ⟨v, hv, he⟩ := (hh ⟨ht₀A, mem_range_self t₀⟩).2
      linarith [B.injOn_Ico t₀ ⟨le_rfl, by linarith⟩ ⟨hv.1.le, hv.2.trans_lt ht₀₁'⟩ he.symm,
        hv.1]
    have hfin : ((hg.parallel r).range ∩ B.toFun '' Ioo t₀ t₁).Finite := by
      refine Set.Finite.subset ?_ (inter_subset_inter_right _ (image_subset_range _ _))
      exact Canon.finite_inter_range o hrt
    have hkey := ncard_inter_le_of_isMinimalWith hminAB hg hgA r hce.injective hcB
      (hsb.symm.trans (hsame (hcb.symm.trans hcs.symm))) (hfin.subset hsub)
    have h2 := hkey.trans ((ncard_le_ncard hsub hfin).trans hcard)
    rw [hgA] at h2
    omega
  -- so the two arcs of the belt are homotopic, and the belt is null
  have hq : ∀ w (hw : B.toFun w = A s), w ≠ y → |w - y| < 1 →
      (P.trans (Q w hw)).Homotopic (Path.refl _) := fun w hw h1 h2 =>
    Canon.homotopic_refl_of_nullhomotopic_circleCurve (hnull w hw h1 h2)
  have h₁ := hq x hx hxy.ne (abs_lt.2 ⟨by linarith [hy.2], by linarith⟩)
  have h₂ := hq (x + 1) hxA (by linarith [hy.2]) (abs_lt.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩)
  have hQ : (Q x hx).Homotopic (Q (x + 1) hxA) := by
    rw [← Path.Homotopic.Quotient.eq] at h₁ h₂ ⊢
    simp only [Path.Homotopic.Quotient.mk_trans] at h₁ h₂
    have e := congrArg (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk P).symm)
      (h₁.trans h₂.symm)
    rwa [← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
      Path.Homotopic.Quotient.refl_trans] at e
  have hloop : ((arcPath Bc x (x + 1)).cast rfl (B.periodic x).symm).Homotopic (Path.refl _) := by
    have h3 : (((arcPath Bc x y).trans (arcPath Bc y (x + 1))).cast rfl
        (B.periodic x).symm).Homotopic ((arcPath Bc x (x + 1)).cast rfl (B.periodic x).symm) :=
      (arcPath_trans_homotopic Bc x y (x + 1)).pathCast _ _
    refine h3.symm.trans ?_
    have h4 : ((Q x hx).symm.trans (Q (x + 1) hxA)).Homotopic (Path.refl _) := by
      refine (Path.Homotopic.hcomp hQ.symm₂ (.refl _)).trans ?_
      rw [← Path.Homotopic.Quotient.eq]
      simp [Path.Homotopic.Quotient.symm_trans]
    have e1 : ((arcPath Bc x y).trans (arcPath Bc y (x + 1))).cast rfl (B.periodic x).symm =
        ((Q x hx).symm.trans (Q (x + 1) hxA)).cast (show Bc x = Ac s from hx) hx := by
      refine Path.ext (funext fun u => ?_)
      simp only [Path.cast_coe]
      exact Path.trans_apply_congr
        (fun v => (congrFun (congrArg DFunLike.coe (arcPath_symm Bc y x)) v).symm) (fun _ => rfl) u
    have e2 : Path.refl (Bc x) = (Path.refl (Ac s)).cast (show Bc x = Ac s from hx) hx :=
      Path.ext (funext fun _ => hx)
    rw [e1, e2]
    exact h4.pathCast _ _
  refine hbn (hsb.symm.nullhomotopic ?_)
  let rot : C(Circle, Circle) := ⟨fun z => Circle.exp (2 * π * x) * z, by fun_prop⟩
  have hrot : cB.Homotopic (cB.comp rot) := ⟨{
    toFun := fun p => cB (Circle.exp (2 * π * (p.1 * x)) * p.2)
    continuous_toFun := cB.continuous.comp (by fun_prop)
    map_zero_left := fun z => by simp
    map_one_left := fun z => by simp [rot] }⟩
  have hrotn : (cB.comp rot).Nullhomotopic := by
    refine ⟨B x, ?_⟩
    convert Canon.homotopic_circleCurve hloop using 1 <;> refine ContinuousMap.ext fun z => ?_ <;>
      obtain ⟨u, rfl⟩ := Canon.surjective_exp_two_pi z <;> rw [Path.circleCurve_exp]
    · show cB (Circle.exp (2 * π * x) * Circle.exp (2 * π * u)) = Bc (x + u * (x + 1 - x))
      rw [← Circle.exp_add, ← mul_add, hcB, add_sub_cancel_left, mul_one]
      rfl
    · rfl
  obtain ⟨c₀, hc₀⟩ := hrotn
  exact ⟨c₀, hrot.trans hc₀⟩

end Handle.IsHandlePieces

end BordismPresentation
