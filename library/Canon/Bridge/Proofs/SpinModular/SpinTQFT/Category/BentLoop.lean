/-
The transport around a loop of two bent cylinders.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.BentFrames
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.HalfLineFrame
import Canon.Lemmas.Bordism.CylinderReparam
import Canon.Lemmas.Manifold.FramePush
import Canon.Lemmas.Manifold.Orientation.Line

/-!
# The transport around a loop of two bent cylinders

Let `E` map the line times a surface `M` onto a manifold with period `2` in the line, and let two
cylinders be carried to the slices of parameters `[0, 1]` and `[1, 2]`.  The frames with a positive
vector along the line and then a frame of the surface form a family over a plane, so the transport
along a path of them depends only on its ends.  Around the whole loop it is the product of the
transports along the two tracks and the two turns to the bent frames.

## Main definitions

* `Manifold.lineFrame`
* `BordismB.loopFrames`

## Main results

* `BordismB.push_cylinderFrame_eq_loopFrames`
* `BordismB.toFun_loopFrames_eq`
-/

open scoped Manifold ContDiff Topology
open Module Set Function Filter Manifold.OrientedFrameBundle
open Canon.SpinLinkedBordism (timeToOne)

noncomputable section

namespace Manifold

namespace OrientedFrameBundle

/-- A product frame carried by `c' ∘ (g × id)` is the product frame carried by `c'` of the image
under `g` of the first frame, the models of the first factors being of one dimension. -/
theorem pushMap_prodMap_eq_of_finrank {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H H' : Type} [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
    {I' : ModelWithCorners ℝ E' H'}
    {R : Type} [TopologicalSpace R] [ChartedSpace H R] [IsManifold I 1 R]
    {R' : Type} [TopologicalSpace R'] [ChartedSpace H' R'] [IsManifold I' 1 R']
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {P : Type} [TopologicalSpace P] [ChartedSpace G P] [IsManifold J 1 P]
    {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {K : Type} [TopologicalSpace K] {L : ModelWithCorners ℝ D K}
    {W : Type} [TopologicalSpace W] [ChartedSpace K W] [IsManifold L 1 W]
    {oR : Orientation I R} {oR' : Orientation I' R'} {oP : Orientation J P} {o : Orientation L W}
    {c : R × P → W} {c' : R' × P → W}
    (hc : (oR.prod oP).Preserves o c) (hcd : ContMDiff (I.prod J) L 1 c)
    (hc' : (oR'.prod oP).Preserves o c') (hcd' : ContMDiff (I'.prod J) L 1 c')
    (hr : finrank ℝ E = finrank ℝ E')
    (h : finrank ℝ (E × F) = finrank ℝ D) (h' : finrank ℝ (E' × F) = finrank ℝ D)
    {g : R → R'} (e : ∀ z, c z = c' (g z.1, z.2))
    (u : OrientedFrameBundle oR) (hg : MDifferentiableAt I I' g u.1.1)
    (u' : OrientedFrameBundle oR') (hu₀ : g u.1.1 = u'.1.1)
    (hu : ∀ i, tangentMap I I' g (u.1.2 i) = u'.1.2 (Fin.cast hr i))
    (p : OrientedFrameBundle oP) :
    pushMap hc hcd h (prodMap oR oP (u, p)) = pushMap hc' hcd' h' (prodMap oR' oP (u', p)) := by
  obtain rfl : c = c' ∘ Prod.map g id := funext e
  refine Subtype.ext (Prod.ext (congrArg (fun a => c' (a, p.1.1)) hu₀) (funext fun k => ?_))
  show tangentMap (I.prod J) L (c' ∘ Prod.map g id)
      ((prodMap oR oP (u, p)).1.2 (Fin.cast h.symm k)) =
    tangentMap (I'.prod J) L c' ((prodMap oR' oP (u', p)).1.2 (Fin.cast h'.symm k))
  obtain ⟨l, hl⟩ := (_root_.Orientation.finSumFinrankEquiv ℝ E F).surjective (Fin.cast h.symm k)
  have hl' : Fin.cast h'.symm k = _root_.Orientation.finSumFinrankEquiv ℝ E' F
      (Sum.map (Fin.cast hr) id l) := by
    refine Fin.ext ?_
    have hv := congrArg Fin.val hl
    cases l with
    | inl i => simpa [_root_.Orientation.finSumFinrankEquiv] using hv.symm
    | inr i => simpa [_root_.Orientation.finSumFinrankEquiv, hr] using hv.symm
  have hd : ∀ (x : R) (_ : MDifferentiableAt I I' g x) (a : TangentSpace I x) w,
      tangentMap (I.prod J) (I'.prod J) (Prod.map g id) ⟨(x, p.1.1), ((a : E), (w : F))⟩ =
        ⟨(g x, p.1.1), (mfderiv I I' g x a, w)⟩ := fun x hx a w => by
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv (I.prod J) (I'.prod J) (Prod.map g id) (x, p.1.1) (a, w) = _
    refine (DFunLike.congr_fun (mfderiv_prodMap (p := (x, p.1.1)) hx
      (mdifferentiableAt_id : MDifferentiableAt J J id p.1.1)) (a, w)).trans ?_
    simp only [mfderiv_id]
    rfl
  obtain ⟨b, -, hb⟩ := u.2
  obtain ⟨c₀, -, hv⟩ := p.2
  rw [← hl, hl']
  show tangentMap (I.prod J) L (c' ∘ Prod.map g id) ((equivTangentBundleProd I R J P).symm _) =
    tangentMap (I'.prod J) L c' ((equivTangentBundleProd I' R' J P).symm _)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  cases l with
  | inl i =>
    simp only [Sum.map_inl, Sum.elim_inl]
    rw [← hu i, hb i, tangentMap_comp_at _ (hcd'.mdifferentiable one_ne_zero _)
      (hg.prodMap (mdifferentiableAt_id : MDifferentiableAt J J id p.1.1))]
    refine congrArg (tangentMap (I'.prod J) L c') ?_
    exact hd u.1.1 hg (b i) 0
  | inr i =>
    simp only [Sum.map_inr, Sum.elim_inr, id]
    rw [hv i, tangentMap_comp_at _ (hcd'.mdifferentiable one_ne_zero _)
      (hg.prodMap (mdifferentiableAt_id : MDifferentiableAt J J id p.1.1)), ← hu₀]
    refine congrArg (tangentMap (I'.prod J) L c') ((hd u.1.1 hg 0 (c₀ i)).trans ?_)
    exact Bundle.TotalSpace.ext rfl (heq_of_eq (Prod.ext (map_zero _) rfl))

end OrientedFrameBundle

/-- The frames of the line by their point and the logarithm of their vector. -/
def lineFrame : C(ℝ × ℝ, OrientedFrameBundle lineOrientation) where
  toFun z := ⟨(z.1, fun _ => ⟨z.1, Real.exp z.2⟩), by
    let b₀ : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
      (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)
    let b := b₀.isUnitSMul (w := fun _ => Real.exp z.2) fun _ => (Real.exp_pos _).ne'.isUnit
    refine ⟨(b : Basis (Fin (finrank ℝ ℝ)) ℝ (TangentSpace 𝓘(ℝ, ℝ) z.1)), ?_, fun i => ?_⟩
    · show b.orientation = b₀.orientation
      refine ((Basis.orientation_eq_iff_det_pos b₀ b).2 ?_).symm
      rw [Basis.det_isUnitSMul]
      exact Finset.prod_pos fun _ _ => Real.exp_pos _
    · refine congrArg (Bundle.TotalSpace.mk z.1) ?_
      show Real.exp z.2 = b i
      simp [b, b₀, Basis.isUnitSMul_apply, Basis.reindex_apply]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_fst.prodMk (continuous_pi fun _ =>
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
        (continuous_fst.prodMk (Real.continuous_exp.comp continuous_snd)))

end Manifold

namespace BordismB

theorem finrank_line_prod :
    finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) = finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) := by
  simp

variable {M : ClosedOrientedManifold 2} {A B : ClosedOrientedManifold 2} {X : BordismB A B}
  {E : ℝ × M.carrier → X.carrier}
  (hor : (Manifold.lineOrientation.prod M.orientation).Preserves X.orientation E)
  (hE : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) 1 E)

/-- The frames with a positive vector along the line, then those of the surface. -/
def loopFrames : C((ℝ × ℝ) × Manifold.OrientedFrameBundle M.orientation,
    Manifold.OrientedFrameBundle X.orientation) :=
  (pushMap hor hE finrank_line_prod).comp
    ((Manifold.OrientedFrameBundle.prodMap Manifold.lineOrientation M.orientation).comp
      (Manifold.lineFrame.prodMap (ContinuousMap.id _)))

/-- The period of the loop. -/
theorem loopFrames_add_two (hper : ∀ s x, E (s + 2, x) = E (s, x)) (s b : ℝ)
    (p : Manifold.OrientedFrameBundle M.orientation) :
    loopFrames hor hE ((s + 2, b), p) = loopFrames hor hE ((s, b), p) := by
  refine Eq.symm (Manifold.OrientedFrameBundle.pushMap_prodMap_eq (g := fun t : ℝ => t + 2)
    hor hE hor hE finrank_line_prod (fun z => (hper z.1 z.2).symm) (Manifold.lineFrame (s, b))
    (differentiableAt_id.add_const 2).mdifferentiableAt (Manifold.lineFrame (s + 2, b)) rfl
    (fun i => ?_) p)
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t + 2) s (Real.exp b) = Real.exp b
  rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
  rfl

/-- **A piece of the loop carries the cylinder frames to loop frames.** -/
theorem push_cylinderFrame_eq_loopFrames {β : ℝ → ℝ} (hβ : IsCylinderReparam β) {c : ℝ}
    {j : (cylinder M).carrier → X.carrier}
    (hj : ∀ w, j w = E (c + β ((cylinderDiffeomorph M w).1 : ℝ), (cylinderDiffeomorph M w).2))
    (hjo : (cylinder M).orientation.Preserves X.orientation j)
    (hjd : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1 j)
    (t : Icc (0 : ℝ) 1) (p : Manifold.OrientedFrameBundle M.orientation) :
    push hjo hjd (cylinderFrame M (t, p)) =
      loopFrames hor hE ((c + β t, Real.log (deriv β t)), p) := by
  have hs : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) 1 (cylinderDiffeomorph M).symm :=
    (cylinderDiffeomorph M).symm.contMDiff.of_le (by simp)
  have ho : ((Manifold.Orientation.icc (0 : ℝ) 1).prod M.orientation).Preserves X.orientation
      (j ∘ (cylinderDiffeomorph M).symm) := fun x =>
    (hjo _).comp (preserves_cylinderDiffeomorph_symm M x)
      (hjd.mdifferentiable one_ne_zero _) (hs.mdifferentiable one_ne_zero _)
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t :=
    (contMDiff_subtypeVal_Icc (n := 1) _).mdifferentiableAt one_ne_zero
  have hd : DifferentiableAt ℝ (fun u => c + β u) (t : ℝ) :=
    ((hβ.contDiff.differentiable (by simp)) _).const_add c
  refine (pushMap_pushMap (preserves_cylinderDiffeomorph_symm M) hjo ho hs hjd
    finrank_prod_eq rfl _).trans ?_
  refine Manifold.OrientedFrameBundle.pushMap_prodMap_eq_of_finrank
    (g := fun u : Icc (0 : ℝ) 1 => c + β u)
    ho (hjd.comp hs) hor hE (by simp) _ finrank_line_prod ?_ (Manifold.unitFrame t)
    (hd.mdifferentiableAt.comp t hval)
    (Manifold.lineFrame (c + β t, Real.log (deriv β t))) rfl (fun i => ?_) p
  · intro z
    show j ((cylinderDiffeomorph M).symm z) = _
    rw [hj, (cylinderDiffeomorph M).apply_symm_apply]
  · refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) ((fun u => c + β u) ∘ Subtype.val) t (1 : TangentSpace (𝓡∂ 1) t) =
      Real.exp (Real.log (deriv β t))
    rw [mfderiv_comp t hd.mdifferentiableAt hval, Real.exp_log (hβ.deriv_pos _)]
    show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u => c + β u) (t : ℝ)
      (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) Subtype.val t (1 : TangentSpace (𝓡∂ 1) t)) = _
    rw [mfderiv_subtypeVal_Icc_one, mfderiv_eq_fderiv, fderiv_const_add]
    show fderiv ℝ β (t : ℝ) (1 : ℝ) = deriv β (t : ℝ)
    exact fderiv_apply_one_eq_deriv

variable {β : ℝ → ℝ}

theorem IsCylinderReparam.apply_zero_and_one (hβ : IsCylinderReparam β) : β 0 = 0 ∧ β 1 = 1 := by
  constructor
  · rw [hβ.eq_left 0 (by norm_num)]
    simp [collarProfileInv]
  · rw [hβ.eq_right 1 (by norm_num)]
    simp [collarProfileInv]

/-- The speeds at the two ends are equal. -/
theorem IsCylinderReparam.deriv_one (hβ : IsCylinderReparam β) : deriv β 1 = deriv β 0 := by
  have h0 : β =ᶠ[𝓝 0] collarProfileInv := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 16)] with u hu
    exact hβ.eq_left u (by simpa [Real.dist_eq] using hu)
  have h1 : β =ᶠ[𝓝 1] fun u => 1 - collarProfileInv (1 - u) := by
    filter_upwards [Metric.closedBall_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 16)] with u hu
    exact hβ.eq_right u (by simpa [Real.dist_eq, abs_sub_comm] using hu)
  rw [h1.deriv_eq, h0.deriv_eq, deriv_const_sub, deriv_comp_const_sub, neg_neg, sub_self]

/-- The parameters of a piece along the track to the time one. -/
def pieceParameters (hβ : IsCylinderReparam β) (c : ℝ) : C(Icc (0 : ℝ) 1, ℝ × ℝ) where
  toFun t := (c + β t, Real.log (deriv β t))
  continuous_toFun :=
    (continuous_const.add (hβ.contDiff.continuous.comp continuous_subtype_val)).prodMk
      (((hβ.contDiff.continuous_deriv (by simp)).comp continuous_subtype_val).log
        fun t => (hβ.deriv_pos _).ne')

variable {q₁ q₂ : Manifold.RigidSpinStructure (cylinder M).orientation}
  {q : Manifold.RigidSpinStructure X.orientation} {j₁ j₂ : (cylinder M).carrier → X.carrier}
  {A₁ A₂ : Set (Manifold.OrientedFrameBundle (cylinder M).orientation)}

/-- A pull-back has the transports of paths between prescribed frames. -/
theorem toFun_eq_of_isPullback {j : (cylinder M).carrier → X.carrier}
    (hjo : (cylinder M).orientation.Preserves X.orientation j)
    (hjd : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1 j)
    {q' : Manifold.RigidSpinStructure (cylinder M).orientation}
    {A' : Set (Manifold.OrientedFrameBundle (cylinder M).orientation)}
    (h : q'.IsPullback j q A') {a b : Manifold.OrientedFrameBundle (cylinder M).orientation}
    (γ : Path a b) (hab : a = b ∨ a ∈ A' ∧ b ∈ A') :
    q.transport.toFun (γ.map (push hjo hjd).continuous) = q'.transport.toFun γ := by
  obtain ⟨k, hk, e⟩ := (Manifold.RigidSpinStructure.isPullback_iff hjo hjd).1 h
  rw [e, PathTransport.gauge_toFun]
  rcases hab with rfl | ⟨ha, hb⟩
  · rw [mul_comm (k a)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
    rfl
  · rw [hk a ha, hk b hb, inv_one, one_mul, mul_one]
    rfl

/-- **The transport around the loop.** -/
theorem toFun_loopFrames_eq (hβ : IsCylinderReparam β) (hper : ∀ s x, E (s + 2, x) = E (s, x))
    (hj₁ : ∀ w, j₁ w = E (β ((cylinderDiffeomorph M w).1 : ℝ), (cylinderDiffeomorph M w).2))
    (hj₂ : ∀ w, j₂ w = E (1 + β ((cylinderDiffeomorph M w).1 : ℝ), (cylinderDiffeomorph M w).2))
    (ho₁ : (cylinder M).orientation.Preserves X.orientation j₁)
    (ho₂ : (cylinder M).orientation.Preserves X.orientation j₂)
    (hd₁ : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1 j₁)
    (hd₂ : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1 j₂)
    (h₁ : q₁.IsPullback j₁ q A₁) (h₂ : q₂.IsPullback j₂ q A₂)
    (p : Manifold.OrientedFrameBundle M.reverse.orientation)
    (ha₁ : bentTimeFrame M ⟨0, by simp⟩ p ∈ A₁)
    (hb₁ : timeFrame M ⟨1, by simp⟩ (reverseFrame M p) ∈ A₁)
    (ha₂ : timeFrame M ⟨0, by simp⟩ (reverseFrame M p) ∈ A₂)
    (hb₂ : bentTimeFrame M ⟨1, by simp⟩ p ∈ A₂)
    (π : Path ((0 : ℝ), Real.log (deriv β 0)) ((2 : ℝ), Real.log (deriv β 0))) :
    q.transport.toFun (π.map ((loopFrames hor hE).comp
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (reverseFrame M p)))).continuous) =
      turnValue q₁ (⟨0, by simp⟩, p) * trackValue q₁ (reverseFrame M p) *
        (trackValue q₂ (reverseFrame M p) * turnValue q₂ (⟨1, by simp⟩, p)) := by
  set p₀ := reverseFrame M p with hp₀
  let b := Real.log (deriv β 0)
  have hb : b = Real.log (deriv β 0) := rfl
  let G : C(ℝ × ℝ, Manifold.OrientedFrameBundle X.orientation) :=
    (loopFrames hor hE).comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ p₀))
  have f₁ : ∀ t, push ho₁ hd₁ (cylinderFrame M (t, p₀)) = G (pieceParameters hβ 0 t) := fun t =>
    push_cylinderFrame_eq_loopFrames hor hE hβ (c := 0) (fun w => by rw [hj₁, zero_add]) ho₁ hd₁
      t p₀
  have f₂ : ∀ t, push ho₂ hd₂ (cylinderFrame M (t, p₀)) = G (pieceParameters hβ 1 t) := fun t =>
    push_cylinderFrame_eq_loopFrames hor hE hβ hj₂ ho₂ hd₂ t p₀
  obtain ⟨hβ0, hβ1⟩ := hβ.apply_zero_and_one
  have u0 : pieceParameters hβ 0 ⟨0, by simp⟩ = (0, b) := by simp [pieceParameters, hβ0, hb]
  have u1 : pieceParameters hβ 0 ⟨1, by simp⟩ = (1, b) := by
    simp [pieceParameters, hβ1, hb, hβ.deriv_one]
  have v0 : pieceParameters hβ 1 ⟨0, by simp⟩ = (1, b) := by simp [pieceParameters, hβ0, hb]
  have v1 : pieceParameters hβ 1 ⟨1, by simp⟩ = (2, b) := by
    simp [pieceParameters, hβ1, hb, hβ.deriv_one]
    norm_num
  let T := timeToOne (⟨0, by simp⟩ : Icc (0 : ℝ) 1)
  let θ₁ : Path ((0 : ℝ), b) (1, b) :=
    (T.map (pieceParameters hβ 0).continuous).cast u0.symm u1.symm
  let θ₂ : Path ((1 : ℝ), b) (2, b) :=
    (T.map (pieceParameters hβ 1).continuous).cast v0.symm v1.symm
  have hθ : q.transport.toFun (π.map G.continuous) =
      q.transport.toFun (θ₁.map G.continuous) * q.transport.toFun (θ₂.map G.continuous) := by
    rw [← q.transport.map_homotopic
      ((SimplyConnectedSpace.paths_homotopic (θ₁.trans θ₂) π).map G), Path.map_trans,
      PathTransport.map_trans]
  have e₁ : q.transport.toFun (θ₁.map G.continuous) = q.transport.toFun
      (((T.prod (Path.refl p₀)).map (cylinderFrame M).continuous).map
        (push ho₁ hd₁).continuous) :=
    q.transport.toFun_congr _ _ fun t => (f₁ (T t)).symm
  have e₂ : q.transport.toFun (θ₂.map G.continuous) = q.transport.toFun
      (((T.prod (Path.refl p₀)).map (cylinderFrame M).continuous).map
        (push ho₂ hd₂).continuous) :=
    q.transport.toFun_congr _ _ fun t => (f₂ (T t)).symm
  let track : Path (timeFrame M ⟨0, by simp⟩ p₀) (timeFrame M ⟨1, by simp⟩ p₀) :=
    (T.prod (Path.refl p₀)).map (cylinderFrame M).continuous
  let t₀ : Path (timeFrame M ⟨0, by simp⟩ p₀) (bentTimeFrame M ⟨0, by simp⟩ p) :=
    (turnHomotopy M ⟨0, by simp⟩).evalAt p
  let t₁ : Path (timeFrame M ⟨1, by simp⟩ p₀) (bentTimeFrame M ⟨1, by simp⟩ p) :=
    (turnHomotopy M ⟨1, by simp⟩).evalAt p
  -- the two turns are one path in the loop
  have hturn : q.transport.toFun (t₀.map (push ho₁ hd₁).continuous) =
      q.transport.toFun (t₁.map (push ho₂ hd₂).continuous) := by
    refine q.transport.toFun_congr _ _ fun s => ?_
    show push ho₁ hd₁ (rotationLoop (cylinderFrame M (⟨0, by simp⟩, p₀)) collarIndex
        firstSliceIndex collarIndex_ne (Circle.exp (Real.pi * (s : ℝ)))) =
      push ho₂ hd₂ (rotationLoop (cylinderFrame M (⟨1, by simp⟩, p₀)) collarIndex
        firstSliceIndex collarIndex_ne (Circle.exp (Real.pi * (s : ℝ))))
    have r₁ := ContinuousMap.congr_fun (pushMap_comp_rotationLoop (hf := ho₁) (hc := hd₁)
      (h := rfl) (cylinderFrame M (⟨0, by simp⟩, p₀)) collarIndex_ne)
      (Circle.exp (Real.pi * (s : ℝ)))
    have r₂ := ContinuousMap.congr_fun (pushMap_comp_rotationLoop (hf := ho₂) (hc := hd₂)
      (h := rfl) (cylinderFrame M (⟨1, by simp⟩, p₀)) collarIndex_ne)
      (Circle.exp (Real.pi * (s : ℝ)))
    have he : push ho₁ hd₁ (cylinderFrame M (⟨0, by simp⟩, p₀)) =
        push ho₂ hd₂ (cylinderFrame M (⟨1, by simp⟩, p₀)) := by
      rw [f₁, f₂, u0, v1]
      have := loopFrames_add_two hor hE hper 0 b p₀
      rw [zero_add] at this
      exact this.symm
    refine r₁.trans (Eq.trans ?_ r₂.symm)
    rw [he]
  have s₁ : q.transport.toFun ((t₀.symm.trans track).map (push ho₁ hd₁).continuous) =
      q₁.transport.toFun (t₀.symm.trans track) :=
    toFun_eq_of_isPullback ho₁ hd₁ h₁ _ (Or.inr ⟨ha₁, hb₁⟩)
  have s₂ : q.transport.toFun ((track.trans t₁).map (push ho₂ hd₂).continuous) =
      q₂.transport.toFun (track.trans t₁) :=
    toFun_eq_of_isPullback ho₂ hd₂ h₂ _ (Or.inr ⟨ha₂, hb₂⟩)
  rw [Path.map_trans, PathTransport.map_trans, PathTransport.map_trans, ← Path.map_symm,
    PathTransport.toFun_symm, PathTransport.toFun_symm, Int.units_inv_eq_self,
    Int.units_inv_eq_self] at s₁
  rw [Path.map_trans, PathTransport.map_trans, PathTransport.map_trans] at s₂
  show q.transport.toFun (π.map G.continuous) = _
  rw [hθ, e₁, e₂]
  show _ = q₁.transport.toFun t₀ * q₁.transport.toFun track *
    (q₂.transport.toFun track * q₂.transport.toFun t₁)
  rw [← s₁, ← s₂, hturn]
  have hsq := Int.units_mul_self (q.transport.toFun (t₁.map (push ho₂ hd₂).continuous))
  calc _ = (q.transport.toFun (t₁.map (push ho₂ hd₂).continuous) *
          q.transport.toFun (t₁.map (push ho₂ hd₂).continuous)) *
        (q.transport.toFun (track.map (push ho₁ hd₁).continuous) *
          q.transport.toFun (track.map (push ho₂ hd₂).continuous)) := by
        rw [hsq, one_mul]
        rfl
    _ = _ := by ac_rfl

/-- **Loops in one slice have the transports of the first piece.** -/
theorem toFun_loopFrames_slice_eq (hβ : IsCylinderReparam β)
    (hj₁ : ∀ w, j₁ w = E (β ((cylinderDiffeomorph M w).1 : ℝ), (cylinderDiffeomorph M w).2))
    (ho₁ : (cylinder M).orientation.Preserves X.orientation j₁)
    (hd₁ : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1 j₁)
    (h₁ : q₁.IsPullback j₁ q A₁) {p : Manifold.OrientedFrameBundle M.orientation}
    (γ : Path p p) :
    q.transport.toFun (γ.map ((loopFrames hor hE).comp ((ContinuousMap.const _
        ((0 : ℝ), Real.log (deriv β 0))).prodMk (ContinuousMap.id _))).continuous) =
      (q₁.transport.comap (timeFrame M ⟨0, by simp⟩)).toFun γ := by
  refine Eq.trans ?_ (toFun_eq_of_isPullback ho₁ hd₁ h₁
    (γ.map (timeFrame M ⟨0, by simp⟩).continuous) (Or.inl rfl))
  refine q.transport.toFun_congr _ _ fun t => Eq.symm ?_
  refine (push_cylinderFrame_eq_loopFrames hor hE hβ (c := 0) (fun w => by rw [hj₁, zero_add])
    ho₁ hd₁ _ _).trans ?_
  show loopFrames hor hE ((0 + β 0, Real.log (deriv β 0)), γ t) = _
  rw [hβ.apply_zero_and_one.1, zero_add]
  rfl

end BordismB

end
