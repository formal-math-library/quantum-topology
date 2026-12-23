/-
A cylinder swept out by the tracks of end frames.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.ProductCylinder
import Canon.Lemmas.Covering.Existence

/-!
# Tracks of end frames

A family of maps from the identity moves the frames of an end along tracks.  When these are the
vertical lines of a cylinder mapped into the manifold, the spin structure can be changed by marks
off the ends so that it pulls back along the last map to itself and along the cylinder to the
product.

## Main results

* `Manifold.OrientedFrameBundle.continuous_push_family`
* `Canon.LinkedBordism.injective_verticalFreeFrame`
* `Canon.SpinLinkedBordism.exists_isPullback_of_track`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Manifold.OrientedFrameBundle

noncomputable section

namespace Manifold.OrientedFrameBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {o : Orientation I M} {o' : Orientation I' M'}

omit [FiniteDimensional ℝ E] in
/-- A continuously differentiable family of maps carries frames continuously in the parameter and
the frame. -/
theorem continuous_push_family {F : ℝ → M → M'}
    (hF : ContMDiff (𝓘(ℝ).prod I) I' 1 (uncurry F)) (hp : ∀ t, o.Preserves o' (F t))
    (hc : ∀ t, ContMDiff I I' 1 (F t)) :
    Continuous fun z : ℝ × OrientedFrameBundle o => push (hp z.1) (hc z.1) z.2 := by
  apply Continuous.subtype_mk
  refine Continuous.prodMk ?_ (continuous_pi fun k => ?_)
  · exact hF.continuous.comp (continuous_fst.prodMk
      (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
  · have hlift : Continuous fun z : ℝ × OrientedFrameBundle o =>
        (equivTangentBundleProd 𝓘(ℝ) ℝ I M).symm
          ((⟨z.1, 0⟩ : TangentBundle 𝓘(ℝ) ℝ), z.2.1.2 k) :=
      (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
        (((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ) : ℝ → Type _) (IB := 𝓘(ℝ))
          (n := 0)).continuous.comp continuous_fst).prodMk
            ((continuous_apply k).comp
              (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))
    refine ((hF.continuous_tangentMap le_rfl).comp hlift).congr fun z => ?_
    show tangentMap (𝓘(ℝ).prod I) I' (uncurry F) _ = tangentMap I I' (F z.1) (z.2.1.2 k)
    beta_reduce
    generalize z.2.1.2 k = v
    obtain ⟨x, w⟩ := v
    rw [show F z.1 = uncurry F ∘ fun y => (z.1, y) from rfl,
      tangentMap_comp_at (f := fun y => (z.1, y)) _ (hF.mdifferentiable one_ne_zero _)
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id :
          MDifferentiableAt I (𝓘(ℝ).prod I) (fun y => (z.1, y)) x)]
    refine congrArg (tangentMap (𝓘(ℝ).prod I) I' (uncurry F))
      (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
    show ((0 : ℝ), w) = mfderiv I (𝓘(ℝ).prod I) (fun y => (z.1, y)) x w
    rw [mfderiv_prod_right]
    rfl

end Manifold.OrientedFrameBundle

namespace BordismB

/-- A cylinder frame remembers the time and the frame of the surface. -/
theorem injective_cylinderFrame {m : ℕ} (M : ClosedOrientedManifold m) :
    Injective (cylinderFrame M) := by
  rintro ⟨t, p⟩ ⟨t', p'⟩ h
  have h₀ := (proj_cylinderFrame (t, p)).symm.trans
    ((congrArg (fun b => cylinderDiffeomorph M (proj b)) h).trans (proj_cylinderFrame (t', p')))
  have hp := (isAdapted_cylinderFrame t p).2.2.2
  have hp' := (isAdapted_cylinderFrame t' p').2.2.2
  rw [h] at hp
  refine Prod.ext (Prod.ext_iff.1 h₀).1 (Subtype.ext (Prod.ext (Prod.ext_iff.1 h₀).2
    (funext fun k => ?_)))
  obtain ⟨k, rfl⟩ : ∃ l : Fin m, k = Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm l :=
    ⟨Fin.cast finrank_euclideanSpace_fin k, by simp⟩
  exact (hp k).2.symm.trans (hp' k).2

end BordismB

namespace Canon

namespace LinkedBordism

/-- A vertical frame remembers the time and the frame of the surface. -/
theorem injective_verticalFreeFrame (S : BordismB.ExtendedSurface) :
    Injective (verticalFreeFrame S) := fun z z' h =>
  BordismB.injective_cylinderFrame S.surface
    ((SpinLinkedBordism.pushMap_toAdapted_verticalFreeFrame S z).symm.trans
      ((congrArg _ h).trans (SpinLinkedBordism.pushMap_toAdapted_verticalFreeFrame S z')))

end LinkedBordism

/-- The point of the segment at time `τ` on the way from `a` to `b`. -/
def segmentPoint (a b : Icc (0 : ℝ) 1) (τ : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨(1 - Real.smoothTransition τ) * a + Real.smoothTransition τ * b,
    add_nonneg (mul_nonneg (by linarith [Real.smoothTransition.le_one τ]) a.2.1)
      (mul_nonneg (Real.smoothTransition.nonneg τ) b.2.1),
    by nlinarith [Real.smoothTransition.le_one τ, Real.smoothTransition.nonneg τ,
      a.2.2, b.2.2]⟩

@[simp]
theorem segmentPoint_zero (a b : Icc (0 : ℝ) 1) : segmentPoint a b 0 = a :=
  Subtype.ext (by simp [segmentPoint])

@[simp]
theorem segmentPoint_one (a b : Icc (0 : ℝ) 1) : segmentPoint a b 1 = b :=
  Subtype.ext (by simp [segmentPoint])

@[simp]
theorem segmentPoint_self (a : Icc (0 : ℝ) 1) (τ : ℝ) : segmentPoint a a τ = a :=
  Subtype.ext (by simp only [segmentPoint]; ring)

theorem continuous_segmentPoint (a : Icc (0 : ℝ) 1) :
    Continuous fun q : ℝ × Icc (0 : ℝ) 1 => segmentPoint a q.2 q.1 := by
  refine Continuous.subtype_mk ?_ _
  have h := Real.smoothTransition.continuous
  fun_prop

namespace SpinLinkedBordism

open LinkedBordism (unitCylinder verticalFreeFrame)

variable {S : BordismB.ExtendedSpinSurface} {N : Type} [TopologicalSpace N]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) N]
  [IsManifold (collarModel 2) 1 N] {o : _root_.Manifold.Orientation (collarModel 2) N}

/-- **The spin structure along tracks.**  `G` moves the frames of an end along the vertical lines
of the cylinder carried by `g` and fixes those of `B`.  Then some change of marks, trivial on both,
pulls back along `G 1` to the given structure and along `g` to the product. -/
theorem exists_isPullback_of_track (q₀ : _root_.Manifold.RigidSpinStructure o) {G : ℝ → N → N}
    (hG : ContMDiff (𝓘(ℝ).prod (collarModel 2)) (collarModel 2) 1 (uncurry G))
    (hGp : ∀ t, o.Preserves o (G t)) (hGc : ∀ t, ContMDiff (collarModel 2) (collarModel 2) 1 (G t))
    (hG₀ : G 0 = id) (hG₁ : Topology.IsEmbedding (G 1))
    (B : Set (_root_.Manifold.OrientedFrameBundle o))
    (endFrame : C(_root_.Manifold.OrientedFrameBundle S.toExtendedSurface.surface.orientation,
      _root_.Manifold.OrientedFrameBundle o))
    (hB : ∀ P ∈ B, ∀ t, push (hGp t) (hGc t) P = P)
    (hend : q₀.transport.comap endFrame = S.spin.transport)
    (hmid : ∀ p, push (hGp 1) (hGc 1) (endFrame p) ∉ B ∪ range endFrame)
    {g : (unitCylinder S.toExtendedSurface).linkFree → N}
    (hg : (unitCylinder S.toExtendedSurface).freeOrientation.Preserves o g)
    (hgc : ContMDiff (collarModel 2) (collarModel 2) 1 g) {a₀ a₁ : Icc (0 : ℝ) 1}
    (ha : a₀ = 0 ∧ a₁ = 1 ∨ a₀ = 1 ∧ a₁ = 0)
    (htrack : ∀ t p, push (hGp t) (hGc t) (endFrame p) =
      push hg hgc (verticalFreeFrame S.toExtendedSurface (segmentPoint a₀ a₁ t, p))) :
    ∃ q : _root_.Manifold.RigidSpinStructure o, q.IsPullback id q₀ (B ∪ range endFrame) ∧
      q₀.IsPullback (G 1) q (B ∪ range endFrame) ∧
      (idCylinder S).spin.IsPullback g q (idCylinder S).freeEndFrames := by
  classical
  let Φ : C(_root_.Manifold.OrientedFrameBundle o, _root_.Manifold.OrientedFrameBundle o) :=
    push (hGp 1) (hGc 1)
  have hz : ∀ P, push (hGp 0) (hGc 0) P = P := fun P =>
    (DFunLike.congr_fun (pushMap_congr hG₀ (hGp 0) (_root_.Manifold.Orientation.Preserves.id o)
      (hGc 0) contMDiff_id rfl) P).trans (push_id _ _ P)
  let Hm : ContinuousMap.Homotopy (ContinuousMap.id _) Φ :=
    { toFun := fun z => push (hGp (z.1 : ℝ)) (hGc (z.1 : ℝ)) z.2
      continuous_toFun := (continuous_push_family hG hGp hGc).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := hz
      map_one_left := fun _ => rfl }
  let u := fun P => q₀.transport.toFun (Hm.evalAt P)
  have hu : q₀.transport.comap Φ = q₀.transport.gauge u :=
    q₀.transport.comap_eq_gauge_of_homotopy Hm
  have hΦ : Injective Φ := (isEmbedding_push (hGp 1) (hGc 1) hG₁).injective
  let v : _root_.Manifold.OrientedFrameBundle o → ℤˣ :=
    Function.extend (fun P : range endFrame => Φ P.1) (fun P => (u P.1)⁻¹) fun _ => 1
  have hv₁ : ∀ P ∈ B ∪ range endFrame, v P = 1 := fun P hP =>
    Function.extend_apply' _ _ _ fun ⟨⟨_, p, rfl⟩, e⟩ =>
      hmid p (show Φ (endFrame p) ∈ _ by rw [show Φ (endFrame p) = P from e]; exact hP)
  have hv : ∀ p, v (Φ (endFrame p)) = (u (endFrame p))⁻¹ := fun p =>
    (hΦ.comp Subtype.val_injective).extend_apply _ _ ⟨_, p, rfl⟩
  refine ⟨q₀.gauge v, _root_.Manifold.RigidSpinStructure.isPullback_id_iff.2 ⟨v, hv₁, rfl⟩,
    (_root_.Manifold.RigidSpinStructure.isPullback_iff (hGp 1) (hGc 1)).2
      ⟨fun P => (u P * v (Φ P))⁻¹, ?_, ?_⟩, ?_⟩
  · rintro P (hP | ⟨p, rfl⟩)
    · have e : Φ P = P := hB P hP 1
      have hu₁ : u P = 1 :=
        (q₀.transport.toFun_congr (Hm.evalAt P) (Path.refl P) fun t => hB P hP t).trans
          (q₀.transport.map_refl P)
      show (u P * v (Φ P))⁻¹ = 1
      rw [e, hu₁, hv₁ P (Or.inl hP), mul_one, inv_one]
    · show (u _ * v (Φ _))⁻¹ = 1
      rw [hv, mul_inv_cancel, inv_one]
  · rw [_root_.Manifold.RigidSpinStructure.transport_gauge, PathTransport.comap_gauge]
    show _ = ((q₀.transport.comap Φ).gauge (v ∘ Φ)).gauge _
    rw [hu, PathTransport.gauge_gauge, PathTransport.gauge_gauge]
    refine (PathTransport.gauge_one _).symm.trans (congrArg _ (funext fun P => ?_))
    show 1 = u P * (v (Φ P) * (u P * v (Φ P))⁻¹)
    rw [← mul_assoc, mul_inv_cancel]
  · let V : C(Icc (0 : ℝ) 1 × _root_.Manifold.OrientedFrameBundle _,
        _root_.Manifold.OrientedFrameBundle o) :=
      (push hg hgc).comp (verticalFreeFrame S.toExtendedSurface)
    let X := (q₀.gauge v).transport.comap V
    let ι : C(Icc (0 : ℝ) 1 × _root_.Manifold.OrientedFrameBundle
          S.toExtendedSurface.surface.orientation,
        Icc (0 : ℝ) 1 × _root_.Manifold.OrientedFrameBundle
          S.toExtendedSurface.surface.orientation) :=
      ⟨fun z => (a₀, z.2), continuous_const.prodMk continuous_snd⟩
    let F : ContinuousMap.Homotopy ι (ContinuousMap.id _) :=
      { toFun := fun z => (segmentPoint a₀ z.2.1 (z.1 : ℝ), z.2.2)
        continuous_toFun := ((continuous_segmentPoint a₀).comp
          ((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)
        map_zero_left := fun z => Prod.ext (segmentPoint_zero _ _) rfl
        map_one_left := fun z => Prod.ext (by simp) rfl }
    let k := fun z => X.toFun (F.evalAt z)
    have h₀ : X.comap ι = S.spin.transport.comap ⟨Prod.snd, continuous_snd⟩ := by
      have e : V.comp ι = endFrame.comp ⟨Prod.snd, continuous_snd⟩ :=
        ContinuousMap.ext fun z => ((hz (endFrame z.2)).symm.trans ((htrack 0 z.2).trans
          (by rw [segmentPoint_zero]; rfl))).symm
      rw [show X.comap ι = (q₀.gauge v).transport.comap (V.comp ι) from rfl, e,
        _root_.Manifold.RigidSpinStructure.transport_gauge, PathTransport.comap_gauge,
        show v ∘ (endFrame.comp ⟨Prod.snd, continuous_snd⟩) = fun _ => 1 from
          funext fun z => hv₁ _ (Or.inr ⟨z.2, rfl⟩),
        PathTransport.gauge_one, PathTransport.comap_comp, hend]
    have hX : X = (S.spin.transport.comap ⟨Prod.snd, continuous_snd⟩).gauge k :=
      h₀ ▸ X.comap_eq_gauge_of_homotopy F
    have hk₀ : ∀ p, k (a₀, p) = 1 := fun p =>
      (X.toFun_congr (F.evalAt (a₀, p)) (Path.refl (a₀, p)) fun t =>
        Prod.ext (segmentPoint_self a₀ t) rfl).trans (X.map_refl _)
    have hk₁ : ∀ p, k (a₁, p) = 1 := fun p => by
      show (q₀.transport.gauge v).toFun ((F.evalAt (a₁, p)).map V.continuous) = 1
      rw [PathTransport.toFun_congr _ ((F.evalAt (a₁, p)).map V.continuous)
        (Hm.evalAt (endFrame p)) fun t => (htrack t p).symm, PathTransport.gauge_toFun]
      show (v (endFrame p))⁻¹ * u (endFrame p) * v (Φ (endFrame p)) = 1
      rw [hv₁ _ (Or.inr ⟨p, rfl⟩), hv, inv_one, one_mul, mul_inv_cancel]
    let w : _root_.Manifold.OrientedFrameBundle
        (unitCylinder S.toExtendedSurface).freeOrientation → ℤˣ :=
      Function.extend (verticalFreeFrame S.toExtendedSurface) (fun z => (k z)⁻¹) fun _ => 1
    have hw : ∀ z, w (verticalFreeFrame S.toExtendedSurface z) = (k z)⁻¹ :=
      (LinkedBordism.injective_verticalFreeFrame _).extend_apply _ _
    let R := (_root_.Manifold.RigidSpinStructure.comap hg hgc (q₀.gauge v)).gauge w
    have hR : IsProductCylinder R := by
      show ((_root_.Manifold.RigidSpinStructure.comap hg hgc (q₀.gauge v)).transport.gauge w).comap
        _ = _
      rw [PathTransport.comap_gauge]
      show X.gauge _ = _
      rw [hX, PathTransport.gauge_gauge]
      refine Eq.trans (congrArg _ (funext fun z => ?_)) (PathTransport.gauge_one _)
      rw [comp_apply, hw, mul_inv_cancel]
    refine (hR.isPullback_id (isProductCylinder_idCylinder S)).comp
      (_root_.Manifold.Orientation.Preserves.id _) hg hg contMDiff_id hgc
      (B := (idCylinder S).freeEndFrames) ?_ fun P hP => by
        rwa [_root_.Manifold.OrientedFrameBundle.push_id]
    refine (_root_.Manifold.RigidSpinStructure.isPullback_iff hg hgc).2 ⟨w, ?_, rfl⟩
    rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · show w ((unitCylinder S.toExtendedSurface).inFreeFrame p) = 1
      rw [LinkedBordism.inFreeFrame_unitCylinder, hw]
      rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hk₀, inv_one]
      · rw [hk₁, inv_one]
    · show w ((unitCylinder S.toExtendedSurface).outFreeFrame p) = 1
      rw [LinkedBordism.outFreeFrame_unitCylinder, hw]
      rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hk₁, inv_one]
      · rw [hk₀, inv_one]

end SpinLinkedBordism

end Canon

end
