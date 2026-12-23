/-
Spin structures on simply connected pieces and their restrictions to an end.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Marks
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Restriction
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Transfer.Separation
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Transfer.VariantCount
import Canon.Lemmas.Manifold.SpinTorsor
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Spin structures on simply connected pieces

Where loops are null-homotopic two spin structures in rigid form differ by a change of marks, and
a manifold of dimension three with an immersion in space has one.  So a bordism without link from
the empty surface with such structures has one spin variant when each component meets a connected
part of the surface, and two when it is connected and the surface has two connected parts.

## Main definitions

* `Canon.LinkedBordism.flippedVariant`: a variant with the marks changed over the surface.

## Main results

* `Manifold.RigidSpinStructure.exists_eq_gauge_of_homotopic_refl`
* `Manifold.RigidSpinStructure.nonempty_of_bijective_mfderiv`
* `Canon.LinkedBordism.exists_isSpinVariant`, `subsingleton_spinVariant`, `spinVariant_eq_or_eq`
-/

open scoped Manifold ContDiff Topology
open Set Function Module TopologicalSpace Topology

noncomputable section

namespace Manifold

namespace RigidSpinStructure

open OrientedFrameBundle

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Orientation I M}

/-- Where loops are null-homotopic two structures differ by a change of marks. -/
theorem exists_eq_gauge_of_homotopic_refl (hE : 0 < finrank ℝ E)
    (hM : ∀ (x : M) (ℓ : Path x x), ℓ.Homotopic (Path.refl x)) (q q' : RigidSpinStructure o) :
    ∃ k, q' = q.gauge k := by
  obtain ⟨ρ, hρ⟩ := exists_baseTransport hE q q'
  refine exists_eq_gauge_of_forall_loop q q' fun z ℓ => ?_
  have h := hρ z ℓ
  rw [ρ.map_homotopic (hM _ _), ρ.map_refl] at h
  calc q.toFun ℓ = q.toFun ℓ * (q.toFun ℓ * q'.toFun ℓ) := by rw [h, mul_one]
    _ = q'.toFun ℓ := by rw [← mul_assoc, Int.units_mul_self, one_mul]

omit [FiniteDimensional ℝ E] in
/-- **A manifold of dimension three with an immersion in space has a spin structure in rigid
form.** -/
theorem nonempty_of_bijective_mfderiv (hE : finrank ℝ E = 3)
    {g : M → EuclideanSpace ℝ (Fin 3)} (hg : ContMDiff I (𝓡 3) 1 g)
    (hb : ∀ x, Bijective (mfderiv I (𝓡 3) g x)) : Nonempty (RigidSpinStructure o) := by
  let ι : Fin (finrank ℝ E) ≃ Fin 3 := finCongr hE
  let m : OrientedFrameBundle o → Matrix (Fin 3) (Fin 3) ℝ := fun p a k =>
    (show EuclideanSpace ℝ (Fin 3) from (tangentMap I (𝓡 3) g (p.1.2 (ι.symm k))).2) a
  have hm : Continuous m := continuous_pi fun a => continuous_pi fun k => by
    have h1 : Continuous fun p : OrientedFrameBundle o => tangentMap I (𝓡 3) g (p.1.2 (ι.symm k)) :=
      (hg.continuous_tangentMap le_rfl).comp
        ((continuous_apply (ι.symm k)).comp (continuous_snd.comp continuous_subtype_val))
    exact (EuclideanSpace.proj a).continuous.comp
      ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph (𝓡 3)).continuous).comp h1)
  let D : M → E →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := fun x =>
    (show E →L[ℝ] EuclideanSpace ℝ (Fin 3) from mfderiv I (𝓡 3) g x).toLinearMap
  have hvec : ∀ p k a, m p a k = (D p.1.1 (vec p (ι.symm k) : E)) a := fun p k a => by
    obtain ⟨b, -, hv⟩ := p.2
    simp only [m, vec]
    rw [hv (ι.symm k)]
    rfl
  have hdet : ∀ p, (m p).det ≠ 0 := fun p => by
    obtain ⟨b, -, hv⟩ := p.2
    let bE : Basis (Fin (finrank ℝ E)) ℝ E := b
    let A : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := LinearEquiv.ofBijective (D p.1.1) (hb p.1.1)
    let B : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := (bE.map A).reindex ι
    have hk : ∀ k, (vec p k : E) = bE k := fun k => by
      show (p.1.2 k).2 = _
      rw [hv k]
      rfl
    have : m p = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix B := by
      ext a k
      rw [hvec, hk, Basis.toMatrix_apply, Basis.reindex_apply, Basis.map_apply]
      rfl
    rw [this, ← Basis.det_apply]
    exact ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.isUnit_det B).ne_zero
  let d : OrientedFrameBundle o → Matrix (Fin 3) (Fin 3) ℝ := fun p =>
    Matrix.diagonal (update 1 0 ((m p).det / |(m p).det|))
  let f : C(OrientedFrameBundle o, ↥(Matrix.DetPos (Fin 3))) :=
    ⟨fun p => ⟨d p * m p, by
      show 0 < (d p * m p).det
      rw [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three]
      simp only [update_self, ne_eq, one_ne_zero, not_false_eq_true, update_of_ne,
        Fin.reduceEq, Pi.one_apply, mul_one, div_mul_eq_mul_div]
      exact div_pos (mul_self_pos.2 (hdet p)) (abs_pos.2 (hdet p))⟩, by
      refine Continuous.subtype_mk (Continuous.matrix_mul (Continuous.matrix_diagonal ?_) hm) _
      exact continuous_const.update 0
        ((hm.matrix_det).div₀ hm.matrix_det.abs fun p => abs_ne_zero.2 (hdet p))⟩
  obtain ⟨τ, hτ, -⟩ := Matrix.exists_transport_detPos (n := 3) rfl
  refine ⟨.ofTransport (τ.comap f) fun p i j h => (τ.toFun_congr
    ((FundamentalGroup.circleLoop (rotationLoop p i j h)).map f.continuous) _ fun t => ?_).trans
      (hτ (f p) (ι i) (ι j) fun e => h (ι.injective e))⟩
  have hrot : ∀ z : Circle, m (rotationLoop p i j h z) =
      m p * Matrix.planeRotation (ι i) (ι j) (z : ℂ) := fun z => by
    rw [← frameOfMatrix_rotationLoop]
    ext a k
    rw [hvec]
    let v : Fin (finrank ℝ E) → E := fun l => vec p l
    show (D p.1.1 (∑ l, Matrix.planeRotation i j (z : ℂ) l (ι.symm k) • v l)) a = _
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply, Matrix.mul_apply,
      ← Equiv.sum_comp ι]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hR : Matrix.planeRotation i j (z : ℂ) l (ι.symm k) =
        Matrix.planeRotation (ι i) (ι j) (z : ℂ) (ι l) k := by
      simp only [Matrix.planeRotation_apply, Equiv.apply_eq_iff_eq]
      simp only [Equiv.eq_symm_apply]
    rw [← hR, hvec, map_smul, Equiv.symm_apply_apply]
    exact mul_comm _ _
  have hd : ∀ z : Circle, d (rotationLoop p i j h z) = d p := fun z => by
    have hpos := Matrix.det_planeRotation_pos (fun e => h (ι.injective e)) z
    simp only [d, hrot, Matrix.det_mul, abs_mul, abs_of_pos hpos]
    rw [mul_div_mul_right _ _ hpos.ne']
  have key : ∀ z : Circle, f (rotationLoop p i j h z) =
      f p * Matrix.rotationLoop (ι i) (ι j) (fun e => h (ι.injective e)) z := fun z => by
    refine Subtype.ext ?_
    rw [Matrix.DetPos.coe_mul]
    show d _ * m _ = d p * m p * Matrix.planeRotation (ι i) (ι j) (z : ℂ)
    rw [hd z, hrot z, Matrix.mul_assoc]
  exact key _

end RigidSpinStructure

namespace OrientedFrameBundle

/-- Frames over points that are joined are joined. -/
theorem joined_of_joined_proj {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] {o : Orientation I M} {p q : OrientedFrameBundle o}
    (h : Joined p.1.1 q.1.1) : Joined p q := by
  obtain ⟨γ⟩ := h
  obtain ⟨ℓ, h0, hℓ⟩ := exists_lift o γ.toContinuousMap p γ.source.symm
  obtain ⟨δ, -⟩ := exists_path_forall_proj_eq (ℓ 1) q ((hℓ 1).trans γ.target)
  exact Joined.trans ⟨⟨ℓ, h0, rfl⟩⟩ ⟨δ⟩

end OrientedFrameBundle

end Manifold

/-- Loops of a space are null-homotopic when their images under a homeomorphism are. -/
theorem Path.homotopic_refl_of_homeomorph {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {a : A} (ℓ : Path a a) (e : A ≃ₜ B)
    (h : (ℓ.map e.continuous).Homotopic (Path.refl (e a))) : ℓ.Homotopic (Path.refl a) := by
  obtain ⟨F⟩ := h
  exact ⟨{ toFun := fun z => e.symm (F z)
           continuous_toFun := e.symm.continuous.comp F.continuous
           map_zero_left := fun t => by simp
           map_one_left := fun t => by simp
           prop' := fun s t ht => by
             have := F.prop' s t ht
             simp only [ContinuousMap.coe_mk] at this ⊢
             exact (congrArg e.symm this).trans (e.symm_apply_apply _) }⟩

/-- Where the loops of two spaces are null-homotopic, so are those of their disjoint union. -/
theorem Path.homotopic_refl_sum {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (hA : ∀ (a : A) (ℓ : Path a a), ℓ.Homotopic (Path.refl a))
    (hB : ∀ (b : B) (ℓ : Path b b), ℓ.Homotopic (Path.refl b))
    (x : A ⊕ B) (ℓ : Path x x) : ℓ.Homotopic (Path.refl x) := by
  have key : ∀ {C : Type} [TopologicalSpace C] (f : C → A ⊕ B), IsEmbedding f →
      IsClopen (range f) → (∀ (c : C) (m : Path c c), m.Homotopic (Path.refl c)) →
      x ∈ range f → ℓ.Homotopic (Path.refl x) := by
    rintro C _ f hf hcl hC ⟨c, rfl⟩
    have hmem : ∀ t, ℓ t ∈ range f := fun t =>
      ((hcl.preimage ℓ.continuous).eq_univ ⟨0, by simp⟩).symm.subset (mem_univ t)
    choose l hl using hmem
    have hlc : Continuous l := hf.isInducing.continuous_iff.2 (by
      convert ℓ.continuous using 1
      exact funext hl)
    let m : Path c c := ⟨⟨l, hlc⟩, hf.injective ((hl 0).trans ℓ.source),
      hf.injective ((hl 1).trans ℓ.target)⟩
    have h := (hC c m).map ⟨f, hf.continuous⟩
    rwa [show m.map hf.continuous = ℓ from Path.ext (funext hl),
      show (Path.refl c).map hf.continuous = Path.refl (f c) from Path.ext rfl] at h
  rcases x with a | b
  · exact key Sum.inl IsEmbedding.inl isClopen_range_inl hA (mem_range_self a)
  · exact key Sum.inr IsEmbedding.inr isClopen_range_inr hB (mem_range_self b)

namespace Canon

open _root_.Manifold.OrientedFrameBundle (push_toPart)

namespace Bordism

variable {S T : BordismB.ClosedOrientedManifold 2} (W : Bordism S.toOther T.toOther)

/-- Different frames of the surface give different frames of the outgoing end. -/
theorem injective_outFrame : Injective W.outFrame := fun p q h => by
  have hx : p.1.1 = q.1.1 := (Prod.ext_iff.1 (W.isOpenEmbedding_outCollar.injective
    (((W.proj_outFrame p).symm.trans (congrArg _ h)).trans (W.proj_outFrame q)))).1
  refine _root_.Manifold.OrientedFrameBundle.eq_of_forall_vec_eq p q hx fun a => ?_
  have hd := (((isLocalDiffeomorph_comp_swap W.isLocalDiffeomorph_outCollar) (0, p.1.1)
    ).mfderivToContinuousLinearEquiv (by simp)).injective
  have hv : ∀ r, (_root_.Manifold.OrientedFrameBundle.vec (W.outFrame r)
      (Fin.cast finrank_collar_eq (_root_.Orientation.finSumFinrankEquiv ℝ
        (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2)) (Sum.inr a))) :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      mfderiv ((𝓡∂ 1).prod (𝓡 2)) (collarModel 2) (W.outCollar ∘ Prod.swap) (0, r.1.1)
        ((0 : EuclideanSpace ℝ (Fin 1)), _root_.Manifold.OrientedFrameBundle.vec r a) := fun r => by
    refine (_root_.Manifold.OrientedFrameBundle.vec_pushMap (hf := W.preserves_outCollar_swap)
      (hc := (isLocalDiffeomorph_comp_swap W.isLocalDiffeomorph_outCollar).contMDiff.of_le
        (by simp)) (h := finrank_collar_eq) _ _).trans ?_
    simp only [Fin.cast_cast, Fin.cast_eq_self]
    exact congrArg _ (congrArg Bundle.TotalSpace.snd
      (_root_.Manifold.OrientedFrameBundle.slice_inr _ _ _ r a))
  have e := hv p
  rw [h, hv q, ← hx] at e
  exact (congrArg Prod.snd (hd e)).symm

end Bordism

namespace LinkedBordism

variable {S T : BordismB.ExtendedSurface} (W : LinkedBordism S.toOther T.toOther)

/-- Different frames of the surface give different frames of the outgoing end off the link. -/
theorem injective_outFreeFrame : Injective W.outFreeFrame := fun p q h =>
  W.bordism.injective_outFrame <| by
    have := congrArg (_root_.Manifold.OrientedFrameBundle.push
      (W.bordism.orientationB.restrictOpens_preserves W.linkFree) contMDiff_subtype_val) h
    have hg : ∀ x, _root_.Manifold.OrientedFrameBundle.proj (W.bordism.outFrame x) ∈ W.linkFree :=
      fun x hx => (notMem_zeroSections W.bordism (W.link_subset_interior hx)).2 ⟨x.1.1, rfl⟩
    exact (push_toPart (U := W.linkFree) _ hg p).symm.trans
      (this.trans (push_toPart (U := W.linkFree) _ hg q))

section Variant

open _root_.Manifold.RigidSpinStructure (isPullback_id_iff transport_gauge)

variable {U : BordismB.ExtendedSpinSurface}
  (x : LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
    U.toExtendedSurface.toOther)

/-- A structure off an empty link gives a spin variant when the structures on the surface differ
only by marks. -/
theorem exists_isSpinVariant (hx : x.link.image = ∅)
    (hU : ∀ σ : _root_.Manifold.RigidSpinStructure U.toExtendedSurface.surface.orientation,
      ∃ k, U.spin = σ.gauge k)
    (q : _root_.Manifold.RigidSpinStructure x.freeOrientation) : ∃ q', x.IsSpinVariant q' := by
  obtain ⟨k, hk⟩ := hU (x.restrictOut q)
  refine ⟨q.gauge (extend x.outFreeFrame k fun _ => 1), ?_, by simp [hx]⟩
  rw [transport_gauge, PathTransport.comap_gauge, ← x.transport_restrictOut, hk, transport_gauge]
  exact congrArg _ (funext fun p => x.injective_outFreeFrame.extend_apply _ _ p)

/-- Two variants differ by marks that are constant over each component of the surface. -/
theorem exists_variant_eq_gauge (hx : ∀ q q' : _root_.Manifold.RigidSpinStructure x.freeOrientation,
      ∃ k, q' = q.gauge k) {q q' : {q // x.IsSpinVariant q}} :
    ∃ k, q'.1 = q.1.gauge k ∧
      ∀ a b, Joined a b → k (x.outFreeFrame a) = k (x.outFreeFrame b) := by
  obtain ⟨k, hk⟩ := hx q.1 q'.1
  refine ⟨k, hk, fun a b ⟨γ⟩ => ?_⟩
  have h := congrArg (fun τ : PathTransport _ ℤˣ => τ.toFun γ) q'.2.1
  simp only [hk, transport_gauge, PathTransport.comap_gauge, q.2.1, PathTransport.gauge_toFun,
    comp_apply] at h
  rw [mul_comm _ (U.spin.transport.toFun γ), mul_assoc, mul_eq_left, inv_mul_eq_one] at h
  exact h

/-- Two variants whose marks are constant over the part of the surface in each component of the
bordism are one variant. -/
theorem spinVariant_mk_eq {q q' : {q // x.IsSpinVariant q}}
    {k : _root_.Manifold.OrientedFrameBundle x.freeOrientation → ℤˣ} (hk : q'.1 = q.1.gauge k)
    (hc : ∀ a b, x.frameComponent (x.outFreeFrame a) = x.frameComponent (x.outFreeFrame b) →
      k (x.outFreeFrame a) = k (x.outFreeFrame b)) :
    (Quotient.mk _ q' : x.SpinVariant) = Quotient.mk _ q := by
  let t := extend (fun a => x.frameComponent (x.outFreeFrame a)) (fun a => k (x.outFreeFrame a))
    fun _ => 1
  have hf : FactorsThrough (fun a => k (x.outFreeFrame a))
      fun a => x.frameComponent (x.outFreeFrame a) := fun a b e => hc a b e
  refine Quotient.sound (isPullback_id_iff.2 ⟨fun p => k p * t (x.frameComponent p),
    fun p hp => ?_, ?_⟩)
  · obtain ⟨b, rfl⟩ := x.mem_freeEndFrames_iff.1 hp
    show k (x.outFreeFrame b) * t _ = 1
    rw [show t (x.frameComponent (x.outFreeFrame b)) = k (x.outFreeFrame b) from
      hf.extend_apply _ b, Int.units_mul_self]
  · refine hk.trans (_root_.Manifold.RigidSpinStructure.transport_injective ?_)
    simp only [transport_gauge]
    conv_rhs => rw [← PathTransport.gauge_gauge]
    exact ((x.gauge_eq_self_iff _).2 ⟨t, rfl⟩).symm

/-- There is at most one variant when the points of the surface in one component of the bordism
are joined in the surface. -/
theorem subsingleton_spinVariant
    (hU : ∀ a b, ConnectedComponents.mk (x.bordism.outCollar (a, 0)) =
      ConnectedComponents.mk (x.bordism.outCollar (b, 0)) → Joined a b)
    (hx : ∀ q q' : _root_.Manifold.RigidSpinStructure x.freeOrientation, ∃ k, q' = q.gauge k) :
    Subsingleton x.SpinVariant := by
  refine ⟨fun v w => Quotient.inductionOn₂ v w fun q q' => ?_⟩
  obtain ⟨k, hk, hc⟩ := exists_variant_eq_gauge x hx (q := q') (q' := q)
  exact x.spinVariant_mk_eq hk fun a b e =>
    hc a b (_root_.Manifold.OrientedFrameBundle.joined_of_joined_proj (hU _ _ (by
      simpa only [frameComponent, proj_outFreeFrame] using e)))

variable {u : U.toExtendedSurface.surface.carrier → ℤˣ} (hu : IsLocallyConstant u)
  {q : _root_.Manifold.RigidSpinStructure x.freeOrientation} (hq : x.IsSpinVariant q)

/-- The variant with the marks changed by signs over the surface. -/
def flippedVariant : x.SpinVariant :=
  Quotient.mk _ ⟨((x.withSpin hq).markOut hu).spin, ((x.withSpin hq).markOut hu).restricts_out,
    ((x.withSpin hq).markOut hu).twisted⟩

/-- On a connected bordism signs that are not constant give another variant. -/
theorem flippedVariant_ne [ConnectedSpace x.bordism.carrier]
    {a b : U.toExtendedSurface.surface.carrier} (hab : u a ≠ u b) :
    x.flippedVariant hu hq ≠ Quotient.mk _ ⟨q, hq⟩ := by
  intro h
  obtain ⟨k, hk, e⟩ := isPullback_id_iff.1 (Quotient.exact h)
  have e' : q.transport.gauge (x.outMark u) = q.transport.gauge k :=
    congrArg _root_.Manifold.RigidSpinStructure.transport e
  have e'' : q.transport.gauge (fun p => x.outMark u p * k p) = q.transport := by
    rw [← PathTransport.gauge_gauge, e', PathTransport.gauge_gauge]
    simp only [Int.units_mul_self, PathTransport.gauge_one]
  obtain ⟨t, ht⟩ := (x.gauge_eq_self_iff _).1 e''
  have hval : ∀ r, u r.1.1 = t (x.frameComponent (x.outFreeFrame r)) := fun r => by
    have := congrFun ht (x.outFreeFrame r)
    rw [hk _ (Or.inr ⟨r, rfl⟩), mul_one, x.outMark_outFreeFrame] at this
    exact this
  have h1 := _root_.Manifold.OrientedFrameBundle.exists_proj_eq
    U.toExtendedSurface.surface.orientation (by rw [finrank_euclideanSpace_fin]; norm_num)
  obtain ⟨r₁, h₁⟩ := h1 a
  obtain ⟨r₂, h₂⟩ := h1 b
  have : PreconnectedSpace x.bordism.carrier := ConnectedSpace.toPreconnectedSpace
  have hc : x.frameComponent (x.outFreeFrame r₁) = x.frameComponent (x.outFreeFrame r₂) :=
    ConnectedComponents.coe_eq_coe'.2 (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
  refine hab ?_
  rw [← show r₁.1.1 = a from h₁, ← show r₂.1.1 = b from h₂, hval, hval, hc]

/-- **When two points reach every point of the surface and the signs tell them apart, every
variant is the given one or the changed one.** -/
theorem spinVariant_eq_or_eq {a b : U.toExtendedSurface.surface.carrier}
    (hab : u a = 1 ∧ u b = -1) (hU : ∀ z, Joined z a ∨ Joined z b)
    (hx : ∀ q q' : _root_.Manifold.RigidSpinStructure x.freeOrientation, ∃ k, q' = q.gauge k)
    (v : x.SpinVariant) : v = Quotient.mk _ ⟨q, hq⟩ ∨ v = x.flippedVariant hu hq := by
  induction v using Quotient.inductionOn with | _ w => ?_
  obtain ⟨k, hk, hc⟩ := exists_variant_eq_gauge x hx (q := ⟨q, hq⟩) (q' := w)
  have h1 := _root_.Manifold.OrientedFrameBundle.exists_proj_eq
    U.toExtendedSurface.surface.orientation (by rw [finrank_euclideanSpace_fin]; norm_num)
  obtain ⟨p₁, h₁⟩ := h1 a
  obtain ⟨p₂, h₂⟩ := h1 b
  let c₁ := k (x.outFreeFrame p₁)
  let c₂ := k (x.outFreeFrame p₂)
  have hval : ∀ r, k (x.outFreeFrame r) * c₁ = if c₁ = c₂ then 1 else u r.1.1 := fun r => by
    rcases hU r.1.1 with h | h
    · rw [hc r p₁ (_root_.Manifold.OrientedFrameBundle.joined_of_joined_proj (h₁.symm ▸ h)),
        Int.units_mul_self, hu.apply_eq_of_isPreconnected (isPreconnected_range
          h.somePath.continuous) ⟨0, h.somePath.source⟩ ⟨1, h.somePath.target⟩, hab.1, ite_self]
    · rw [hc r p₂ (_root_.Manifold.OrientedFrameBundle.joined_of_joined_proj (h₂.symm ▸ h)),
        hu.apply_eq_of_isPreconnected (isPreconnected_range h.somePath.continuous)
          ⟨0, h.somePath.source⟩ ⟨1, h.somePath.target⟩, hab.2]
      split_ifs with h
      · exact h ▸ Int.units_mul_self _
      · show c₂ * c₁ = -1
        rw [Int.units_ne_iff_eq_neg.1 h, mul_neg, Int.units_mul_self]
  have hk' : w.1 = q.gauge (fun p => k p * c₁) :=
    hk.trans (_root_.Manifold.RigidSpinStructure.transport_injective
      (by simp only [transport_gauge]; exact (PathTransport.gauge_mul_const _ k _).symm))
  by_cases h : c₁ = c₂
  · refine Or.inl (Quotient.sound (isPullback_id_iff.2 ⟨_, fun p hp => ?_, hk'⟩))
    obtain ⟨r, rfl⟩ := x.mem_freeEndFrames_iff.1 hp
    exact (hval r).trans (if_pos h)
  · refine Or.inr (Quotient.sound ?_)
    show w.1.IsPullback id (q.gauge (x.outMark u)) x.freeEndFrames
    rw [hk']
    refine (x.withSpin hq).isPullback_id_gauge_of_eqOn fun p hp => ?_
    obtain ⟨r, rfl⟩ := x.mem_freeEndFrames_iff.1 hp
    exact ((hval r).trans (if_neg h)).trans (x.outMark_outFreeFrame _ r).symm

omit hu hq in
/-- Every component meets the surface when every point is in the component of a collar point. -/
theorem componentsOffEnd_eq_empty (h : ∀ z, ∃ a, ConnectedComponents.mk z =
      ConnectedComponents.mk (x.bordism.outCollar (a, 0))) : x.componentsOffEnd = ∅ :=
  eq_empty_of_forall_notMem fun c hc => by
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨a, ha⟩ := h z
    exact hc a ha.symm

end Variant

section Pieces

variable {X Y : BordismB.ExtendedSurface} (W : LinkedBordism X.toOther Y.toOther)

/-- Off an empty link, where loops of the bordism are null-homotopic, two structures differ by
marks. -/
theorem exists_eq_gauge_of_homotopic_refl (hW : W.link.image = ∅)
    (hl : ∀ (z : W.bordism.carrier) (ℓ : Path z z), ℓ.Homotopic (Path.refl z))
    (q q' : _root_.Manifold.RigidSpinStructure W.freeOrientation) : ∃ k, q' = q.gauge k := by
  refine _root_.Manifold.RigidSpinStructure.exists_eq_gauge_of_homotopic_refl (by simp)
    (fun z ℓ => ?_) q q'
  let e : W.linkFree ≃ₜ W.bordism.carrier :=
    (Homeomorph.setCongr (show (W.linkFree : Set W.bordism.carrier) = univ by
      simp [LinkedBordism.linkFree, hW])).trans (Homeomorph.Set.univ _)
  exact ℓ.homotopic_refl_of_homeomorph e (hl _ _)

/-- A bordism in space has a structure on the complement of its link. -/
theorem nonempty_spin_of_space {g : W.bordism.carrier → EuclideanSpace ℝ (Fin 3)}
    (hg : ContMDiff (collarModel 2) (𝓡 3) 1 g)
    (hb : ∀ x, Bijective (mfderiv (collarModel 2) (𝓡 3) g x)) :
    Nonempty (_root_.Manifold.RigidSpinStructure W.freeOrientation) := by
  refine _root_.Manifold.RigidSpinStructure.nonempty_of_bijective_mfderiv
    (g := g ∘ Subtype.val) (by simp) (hg.comp contMDiff_subtype_val) fun x => ?_
  rw [mfderiv_comp x (hg.mdifferentiableAt one_ne_zero)
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)]
  exact (hb _).comp
    ((W.linkFree.isLocalDiffeomorph_val (n := ∞) x).mfderivToContinuousLinearEquiv (by simp)).bijective

end Pieces

end LinkedBordism

end Canon

end
