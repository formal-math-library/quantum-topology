/-
Frames of an embedded manifold from the frames of the ambient manifold.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Forward
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Structure
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Transfer.BandThreading

/-!
# Frames carried back

Let a three-manifold be embedded in another by a local diffeomorphism that keeps orientations.
Continuous families of frames of the ambient manifold over the range come from continuous families
of frames of the embedded manifold, and band loops come from the curves of frames of the bands
that go to the bands.

## Main results

* `Canon.SpinModular.exists_carriedBack`
* `Canon.SpinModular.isBandFrameCurve_of_isCarriedFrame`
-/

noncomputable section

open Set Function Module TopologicalSpace
open scoped Manifold ContDiff Real

namespace Canon.SpinModular

open _root_.Manifold.OrientedFrameBundle (toPart push pushMap otherHomeomorph proj)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]
  {o' : _root_.Manifold.Orientation I W} {V : Opens W}

section

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [Nonempty M]
  {o : ManifoldOrientation (𝓡 3) M} {X : Set M} {f : M → W}

/-- **Frames over the range are carried back.** -/
theorem exists_carriedBack (hf : (_root_.Manifold.Orientation.ofOther o).Preserves o' f)
    (hl : IsLocalDiffeomorph (𝓡 3) I ∞ f) (hi : Injective f) (h : finrank ℝ E = 3)
    (hV : ∀ x, f x ∈ V → x ∉ X) {Z : Type} [TopologicalSpace Z]
    (δ : C(Z, _root_.Manifold.OrientedFrameBundle (o'.restrictOpens V)))
    (hδ : ∀ z, ((proj (o := o'.restrictOpens V) (δ z) : V) : W) ∈ range f) :
    ∃ γ : C(Z, ↥(framesOver o Xᶜ)), ∀ z, IsCarriedFrame f (γ z).1 (δ z) := by
  let O := _root_.Manifold.Orientation.ofOther o
  have h3 : finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  let R : Opens W := ⟨range f, hl.isOpen_range⟩
  let g : R → M := fun w => (hl.toPartialDiffeomorphOfInjective hi).invFun w.1
  have hfg : ∀ w : R, f (g w) = w.1 := fun w => invFun_eq w.2
  have hgc : ContMDiff I (𝓡 3) 1 g :=
    ((hl.toPartialDiffeomorphOfInjective hi).contMDiffOn_invFun.comp_contMDiff
      contMDiff_subtype_val fun w => w.2).of_le (by simp)
  have hgo : (o'.restrictOpens R).Preserves O g := by
    refine ((o'.restrictOpens R).preserves_toOther_iff O g).1 fun w => ?_
    refine PreservesOrientationAt.of_comp_left
      ((O.preserves_toOther_iff o' f).2 hf (g w)) ?_ (hl.mdifferentiable (by simp) _)
      (hgc.mdifferentiable one_ne_zero w)
    rw [show f ∘ g = Subtype.val from funext hfg]
    exact ((o'.restrictOpens R).preserves_toOther_iff o' _).2 (o'.restrictOpens_preserves R) w
  let incl : C(Z, _root_.Manifold.OrientedFrameBundle o') :=
    (push (o'.restrictOpens_preserves V) (contMDiff_subtype_val (n := 1) (U := V))).comp δ
  let toR : C(Z, _root_.Manifold.OrientedFrameBundle (o'.restrictOpens R)) :=
    toPart (U := R) incl hδ
  let J : _root_.Manifold.OrientedFrameBundle O ≃ₜ PositiveFrames o 3 :=
    otherHomeomorph (o := O) h3
  let c : C(Z, PositiveFrames o 3) :=
    (J : C(_, _)).comp ((pushMap hgo hgc (h.trans h3.symm)).comp toR)
  have hback : ∀ z (i : Fin (finrank ℝ E)) (j : Fin 3), (i : ℕ) = j →
      tangentMap I I (Subtype.val : V → W) ((δ z).1.2 i) = tangentMap (𝓡 3) I f ((c z).1 j) := by
    intro z i j hij
    have e1 : (c z).1 j = tangentMap I (𝓡 3) g ((toR z).1.2 i) :=
      congrArg (tangentMap I (𝓡 3) g) (congrArg _ (Fin.ext hij.symm))
    rw [e1]
    refine Eq.trans ?_ (tangentMap_comp_at _ (hl.mdifferentiable (by simp) _)
      (hgc.mdifferentiable one_ne_zero _))
    rw [show f ∘ g = Subtype.val from funext hfg]
    exact (congrArg (fun b : _root_.Manifold.OrientedFrameBundle o' => b.1.2 i)
      (_root_.Manifold.OrientedFrameBundle.push_toPart incl hδ z)).symm
  have hoff : ∀ z, c z ∈ framesOver o Xᶜ := fun z => by
    refine hV _ ?_
    have e := congrArg Bundle.TotalSpace.proj (hback z (Fin.cast h.symm 0) 0 rfl)
    refine mem_of_eq_of_mem e.symm ?_
    obtain ⟨b, -, hb⟩ := (δ z).2
    exact mem_of_eq_of_mem (congrArg (fun q => ((Bundle.TotalSpace.proj q : V) : W)) (hb _))
      (proj (δ z)).2
  exact ⟨⟨fun z => ⟨c z, hoff z⟩, c.continuous.subtype_mk hoff⟩, hback⟩

end

variable {M : ClosedOrientedManifold 3} {f : M.carrier → W} {n : ℕ}
  {e' : Fin n → ℝ × ℝ → M.carrier}

omit [FiniteDimensional ℝ E] in
/-- A curve of frames carried to a band loop runs along the band carried to its band. -/
theorem isBandFrameCurve_of_isCarriedFrame (hl : IsLocalDiffeomorph (𝓡 3) I ∞ f) (hi : Injective f)
    (h : finrank ℝ E = 3) (he' : Skein.IsBandFamily (𝓡 3) e') (c : Fin n) {e : ℝ × ℝ → V}
    (he : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I e (t, 0)) (hee : ∀ p, f (e' c p) = e p)
    {δ : C(Circle, _root_.Manifold.OrientedFrameBundle (o'.restrictOpens V))}
    (hδ : _root_.Manifold.OrientedFrameBundle.IsBandLoop h e δ)
    {γ : C(Circle, PositiveFrames M.orientation 3)}
    (hγ : ∀ z, IsCarriedFrame f (γ z) (δ z)) : IsBandFrameCurve (bandCoreLink he') c γ := by
  have hinj : Injective (tangentMap (𝓡 3) I f) := by
    rintro ⟨z, u⟩ ⟨z', u'⟩ q
    obtain rfl : z = z' := hi (congrArg Bundle.TotalSpace.proj q)
    exact congrArg _ ((bijective_differential (hl z) (by simp)).injective
      (eq_of_heq (Bundle.TotalSpace.mk.inj q).2))
  intro t
  have key : ∀ (w : ℝ × ℝ) (k : Fin 3),
      (δ (Circle.exp (2 * π * t))).1.2 (Fin.cast h.symm k) =
        tangentMap 𝓘(ℝ, ℝ × ℝ) I e ⟨(t, 0), w⟩ →
      (γ (Circle.exp (2 * π * t))).1 k = tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (e' c) ⟨(t, 0), w⟩ := by
    intro w k hk
    refine hinj ((hγ _ (Fin.cast h.symm k) k rfl).symm.trans ?_)
    rw [hk, ← tangentMap_comp_at _
      ((contMDiff_subtype_val (n := 1) (U := V)).mdifferentiable one_ne_zero _) (he t),
      show (Subtype.val : V → W) ∘ e = f ∘ e' c from funext fun p => (hee p).symm]
    exact tangentMap_comp_at _ (hl.mdifferentiable (by simp) _)
      ((he'.1 c).mdifferentiableAt (by simp))
  refine ⟨(key _ 0 (hδ t).1).trans ?_, key _ 1 (hδ t).2⟩
  -- the velocity of the core
  show _ = tangentMap 𝓘(ℝ, ℝ) (𝓡 3) (e' c ∘ fun u : ℝ => (u, (0 : ℝ))) ⟨t, (1 : ℝ)⟩
  have hd : HasFDerivAt (fun u : ℝ => (u, (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℝ ℝ) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const (0 : ℝ) t)
  rw [tangentMap_comp_at _ ((he'.1 c).mdifferentiableAt (by simp))
    hd.differentiableAt.mdifferentiableAt]
  refine congrArg _ (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
  show ((1 : ℝ), (0 : ℝ)) = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u : ℝ => (u, (0 : ℝ))) t (1 : ℝ)
  rw [mfderiv_eq_fderiv, hd.fderiv]
  rfl

end Canon.SpinModular

end
