/-
Gluings of equivalent spin bordisms with p₁-structure.
-/
import Canon.Lemmas.Bordism.P1.GluingCongr
import Canon.Lemmas.Bordism.SpinP1.Equiv
import Canon.Lemmas.Bordism.SpinP1.Forget
import Canon.Lemmas.SpinTQFT.Rigid.BordismSum
import Canon.Lemmas.SpinTQFT.Rigid.SpinGluing

/-!
# Gluings of equivalent spin bordisms

The morphism that a gluing of two spin bordisms with `p₁`-structure represents depends only on the
morphisms that the two pieces represent.

## Main results

* `BordismB.SpinBordism.IsGluing.isPullback_of_isPullback`: a diffeomorphism between gluings that
  restricts to spin diffeomorphisms of the pieces is one.
* `BordismB.SpinP1Bordism.IsGluing.equiv_of_equiv`: gluings of equivalent bordisms are equivalent.
-/

open Set Manifold Manifold.OrientedFrameBundle
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.RigidSpinStructure

universe v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {M' : Type v} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E H''}
  {M'' : Type v} [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' 1 M'']
  {o : Orientation I M} {o' : Orientation I' M'} {o'' : Orientation I'' M''}
  {f : M → M'} {g : M' → M''}

/-- A pull-back of a pulled back structure is one along the composite. -/
theorem isPullback_comap_iff (hf : o.Preserves o' f) (hg : o'.Preserves o'' g)
    (hc : ContMDiff I I' 1 f) (hd : ContMDiff I' I'' 1 g) {q : RigidSpinStructure o}
    {q'' : RigidSpinStructure o''} {A : Set (OrientedFrameBundle o)} :
    q.IsPullback f (comap hg hd q'') A ↔ q.IsPullback (g ∘ f) q'' A := by
  have hgf : o.Preserves o'' (g ∘ f) := fun x => (hg (f x)).comp (hf x)
    (hd.mdifferentiableAt one_ne_zero) (hc.mdifferentiableAt one_ne_zero)
  rw [isPullback_iff hf hc, isPullback_iff hgf (hd.comp hc), transport_comap,
    ← PathTransport.comap_comp, show (push hg hd).comp (push hf hc) = push hgf (hd.comp hc) from
      ContinuousMap.ext (push_push hf hg hgf hc hd)]

end Manifold.RigidSpinStructure

namespace BordismB

namespace SpinBordism

variable {S S' S'' : SpinSurface} {W₁ W₁' : SpinBordism S S'} {W₂ W₂' : SpinBordism S' S''}
  {X X' : SpinBordism S S''} {j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier}
  {j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier}
  {i₁ : W₁'.toBordismB.carrier → X'.toBordismB.carrier}
  {i₂ : W₂'.toBordismB.carrier → X'.toBordismB.carrier}

/-- **A spin structure of a gluing is determined by the pieces**, up to isomorphisms relative to the
ends. -/
theorem IsGluing.isPullback_id (h : W₁.IsGluing W₂ X j₁ j₂)
    {q : RigidSpinStructure X.toBordismB.orientation}
    (h₁ : W₁.spin.IsPullback j₁ q W₁.toBordismB.endFrames)
    (h₂ : W₂.spin.IsPullback j₂ q W₂.toBordismB.endFrames) :
    q.IsPullback id X.spin X.toBordismB.endFrames := by
  obtain ⟨k, hk₁, hk₂, e⟩ := h.1.exists_gauge_of_spin two_pos h.2.1 h.2.2 h₁ h₂
  refine RigidSpinStructure.isPullback_id_iff.2 ⟨k, ?_, e⟩
  rintro a (⟨p, ha⟩ | ⟨p, ha⟩)
  · obtain ⟨b, hb⟩ := W₁.exists_isEndFrame_inCollar p
    rw [ha.eq (hb.push h.1.preserves_left (h.1.contMDiff_left.of_le (by simp))
      W₁.toBordismB.isLocalDiffeomorph_inCollar.contMDiff h.1.exists_inCollar)]
    exact hk₁ b (Or.inl ⟨p, hb⟩)
  · obtain ⟨b, hb⟩ := W₂.exists_isEndFrame_outCollar p
    rw [ha.eq (hb.push h.1.preserves_right (h.1.contMDiff_right.of_le (by simp))
      W₂.toBordismB.isLocalDiffeomorph_outCollar.contMDiff h.1.exists_outCollar)]
    exact hk₂ b (Or.inr ⟨p, hb⟩)

/-- A diffeomorphism between gluings that restricts to spin diffeomorphisms of the pieces, relative
to the ends, is one. -/
theorem IsGluing.isPullback_of_isPullback (h : W₁.IsGluing W₂ X j₁ j₂)
    (h' : W₁'.IsGluing W₂' X' i₁ i₂)
    {ψ₁ : W₁.toBordismB.carrier → W₁'.toBordismB.carrier}
    {ψ₂ : W₂.toBordismB.carrier → W₂'.toBordismB.carrier}
    {ψ : X.toBordismB.carrier → X'.toBordismB.carrier}
    (hψ₁ : W₁.toBordismB.orientation.Preserves W₁'.toBordismB.orientation ψ₁)
    (hψ₂ : W₂.toBordismB.orientation.Preserves W₂'.toBordismB.orientation ψ₂)
    (hψ : X.toBordismB.orientation.Preserves X'.toBordismB.orientation ψ)
    (hd₁ : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 ψ₁) (hd₂ : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 ψ₂)
    (hd : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 ψ)
    (hc₁ : ψ ∘ j₁ = i₁ ∘ ψ₁) (hc₂ : ψ ∘ j₂ = i₂ ∘ ψ₂)
    (hE₁ : ∀ a ∈ W₁.toBordismB.endFrames, push hψ₁ hd₁ a ∈ W₁'.toBordismB.endFrames)
    (hE₂ : ∀ a ∈ W₂.toBordismB.endFrames, push hψ₂ hd₂ a ∈ W₂'.toBordismB.endFrames)
    (e₁ : W₁.spin.IsPullback ψ₁ W₁'.spin W₁.toBordismB.endFrames)
    (e₂ : W₂.spin.IsPullback ψ₂ W₂'.spin W₂.toBordismB.endFrames) :
    X.spin.IsPullback ψ X'.spin X.toBordismB.endFrames := by
  have hj₁ := h'.1.contMDiff_left.of_le (m := 1) (by simp)
  have hj₂ := h'.1.contMDiff_right.of_le (m := 1) (by simp)
  obtain ⟨k, hk, e⟩ := RigidSpinStructure.isPullback_id_iff.1 <|
    h.isPullback_id (q := RigidSpinStructure.comap hψ hd X'.spin)
    ((RigidSpinStructure.isPullback_comap_iff h.1.preserves_left hψ
      (h.1.contMDiff_left.of_le (by simp)) hd).2 (hc₁ ▸ e₁.comp hψ₁ h'.1.preserves_left
        (fun x => (h'.1.preserves_left (ψ₁ x)).comp (hψ₁ x) (hj₁.mdifferentiableAt one_ne_zero)
          (hd₁.mdifferentiableAt one_ne_zero)) hd₁ hj₁ h'.2.1 hE₁))
    ((RigidSpinStructure.isPullback_comap_iff h.1.preserves_right hψ
      (h.1.contMDiff_right.of_le (by simp)) hd).2 (hc₂ ▸ e₂.comp hψ₂ h'.1.preserves_right
        (fun x => (h'.1.preserves_right (ψ₂ x)).comp (hψ₂ x) (hj₂.mdifferentiableAt one_ne_zero)
          (hd₂.mdifferentiableAt one_ne_zero)) hd₂ hj₂ h'.2.2 hE₂))
  refine (RigidSpinStructure.isPullback_iff hψ hd).2 ⟨k, hk, ?_⟩
  rw [← RigidSpinStructure.transport_comap, e, RigidSpinStructure.transport_gauge,
    PathTransport.gauge_gauge]
  simp only [Int.units_mul_self]
  exact (PathTransport.gauge_one _).symm

end SpinBordism

namespace SpinP1Bordism

variable {S S' S'' : SpinP1Surface} {W₁ W₁' : SpinP1Bordism S S'} {W₂ W₂' : SpinP1Bordism S' S''}
  {X X' : SpinP1Bordism S S''} {j₁ : W₁.bordism.carrier → X.bordism.carrier}
  {j₂ : W₂.bordism.carrier → X.bordism.carrier} {i₁ : W₁'.bordism.carrier → X'.bordism.carrier}
  {i₂ : W₂'.bordism.carrier → X'.bordism.carrier}

/-- **Gluings of equivalent spin bordisms with `p₁`-structure are equivalent.** -/
theorem IsGluing.equiv_of_equiv (h : W₁.IsGluing W₂ X j₁ j₂) (h' : W₁'.IsGluing W₂' X' i₁ i₂)
    (e₁ : W₁.Equiv W₁') (e₂ : W₂.Equiv W₂') : X.Equiv X' := by
  obtain ⟨ψ₁, hψ₁, hin₁, hout₁, hs₁, β₁, hβ₁, hp₁⟩ := e₁
  obtain ⟨ψ₂, hψ₂, hin₂, hout₂, hs₂, β₂, hβ₂, hp₂⟩ := e₂
  obtain ⟨h, hs⟩ := isGluing_iff.1 h
  obtain ⟨h', hs'⟩ := isGluing_iff.1 h'
  obtain ⟨ψ, hψ, hin, hout, hc₁, hc₂⟩ :=
    h.1.exists_diffeomorph_of_equiv h'.1 ψ₁ hψ₁ hin₁ hout₁ ψ₂ hψ₂ hin₂ hout₂
  refine ⟨ψ, hψ, hin, hout, hs.isPullback_of_isPullback hs' hψ₁ hψ₂ hψ
    (ψ₁.contMDiff.of_le (by simp)) (ψ₂.contMDiff.of_le (by simp)) (ψ.contMDiff.of_le (by simp))
    hc₁ hc₂ (fun a ha => push_mem_endFrames hψ₁ _ hin₁ hout₁ ha)
    (fun a ha => push_mem_endFrames hψ₂ _ hin₂ hout₂ ha) hs₁ hs₂, _,
    h.homotopic_comap h' hψ₁ hψ₂ hψ hc₁ hc₂ ((P1Cobordism.exists_pullback_iff hψ₁).1 ⟨β₁, hp₁, hβ₁⟩)
      ((P1Cobordism.exists_pullback_iff hψ₂).1 ⟨β₂, hp₂, hβ₂⟩), fun _ _ => rfl⟩

end SpinP1Bordism

end BordismB
