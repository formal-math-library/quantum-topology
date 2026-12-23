/-
Pseudo-Anosov maps over diagonal maps of the plane.
-/
import Canon.Lemmas.FurtherTheorems.CurveGraphDiameter.HalfTranslation
import Canon.Surface.NielsenThurstonTypes.Proofs.Closed.Filling

/-!
# Pseudo-Anosov maps from half-translation coverings

The local lifts of a surface to a half-translation covering of the plane are the natural
coordinates of a transverse pair of measured foliations, and a map over a diagonal map of the
plane stretches the pair.

## Main results

* `FurtherTheorems.CurveGraphDiameter.IsHalfTranslationCover.isPseudoAnosovMap`
-/

open Complex Filter Metric Set Surface Topology TopologicalSpace

noncomputable section

namespace FurtherTheorems.CurveGraphDiameter.IsHalfTranslationCover

variable {M S X : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace X] {π : ℂ → X}
  {C : Set X}

/-- **Maps over diagonal maps of the plane are pseudo-Anosov.**  Let `M` cover `X` with simple
branch points at `B`, and let `S` be `M` less finitely many points, among them the cone points
that are not branch points.  A homeomorphism of `S` over the diagonal map of the plane with
entries `± c` and `± c⁻¹` is pseudo-Anosov. -/
theorem isPseudoAnosovMap (hπ : IsHalfTranslationCover π C) {q : M → X}
    {B : Set M} (hq : IsSimplyBranched q B) (hB : B.Finite) (hC : (q ⁻¹' C).Finite) {ι : S → M}
    {g n : ℕ} (hι : IsPuncturedSurface ι g n) (hone : ∀ x, q (ι x) ∈ C → ι x ∈ B) {ψ : S ≃ₜ S}
    (hψ : ∀ x, ι (ψ x) ∈ B ∪ q ⁻¹' C ↔ ι x ∈ B ∪ q ⁻¹' C) {c : ℝ} (hc : 1 < c) {σ τ : ℤˣ}
    (hst : ∀ z x, π z = q (ι x) →
      π ⟨(σ : ℤ) * c * z.re, (τ : ℤ) * c⁻¹ * z.im⟩ = q (ι (ψ x))) :
    IsPseudoAnosovMap ι ψ := by
  have := hι.1.t2Space
  have hZ := hB.union hC
  let U : Opens S :=
    ⟨{x | ι x ∉ B ∪ q ⁻¹' C}, (hZ.isClosed.preimage hι.2.1.continuous).isOpen_compl⟩
  have hU : (U : Set S)ᶜ.Finite :=
    (hZ.preimage hι.2.1.injective.injOn).subset fun x hx => not_not.1 hx
  let ψ' : U ≃ₜ U := ψ.subtype fun x => not_congr (hψ x).symm
  let charts : Set (OpenPartialHomeomorph U ℂ) := {e | ∀ w ∈ e.source, π (e w) = q (ι w)}
  have hιU : IsOpenEmbedding fun x : U => ι x := hι.2.1.comp U.isOpenEmbedding'
  have hreg : ∀ x : U, q (ι x) ∉ C := fun x hx => x.2 (Or.inr hx)
  have hch : ∀ u ∈ charts, ∀ x ∈ u.source, ∀ᶠ w in 𝓝 x, π (u w) = q (ι w) := fun u hu x hx =>
    (u.open_source.eventually_mem hx).mono hu
  let F : TransverseMeasuredFoliations fun x : U => ι x :=
    { t2Space := inferInstance
      isOpenEmbedding := hιU
      finite_punctures := by
        refine (hι.2.2.1.union hZ).subset fun y hy => ?_
        by_contra h
        rw [mem_union, not_or, mem_compl_iff, not_not] at h
        obtain ⟨⟨x, rfl⟩, h⟩ := h
        exact hy ⟨⟨x, h⟩, rfl⟩
      singular := ∅
      charts := charts
      finite_singular := finite_empty
      disjoint_singular := fun _ _ => disjoint_empty _
      exists_chart := fun x _ => by
        have : Nonempty U := ⟨x⟩
        obtain ⟨z₀, hz₀⟩ := hπ.surjective (q (ι x))
        obtain ⟨r, k, m, hr, hks, hk, ⟨h1, -⟩ | ⟨-, rfl⟩⟩ := hπ.exists_chart z₀
        · exact absurd (hz₀ ▸ h1) (hreg x)
        have hz₀r := mem_ball_self (x := z₀) hr
        obtain ⟨h, m, hx, -, hh, ⟨h1, -⟩ | ⟨-, rfl⟩⟩ := hq (ι x) k
          (by rw [hks]; exact ⟨z₀, hz₀r, hz₀⟩) (by rw [← hz₀, hk _ hz₀r, sub_self, pow_one])
        · exact absurd (Or.inl h1) x.2
        refine ⟨((hιU.toOpenPartialHomeomorph _).trans h).trans
          (Homeomorph.addRight z₀).toOpenPartialHomeomorph, fun w hw => ?_, by simpa using hx⟩
        obtain ⟨h1, h2⟩ := hh (ι w) (by simpa using hw)
        rw [hks] at h1
        obtain ⟨z, hz, hzw⟩ := h1
        rw [← hzw, hk z hz, pow_one, pow_one] at h2
        show π (h (ι w) + z₀) = _
        rw [← h2, sub_add_cancel, hzw]
      compatible := fun u hu u' hu' x hx =>
        hπ.eventually_eq (u.continuousAt hx.1) (u'.continuousAt hx.2)
          ((hch u hu x hx.1).mp ((hch u' hu' x hx.2).mono fun w h1 h2 => h2.trans h1.symm))
          (by rw [hu' x hx.2]; exact hreg x)
      prongs := fun y hy => by
        obtain ⟨p, h, hp, -, hy', hy0, hpr⟩ := hπ.exists_prongs hq hιU.continuous y
        exact ⟨p, h, hp, fun h => by simp at h, hy', hy0, hpr⟩ }
  refine isPseudoAnosovMap_of_restrict hι hU ψ ψ' (fun _ => rfl) hc F
    ⟨image_empty _, fun u hu u' hu' x hx hx' => ?_⟩ fun y _ => ?_
  · have hux := u.continuousAt hx
    obtain ⟨s, b, hs⟩ := hπ.eventually_eq (x := x)
      (f := fun w => ⟨(σ : ℤ) * c * (u w).re, (τ : ℤ) * c⁻¹ * (u w).im⟩)
      (f' := fun w => u' (ψ' w)) (by
        have h : Continuous fun z : ℂ =>
            (⟨(σ : ℤ) * c * z.re, (τ : ℤ) * c⁻¹ * z.im⟩ : ℂ) :=
          equivRealProdCLM.symm.continuous.comp
            ((continuous_const.mul continuous_re).prodMk (continuous_const.mul continuous_im))
        exact h.continuousAt.comp hux)
      ((u'.continuousAt hx').comp ψ'.continuous.continuousAt)
      ((hch u hu x hx).mp ((ψ'.continuous.continuousAt.eventually (hch u' hu' _ hx')).mono
        fun w h1 h2 => (hst _ _ h2).trans h1.symm))
      (by rw [hu' _ hx']; exact hreg _)
    refine ⟨s * σ, s * τ, b.re, b.im, hs.mono fun w hw => ?_⟩
    rw [hw]
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  · obtain ⟨p, h, -, hp, hy', hy0, hpr⟩ := hπ.exists_prongs hq hιU.continuous (ι y)
    exact ⟨p, h, hp (hone y), hy', hy0, hpr⟩

end FurtherTheorems.CurveGraphDiameter.IsHalfTranslationCover

end
