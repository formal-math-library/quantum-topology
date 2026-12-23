/-
Correcting a diffeomorphism near a compact core.
-/
import Canon.Lemmas.Manifold.GermExtension

/-!
# Correcting a diffeomorphism near a compact core

Let a diffeomorphism of a vector space and a map defined near a compact set agree on that set,
and let the segment between their differentials there consist of injective maps.  Then another
diffeomorphism, equal to the first outside a compact set, agrees with the map near the core.

## Main results

* `FarFloer.HaydenSundberg.exists_diffeomorph_eq_near`.
-/

open Function Set Filter
open scoped ContDiff Topology

noncomputable section

namespace FarFloer.HaydenSundberg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A diffeomorphism is corrected to agree near a compact core with a map that agrees with it
on the core**, if the segment between the differentials there consists of injective maps. -/
theorem exists_diffeomorph_eq_near {A U : Set E} (hA : IsCompact A) (hU : IsOpen U) (hAU : A ⊆ U)
    {X X' ψ : E → E} (hX : ContDiff ℝ ∞ X) (hX' : ContDiff ℝ ∞ X') (hl : ∀ x, X' (X x) = x)
    (hr : ∀ y, X (X' y) = y) (hψ : ContDiffOn ℝ ∞ ψ U) (heq : ∀ x ∈ A, ψ x = X x)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ A,
      Injective ((1 - s) • fderiv ℝ X x + s • fderiv ℝ ψ x)) :
    ∃ Y Y' : E → E, ContDiff ℝ ∞ Y ∧ ContDiff ℝ ∞ Y' ∧ (∀ x, Y' (Y x) = x) ∧
      (∀ y, Y (Y' y) = y) ∧ (∀ᶠ x in 𝓝ˢ A, Y x = ψ x) ∧
      ∃ C, IsCompact C ∧ ∀ x ∉ C, Y x = X x := by
  have hW : IsOpen (X' ⁻¹' U) := hU.preimage hX'.continuous
  have hKW : X '' A ⊆ X' ⁻¹' U := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_preimage, hl]
    exact hAU hx
  let f : ℝ → E → E := fun s y => y + s • (ψ (X' y) - y)
  have hfix : ∀ s, ∀ y ∈ X '' A, f s y = y := by
    rintro s _ ⟨x, hx, rfl⟩
    simp [f, hl, heq x hx]
  have hh : ContDiffOn ℝ ∞ (fun y => ψ (X' y)) (X' ⁻¹' U) :=
    hψ.comp hX'.contDiffOn fun _ hy => hy
  have hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ (X' ⁻¹' U)) :=
    contDiffOn_snd.add (contDiffOn_fst.smul
      ((hh.comp contDiffOn_snd fun _ hp => hp.2).sub contDiffOn_snd))
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ X '' A, Bijective (fderiv ℝ (f s) y) := by
    rintro s hs y ⟨x, hx, rfl⟩
    have hdX : HasFDerivAt X (fderiv ℝ X x) x := (hX.differentiable (by simp) x).hasFDerivAt
    have hdX' : HasFDerivAt X' (fderiv ℝ X' (X x)) (X x) :=
      (hX'.differentiable (by simp) _).hasFDerivAt
    have hdψ : HasFDerivAt ψ (fderiv ℝ ψ x) (X' (X x)) := by
      rw [hl]
      exact ((hψ.contDiffAt (hU.mem_nhds (hAU hx))).differentiableAt (by simp)).hasFDerivAt
    have hdf : HasFDerivAt (f s) (ContinuousLinearMap.id ℝ E + s •
        ((fderiv ℝ ψ x).comp (fderiv ℝ X' (X x)) - ContinuousLinearMap.id ℝ E)) (X x) :=
      (hasFDerivAt_id _).add (((hdψ.comp _ hdX').sub (hasFDerivAt_id _)).const_smul s)
    rw [hdf.fderiv]
    have hXX : ∀ w, fderiv ℝ X x (fderiv ℝ X' (X x) w) = w := fun w => by
      have h := (show HasFDerivAt X (fderiv ℝ X x) (X' (X x)) by rw [hl]; exact hdX).comp _ hdX'
      rw [show X ∘ X' = id from funext hr] at h
      exact DFunLike.congr_fun (h.unique (hasFDerivAt_id _)) w
    have hinj : Injective (ContinuousLinearMap.id ℝ E + s •
        ((fderiv ℝ ψ x).comp (fderiv ℝ X' (X x)) - ContinuousLinearMap.id ℝ E)) := by
      intro u v h
      have e : fderiv ℝ X' (X x) u = fderiv ℝ X' (X x) v := by
        refine hseg s hs x hx ?_
        simp only [add_apply, ContinuousLinearMap.coe_id', _root_.id_eq, smul_apply, sub_apply,
          ContinuousLinearMap.comp_apply] at h
        simp only [add_apply, smul_apply, hXX]
        linear_combination (norm := module) h
      simpa only [hXX] using congrArg (fderiv ℝ X x) e
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  obtain ⟨Θ, τ, ⟨hΘ, -, ⟨Θ', hΘ', hinv⟩, C, hC, -, hout⟩, -, -, -, hτ, -, hag⟩ :=
    Manifold.exists_supportedFamily_extending (hA.image hX.continuous) hW hKW hf
      (fun y _ => by simp [f]) isOpen_univ (isOpen_empty (X := E)) (fun _ _ h => h.1.elim)
      (fun s _ u hu v hv h => by rwa [hfix s u hu, hfix s v hv] at h) hder
      (fun _ _ _ _ => Or.inl trivial)
  refine ⟨fun x => Θ 1 (X x), fun y => X' (Θ' 1 y),
    (hΘ.comp (contDiff_const.prodMk contDiff_id)).comp hX,
    hX'.comp (hΘ'.comp (contDiff_const.prodMk contDiff_id)),
    fun x => by simp only [(hinv 1 _).1, hl], fun y => by simp only [hr, (hinv 1 y).2], ?_,
    X' '' C, hC.image hX'.continuous, fun x hx => hout 1 _ fun h => hx ⟨_, h, hl x⟩⟩
  filter_upwards [hX.continuous.tendsto_nhdsSet (mapsTo_image X A) hag] with x hx
  rw [hx 1, hτ]
  simp [f, hl]

end FarFloer.HaydenSundberg

end
