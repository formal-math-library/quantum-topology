/-
Homotopic aperiodicity and the Nielsen–Thurston types along diffeomorphisms.
-/
import Canon.Bridge.Proofs.Surface.MappingClass
import Canon.Lemmas.Surface.HomotopicallyAperiodic.Basic
import Canon.Lemmas.Surface.NielsenThurston

/-!
# Transfer to another surface

Homotopic aperiodicity passes along homeomorphisms of the surface, and being pseudo-Anosov, in
the sense of exclusion, along orientation preserving diffeomorphisms, also between different
models and universes.

## Main results

* `Homeomorph.isHomotopicallyAperiodic_conjHomeo_iff`
* `Surface.Mod.isReducible_modCongr_iff`, `Surface.Mod.isPeriodic_modCongr_iff`
-/

open Set Function Topology
open scoped Manifold ContDiff

namespace Homeomorph

variable {S : Type*} [TopologicalSpace S] {S' : Type*} [TopologicalSpace S']

/-- Conjugation by a homeomorphism keeps homotopic aperiodicity. -/
theorem IsHomotopicallyAperiodic.conjHomeo {φ : S' ≃ₜ S'} (h : φ.IsHomotopicallyAperiodic)
    (e : S ≃ₜ S') : (Surface.conjHomeo e φ).IsHomotopicallyAperiodic := by
  rw [isHomotopicallyAperiodic_iff_forall_circle] at h ⊢
  intro n hn c hnull hper hhom
  have hc : (e.symm : C(S', S)).comp ((e : C(S, S')).comp c) = c :=
    ContinuousMap.ext fun z => e.symm_apply_apply (c z)
  refine h n hn ((e : C(S, S')).comp c) (fun hn' => hnull ?_) ?_ ?_
  · have := hn'.comp_right (e.symm : C(S', S))
    rwa [hc] at this
  · rintro ⟨f, hf, c', hc', hcc'⟩
    refine hper ⟨e.symm ∘ f, e.symm.isClosedEmbedding.comp hf, (e.symm : C(S', S)).comp c',
      fun z => ?_, ?_⟩
    · obtain ⟨w, hw⟩ := hc' z
      exact ⟨w, congrArg e.symm hw⟩
    · have := (ContinuousMap.Homotopic.refl (e.symm : C(S', S))).comp hcc'
      rwa [hc] at this
  · rw [← map_pow] at hhom
    have := (ContinuousMap.Homotopic.refl (e : C(S, S'))).comp hhom
    have key : (e : C(S, S')).comp
        (((Surface.conjHomeo e (φ ^ n) : S ≃ₜ S) : C(S, S)).comp c) =
        ((φ ^ n : S' ≃ₜ S') : C(S', S')).comp ((e : C(S, S')).comp c) :=
      ContinuousMap.ext fun z => e.apply_symm_apply _
    rwa [key] at this

/-- A homeomorphism is homotopically aperiodic exactly when its conjugate by a homeomorphism
onto another space is. -/
theorem isHomotopicallyAperiodic_conjHomeo_iff (e : S ≃ₜ S') (φ : S' ≃ₜ S') :
    (Surface.conjHomeo e φ).IsHomotopicallyAperiodic ↔ φ.IsHomotopicallyAperiodic := by
  refine ⟨fun h => ?_, fun h => h.conjHomeo e⟩
  have h' := h.conjHomeo e.symm
  rwa [show Surface.conjHomeo e.symm (Surface.conjHomeo e φ) = φ from
    Homeomorph.ext fun y => by simp [Surface.conjHomeo_apply]] at h'

end Homeomorph

namespace Surface.Mod

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [BoundarylessManifold I' N]
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' N}

/-- Being periodic passes along an orientation preserving diffeomorphism. -/
theorem isPeriodic_modCongr_iff (Φ : M ≃ₘ^∞⟮I, I'⟯ N) (hΦ : o.Preserves o' Φ)
    (φ : Mod o (∅ : Set M)) : IsPeriodic (modCongr Φ hΦ φ) ↔ IsPeriodic φ := by
  rw [isPeriodic_iff_isOfFinOrder, isPeriodic_iff_isOfFinOrder]
  exact isOfFinOrder_iff_pow_eq_one.trans ((exists_congr fun m => and_congr_right fun _ => by
    rw [← map_pow, MulEquiv.map_eq_one_iff]).trans isOfFinOrder_iff_pow_eq_one.symm)

/-- A reducible class goes to a reducible class. -/
theorem IsReducible.modCongr (Φ : M ≃ₘ^∞⟮I, I'⟯ N) (hΦ : o.Preserves o' Φ)
    {φ : Mod o (∅ : Set M)} (h : IsReducible φ) : IsReducible (modCongr Φ hΦ φ) := by
  obtain ⟨f, rfl, C, ⟨n, c, hc, hd, rfl, hne⟩, hfC⟩ := h
  have hM : I.interior M = univ := ModelWithCorners.interior_eq_univ
  have hN : I'.interior N = univ := ModelWithCorners.interior_eq_univ
  let e : ↥(I.interior M \ (∅ : Set M)) ≃ₜ ↥(I'.interior N \ (∅ : Set N)) :=
    Φ.toHomeomorph.subtype fun x => by simp [hM, hN]
  have hval : ∀ s : Set ↥(I.interior M \ (∅ : Set M)),
      Φ '' (Subtype.val '' s) = Subtype.val '' (e '' s) := fun s => by
    rw [← image_comp, ← image_comp]
    rfl
  refine ⟨diffeoGroupCongr Φ hΦ f, (modCongr_mk Φ hΦ f).symm,
    Φ '' ⋃ i, Subtype.val '' c i, ⟨n, fun i => e '' c i, fun i => ⟨?_, ?_, ?_⟩, ?_, ?_,
      hne.image Φ⟩, ?_⟩
  · exact CurveSystem.isSimpleClosedCurve_image_homeomorph (hc i).1 e
  · rw [CurveSystem.isContractibleCurve_image_homeomorph_iff]
    exact (hc i).2.1
  · rw [EssentialCurve.isPeripheralLoop_image_homeomorph_iff]
    exact (hc i).2.2
  · exact fun i j hij => (disjoint_image_iff e.injective).2 (hd hij)
  · rw [image_iUnion]
    exact iUnion_congr fun i => hval (c i)
  · rw [← image_comp, show ((diffeoGroupCongr Φ hΦ f : N ≃ₜ N) : N → N) ∘ Φ =
      Φ ∘ (f : M ≃ₜ M) from funext fun x => by simp [diffeoGroupCongr_apply],
      image_comp, hfC]

/-- Being reducible passes along an orientation preserving diffeomorphism. -/
theorem isReducible_modCongr_iff (Φ : M ≃ₘ^∞⟮I, I'⟯ N) (hΦ : o.Preserves o' Φ)
    (φ : Mod o (∅ : Set M)) : IsReducible (modCongr Φ hΦ φ) ↔ IsReducible φ := by
  refine ⟨fun h => ?_, fun h => h.modCongr Φ hΦ⟩
  have h' := h.modCongr Φ.symm (preserves_diffeomorph_symm Φ hΦ)
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  rwa [modCongr_mk, modCongr_mk, show diffeoGroupCongr Φ.symm (preserves_diffeomorph_symm Φ hΦ)
    (diffeoGroupCongr Φ hΦ f) = f from
      Subtype.ext (Homeomorph.ext fun x => by simp [diffeoGroupCongr_apply])] at h'

end Surface.Mod
