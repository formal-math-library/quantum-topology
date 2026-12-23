/-
The two definitions of pseudo-Anosov mapping classes agree.
-/
import Canon.Bridge.Proofs.Surface.HomotopicallyAperiodic.PseudoAnosov
import Canon.Surface.NielsenThurstonTypes.Proofs

/-!
# Pseudo-Anosov by exclusion and by measured foliations

Birman and Brendle (p. 73) call a mapping class pseudo-Anosov when it is neither reducible nor
periodic, and `Surface.Mod.IsPseudoAnosov` says the same.  The other definition asks for a
representative that stretches a pair of measured foliations.  On a closed surface less finitely many
points, of negative Euler characteristic, the two agree.

## Main result

* `Checks.NielsenThurston.isPseudoAnosov_iff_isPseudoAnosovClass`
-/

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Checks.NielsenThurston

open Surface

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] [IsManifold (𝓡 2) ∞ N] {U : Opens N}

/-- **The two definitions of pseudo-Anosov classes agree.**  Let `N` be a closed surface of genus
`g` and `U` the surface `N` less `n` points, of negative Euler characteristic.  The class of a
diffeomorphism of `U` is neither reducible nor periodic exactly when some homeomorphism isotopic to
it stretches a pair of measured foliations. -/
theorem isPseudoAnosov_iff_isPseudoAnosovClass {g n : ℕ} {o : Manifold.Orientation (𝓡 2) U}
    (hU : IsPuncturedSurface (Subtype.val : U → N) g n) (hgn : 2 < 2 * g + n)
    (φ : Mod o (∅ : Set U)) :
    Mod.IsPseudoAnosov φ ↔ IsPseudoAnosovClass (Subtype.val : U → N) (toHomeoMod o φ) := by
  obtain ⟨ψ, rfl⟩ := QuotientGroup.mk_surjective φ
  constructor
  · rintro ⟨-, -, -, hred, hper⟩
    rcases isPeriodicClass_or_isReducibleClass_or_isPseudoAnosovClass_proved o _ g n hU
      (toHomeoMod o (QuotientGroup.mk ψ)) with h | h | h
    · exact absurd (hU.isPeriodic_of_isPeriodicClass hgn ψ h) hper
    · exact absurd (isReducible_of_isReducibleClass o ψ h) hred
    · exact h
  · intro h
    refine ⟨⟨g, 0, n, hU.isOfType⟩, finite_empty, empty_subset _, ?_, fun hper => ?_⟩
    · rintro ⟨f, hf, C, hC, hfC⟩
      obtain ⟨m, hm, c, hc, hnc, hnp, hmc⟩ :=
        QuantumRep.exists_iterate_image_eq_of_isEssentialCurveSystem hC (f : U ≃ₜ U) hfC
      let e : ↥((𝓡 2).interior U \ (∅ : Set U)) ≃ₜ U :=
        (Homeomorph.setCongr (by rw [ModelWithCorners.interior_eq_univ, sdiff_empty])).trans
          (Homeomorph.Set.univ U)
      have he : e '' c = Subtype.val '' c := rfl
      have hess : IsEssentialCurve (e '' c) :=
        ⟨(isSimpleClosedCurve_image_homeomorph e c).2 hc, fun hb => hnc
          ((CurveSystem.isContractibleCurve_image_homeomorph_iff e c).1 hb.isContractibleCurve),
          fun hp => hnp ((EssentialCurve.isPeripheralLoop_image_homeomorph_iff e c).1 hp)⟩
      refine not_isReducibleClass_of_isPseudoAnosovClass_proved o _ g n hU
        (toHomeoMod o (QuotientGroup.mk ψ) ^ m) ?_ ?_
      · obtain ⟨hS, φ, hφ, hS', c, F, hc, hst⟩ := h
        exact ⟨hS, φ ^ m, by rw [QuotientGroup.mk_pow, hφ], hS', c ^ m, F, one_lt_pow₀ hc hm.ne',
          hst.pow hm⟩
      · refine ⟨⟨f, diffeoGroup_le_homeoGroup ∅ f.2⟩ ^ m, by rw [← hf]; rfl, {e '' c},
          ⟨singleton_nonempty _, finite_singleton _, by simpa using hess, pairwise_singleton _ _⟩,
          ?_⟩
        have hpow (k : ℕ) : (((f : U ≃ₜ U) ^ k : U ≃ₜ U) : U → U) = (⇑(f : U ≃ₜ U))^[k] := by
          induction k with
          | zero => rfl
          | succ k ih => rw [pow_succ, Function.iterate_succ, ← ih]; rfl
        have : (((f : U ≃ₜ U) ^ m : U ≃ₜ U) : U → U) '' (e '' c) = e '' c := by rw [hpow, he, hmc]
        rw [sUnion_singleton]
        exact (congrArg (IsotopicB · _) this).mpr (IsotopicB.refl _)
    · obtain ⟨m, hm, h1⟩ :=
        isOfFinOrder_iff_pow_eq_one.1 (Mod.isPeriodic_iff_isOfFinOrder.1 hper)
      exact pow_ne_one_of_isPseudoAnosovClass_proved o _ g n hU _ h m hm
        (by rw [← map_pow, h1, map_one])

end Checks.NielsenThurston
