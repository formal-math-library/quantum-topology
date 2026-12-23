/-
Cyclotomic interpolation of the invariants of a homology sphere, carried from the other
development.
-/
import Canon.Bridge.Proofs.Manifold.HomologySphereModel
import Canon.Bridge.Proofs.WRT.InterpolatedValues
import Canon.Bridge.Proofs.WRT.ManifoldValue
import Canon.Manifold.OrientedHomeomorphic
import Canon.Other.Proofs.QuantumInvariant.UnifiedWRT.Proofs.OhtsukiSeries

/-!
# The invariants of a homology sphere at all roots of unity

Let `(M, o)` be an integral homology sphere that is surgery on a framed link.  When the values of
framed links agree in the two developments, Habiro's theorem, the integrality, the Ohtsuki series
and its cyclotomic expansion of the other development hold for `WRT.IsValue`.

## Main results

* `WRT.exists_copy_isValue_iff`: a copy with the same values.
* `WRT.exists_habiroRing_isValue_iff`: Habiro's theorem for `(M, o)` and all its homeomorphic
  copies.
* `WRT.exists_isOhtsukiSeries_and_expansion`: the Ohtsuki series and its expansions.
-/

open scoped Manifold ContDiff LaurentPolynomial
open Metric

noncomputable section

universe u

namespace WRT

variable (hlink : ∀ (r : ℕ) (A : ℂˣ), 0 < r → IsPrimitiveRoot (A : ℂ) (4 * r) →
    ∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (s : ℂ),
      IsLinkValue r A L s → ∃ N : Canon.ClosedOrientedManifold 3,
        Kirby.IsSurgery L N.carrier (Manifold.Orientation.ofOther N.orientation) ∧
          N.IsWRTInvariant r (-A) s)
  (hpres : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M),
      Manifold3.IsIntegralHomologySphere (𝓡 3) M →
        ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
          Kirby.IsSurgery L M o)
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
include hlink hpres hM

/-- An integral homology sphere has a copy in the other development with the same values at all
primitive `4r`-th roots of unity, the variables being `A` and `-A`. -/
theorem exists_copy_isValue_iff :
    ∃ (T : Canon.OrientedHomologySphere) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ T.carrier),
      o.Preserves (Manifold.Orientation.ofOther T.orientation) Φ ∧
        ∀ (r : ℕ) (A : ℂˣ), 0 < r → IsPrimitiveRoot (A : ℂ) (4 * r) →
          ∀ t : ℂ, IsValue r A M o t ↔ T.IsWRTInvariant r (-A) t := by
  obtain ⟨T, Φ, hΦ⟩ := o.exists_orientedHomologySphere_other hM
  exact ⟨T, Φ, hΦ, fun r A hr hA _ =>
    isValue_iff_isWRTInvariant_of_diffeomorph (hlink r A hr hA) hr (hpres M o hM) hΦ⟩

/-- Habiro's theorem: one element of the Habiro ring gives the values of the manifold and of all
the manifolds that a homeomorphism relates to it, orientations preserved. -/
theorem exists_habiroRing_isValue_iff :
    ∃ J : HabiroRingB,
      (∀ (ζ : ℂ) (hζ : IsOfFinOrder ζ) (A : ℂˣ), (A : ℂ) ^ 4 = ζ →
        IsPrimitiveRoot (A : ℂ) (4 * orderOf ζ) →
          ∀ t : ℂ, IsValue (orderOf ζ) A M o t ↔ t = HabiroRingB.eval ζ hζ J) ∧
      ∀ (M' : Type u) [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
        [IsManifold (𝓡 3) ∞ M'] (o' : Manifold.Orientation (𝓡 3) M') (h : M ≃ₜ M'),
        o.HomeomorphPreserves o' h →
        ∀ (ζ : ℂ) (hζ : IsOfFinOrder ζ) (A : ℂˣ), (A : ℂ) ^ 4 = ζ →
          IsPrimitiveRoot (A : ℂ) (4 * orderOf ζ) →
            ∀ t : ℂ, IsValue (orderOf ζ) A M' o' t ↔ t = HabiroRingB.eval ζ hζ J := by
  obtain ⟨J, hcongr, hJ⟩ := Canon.QuantumInvariant.exists_unifiedWRTInvariant_proved
  obtain ⟨T, Φ, hΦ, hv⟩ := exists_copy_isValue_iff hlink hpres o hM
  refine ⟨HabiroRingB.toOther.symm (J T.toClosedOrientedManifold),
    forall_iff_eq_eval_of_interpolatesAtRootsOfUnity hv
      (hJ _ T.isIntegralHomologySphere), fun M' _ _ _ o' h hh => ?_⟩
  have hM' : Manifold3.IsIntegralHomologySphere (𝓡 3) M' := hM.of_homeomorph_model (by simp) h
  obtain ⟨T', Φ', hΦ', hv'⟩ := exists_copy_isValue_iff hlink hpres o' hM'
  have htop {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N] {p : Manifold.Orientation (𝓡 3) N} {P : Canon.OrientedHomologySphere}
      (Ψ : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ P.carrier)
      (hΨ : p.Preserves (Manifold.Orientation.ofOther P.orientation) Ψ) :
      Canon.AreOrientedHomeomorphic p.toOther P.orientation :=
    ⟨Ψ.toHomeomorph, Canon.isTopologicallyOrientationPreserving_of_mdifferentiable
      (Ψ.mdifferentiable (by simp)) ((p.preserves_toOther_iff _ Ψ).2 hΨ)⟩
  have hTT : Canon.AreOrientedHomeomorphic T.orientation T'.orientation :=
    ((htop Φ hΦ).symm.trans ⟨h, (o.homeomorphPreserves_toOther_iff o' h).2 hh⟩).trans (htop Φ' hΦ')
  rw [hcongr _ T'.toClosedOrientedManifold T.isIntegralHomologySphere hTT]
  exact forall_iff_eq_eval_of_interpolatesAtRootsOfUnity hv' (hJ _ T'.isIntegralHomologySphere)

/-- The manifold has an Ohtsuki series, and every Ohtsuki series has two cyclotomic expansions
that give the values of the manifold at all roots of unity. -/
theorem exists_isOhtsukiSeries_and_expansion :
    (∃ x : PowerSeries ℤ, IsOhtsukiSeries M o x) ∧
      ∀ x : PowerSeries ℤ, IsOhtsukiSeries M o x →
        ∃ (q : (PowerSeries ℚ)ˣ) (l l' : ℕ → ℤ[T;T⁻¹]),
          (q : PowerSeries ℚ) = 1 + PowerSeries.X ∧ l ≠ l' ∧
          ∀ c : ℕ → ℤ[T;T⁻¹], c = l ∨ c = l' →
            (∀ N : ℕ, PowerSeries.X ^ N ∣ PowerSeries.map (Int.castRingHom ℚ) x -
              ∑ n ∈ Finset.range N,
                LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) q (c n) *
                  ∏ i ∈ Finset.range n, ((q : PowerSeries ℚ) ^ (i + 1) - 1)) ∧
            ∀ ζ A : ℂˣ, IsOfFinOrder ζ → (A : ℂ) ^ 4 = (ζ : ℂ) →
              IsPrimitiveRoot (A : ℂ) (4 * orderOf ζ) →
                ∀ t : ℂ, IsValue (orderOf ζ) A M o t ↔
                  t = ∑ n ∈ Finset.range (orderOf ζ),
                    LaurentPolynomial.eval₂ (Int.castRingHom ℂ) ζ (c n) *
                      ∏ i ∈ Finset.range n, ((ζ : ℂ) ^ (i + 1) - 1) := by
  obtain ⟨S, Φ, hΦ, hv⟩ := exists_copy_isValue_iff hlink hpres o hM
  obtain ⟨s, ⟨x₀, hs, hx₀⟩, hexp⟩ := Canon.QuantumInvariant.exists_cyclotomicExpansion_proved
    S.toClosedOrientedManifold S.isIntegralHomologySphere
  refine ⟨⟨x₀, hM, (interpolates_iff_convergesAtOddPrimePowers hv x₀).2 hx₀⟩, fun x hx => ?_⟩
  obtain ⟨⟨J, hJ⟩, htaylor⟩ := Canon.QuantumInvariant.taylorOne_eq_ohtsukiSeries_proved
    S.toClosedOrientedManifold S.isIntegralHomologySphere
  have huniq := (htaylor J hJ).2
  have hxs : PowerSeries.map (Int.castRingHom ℚ) x = s :=
    (huniq _ ⟨x, rfl, (interpolates_iff_convergesAtOddPrimePowers hv x).1 hx.2⟩).symm.trans
      (huniq _ ⟨x₀, hs, hx₀⟩)
  exact exists_expansion_of_values hv (hxs ▸ hexp)

end WRT

end
