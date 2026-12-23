/-
Sums over principal bundles are integrals over flat bundles.
-/
import Canon.Lemmas.FiniteGauge.BundleAut
import Canon.Lemmas.FiniteGauge.BundleIntegralBijective

/-!
# Principal bundles against path transports

A sum over the isomorphism classes of principal bundles, weighted by the inverse numbers of
automorphisms, of a gauge invariant function of the path transport is the integral of the
function over the flat bundles.

## Main results

* `FiniteGauge.PrincipalBundleB.isIsomorphic_of_eq_gauge`,
  `FiniteGauge.PrincipalBundleB.exists_eq_gauge_of_isIsomorphic`: two principal bundles are
  isomorphic if and only if their path transports are gauge equivalent.
* `FiniteGauge.finsum_isoClass_eq_bundleIntegral`: the sum over the isomorphism classes of
  bundles is the integral over the flat bundles.
-/

universe v

open CategoryTheory AlgebraicTopology BordismB

noncomputable section

namespace FiniteGauge

variable {Γ : Type v} [Group Γ] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Two principal bundles with choices of points whose path transports are gauge equivalent are
isomorphic. -/
theorem PrincipalBundleB.isIsomorphic_of_eq_gauge [LocallyPathConnectedSpace X]
    {P Q : PrincipalBundleB Γ X} (S : ∀ x, P.proj ⁻¹' {x}) (S' : ∀ x, Q.proj ⁻¹' {x})
    (k : X → Γ) (h : Q.toPathTransport S' = (P.toPathTransport S).gauge k) :
    IsIsomorphic P Q := by
  rw [← P.toPathTransport_smul S k] at h
  obtain ⟨φ, -⟩ := PrincipalBundleB.exists_hom_mapPoints_eq _ S' h.symm
  have := PrincipalBundleB.isIso_hom φ
  exact ⟨asIso φ⟩

/-- The path transports of two isomorphic principal bundles, relative to any choices of points,
are gauge equivalent. -/
theorem PrincipalBundleB.exists_eq_gauge_of_isIsomorphic {P Q : PrincipalBundleB Γ X}
    (h : IsIsomorphic P Q) (S : ∀ x, P.proj ⁻¹' {x}) (S' : ∀ x, Q.proj ⁻¹' {x}) :
    ∃ k : X → Γ, Q.toPathTransport S' = (P.toPathTransport S).gauge k := by
  obtain ⟨e⟩ := h
  refine ⟨Q.gaugeDiff (e.hom.mapPoints S) S', ?_⟩
  rw [Q.toPathTransport_eq_gauge (e.hom.mapPoints S) S',
    PrincipalBundleB.toPathTransport_mapPoints]

/-- **Bundles against path transports.**  On a locally path-connected and semilocally simply
connected space, the sum over the isomorphism classes of principal bundles of a function `K` of
the bundle, divided by the number of automorphisms, is the integral over the flat bundles of a
gauge invariant function `F` of the path transport, if `K` is `F` of the path transport of the
bundle relative to any choice of points. -/
theorem finsum_isoClass_eq_bundleIntegral [LocallyPathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) (F : PathTransport X Γ → ℂ)
    (hF : ∀ (ρ : PathTransport X Γ) (k : X → Γ), F (ρ.gauge k) = F ρ)
    (K : PrincipalBundleB Γ X → ℂ)
    (hK : ∀ (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x}),
      K P = F (P.toPathTransport S)) :
    ∑ᶠ c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)),
        K c.out / (Nat.card (Aut c.out) : ℂ) =
      bundleIntegral (∅ : Set X) Set.univ F := by
  -- a choice of points of every bundle, and the path transport of the representatives
  obtain ⟨S⟩ : Nonempty (∀ (P : PrincipalBundleB Γ X) (x : X), P.proj ⁻¹' {x}) :=
    ⟨fun P => P.nonempty_points.some⟩
  obtain ⟨r, hr⟩ : ∃ r : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)) →
      (Set.univ : Set (PathTransport X Γ)),
      ∀ c, (r c).1 = c.out.toPathTransport (S c.out) :=
    ⟨fun c => ⟨c.out.toPathTransport (S c.out), trivial⟩, fun _ => rfl⟩
  have hbij : Function.Bijective fun c =>
      Quotient.mk (gaugeSetoid (∅ : Set X) Set.univ) (r c) := by
    constructor
    · intro c c' hcc
      obtain ⟨k, -, hk⟩ := Quotient.exact hcc
      rw [hr, hr] at hk
      have hiso : IsIsomorphic c.out c'.out :=
        PrincipalBundleB.isIsomorphic_of_eq_gauge (S c.out) (S c'.out) k hk
      rw [← Quotient.out_eq c, ← Quotient.out_eq c']
      exact Quotient.sound hiso
    · intro q
      obtain ⟨ρ, rfl⟩ := Quotient.exists_rep q
      obtain ⟨P, S', hP⟩ := PrincipalBundleB.exists_toPathTransport_eq hX ρ.1
      obtain ⟨k, hk⟩ := PrincipalBundleB.exists_eq_gauge_of_isIsomorphic
        (Quotient.mk_out (s := isIsomorphicSetoid (PrincipalBundleB Γ X)) P)
        (S (Quotient.mk (isIsomorphicSetoid (PrincipalBundleB Γ X)) P).out) S'
      refine ⟨Quotient.mk (isIsomorphicSetoid (PrincipalBundleB Γ X)) P, Quotient.sound ?_⟩
      refine ⟨k, fun x hx => absurd hx (Set.notMem_empty x), ?_⟩
      rw [hr, ← hk, hP]
  rw [bundleIntegral_eq_finsum_of_bijective (∅ : Set X) Set.univ F (fun ρ k _ _ _ => hF ρ k) r
    hbij]
  refine finsum_congr fun c => ?_
  rw [hK c.out (S c.out), PrincipalBundleB.card_aut_eq_card_stabilizer c.out (S c.out), hr]

end FiniteGauge
