/-
Sums over bundles with an identification of their pull-back are integrals over flat bundles.
-/
import Canon.Lemmas.FiniteGauge.BundleIntegralBijective
import Canon.Lemmas.FiniteGauge.RelativeBundleAut
import Canon.Lemmas.FiniteGauge.RelativeBundleExists
import Canon.Lemmas.FiniteGauge.RelativeBundleIso

/-!
# Bundles with an identification against path transports with a restriction

A sum over the isomorphism classes of the bundles with an identification of their pull-back
with `Q`, weighted by the inverse numbers of automorphisms, of a function of the path transport
relative to compatible points is the integral of the function over the flat bundles whose
restriction is the path transport of `Q`.
-/

universe v

open CategoryTheory AlgebraicTopology BordismB

noncomputable section

namespace FiniteGauge

variable {Γ : Type v} [Group Γ] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

open PrincipalBundleB in
/-- **Bundles with an identification against path transports with a restriction.** -/
theorem finsum_isoClass_costructuredArrow_eq_bundleIntegral [LocallyPathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) [LocallyPathConnectedSpace Y] {ι : C(Y, X)}
    (hι : Function.Injective ι) (Q : PrincipalBundleB Γ Y) (Sec : ∀ y, Q.proj ⁻¹' {y})
    (F : PathTransport X Γ → ℂ)
    (hF : ∀ (ρ : PathTransport X Γ) (k : X → Γ), ρ.comap ι = Q.toPathTransport Sec →
      (∀ x ∈ Set.range ι, k x = 1) → F (ρ.gauge k) = F ρ)
    (K : CostructuredArrow (pullbackFunctor Γ ι) Q → ℂ)
    (hK : ∀ (a : CostructuredArrow (pullbackFunctor Γ ι) Q) (S : ∀ x, a.left.proj ⁻¹' {x}),
      Hom.mapPoints a.hom (a.left.pullbackPoints ι S) = Sec →
        K a = F (a.left.toPathTransport S)) :
    ∑ᶠ c : Quotient (isIsomorphicSetoid (CostructuredArrow (pullbackFunctor Γ ι) Q)),
        (Nat.card (Aut c.out) : ℂ)⁻¹ * K c.out =
      bundleIntegral (Set.range ι) {ρ | ρ.comap ι = Q.toPathTransport Sec} F := by
  classical
  choose S hS using fun a : CostructuredArrow (pullbackFunctor Γ ι) Q =>
    exists_mapPoints_pullbackPoints_eq hι a Sec
  let r : Quotient (isIsomorphicSetoid (CostructuredArrow (pullbackFunctor Γ ι) Q)) →
      {ρ : PathTransport X Γ | ρ.comap ι = Q.toPathTransport Sec} :=
    fun c => ⟨c.out.left.toPathTransport (S c.out),
      comap_toPathTransport_of_mapPoints_eq c.out (hS c.out)⟩
  have hr : Function.Bijective fun c => Quotient.mk (gaugeSetoid (Set.range ι)
      {ρ : PathTransport X Γ | ρ.comap ι = Q.toPathTransport Sec}) (r c) := by
    constructor
    · intro c c' hcc
      obtain ⟨k, hk, h⟩ := Quotient.exact hcc
      have hiso : IsIsomorphic c.out c'.out :=
        isIsomorphic_of_toPathTransport_eq_gauge (hS c.out) (hS c'.out) k hk h
      rw [← Quotient.out_eq c, ← Quotient.out_eq c']
      exact Quotient.sound hiso
    · intro q
      induction q using Quotient.inductionOn with
      | _ ρ' =>
        obtain ⟨a, S', hS', hρ⟩ :=
          exists_costructuredArrow_toPathTransport_eq hX ι Q Sec ρ'.1 ρ'.2
        have hiso := Quotient.exact (Quotient.out_eq (Quotient.mk
          (isIsomorphicSetoid (CostructuredArrow (pullbackFunctor Γ ι) Q)) a))
        obtain ⟨φ⟩ : IsIsomorphic _ a := hiso
        have h1 := mapPoints_left_mapPoints_eq φ.inv hS'
        have h2 := toPathTransport_mapPoints φ.inv.left S'
        obtain ⟨k, hk, h3⟩ := exists_gauge_of_mapPoints_eq _ (hS _) h1
        refine ⟨Quotient.mk _ a, Quotient.sound ⟨k, hk, ?_⟩⟩
        rw [← hρ, ← h2]
        exact h3
  rw [bundleIntegral_eq_finsum_of_bijective (Set.range ι)
    {ρ : PathTransport X Γ | ρ.comap ι = Q.toPathTransport Sec} F
    (fun ρ k hρ _ hk => hF ρ k hρ hk) r hr]
  refine finsum_congr fun c => ?_
  rw [hK c.out (S c.out) (hS c.out), card_aut_costructuredArrow c.out (S c.out), inv_mul_eq_div]

end FiniteGauge
