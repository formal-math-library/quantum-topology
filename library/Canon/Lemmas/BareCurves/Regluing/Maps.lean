/-
Lemmas only: the domains of nearly holomorphic maps near a given one.
-/
import Canon.Lemmas.BareCurves.AreaLimit
import Canon.Lemmas.BareCurves.Regluing.Straight
import Canon.Lemmas.BareCurves.Value.Parts

/-!
# The domains of nearly holomorphic maps near a given one

If nearly holomorphic maps tend to a bare map off finitely many points, and keep its Euler
characteristic, then in the end their domains are diffeomorphic to its domain: no component is
small, so none is hidden near these points.

## Main results

* `BareCurves.eventually_nearly_exists_isConformalUpTo`: the diffeomorphisms, which extend the given
  embeddings and are nearly conformal.
* `BareCurves.eventually_nearly_exists_diffeomorph`: the same without the last clause.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- A homeomorphism that agrees with `ψ` off a small set is as close to the identity as `ψ`. -/
theorem isCloseOff_of_eqOn {X : Type} [TopologicalSpace X] {L : Set X} {u v : BareMap L}
    {W N : Set u.carrier} {U : Set (u.carrier × X)} {ψ : u.carrier → v.carrier}
    (h : BareMap.IsExactOff N U ψ) (θ : u.carrier ≃ₜ v.carrier) (hN : closure N ⊆ W)
    (hθ : EqOn θ ψ Nᶜ) : BareMap.IsExactOff W U θ := by
  have hW : EqOn θ ψ Wᶜ := hθ.mono (compl_subset_compl.2 (subset_closure.trans hN))
  obtain ⟨-, h1, h2⟩ := h.mono (subset_closure.trans hN)
  obtain ⟨⟨O, hO, _, hf⟩, -⟩ := h
  let O' : Opens u.carrier := ⟨(closure N)ᶜ, isClosed_closure.isOpen_compl⟩
  have hO' : (O' : Set u.carrier) ⊆ Nᶜ := compl_subset_compl.2 subset_closure
  refine ⟨⟨O', compl_subset_compl.2 hN, θ.isOpenEmbedding.comp O'.isOpenEmbedding', ?_⟩,
    fun p hp => (hW hp).symm ▸ h1 p hp, fun q hq => h2 q (hW.image_eq ▸ hq)⟩
  have h3 := isHolomorphic_of_le (show O' ≤ O from hO'.trans hO) hf
  exact (funext fun p : O' => hθ (hO' p.2) : (fun p : O' => θ p) = fun p : O' => ψ p) ▸ h3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

/-- **The domains of nearly holomorphic maps** near `u` with at least the Euler characteristic of
the domain of `u` are diffeomorphic to it, by nearly conformal maps. -/
theorem eventually_nearly_exists_isConformalUpTo (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) (u : BareMap (range i)) (P : Finset u.carrier) {N : Set u.carrier}
    (hN : IsOpen N) (hP : ↑P ⊆ N) {B : Set (Σ v : BareMap (range i), u.carrier → v.carrier)}
    (hB : B ∈ u.exactApproach P) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ q in nearly σ J u P, eulerCharacteristic u.carrier ≤ eulerCharacteristic q.1.carrier →
      ∃ θ : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.1.carrier, EqOn θ q.2 Nᶜ ∧
        (⟨q.1, θ⟩ : Σ v : BareMap (range i), u.carrier → v.carrier) ∈ B ∧
          ∀ p, IsConformalUpTo s (surfaceDeriv θ p) := by
  have : TopologicalSpace.MetrizableSpace X := hw.isEmbedding.metrizableSpace
  obtain ⟨⟨W, Γ⟩, ⟨⟨hW, hPW⟩, hΓ, huΓ⟩, hB⟩ := (hasBasis_approach u P).mem_iff.1 hB
  obtain ⟨C, _, K, hK, hap⟩ := exists_forall_isApproach hw hJ hσ hi hc u
  obtain ⟨δ, hδ, hδ'⟩ := exists_le_norm_sub hw hi hc hK C
  obtain ⟨N₁, hN₁, hPN₁, hNW⟩ := normal_exists_closure_subset P.finite_toSet.isClosed
    (hN.inter hW) (subset_inter hP hPW)
  obtain ⟨N', hN', hNo, hPN, U, hU, huU, hmem⟩ := exists_forall_exists_mem_of_isCloseOff
    hw.isEmbedding.continuous hδ u P hN₁ hPN₁
  obtain ⟨W', hW', hPW', hθ⟩ := exists_diffeomorph_isConformalUpTo P hNo hPN hs
  have h1 : {q : Σ v : BareMap (range i), u.carrier → v.carrier |
      BareMap.IsExactOff (W' ∩ N') (U ∩ Γ) q.2} ∈ u.exactApproach P :=
    (hasBasis_approach u P).mem_of_mem (i := (W' ∩ N', U ∩ Γ)) ⟨⟨hW'.inter hNo,
      subset_inter hPW' hPN⟩, hU.inter hΓ, fun p => ⟨huU p, huΓ p⟩⟩
  filter_upwards [mem_inf_of_left h1, (hap P).2] with q hq ⟨_, h2, h3⟩ hχ
  have hq' := hq.mono inter_subset_right
  obtain ⟨θ, h4, h5⟩ := hθ q.2 ⟨(hq.mono inter_subset_left).1, hmem q.1 q.2
    ⟨hq'.1, fun p hp => (hq'.2.1 p hp).1, fun p hp => (hq'.2.2 p hp).imp fun x hx =>
      ⟨hx.1, hx.2.1⟩⟩ (hδ' q.1 h2 h3), hχ⟩
  refine ⟨θ, h4.mono (compl_subset_compl.2 (hN'.trans (subset_closure.trans (hNW.trans
    inter_subset_left)))), hB (isCloseOff_of_eqOn ⟨hq'.1, fun p hp => (hq'.2.1 p hp).2,
      fun p hp => (hq'.2.2 p hp).imp fun x hx => ⟨hx.1, hx.2.2⟩⟩ θ.toHomeomorph
        ((closure_mono hN').trans (hNW.trans inter_subset_right)) h4), h5⟩

/-- The domains of nearly holomorphic maps near `u` with at least the Euler characteristic of the
domain of `u` are diffeomorphic to it. -/
theorem eventually_nearly_exists_diffeomorph (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) (u : BareMap (range i)) (P : Finset u.carrier) {N : Set u.carrier}
    (hN : IsOpen N) (hP : ↑P ⊆ N) {B : Set (Σ v : BareMap (range i), u.carrier → v.carrier)}
    (hB : B ∈ u.exactApproach P) :
    ∀ᶠ q in nearly σ J u P, eulerCharacteristic u.carrier ≤ eulerCharacteristic q.1.carrier →
      ∃ θ : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.1.carrier, EqOn θ q.2 Nᶜ ∧
        (⟨q.1, θ⟩ : Σ v : BareMap (range i), u.carrier → v.carrier) ∈ B :=
  (eventually_nearly_exists_isConformalUpTo hw hJ hσ hi hc u P hN hP hB one_pos).mono
    fun _ h hχ => (h hχ).imp fun _ h => ⟨h.1, h.2.1⟩

end BareCurves
