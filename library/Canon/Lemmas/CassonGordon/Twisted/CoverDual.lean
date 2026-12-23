/-
Twisted cocycles dual to the cycles of a covering.
-/
import Canon.Lemmas.CassonGordon.Signature.CompactExtension
import Canon.Lemmas.CassonGordon.Twisted.LiftOrientation
import Canon.Lemmas.TopologicalTheories.CG.Anchor.Span
import Canon.Lemmas.TopologicalTheories.CG.Piece.TubeCocycle
import Canon.Lemmas.MixedLemmas.Duality.All

/-!
# Twisted cocycles dual to the cycles of a covering

Let `W` be a space with an oriented open part `N`, for instance a 4-manifold and its interior, and
let `Y` be a regular covering of `W`.  A cocycle of the part of `Y` over `N` with compact support,
dual to a cycle `c`, is pushed down to a twisted cocycle of `W`.  The twisted intersection number of
this cocycle with another is the value of the other on `c`.

## Main results

* `Knot.CassonGordon.twistedPairing_pushCochain_eq`: the intersection numbers.
* `Knot.CassonGordon.exists_linearCombination_pushCochain`: the values on the cycles of `Y`.
-/

open AlgebraicTopology CategoryTheory Opposite Set Simplicial SingularSimplex
open scoped LaurentPolynomial
open CassonGordon Knot.IsTwistedIntersectionMatrix FarTopology.CG FarTopology.CG.Anchor
open Finsupp (linearCombination)

noncomputable section

namespace Knot.CassonGordon

variable {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y] {m : ℕ}
  {a : singularCochain W (ZMod m × ℤ) 1}

/-- The twisted intersection number on the image of a chain. -/
theorem twistedPairing_singularChainPush (f : C(Y, W)) (z : singularChain Y 4)
    (φ ψ : singularCochain W ℂ[T;T⁻¹] 2) :
    twistedPairing a (singularChainPush 4 f z) φ ψ =
      twistedPairing (fun e => a (singularSimplexMap 1 f e)) z
        (fun σ => φ (singularSimplexMap 2 f σ)) (fun σ => ψ (singularSimplexMap 2 f σ)) := by
  rw [twistedPairing, ← linearCombination_singularCochainMap_eq (R := ℤ)]
  rfl

variable {G : Type*} [AddGroup G] [AddAction G Y] {q : Y → ↥(univ : Set W)}
  (hq : IsAddQuotientCoveringMap q G) {N : Set W} {N' : Set Y} [AddAction G N']
  {q' : N' → ↥(univ : Set N)} (hq' : IsAddQuotientCoveringMap q' G)

/-- **The push down over an open part of the base.** -/
theorem pushCochain_singularSimplexMap (hN' : N' = coverProj hq ⁻¹' N)
    (hqq' : ∀ e, (coverProj hq' e : W) = coverProj hq e) {K : Set Y} (b : Y → ZMod m × ℤ)
    (φ : singularCochain Y ℚ 2) (σ : (TopCat.toSSet.obj (TopCat.of N)) _⦋2⦌) :
    pushCochain hq K b φ (singularSimplexMap 2 (subsetInclusion N) σ) =
      pushCochain hq' (Subtype.val ⁻¹' K) (fun e => b e)
        (singularCochainMap ℚ ℚ 2 (subsetInclusion N') φ) σ := by
  have h : liftsMeeting hq K (singularSimplexMap 2 (subsetInclusion N) σ) =
      singularSimplexMap 2 (subsetInclusion N') '' liftsMeeting hq' (Subtype.val ⁻¹' K) σ := by
    ext τ
    constructor
    · rintro ⟨hτ, t, ht⟩
      have hp : ∀ s, coverProj hq (toMap τ s) = (toMap σ s : W) := fun s =>
        congrArg (fun ρ => toMap ρ s) hτ
      have hmem : ∀ s, toMap τ s ∈ N' := fun s => by
        rw [hN', mem_preimage, hp]
        exact (toMap σ s).2
      refine ⟨restrictSimplex τ hmem, ⟨ext_toMap fun s => Subtype.ext ?_, t, ?_⟩,
        singularSimplexMap_restrictSimplex τ hmem⟩
      · exact (hqq' _).trans ((congrArg _ (toMap_restrictSimplex τ hmem s)).trans (hp s))
      · exact (congrArg (· ∈ K) (toMap_restrictSimplex τ hmem t)).mpr ht
    · rintro ⟨τ, ⟨rfl, t, ht⟩, rfl⟩
      exact ⟨ext_toMap fun s => (hqq' _).symm, t, ht⟩
  rw [pushCochain, h, finsum_mem_image
    (singularSimplexMap_injective 2 (f := subsetInclusion N') Subtype.val_injective).injOn]
  rfl

omit [AddAction G Y] [AddAction G N'] in
/-- The value of a cochain on the image of a chain of a part of the covering. -/
theorem linearCombination_coverMap_subsetInclusion {p : C(Y, W)} {p' : C(N', N)}
    (h : ∀ e, (p' e : W) = p e) (b : Y → ZMod m × ℤ) (ψ : singularCochain W ℂ[T;T⁻¹] 2)
    (c : singularChain N' 2) :
    linearCombination ℂ[T;T⁻¹] (fun σ => ψ (singularSimplexMap 2 (subsetInclusion N) σ))
        (coverMap p' (fun e => b e) 2 c) =
      linearCombination ℂ[T;T⁻¹] ψ
        (coverMap p b 2 (singularChainPush 2 (subsetInclusion N') c)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single τ j =>
    rw [← Finsupp.smul_single_one τ j]
    simp only [map_zsmul, singularChainPush_single, coverMap, pushTwisted_single, one_smul,
      Finsupp.linearCombination_single]
    congr 3
    exact ext_toMap fun t => h _

omit [AddAction G Y] in
/-- The image of a cap product with an integral cochain. -/
theorem coverMap_capChain {p : C(Y, W)} (b : Y → ZMod m × ℤ) (α : singularCochain Y ℤ 2)
    (c : singularChain Y 4) :
    coverMap p b 2 (capChain 2 2 4 α c) = linearCombination ℤ (fun τ =>
      (ratCochain α ((TopCat.toSSet.obj (TopCat.of Y)).map (backFace 2 4).op τ) : ℂ) •
        coverMap p b 2
          (Finsupp.single ((TopCat.toSSet.obj (TopCat.of Y)).map (frontFace 2 4).op τ) 1)) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single τ j =>
    rw [capChain, Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_zsmul,
      ← Finsupp.smul_single_one, map_zsmul, ratCochain_apply, Rat.cast_intCast,
      Int.cast_smul_eq_zsmul]

variable [T2Space W] {b : Y → ZMod m × ℤ} {O : singularChain N 4 → N → Prop}

/-- **The push down of a dual cocycle.** -/
theorem twistedPairing_pushCochain_eq (ha : a ∈ singularCocyclesB ℤ W (ZMod m × ℤ) 1)
    (hp : IsCocycleCover a (coverProj hq) b) (hN' : N' = coverProj hq ⁻¹' N)
    (hqq' : ∀ e, (coverProj hq' e : W) = coverProj hq e) (hO : IsOrientation O)
    {z : singularChain W 4}
    (hz : ∀ K : Set N, IsCompact K → ∃ d, IsOrientedFundamentalChain O K d ∧
      HomologousRel (Subtype.val '' K)ᶜ z (singularChainPush 4 (subsetInclusion N) d))
    {K : Set Y} (hK : IsCompact K) (hKN : K ⊆ N') {Ψ : singularCochain Y ℚ 2}
    (hΨK : IsVanishingOn Ψ Kᶜ) (hΨ : singularCoboundary ℚ Y ℚ 2 Ψ = 0) {K₀ : Set N'}
    (hK₀ : IsCompact K₀) (hK₀K : Subtype.val '' K₀ ⊆ K) {α : singularCochain N' ℤ 2}
    (hα : α ∈ relativeCocycles ℤ N' ℤ K₀ᶜ 2)
    (hΨα : singularCochainMap ℚ ℚ 2 (subsetInclusion N') Ψ = ratCochain α)
    {μ : singularChain N' 4}
    (hμ : IsOrientedFundamentalChain (pullbackOrientation (coverProj hq') O) K₀ μ)
    {c : singularChain N' 2}
    (hc : ∃ w, singularChainBoundary N' 3 w = capChain 2 2 4 α μ - c)
    {ψ : singularCochain W ℂ[T;T⁻¹] 2} (hψ : twistedCoboundary a ψ = 0) :
    twistedPairing a z ψ (pushCochain hq K b Ψ) = linearCombination ℂ[T;T⁻¹] ψ
      (coverMap (coverProj hq) b 2 (singularChainPush 2 (subsetInclusion N') c)) := by
  have hK' : IsCompact (Subtype.val ⁻¹' K : Set N') :=
    Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by simpa using hKN) |>.2 hK
  have hαK : IsVanishingOn (ratCochain α) (Subtype.val ⁻¹' K : Set N')ᶜ := fun τ hτ => by
    rw [← hΨα]
    exact hΨK _ hτ
  obtain ⟨d, hd, hzd⟩ := hz _ (hK'.image (coverProj hq').continuous)
  have := hq'.isCoveringMap.t2Space
  have hOY := hO.pullback (isLocalHomeomorph_coverProj hq' isOpen_univ)
  have hL := isOrientedFundamentalChain_liftChain hq' hO isOpen_univ hK'
    ((mem_singularChainsIn_iff d).2 fun _ _ _ => mem_univ _) hd
  -- the intersection number on the interior
  have h1 : twistedPairing a z ψ (pushCochain hq K b Ψ) =
      twistedPairing (fun e => a (singularSimplexMap 1 (subsetInclusion N) e)) d
        (fun σ => ψ (singularSimplexMap 2 (subsetInclusion N) σ))
        (pushCochain hq' (Subtype.val ⁻¹' K) (fun e => b e) (ratCochain α)) := by
    have hS : pushCochain hq K b Ψ ∈ relativeCochains ℤ W ℂ[T;T⁻¹]
        (Subtype.val '' (coverProj hq' '' (Subtype.val ⁻¹' K)))ᶜ 2 :=
      mem_relativeCochains_iff_forall.2 fun σ hσ => mem_relativeCochains_iff_forall.1
        (pushCochain_mem_relativeCochains hq K Ψ) σ fun t ⟨y, hy, hyt⟩ =>
          hσ t ⟨_, ⟨⟨y, hKN hy⟩, hy, rfl⟩, (hqq' _).trans hyt⟩
    rw [twistedPairing_eq_of_homologousRel ha hψ (twistedCoboundary_pushCochain hq hp hK hΨK hΨ)
      hS hzd, twistedPairing_singularChainPush]
    congr 1
    funext σ
    rw [pushCochain_singularSimplexMap hq hq' hN' hqq', hΨα]
  have hp' : IsCocycleCover (fun e => a (singularSimplexMap 1 (subsetInclusion N) e))
      (coverProj hq') (fun e : N' => b e) := by
    subst hN'
    convert hp.restrict N using 1
    exact ContinuousMap.ext fun e => Subtype.ext (hqq' e)
  rw [h1, ← linearCombination_twistedCap, twistedCap_pushCochain hq' hp' hK' hαK,
    ← coverMap_capChain, linearCombination_coverMap_subsetInclusion hqq', ← sub_eq_zero, ← map_sub,
    ← map_sub, ← map_sub]
  obtain ⟨w, hw⟩ := hc
  obtain ⟨v, u, hu, hv⟩ := (hL.mono fun x hx => hK₀K ⟨x, hx, rfl⟩).homologousRel hOY hK₀ hμ
  have hcap : singularChainBoundary N' 3 (w - capChain 3 2 5 α v) =
      capChain 2 2 4 α (liftChain hq' (Subtype.val ⁻¹' K) d) - c := by
    rw [map_sub, hw, ← capChain_singularChainBoundary 2 2 5 rfl α hα.2 v]
    change _ - capChain 2 2 4 α (singularChainBoundary N' 5 v) = _
    rw [hv, map_sub, map_sub, capChain_eq_zero_of_mem_relativeCochains hα.1 hu]
    abel
  rw [← hcap]
  exact linearCombination_eq_zero_of_mem_range hψ ⟨_, (twistedBoundary_coverMap hp 3 _).trans
    (congrArg _ (singularChainBoundary_singularChainPush 3 _ _))⟩

omit [AddAction G N'] in
/-- **The value of a push down on the image of a chain** is the sum of the values of the cochain on
the translates, with their monomials. -/
theorem exists_linearCombination_pushCochain {θ : G → ZMod m × ℤ}
    (hθ : ∀ g y, b (g +ᵥ y) = θ g + b y) {K : Set Y} (hK : IsCompact K)
    {Ψ : singularCochain Y ℚ 2} (hΨK : IsVanishingOn Ψ Kᶜ) (c : singularChain Y 2) :
    ∃ S : Finset G,
      (∀ g ∉ S, linearCombination ℤ Ψ (singularChainPush 2 (translate hq g) c) = 0) ∧
      linearCombination ℂ[T;T⁻¹] (pushCochain hq K b Ψ) (coverMap (coverProj hq) b 2 c) =
        ∑ g ∈ S, (linearCombination ℤ Ψ (singularChainPush 2 (translate hq g) c) : ℂ) •
          monomial (-θ g) := by
  obtain ⟨L, hL, hcL⟩ := exists_isCompact_mem_singularChainsIn c
  obtain ⟨S, hS, -⟩ := exists_finset_liftSum_comp hq hK hL hΨK
  refine ⟨S, fun g hg => ?_, ?_⟩
  · rw [← linearCombination_singularCochainMap_eq (R := ℚ)]
    exact (hS g hg).linearCombination_eq_zero hcL
  · rw [← Finsupp.sum_single c, Finsupp.sum]
    simp only [map_sum, Rat.cast_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [← Finsupp.smul_single_one τ (c τ)]
    simp only [map_zsmul]
    rw [linearCombination_pushCochain_single hq hθ hΨK hS ((mem_singularChainsIn_iff c).1 hcL τ hτ),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [singularChainPush_single, Finsupp.linearCombination_single, one_smul,
      zsmul_eq_mul (Ψ _) (c τ), Rat.cast_mul, Rat.cast_intCast, mul_smul, Int.cast_smul_eq_zsmul]

end Knot.CassonGordon
