/-
The twisted cocycle of a cycle of a regular covering of a 4-manifold.
-/
import Canon.Lemmas.CassonGordon.Twisted.CoverDual
import Canon.Lemmas.Covering.RegularManifold
import Canon.Lemmas.Knot.Solvable.InteriorCovering
import Canon.Lemmas.MixedLemmas.Duality.Number
import Canon.Lemmas.MixedLemmas.HalfSolvable.InteriorCover
import Canon.Lemmas.MixedLemmas.HalfSolvable.PieceIntersection

/-!
# The twisted cocycle of a cycle of the covering

Let `W` be an oriented 4-manifold with boundary and `Y` a regular covering of `W` with group
`ℤ/m × ℤ`.  Every integral 2-cycle `c` of `Y` has a twisted cocycle of `W` relative to the boundary.
Its values on the cycles of `Y` are the sums of the intersection numbers with the translates of `c`,
and its twisted intersection number with a cocycle is the value of that cocycle on `c`.

## Main results

* `Knot.CassonGordon.exists_twistedCocycle_of_cycle`
-/

open AlgebraicTopology Set Topology TopManifold
open scoped LaurentPolynomial
open CassonGordon FarTopology.CG FarTopology.CG.Anchor Knot.IsTwistedIntersectionMatrix
open Manifold.IsHomologyIntersectionForm MixedLemmas MixedLemmas.HalfSolvable
open Finsupp (linearCombination)

noncomputable section

namespace Knot.CassonGordon

/-- **The interior part of a fundamental chain.**  Relative to the complement of a compact set of
the interior, a chain that represents the orientation is the image of a fundamental chain of that
set. -/
theorem exists_isOrientedFundamentalChain_manifoldInterior {n : ℕ} [NeZero n] {W : Type}
    [TopologicalSpace W] (hW : IsTopologicalManifold n W) {μ : Orientation n W}
    {O : singularChain (manifoldInterior n W) n → manifoldInterior n W → Prop}
    (hO : ∀ c x, singularChainBoundary _ n c ∈ singularChainsIn _ {x}ᶜ (n - 1) →
      relChainClass {x}ᶜ n c = (μ.toFun x).val → O c x)
    {z : singularChain W n}
    (hz : singularChainBoundary W n z ∈ singularChainsIn W (TopManifold.boundary n W) (n - 1))
    (hzμ : ∀ x : manifoldInterior n W, relChainClass {(x : W)}ᶜ n z =
      (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x n).hom
        (μ.toFun x).val)
    {K : Set (manifoldInterior n W)} (hK : IsCompact K) :
    ∃ d, IsOrientedFundamentalChain O K d ∧ HomologousRel (Subtype.val '' K)ᶜ z
      (singularChainPush n (subsetInclusion (manifoldInterior n W)) d) := by
  have := hW.2.1
  have hN := hW.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal
  have hKz : singularChainBoundary W n z ∈ singularChainsIn W (Subtype.val '' K)ᶜ (n - 1) :=
    singularChainsIn_mono (fun x hx ⟨y, _, hy⟩ => y.2 (hy ▸ hx)) _ hz
  obtain ⟨d, hd, hzd⟩ := exists_homologousRel_singularChainPush
    (f := subsetInclusion (manifoldInterior n W)) hN (hK.image continuous_subtype_val).isClosed z
    hKz
  have hx' : ∀ x ∈ K, ((Subtype.val '' K)ᶜ : Set W) ⊆ {(x : W)}ᶜ := fun x hx =>
    compl_subset_compl.2 (singleton_subset_iff.2 ⟨x, hx, rfl⟩)
  have hdx : ∀ x ∈ K, singularChainBoundary _ n d ∈ singularChainsIn _ {x}ᶜ (n - 1) := fun x hx =>
    singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2 hx)) _ hd
  refine ⟨d, ⟨hd, fun x hx => hO d x (hdx x hx)
    (homologyAlong.map_injective Subtype.val hN x n ?_)⟩, hzd⟩
  rw [← hzμ x, relChainClass_eq_of_homologousRel (singularChainsIn_mono (hx' x hx) _ hKz)
    (hzd.mono (hx' x hx))]
  exact map_relChainClass (subsetInclusion (manifoldInterior n W)) _ (hdx x hx)

/-- **Intersection numbers with the image of a cycle** under a homeomorphism `τ` of the interior
that preserves the orientation: the values of a dual cocycle on the images under the inverse. -/
theorem isIntersectionNumber_singularChainPush {X : Type} [TopologicalSpace X]
    {o : Orientation (2 + 2) X} {O : singularChain ↥(manifoldInterior (2 + 2) X) (2 + 2) →
      ↥(manifoldInterior (2 + 2) X) → Prop}
    (hO : ∀ z x, O z x → relChainClass {x}ᶜ (2 + 2) z = (o.toFun x).val)
    {τ τ' : C(↥(manifoldInterior (2 + 2) X), ↥(manifoldInterior (2 + 2) X))}
    (h : τ'.comp τ = .id _) (h' : τ.comp τ' = .id _) (hτ : MapsOrientation τ O O)
    {A : Set ↥(manifoldInterior (2 + 2) X)} (hA : IsCompact A)
    {μ : singularChain ↥(manifoldInterior (2 + 2) X) (2 + 2)}
    (hμ : IsOrientedFundamentalChain O A μ) {α : singularCochain ↥(manifoldInterior (2 + 2) X) ℤ 2}
    (hα : α ∈ relativeCocycles ℤ ↥(manifoldInterior (2 + 2) X) ℤ Aᶜ 2)
    {c d : singularChain ↥(manifoldInterior (2 + 2) X) 2} (hc : singularChainBoundary _ 2 c = 0)
    (hd : singularChainBoundary _ 2 d = 0) (hx : IsCapClass μ α (chainClass c)) :
    IsIntersectionNumber o
      (chainClass (singularChainPush 2 ((subsetInclusion (manifoldInterior (2 + 2) X)).comp τ) c))
      (chainClass (singularChainPush 2 (subsetInclusion (manifoldInterior (2 + 2) X)) d))
      (linearCombination ℤ α (singularChainPush 2 τ' d)) := by
  have hα' : singularCochainMap ℤ ℤ 2 τ' α ∈
      relativeCocycles ℤ ↥(manifoldInterior (2 + 2) X) ℤ (τ '' A)ᶜ 2 := by
    refine mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_forall.2 fun σ hσ =>
      mem_relativeCochains_iff_forall.1 hα.1 _ fun t ht =>
        hσ t ⟨_, ht, DFunLike.congr_fun h' _⟩, ?_⟩
    rw [← singularCochainMap_singularCoboundary, (mem_relativeCocycles_iff.1 hα).2, map_zero]
  have hαα : singularCochainMap ℤ ℤ 2 τ (singularCochainMap ℤ ℤ 2 τ' α) = α := by
    rw [← LinearMap.comp_apply, ← singularCochainMap_comp, h, singularCochainMap_id,
      LinearMap.id_apply]
  have key := isIntersectionNumber_of_isCapClass hO
    (Function.LeftInverse.injective (DFunLike.congr_fun h)) hτ hA hμ hα' (hαα.symm ▸ hx)
    (chainClass d)
  rw [singularCocycleEval_chainClass _ hd, map_chainClass _ hc, map_chainClass _ hd] at key
  rwa [← linearCombination_singularCochainMap_eq (R := ℤ)]

variable {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y] {m : ℕ}
  {a : singularCochain W (ZMod m × ℤ) 1} {p : C(Y, W)} {b : Y → ZMod m × ℤ}

/-- A twisted cocycle has one value on the images of homologous cycles. -/
theorem linearCombination_coverMap_eq (hp : IsCocycleCover a p b)
    {ψ : singularCochain W ℂ[T;T⁻¹] 2} (hψ : twistedCoboundary a ψ = 0) {c c' : singularChain Y 2}
    (hc : singularChainBoundary Y 2 c = 0) (hc' : singularChainBoundary Y 2 c' = 0)
    (h : chainClass c = chainClass c') :
    linearCombination ℂ[T;T⁻¹] ψ (coverMap p b 2 c) =
      linearCombination ℂ[T;T⁻¹] ψ (coverMap p b 2 c') := by
  obtain ⟨w, hw⟩ := (cycleClass_symm_eq_iff c c' hc hc').1 h
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← hw]
  exact linearCombination_eq_zero_of_mem_range hψ ⟨_, twistedBoundary_coverMap hp 3 w⟩

variable [AddAction (ZMod m × ℤ) Y] [ContinuousConstVAdd (ZMod m × ℤ) Y]

/-- **The twisted cocycle of a cycle of the covering.**  Let `Y` be the regular covering of the
oriented 4-manifold `W` that belongs to the cocycle `a`, and `c` an integral 2-cycle of `Y`.  There
is a twisted cocycle `φ` of `W` relative to the boundary whose value on a cycle `d` of `Y` is the
sum `∑ (gc · d) g`, and whose twisted intersection number with a cocycle `ψ` is the value of `ψ`
on `c`. -/
theorem exists_twistedCocycle_of_cycle (hW : IsTopologicalManifold (2 + 2) W)
    (ha : a ∈ singularCocyclesB ℤ W (ZMod m × ℤ) 1)
    (hp : IsAddQuotientCoveringMap p (ZMod m × ℤ)) (hb : IsCocycleCover a p b)
    (hbg : ∀ g y, b (g +ᵥ y) = g + b y) {μ : Orientation (2 + 2) W} {o : Orientation (2 + 2) Y}
    (ho : ∀ y, ∃ U ∈ 𝓝 y, o.PreservesOn μ p U) {z : singularChain W (2 + 2)}
    (hz : singularChainBoundary W (2 + 2) z ∈
      singularChainsIn W (TopManifold.boundary (2 + 2) W) (2 + 2 - 1))
    (hzμ : ∀ x : ↥(manifoldInterior (2 + 2) W), relChainClass {(x : W)}ᶜ (2 + 2) z =
      (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x (2 + 2)).hom
        (μ.toFun x).val)
    {c : singularChain Y 2} (hc : singularChainBoundary Y 2 c = 0) :
    ∃ φ ∈ twistedCocycles (TopManifold.boundary (2 + 2) W) a,
      (∀ d, singularChainBoundary Y 2 d = 0 → ∃ f : (ZMod m × ℤ) →₀ ℤ,
        (∀ g, IsIntersectionNumber o
          (chainClass (singularChainPush 2 ⟨(g +ᵥ ·), continuous_const_vadd g⟩ c))
          (chainClass d) (f g)) ∧
        linearCombination ℂ[T;T⁻¹] φ (coverMap p b 2 d) = f.sum fun g n => n • monomial g) ∧
      ∀ ψ, twistedCoboundary a ψ = 0 →
        twistedPairing a z ψ φ = linearCombination ℂ[T;T⁻¹] ψ (coverMap p b 2 c) := by
  have := hW.2.1
  have : Countable (ZMod m) := ZMod.intCast_surjective.countable
  have hY := hp.isTopologicalManifold hW
  have := hY.2.1
  have hN' := manifoldInterior_eq_preimage (n := 2 + 2) hp.isCoveringMap.isLocalHomeomorph
  obtain ⟨act, hq₀, hact⟩ := exists_isAddQuotientCoveringMap_restrict hp hN'
  have hq := hp.homeomorph_comp (Homeomorph.Set.univ W).symm
  have hq' := hq₀.homeomorph_comp (Homeomorph.Set.univ ↥(manifoldInterior (2 + 2) W)).symm
  obtain ⟨O, π, hO, hOμ, hπp, hπO, hπo⟩ := FurtherNotions.Wall.exists_pullbackOrientation two_pos hY hW
    hp.isCoveringMap.isLocalHomeomorph ho
  obtain rfl : π = coverProj hq' := ContinuousMap.ext fun e => Subtype.ext (hπp e)
  -- the dual cocycle of the cycle
  obtain ⟨c₀, hc₀, hcc₀⟩ := exists_interior_chainClass_eq hY (chainClass c)
  obtain ⟨α, K₀, hK₀, -, hα, ν, -, hν, hcap⟩ := (Duality.hasDuality_of_isOpen hπO four_ne_zero
    isOpen_univ).exists_isDual rfl c₀ ((mem_singularChainsIn_iff c₀).2 fun _ _ _ => mem_univ _) hc₀
  obtain ⟨Ψ, ⟨⟨K₁, hK₁, hK₁N, hΨK₁⟩, hδΨ⟩, hΨα⟩ := CassonGordon.exists_extendCocycle
    hY.isOpen_manifoldInterior (ratCochain_mem_compactSupportCocycles hK₀ hα)
  have hK : IsCompact (K₁ ∪ Subtype.val '' K₀) := hK₁.union (hK₀.image continuous_subtype_val)
  have hKN : K₁ ∪ Subtype.val '' K₀ ⊆ manifoldInterior (2 + 2) Y :=
    union_subset hK₁N (image_subset_iff.2 fun y _ => y.2)
  have hΨK : IsVanishingOn Ψ (K₁ ∪ Subtype.val '' K₀)ᶜ := fun σ hσ =>
    hΨK₁ σ fun t ht => hσ t (Or.inl ht)
  have hφ := twistedCoboundary_pushCochain hq hb hK hΨK hδΨ
  have hcomp : ∀ g, (translate hq g).comp (subsetInclusion (manifoldInterior (2 + 2) Y)) =
      (subsetInclusion _).comp (translate hq' g) := fun g =>
    ContinuousMap.ext fun e => (hact g e).symm
  have hpush : ∀ {e : singularChain ↥(manifoldInterior (2 + 2) Y) 2},
      singularChainBoundary _ 2 e = 0 →
      singularChainBoundary Y 2 (singularChainPush 2 (subsetInclusion _) e) = 0 := fun he => by
    rw [singularChainBoundary_singularChainPush, he, map_zero]
  have := hq'.toContinuousConstVAdd
  refine ⟨pushCochain hq (K₁ ∪ Subtype.val '' K₀) b Ψ, ⟨?_, hφ⟩, fun d hd => ?_, fun ψ hψ => ?_⟩
  · exact mem_relativeCochains_iff_forall.2 fun σ hσ => mem_relativeCochains_iff_forall.1
      (pushCochain_mem_relativeCochains hq _ Ψ) σ fun t ⟨y, hy, hyt⟩ =>
        hN'.le (hKN hy) (hyt ▸ hσ t)
  · obtain ⟨d₀, hd₀, hdd₀⟩ := exists_interior_chainClass_eq hY (chainClass d)
    obtain ⟨S, hS, hval⟩ := exists_linearCombination_pushCochain hq (θ := id) hbg hK hΨK
      (singularChainPush 2 (subsetInclusion _) d₀)
    have hΨα' : ∀ g, linearCombination ℤ Ψ (singularChainPush 2 (translate hq g)
        (singularChainPush 2 (subsetInclusion _) d₀)) =
          (linearCombination ℤ α (singularChainPush 2 (translate hq' g) d₀) : ℤ) := fun g => by
      rw [← linearCombination_ratCochain, ← hΨα, linearCombination_singularCochainMap_eq (R := ℚ),
        ← singularChainPush_comp, ← singularChainPush_comp, hcomp]
    refine ⟨Finsupp.onFinset (S.image Neg.neg) (fun g =>
      linearCombination ℤ α (singularChainPush 2 (translate hq' (-g)) d₀)) fun g hg =>
        Finset.mem_image.2 ⟨-g, by_contra fun h =>
          hg (Int.cast_eq_zero.1 ((hΨα' (-g)).symm.trans (hS _ h))), neg_neg g⟩, fun g => ?_, ?_⟩
    · have hI := isIntersectionNumber_singularChainPush (fun z x h => ((hπo z x).1 h).2)
        (τ := translate hq' g) (τ' := translate hq' (-g))
        (ContinuousMap.ext fun e => neg_vadd_vadd g e)
        (ContinuousMap.ext fun e => vadd_neg_vadd g e)
        (mapsOrientation_pullbackOrientation_of_comp_eq (AddAction.injective g)
          (Homeomorph.vadd g).isOpenMap (coverProj_vadd hq' g)) hK₀ hν hα hc₀ hd₀
        (isCapClass_of_sub_mem_boundariesIn hα hν.1 hc₀ hcap)
      rw [← hcomp, singularChainPush_comp, ← map_chainClass _ (hpush hc₀)] at hI
      rw [← map_chainClass _ hc, ← hcc₀, ← hdd₀]
      exact hI
    · rw [linearCombination_coverMap_eq hb hφ hd (hpush hd₀) hdd₀.symm,
        Finsupp.onFinset_sum _ fun g => zero_smul ℤ (monomial g),
        Finset.sum_image neg_injective.injOn]
      refine hval.trans (Finset.sum_congr rfl fun g _ => ?_)
      rw [hΨα', neg_neg, Rat.cast_intCast, Int.cast_smul_eq_zsmul, id]
  · obtain ⟨w, -, hw⟩ := hcap
    exact (twistedPairing_pushCochain_eq hq hq' ha hb hN' hπp hO (fun K hK =>
      exists_isOrientedFundamentalChain_manifoldInterior hW (fun d x h h' => (hOμ d x).2 ⟨h, h'⟩)
        hz hzμ hK) hK hKN hΨK hδΨ hK₀ subset_union_right hα hΨα hν ⟨w, hw⟩ hψ).trans
      (linearCombination_coverMap_eq hb hψ (hpush hc₀) hc hcc₀)

end Knot.CassonGordon
