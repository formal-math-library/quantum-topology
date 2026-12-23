/-
The signature defects of two manifolds with one boundary.
-/
import Canon.Lemmas.CassonGordon.Signature.FreeCover
import Canon.Lemmas.CassonGordon.Uniqueness.CutCover
import Canon.Lemmas.CassonGordon.Uniqueness.EvaluatedMatrix
import Canon.Lemmas.CassonGordon.Uniqueness.GluedOrientation
import Canon.Lemmas.CassonGordon.Uniqueness.PieceSignature
import Canon.Lemmas.CassonGordon.Uniqueness.RootCharacter
import Canon.Lemmas.Duality.Oriented.ReverseOrientation
import Canon.Lemmas.Manifold.LocalHomeomorph

/-!
# The signature defects of two manifolds with one boundary

Let the boundaries of two compact oriented 4-manifolds be `r` and `r'` copies of one closed
3-manifold, with characters which agree on its loops.  In the cover of the gluing of `r'` copies
of the first and `r` of the second every weight sees one signature, so at a generic root of unity
of order at least three the twisted signatures minus the ordinary ones are as `r` to `r'`.

## Main results

* `Knot.CassonGordon.exists_forall_mul_signature_sub_eq`.
-/

open scoped Manifold ContDiff LaurentPolynomial ComplexConjugate
open Set Function Topology QuadraticMap AlgebraicTopology SingularSimplex

noncomputable section

namespace Knot.CassonGordon

open IsCassonGordonSignature (hermitianSignature)

/-- The pull-back of the opposite orientation is the opposite of the pull-back. -/
theorem pullbackOrientation_neg {N M : Type} [TopologicalSpace N] [TopologicalSpace M] {n : ℕ}
    (p : C(N, M)) (O : singularChain M n → M → Prop) :
    pullbackOrientation p (fun c x => O (-c) x) =
      fun c x => pullbackOrientation p O (-c) x := by
  funext z y
  refine propext ⟨?_, ?_⟩
  all_goals
    rintro ⟨V, hV, hy, hinj, z', hz', hrel, hOz⟩
    refine ⟨V, hV, hy, hinj, -z', neg_mem hz', ?_, ?_⟩
  · exact hrel.neg
  · rw [map_neg]
    exact hOz
  · simpa using hrel.neg
  · show O (-singularChainPush n p (-z')) (p y)
    rw [map_neg, neg_neg]
    exact hOz

/-- **The signature defects of two manifolds with one boundary**, at generic roots of unity. -/
theorem exists_forall_mul_signature_sub_eq {W W' N : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] [CompactSpace W]
    [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W'] [IsManifold (𝓡∂ 4) ∞ W']
    [T2Space W'] [CompactSpace W'] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {r r' : ℕ} {g : Fin r → C(N, W)}
    {g' : Fin r' → C(N, W')} (hginj : Injective fun x : Fin r × N => g x.1 x.2)
    (hgr : range (fun x : Fin r × N => g x.1 x.2) = (𝓡∂ 4).boundary W)
    (hg : ∀ j, ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (g j) ∧
      ∀ x, Injective (mfderiv (𝓡 3) (𝓡∂ 4) (g j) x))
    (hginj' : Injective fun x : Fin r' × N => g' x.1 x.2)
    (hgr' : range (fun x : Fin r' × N => g' x.1 x.2) = (𝓡∂ 4).boundary W')
    (hg' : ∀ i, ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (g' i) ∧
      ∀ x, Injective (mfderiv (𝓡 3) (𝓡∂ 4) (g' i) x))
    {m : ℕ} {oW : Manifold.Orientation (𝓡∂ 4) W} {z : singularChain W 4}
    {a : singularCochain W (ZMod m × ℤ) 1} {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]}
    (hA : IsTwistedIntersectionMatrix oW a z A) {sW : ℤ} (hsW : Manifold.IsSignature 1 oW sW)
    {oW' : Manifold.Orientation (𝓡∂ 4) W'} {z' : singularChain W' 4}
    {a' : singularCochain W' (ZMod m × ℤ) 1} {k' : ℕ}
    {A' : Matrix (Fin k') (Fin k') ℂ[T;T⁻¹]}
    (hA' : IsTwistedIntersectionMatrix oW' a' z' A') {sW' : ℤ}
    (hsW' : Manifold.IsSignature 1 oW' sW') {zN : singularChain N 3}
    {b : singularChain W 4} (hb : b ∈ singularChainsIn W ((𝓡∂ 4).boundary W) 4)
    {b' : singularChain W' 4} (hb' : b' ∈ singularChainsIn W' ((𝓡∂ 4).boundary W') 4)
    (hzb : singularChainBoundary W 4 z =
      ∑ j, singularChainPush 3 (g j) zN + singularChainBoundary W 4 b)
    (hzb' : singularChainBoundary W' 4 z' =
      ∑ i, singularChainPush 3 (g' i) zN + singularChainBoundary W' 4 b')
    (hagree : ∀ j i (x : N) (γ : Path x x), a (singularSimplexMap 1 (g j) (ofPath γ)) =
      a' (singularSimplexMap 1 (g' i) (ofPath γ))) :
    ∃ s : ℂ[T;T⁻¹], s ≠ 0 ∧ ∀ (L : ℕ) (ζ : Circle), 0 < L → ζ ^ L = 1 → ζ ^ 2 ≠ 1 →
      evalUnit (Circle.toUnits ζ) s ≠ 0 →
        (r' : ℤ) * (hermitianSignature (A.map (evalUnit (Circle.toUnits ζ))) - sW) =
          r * (hermitianSignature (A'.map (evalUnit (Circle.toUnits ζ))) - sW') := by
  classical
  obtain ⟨s, hs, hev⟩ := exists_forall_evaluated hA
  obtain ⟨s', hs', hev'⟩ := exists_forall_evaluated hA'
  refine ⟨s * s', mul_ne_zero hs hs', fun L ζ hL hζL hζ2 hne => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hne
  obtain ⟨φ, hφ, hspan, hval⟩ := hev ζ hne.1
  obtain ⟨φ', hφ', hspan', hval'⟩ := hev' ζ hne.2
  obtain ⟨-, -, hz, hm, ha, -⟩ := id hA
  obtain ⟨-, -, hz', -, ha', -⟩ := id hA'
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero L := ⟨hL.ne'⟩
  have hmL : NeZero (m * L) := ⟨mul_ne_zero hm.ne' hL.ne'⟩
  obtain ⟨α, κ, hκ, hmul⟩ := exists_hom_evalMultiplier_eq (m := m) hζL
  let G := ZMod (m * L)
  -- the gluing and its cocycle
  obtain ⟨X, _, _, _, _, _, ⟨S⟩⟩ := exists_seamGluing (fun j => (hg j).1) (fun j => (hg j).2)
    hginj hgr (fun i => (hg' i).1) (fun i => (hg' i).2) hginj' hgr'
  obtain ⟨zX, -, hOX, hzl, hzr⟩ := S.exists_orientation hgr hgr' hz hz' hb hb' hzb hzb'
  obtain ⟨aX, haX, μ, hleft, hright⟩ := S.exists_cocycle hgr hgr'
    (comp_mem_singularCocycles ha α) (comp_mem_singularCocycles ha' α)
    fun j i x γ => congrArg α (hagree j i x γ)
  have hXm := convexModel_manifold (M := X) (𝓡 4)
  have := locallyPathConnectedSpace_of_convexModel hXm
  -- the cover
  obtain ⟨Y, _, _, q, b₀, hq, hp, hbt₀⟩ :=
    exists_isCocycleCover haX (exists_primitive_near hXm haX)
  have hqm := hq.toMultiplicative
  have hc : IsCoveringMap q := hqm.isCoveringMap
  have : T2Space Y := hc.t2Space
  have : CompactSpace Y := hqm.compactSpace_of_finite
  have : ContinuousConstSMul (Multiplicative G) Y := ⟨fun γ => hq.continuous_const_vadd γ.toAdd⟩
  have hqt : ∀ (γ : Multiplicative G) (y : Y), q (γ • y) = q y := fun γ y =>
    hq.apply_eq_iff_mem_orbit.2 ⟨γ.toAdd, rfl⟩
  have hbt : ∀ (γ : Multiplicative G) (y : Y), b₀ (γ • y) = γ.toAdd + b₀ y :=
    fun γ y => hbt₀ γ.toAdd y
  have hfree : ∀ (γ : Multiplicative G) (y : Y), γ • y = y → γ = 1 := fun γ y hy => by
    have h := hbt γ y
    rw [hy] at h
    exact Multiplicative.toAdd.injective (by simpa using h)
  let OY := pullbackOrientation q fun c x => HomologousRel {x}ᶜ zX c
  have hOY : IsOrientation OY := hOX.pullback hc.isLocalHomeomorph
  have hgO : ∀ γ : Multiplicative G,
      MapsOrientation ((Homeomorph.smul γ : Y ≃ₜ Y) : C(Y, Y)) OY OY := fun γ =>
    mapsOrientation_pullbackOrientation_of_comp_eq (Homeomorph.smul γ).injective
      (Homeomorph.smul γ).isOpenMap fun y => hqt γ y
  let csY := hc.isLocalHomeomorph.pullbackChartedSpace (H := EuclideanSpace ℝ (Fin 4))
  have : IsManifold (𝓡 4) ∞ Y := hc.isLocalHomeomorph.isManifold_pullbackChartedSpace (𝓡 4) ∞
  have hql := hc.isLocalHomeomorph.isLocalDiffeomorph_pullbackChartedSpace (𝓡 4) ∞
  have hsm : ∀ γ : Multiplicative G, ContMDiff (𝓡 4) (𝓡 4) ∞ (γ • · : Y → Y) := fun γ =>
    (IsLocalDiffeomorph.contMDiff_comp_iff_left hql (continuous_const_smul γ)).1
      (by rw [show ⇑q ∘ (γ • ·) = ⇑q from funext (hqt γ)]; exact hql.contMDiff)
  -- the character and the weights
  let χc : Multiplicative G →* Circle := (ZMod.toCircle (N := m * L)).toMonoidHom
  have hχc : ∀ γ : Multiplicative G, (χc γ : ℂ) = ZMod.stdAddChar γ.toAdd := fun γ => rfl
  have hχinj : Injective χc := fun x y h => Multiplicative.toAdd.injective
    (ZMod.injective_stdAddChar (congrArg (fun u : Circle => (u : ℂ)) h))
  have hκ2 : ZMod.stdAddChar (κ + κ) ≠ (1 : ℂ) := by
    rw [AddChar.map_add_eq_mul, hκ, ← _root_.sq, ← Circle.coe_pow]
    exact fun h => hζ2 (Subtype.ext h)
  have hcard : 1 < Fintype.card (Multiplicative G) := by
    refine Fintype.one_lt_card_iff.2 ⟨1, Multiplicative.ofAdd κ, fun h => hκ2 ?_⟩
    rw [show κ = 0 from (congrArg Multiplicative.toAdd h).symm, add_zero, AddChar.map_zero_eq_one]
  obtain ⟨q₀, hu₀, he₀, hc₀, hq₀⟩ :=
    LinearMap.BilinForm.exists_weight_eigenPart χc hχinj (j := 0) Fintype.card_pos
  obtain ⟨q₁, hu₁, he₁, hc₁, hq₁⟩ :=
    LinearMap.BilinForm.exists_weight_eigenPart χc hχinj (j := 1) hcard
  rw [MonoidAlgebra.eigenMultiplicity_zero] at hc₀
  rw [show MonoidAlgebra.eigenMultiplicity χc 1 = 2 from if_neg fun h => hκ2 (by
    have h1 := h (Multiplicative.ofAdd κ)
    rwa [hχc, mul_one, _root_.sq, ← AddChar.map_add_eq_mul] at h1)] at hc₁
  -- the pieces
  have hopenl := fun i => S.isOpen_image_leftCopy_interior hgr i
  have hopenr := fun j => S.isOpen_image_rightCopy_interior hgr' j
  rw [hmul W a] at hφ hspan hval
  rw [hmul W' a'] at hφ' hspan' hval'
  have hAh : ∀ {V : Type} [TopologicalSpace V] [ChartedSpace (EuclideanHalfSpace 4) V]
      [IsManifold (𝓡∂ 4) ∞ V] {oV : Manifold.Orientation (𝓡∂ 4) V}
      {aV : singularCochain V (ZMod m × ℤ) 1} {zV : singularChain V 4} {l : ℕ}
      {AV : Matrix (Fin l) (Fin l) ℂ[T;T⁻¹]}, IsTwistedIntersectionMatrix oV aV zV AV →
      (AV.map (evalUnit (Circle.toUnits ζ))).IsHermitian := fun h =>
    IsTwistedIntersectionMatrix.isHermitian_map_eval
      (IsTwistedIntersectionMatrix.isHermitian h.2.2.1.2.1 h.2.2.2) ζ
  have hl := fun i => signatureOn_copy hginj hgr hz hsW hp hc hqt hbt
    (S.isEmbedding_leftCopy i) (hopenl i) (a₁ := fun e => α (a e)) 0
    (fun e => by rw [hleft i e]; simp) hOX (fun w hw => hzl i w hw) χc hχc hκ2 (hAh hA) φ hφ hspan
    hval he₀ he₁ hq₀ hq₁
  have hOX' := hOX.reverse (by norm_num)
  have hr0 := fun j => signatureOn_copy hginj' hgr' hz' hsW' hp hc hqt hbt
    (S.isEmbedding_rightCopy j) (hopenr j) (a₁ := fun e => α (a' e)) (μ j) (hright j) hOX'
    (fun w hw => hzr j w hw) χc hχc hκ2 (hAh hA') φ' hφ' hspan' hval' he₀ he₁ hq₀ hq₁
  set B := Oriented.selfPairing hOY (k := 2) rfl
  set ρ := cohomologyRep (Multiplicative G) Y 2
  set hσ : ℤ := hermitianSignature (A.map (evalUnit (Circle.toUnits ζ)))
  set hσ' : ℤ := hermitianSignature (A'.map (evalUnit (Circle.toUnits ζ)))
  have hneg : Oriented.selfPairing (hOX'.pullback hc.isLocalHomeomorph) (k := 2) rfl = -B := by
    have h := Oriented.selfPairing_reverse hOY (hOY.reverse (by norm_num)) (k := 2) rfl
    rw [← h]
    congr 1
    exact pullbackOrientation_neg (n := 4) q fun c x => HomologousRel {x}ᶜ zX c
  have hr : ∀ j, (B.weighted ρ q₀).signatureOn
        (classesIn (q ⁻¹' (S.rightCopy j '' ((𝓡∂ 4).boundary W')ᶜ)) 2) =
        B.signatureOn (classesIn (q ⁻¹' (S.rightCopy j '' ((𝓡∂ 4).boundary W')ᶜ)) 2) + 2 * sW' ∧
      (B.weighted ρ q₁).signatureOn
        (classesIn (q ⁻¹' (S.rightCopy j '' ((𝓡∂ 4).boundary W')ᶜ)) 2) =
        B.signatureOn (classesIn (q ⁻¹' (S.rightCopy j '' ((𝓡∂ 4).boundary W')ᶜ)) 2) + 4 * hσ' :=
    fun j => by
    have h := hr0 j
    simp only [hneg] at h
    have hw : ∀ w, (-B).weighted ρ w = -(B.weighted ρ w) := fun w =>
      LinearMap.ext fun x => LinearMap.ext fun y => rfl
    simp only [hw, LinearMap.BilinForm.signatureOn_neg] at h
    constructor <;> linarith [h.1, h.2]
  -- all weights see one signature
  have hcut1 := S.signatureOn_weighted_of_cover hgr hgr' q hc hqt hOY hgO (w := 1) isUnit_one
    (by simp [MonoidAlgebra.one_def])
  rw [LinearMap.BilinForm.weighted_one] at hcut1
  have hcut₀ := S.signatureOn_weighted_of_cover hgr hgr' q hc hqt hOY hgO hu₀ he₀
  have hcut₁ := S.signatureOn_weighted_of_cover hgr hgr' q hc hqt hOY hgO hu₁ he₁
  have hA₀ := Oriented.card_mul_signatureOn_weighted_of_smooth_free hχinj hOY hgO hfree hsm hu₀ he₀
  have hA₁ := Oriented.card_mul_signatureOn_weighted_of_smooth_free hχinj hOY hgO hfree hsm hu₁ he₁
  rw [hc₀, hcut₀, Finset.sum_congr rfl fun i _ => (hl i).1,
    Finset.sum_congr rfl fun j _ => (hr j).1] at hA₀
  rw [hc₁, hcut₁, Finset.sum_congr rfl fun i _ => (hl i).2,
    Finset.sum_congr rfl fun j _ => (hr j).2] at hA₁
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hA₀ hA₁
  have hLne : (4 * Fintype.card (Multiplicative G) : ℤ) ≠ 0 := by positivity
  refine mul_left_cancel₀ hLne ?_
  push_cast at hA₀ hA₁ ⊢
  linear_combination 2 * hA₀ - hA₁ + (Fintype.card (Multiplicative G) : ℤ) * hcut1

end Knot.CassonGordon
