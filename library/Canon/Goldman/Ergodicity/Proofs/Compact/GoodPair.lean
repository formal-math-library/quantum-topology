/-
One good pair: the centralisers of the translates of an element by a maximal torus see all
variations but the trivial ones.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.FixedExpansion
import Canon.Goldman.Ergodicity.Proofs.Compact.Torus.Rotations
import Canon.Goldman.Ergodicity.Proofs.Compact.TriangleDerivation

/-!
# A good pair

Let `t` be a maximal abelian subspace of the Lie algebra of a compact connected group.  For a
generic `Z` orthogonal to `t` and all small `ε ≠ 0` the element `b = exp (ε Z)` is good: a vector
orthogonal to the fixed vectors of every regular `b * exp x`, `x ∈ t`, is `h - Ad b h` for some
`h ∈ t`.  Otherwise a limit of unit counterexamples is orthogonal to the expansions of the fixed
vectors.  The first order puts it on the quarter turns of the parts of `Z`, with numbers `s i`,
and the second order, an identity between products of cotangents, makes them additive along the
triangles of planes, so the limit is a bracket of `Z` with a vector of `t`.

## Main results

* `Goldman.CompactErgodicity.exists_additive_of_limit`: what the limit satisfies.
* `Goldman.CompactErgodicity.exists_eventually_goodPair`: all small `exp (ε Z)` are good.
* `Goldman.CompactErgodicity.exists_goodPair`: some element is good.
-/

open LieGroup LieGroup.ChartCalculus Finset Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman.CompactErgodicity

/-- Projection onto a subspace for a positive bilinear map. -/
theorem exists_orthogonal_sub {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hpos : ∀ x, x ≠ 0 → 0 < b x x) (W : Submodule ℝ V) (c : V) :
    ∃ w ∈ W, ∀ u ∈ W, b (c - w) u = 0 := by
  let Ψ : W →ₗ[ℝ] Dual ℝ W := b.compl₁₂ W.subtype W.subtype
  have hinj : Function.Injective Ψ := (injective_iff_map_eq_zero Ψ).2 fun w hw => by
    by_contra hne
    exact (hpos w fun h => hne (Subtype.ext h)).ne' (LinearMap.congr_fun hw w)
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hinj ((b c).comp W.subtype)
  refine ⟨w, w.2, fun u hu => ?_⟩
  have h : b w u = b c u := LinearMap.congr_fun hw ⟨u, hu⟩
  rw [map_sub, LinearMap.sub_apply, h, sub_self]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
  {t : Submodule ℝ E} (habel : ∀ x ∈ t, ∀ y ∈ t, structureForm 𝓘(ℝ, E) G x y = 0)
  (hmax : ∀ y, (∀ x ∈ t, structureForm 𝓘(ℝ, E) G x y = 0) → y ∈ t)
  {ι : Type*} [Fintype ι] (α : ι → E →L[ℝ] ℝ) (J : ι → E →L[ℝ] E)
  {X₀ : E} (hX₀ : X₀ ∈ t) (hα : ∀ i, 0 < α i X₀)
  (hprop : ∀ i j (r : ℝ), (∀ x ∈ t, α i x = r * α j x) → i = j)
  (hskew : ∀ i a b, Bc (J i a) b + Bc a (J i b) = 0)
  (hJ3 : ∀ i a, J i (J i (J i a)) = -J i a)
  (hJij : ∀ i j, i ≠ j → ∀ a, J i (J j a) = 0)
  (hJt : ∀ i, ∀ x ∈ t, J i x = 0) (hdec : ∀ a, a + ∑ i, J i (J i a) ∈ t)
  (hbr : ∀ x ∈ t, ∀ a, structureForm 𝓘(ℝ, E) G x a = ∑ i, α i x • J i a)
  (htwo : ∀ i x z, J i (J i x) = -x → x ≠ 0 → J i (J i z) = -z →
    z ∈ Submodule.span ℝ {x, J i x})
  {Z : E} (hZt : ∀ h ∈ t, Bc h Z = 0) (hZ : ∀ i, J i Z ≠ 0)
  {γ : ℝ → G} (hγc : Continuous γ) (h0 : γ 0 = 1) (hadd : ∀ r s, γ (r + s) = γ r * γ s)
  (hγ : ∀ w s, HasDerivAt (fun r => chartAd 𝓘(ℝ, E) (γ r) w)
    (-structureForm 𝓘(ℝ, E) G Z (chartAd 𝓘(ℝ, E) (γ s) w)) s)

include hX₀ hα hprop in
omit [FiniteDimensional ℝ E] in
/-- A vector of `t` where the functionals are positive and different. -/
theorem exists_injective_values :
    ∃ X₁ ∈ t, (∀ i, 0 < α i X₁) ∧ ∀ i j, α i X₁ = α j X₁ → i = j := by
  classical
  let L : ι × ι → t →ₗ[ℝ] ℝ := fun p =>
    ((α p.1).toLinearMap - (α p.2).toLinearMap) ∘ₗ t.subtype
  obtain ⟨⟨K, hK⟩, hgen⟩ := exists_forall_apply_ne_zero (univ : Finset (ι × ι)) L
  have h1 : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), ∀ i, 0 < α i (X₀ + δ • K) := by
    refine eventually_all.2 fun i => eventually_nhdsWithin_of_eventually_nhds ?_
    exact (show Continuous fun δ : ℝ => α i (X₀ + δ • K) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa using hα i))
  have h2 : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), ∀ p : ι × ι, p.1 ≠ p.2 →
      α p.1 (X₀ + δ • K) ≠ α p.2 (X₀ + δ • K) := by
    refine eventually_all.2 fun p => ?_
    by_cases hp : p.1 = p.2
    · exact Eventually.of_forall fun δ h => absurd hp h
    have hLK : α p.1 K - α p.2 K ≠ 0 := hgen p (mem_univ _) fun h0 => hp <| hprop _ _ 1
      fun x hx => by
        have := LinearMap.congr_fun h0 ⟨x, hx⟩
        simp [L] at this
        linarith
    by_cases hX : α p.1 X₀ = α p.2 X₀
    · refine eventually_mem_nhdsWithin.mono fun δ hδ _ heq => hLK ?_
      simp only [map_add, map_smul, hX, smul_eq_mul, add_right_inj] at heq
      rw [mul_left_cancel₀ hδ heq, sub_self]
    · refine eventually_nhdsWithin_of_eventually_nhds ?_
      filter_upwards [((show Continuous fun δ : ℝ => α p.1 (X₀ + δ • K) - α p.2 (X₀ + δ • K) by
        fun_prop).continuousAt (x := 0)).eventually_ne (by simpa using sub_ne_zero.2 hX)]
        with δ hδ _ heq
      exact hδ (sub_eq_zero.2 heq)
  obtain ⟨δ, hδ1, hδ2⟩ := (h1.and h2).exists
  exact ⟨X₀ + δ • K, t.add_mem hX₀ (t.smul_mem _ hK), hδ1,
    fun i j h => by_contra fun hij => hδ2 (i, j) hij h⟩

omit [FiniteDimensional ℝ E] in
include hsym hpos hskew hJt hdec in
/-- A vector orthogonal to `t` is the sum of its parts in the planes. -/
theorem eq_sum_planes_of_orthogonal {v : E} (hv : ∀ h ∈ t, Bc h v = 0) :
    v = ∑ i, -J i (J i v) := by
  have hmem := hdec v
  set u := v + ∑ i, J i (J i v) with hu
  have h0 : u = 0 := by
    by_contra hne
    refine (hpos _ hne).ne' ?_
    nth_rw 1 [hu]
    rw [map_add, hv _ hmem, map_sum, zero_add]
    refine sum_eq_zero fun i _ => ?_
    rw [hsym]
    have e := hskew i (J i v) u
    rw [hJt i u hmem, map_zero, add_zero] at e
    exact e
  rw [sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_left h0

omit [FiniteDimensional ℝ E] in
include hskew hJ3 hJij in
/-- The partial inverse paired with the quarter turn of one part. -/
theorem pairing_partialInverse (k : ι → ℝ) (l : ι) (z x : E) :
    Bc (J l z) ((-(1 / 2 : ℝ) • ∑ i, (J i ∘L J i + k i • J i)) x) =
      1 / 2 * (Bc (J l z) x - k l * Bc (-J l (J l z)) x) := by
  classical
  simp only [smul_apply, _root_.sum_apply, add_apply, ContinuousLinearMap.comp_apply, map_smul,
    map_sum, map_add, smul_eq_mul]
  have e1 : ∀ j, Bc (J l z) (J j (J j x)) = if j = l then -Bc (J l z) x else 0 := fun j => by
    have a1 := hskew j (J l z) (J j x)
    have a2 := hskew j (J j (J l z)) x
    split_ifs with h
    · subst h
      rw [hJ3, map_neg, neg_apply] at a2
      linarith
    · rw [hJij j l h, map_zero, zero_apply, zero_add] at a1
      exact a1
  have e2 : ∀ j, Bc (J l z) (J j x) = if j = l then Bc (-J l (J l z)) x else 0 := fun j => by
    have a1 := hskew j (J l z) x
    split_ifs with h
    · subst h
      simp only [map_neg, neg_apply]
      linarith
    · rw [hJij j l h, map_zero, zero_apply, zero_add] at a1
      exact a1
  simp only [e1, e2, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  ring

omit [FiniteDimensional ℝ E] [Fintype ι] in
include hsym hpos hskew hJ3 htwo in
/-- A vector whose part in one plane is orthogonal to a vector of that plane has there a multiple
of the quarter turn of the vector. -/
theorem exists_smul_turn {i : ι} {z c : E} (hz : J i z ≠ 0) (hc : Bc c (-J i (J i z)) = 0) :
    ∃ s : ℝ, -J i (J i c) = s • J i z := by
  set x := -J i (J i z)
  have hJx : J i x = J i z := by simp only [x, map_neg, hJ3, neg_neg]
  have hJJx : J i (J i x) = -x := by rw [hJx]; simp [x]
  have hx0 : x ≠ 0 := fun h => hz (by rw [← hJx, h, map_zero])
  have hcp : J i (J i (-J i (J i c))) = - -J i (J i c) := by simp [map_neg, hJ3]
  obtain ⟨p, s, hps⟩ := Submodule.mem_span_pair.1 (htwo i x _ hJJx hx0 hcp)
  rw [hJx] at hps
  refine ⟨s, ?_⟩
  have h1 : Bc (-J i (J i c)) x = 0 := by
    have e1 := hskew i (J i c) x
    have e2 := hskew i c (J i x)
    rw [hJJx, map_neg (Bc c) x, hc] at e2
    rw [map_neg Bc (J i (J i c)), neg_apply]
    linarith
  have h2 : Bc (J i z) x = 0 := by
    have e := hskew i x x
    rw [hJx, hsym x] at e
    linarith
  rw [← hps, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, h2,
    smul_zero, add_zero, smul_eq_zero] at h1
  rw [← hps, h1.resolve_right (hpos _ hx0).ne', zero_smul, zero_add]

include hB hsym hpos habel hmax hJ3 hJij hdec hbr hγc h0 hadd hγ in
/-- **The first two orders at one torus point.**  With `A = -ad Z` and `N` the partial inverse at
`exp H`, the vectors `c n` pair with the expansion of the fixed vectors over `H'`. -/
theorem tendsto_pairing_expansion {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝[≠] 0))
    (hε0 : ∀ n, ε n ≠ 0) {c : ℕ → E} {c₀ : E} (hc : Tendsto c atTop (𝓝 c₀))
    (hfix : ∀ n, ∀ x ∈ t, ∀ δ : ℝ → G, δ 0 = 1 →
      (∀ w s, HasDerivAt (fun r => chartAd 𝓘(ℝ, E) (δ r) w)
        (-structureForm 𝓘(ℝ, E) G x (chartAd 𝓘(ℝ, E) (δ s) w)) s) →
      (∀ u v, chartAd 𝓘(ℝ, E) (γ (ε n) * δ 1) u = u → chartAd 𝓘(ℝ, E) (γ (ε n) * δ 1) v = v →
        structureForm 𝓘(ℝ, E) G u v = 0) →
      ∀ Y, chartAd 𝓘(ℝ, E) (γ (ε n) * δ 1) Y = Y → Bc (c n) Y = 0)
    {H H' : E} (hH : H ∈ t) (hHreg : ∀ i, Real.sin (α i H / 2) ≠ 0) (hH' : H' ∈ t)
    (N A : E →L[ℝ] E)
    (hN : N = -(1 / 2 : ℝ) • ∑ i, (J i ∘L J i + Real.cot (α i H / 2) • J i))
    (hA : A = -structureForm 𝓘(ℝ, E) G Z) :
    Tendsto (fun n => -(Bc (c n) H') / ε n) atTop (𝓝 (Bc c₀ (N (A H')))) ∧
      Tendsto (fun n => (ε n)⁻¹ * (-(Bc (c n) H') / ε n - Bc (c n) (N (A H')))) atTop
        (𝓝 (Bc c₀ (N (A (N (A H')) - (1 / 2 : ℝ) • A (A H'))))) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have hε' : Tendsto ε atTop (𝓝 0) := hε.mono_right nhdsWithin_le_nhds
  have happ : ∀ {u : ℕ → E} {u₀ : E}, Tendsto u atTop (𝓝 u₀) →
      Tendsto (fun n => Bc (c n) (u n)) atTop (𝓝 (Bc c₀ u₀)) := fun {u u₀} hu =>
    ((continuous_fst.clm_apply continuous_snd).tendsto (Bc c₀, u₀)).comp
      (((Bc.continuous.tendsto c₀).comp hc).prodMk_nhds hu)
  obtain ⟨δ, -, hδ0, -, -, hδ⟩ := exists_oneParameter (G := G) H
  set U := chartAd 𝓘(ℝ, E) (δ 1)
  let e : ℕ → E →L[ℝ] E := fun n => chartAd 𝓘(ℝ, E) (γ (-ε n))
  have hNmem : ∀ x, x - N (x - U x) ∈ t := fun x => hN ▸
    sub_partialInverse_mem hδ0 hδ Bc hB hpos habel α J hJ3 hJij hdec hbr hH hHreg x
  have hinvγ : ∀ r w, chartAd 𝓘(ℝ, E) (γ (-r)) (chartAd 𝓘(ℝ, E) (γ r) w) = w := fun r w => by
    rw [← ContinuousLinearMap.comp_apply, ← chartAd_mul, ← hadd, neg_add_cancel, h0,
      chartAd_one, ContinuousLinearMap.id_apply]
  have hmove : ∀ n y, chartAd 𝓘(ℝ, E) (γ (ε n) * δ 1) y = y ↔ U y = e n y := fun n y => by
    rw [chartAd_mul, ContinuousLinearMap.comp_apply]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact (hinvγ _ _).symm.trans (congrArg (chartAd 𝓘(ℝ, E) (γ (-ε n))) h)
    · rw [h]
      simpa using hinvγ (-ε n) y
  have hdim : ∀ n, finrank ℝ t ≤ finrank ℝ (LinearMap.ker (U - e n).toLinearMap) := fun n => by
    obtain ⟨t', hfix', habel', hmax'⟩ :=
      exists_maximalAbelian_fixed Bc hB hpos (γ (ε n) * δ 1)
    rw [← finrank_eq_of_maximalAbelian Bc hB hpos habel hmax hsym habel' hmax']
    refine Submodule.finrank_mono fun y hy => LinearMap.mem_ker.2 ?_
    simpa [sub_eq_zero] using (hmove n y).1 (hfix' y hy)
  obtain ⟨v, hv, hv1, hv2⟩ := exists_fixed_expansion U N A e ε t hε' hε0
    (fun x => by
      simpa [hA, e, Function.comp_def] using (tendsto_slope_chartAd h0 hγ x).comp hε)
    (fun x => by
      simpa [hA, e, Function.comp_def, ← sub_eq_add_neg, sub_eq_add_neg] using
        (tendsto_second_slope_chartAd h0 hγ x).comp hε)
    hNmem hdim hH'
  have hreg : ∀ᶠ n in atTop, ∀ u v, chartAd 𝓘(ℝ, E) (γ (ε n) * δ 1) u = u →
      chartAd 𝓘(ℝ, E) (γ (ε n) * δ 1) v = v → structureForm 𝓘(ℝ, E) G u v = 0 := by
    have hlim : Tendsto (fun n => γ (ε n) * δ 1) atTop (𝓝 (δ 1)) := by
      simpa [h0, Function.comp_def] using
        ((hγc.mul (continuous_const (y := δ 1))).tendsto 0).comp hε'
    refine hlim.eventually ((isOpen_regular Bc hB hpos hsym).mem_nhds ?_)
    have hft : ∀ x, U x = x → x ∈ t := fun x hx => by
      simpa [hx] using hNmem x
    exact fun x y hx hy => habel x (hft x hx) y (hft y hy)
  have heq : ∀ᶠ n in atTop, Bc (c n) (v n) = -(Bc (c n) H') / ε n := by
    filter_upwards [hv, hreg] with n hn hr
    have h := hfix n H hH δ hδ0 hδ hr _ ((hmove n _).2 hn)
    rw [map_add, map_smul, smul_eq_mul] at h
    rw [eq_div_iff (hε0 n)]
    linarith
  refine ⟨(happ hv1).congr' heq, (happ hv2).congr' (heq.mono fun n hn => ?_)⟩
  rw [map_smul, map_sub, hn, smul_eq_mul]

omit [ConnectedSpace G] in
include hB hsym hpos hX₀ hα hprop hskew hJ3 hJij hJt hdec hbr hZt in
/-- **The second order.**  If for every regular torus point the second order pairing is a limit of
combinations of single cotangents, the numbers `s i` of `c₀ = ∑ s i • J i Z` are additive along
every triangle with non-zero pairing of the parts of `Z`. -/
theorem add_eq_of_second_order (s : ι → ℝ) {c₀ : E} (hc₀ : c₀ = ∑ i, s i • J i Z)
    (h : ∀ H' ∈ t, ∃ a : ℕ → Option ι → ℝ, ∀ H ∈ t, (∀ i, Real.sin (α i H / 2) ≠ 0) →
      ∀ N : E →L[ℝ] E, N = -(1 / 2 : ℝ) • ∑ i, (J i ∘L J i + Real.cot (α i H / 2) • J i) →
      Tendsto (fun n => a n none + ∑ i, a n (some i) * Real.cot (α i H / 2)) atTop
        (𝓝 (Bc c₀ (N (-(1 / 2 : ℝ) • ∑ b, (α b H' * Real.cot (α b H / 2)) •
          structureForm 𝓘(ℝ, E) G Z (-J b (J b Z)))))))
    {a b l : ι} (hl : ∀ h ∈ t, α l h = α a h + α b h)
    (hne : Bc (structureForm 𝓘(ℝ, E) G (J a (J a Z)) (J b (J b Z))) (J l (J l Z)) ≠ 0) :
    s l = s a + s b := by
  classical
  set β := structureForm 𝓘(ℝ, E) G with hβ
  have hinv : ∀ d a b, Bc (β d a) b + Bc a (β d b) = 0 := structureForm_invariant 𝓘(ℝ, E) Bc hB
  have hswap : ∀ a b, β a b = -β b a := structureForm_swap 𝓘(ℝ, E) G
  let Zp : ι → E := fun i => -J i (J i Z)
  have hJJZp : ∀ i, J i (J i (Zp i)) = -Zp i := fun i => by simp [Zp, map_neg, hJ3]
  let τ : ι → ι → ι → ℝ := fun a b l => Bc (β (Zp a) (Zp b)) (Zp l)
  have hτsum : ∀ b l, ∑ a, τ a b l = Bc (β Z (Zp b)) (Zp l) := fun b l => by
    conv_rhs => rw [eq_sum_planes_of_orthogonal Bc hsym hpos J hskew hJt hdec hZt]
    simp [τ, Zp, map_sum]
  have h12 : ∀ a b l, τ a b l = -τ b a l := fun a b l => by
    show Bc (β (Zp a) (Zp b)) (Zp l) = -Bc (β (Zp b) (Zp a)) (Zp l)
    rw [hswap (Zp a) (Zp b), map_neg (Bc) (β (Zp b) (Zp a)), neg_apply]
  have h23 : ∀ a b l, τ a b l = -τ a l b := fun a b l => by
    show Bc (β (Zp a) (Zp b)) (Zp l) = -Bc (β (Zp a) (Zp l)) (Zp b)
    linarith [hinv (Zp a) (Zp b) (Zp l), hsym (Zp b) (β (Zp a) (Zp l))]
  let L : ι → t →ₗ[ℝ] ℝ := fun i => ((2 * Real.pi)⁻¹ • (α i).toLinearMap) ∘ₗ t.subtype
  have hL : ∀ i (H : t), L i H = (2 * Real.pi)⁻¹ * α i H := fun i H => rfl
  have hπ : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero Real.two_pi_pos.ne'
  have hLadd : ∀ a b l, (∀ h ∈ t, α l h = α a h + α b h) → L l = L a + L b := fun a b l h =>
    LinearMap.ext fun H => by
      rw [LinearMap.add_apply, hL, hL, hL, h H H.2, mul_add]
  have hid : ∀ H' : t, ∃ (μ : ι → ℝ) (ρ : ℝ), ∀ H : t,
      (∀ i, Real.sin (Real.pi * L i H) ≠ 0) →
      ∑ b, ∑ l, (s l * L b H' * ∑ a, τ a b l) *
          (Real.cot (Real.pi * L b H) * Real.cot (Real.pi * L l H)) +
        ∑ b, μ b * Real.cot (Real.pi * L b H) + ρ = 0 := by
    rintro ⟨H', hH'⟩
    obtain ⟨a, ha⟩ := h H' hH'
    -- the limit lies in the span of one cotangent and the constants
    let R : Set E := {H | H ∈ t ∧ ∀ i, Real.sin (α i H / 2) ≠ 0}
    let k : ι → E → ℝ := fun i H => Real.cot (α i H / 2)
    let Ψ : (Option ι → ℝ) →ₗ[ℝ] (R → ℝ) :=
      { toFun := fun g H => g none + ∑ i, g (some i) * k i H
        map_add' := fun g g' => funext fun H => by
          simp only [Pi.add_apply, add_mul, sum_add_distrib]
          ring
        map_smul' := fun a g => funext fun H => by
          simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_add, mul_sum, mul_assoc] }
    obtain ⟨g, hg⟩ : (fun H : R => Bc c₀ ((-(1 / 2 : ℝ) • ∑ i, (J i ∘L J i + k i H • J i))
        (-(1 / 2 : ℝ) • ∑ b, (α b H' * k b H) • β Z (Zp b)))) ∈ LinearMap.range Ψ :=
      (Submodule.closed_of_finiteDimensional (LinearMap.range Ψ)).mem_of_tendsto
        (b := (atTop : Filter ℕ)) (f := fun n => Ψ (a n))
        (tendsto_pi_nhds.2 fun H => ha H H.2.1 H.2.2 _ rfl)
        (Eventually.of_forall fun n => ⟨_, rfl⟩)
    refine ⟨fun b => -(2 / Real.pi) * ((1 / 4) * α b H' * ∑ l, s l * Bc (J l Z) (β Z (Zp b)) +
      g (some b)), -(2 / Real.pi) * g none, fun H hH => ?_⟩
    have harg : ∀ i, Real.pi * L i H = α i H / 2 := fun i => by
      rw [hL]
      field_simp
    simp only [harg] at hH ⊢
    have h := congrFun hg ⟨(H : E), H.2, hH⟩
    simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk] at h
    have hNc : ∀ x, Bc c₀ ((-(1 / 2 : ℝ) • ∑ i, (J i ∘L J i + k i H • J i)) x) =
        1 / 2 * ∑ l, s l * (Bc (J l Z) x - k l H * Bc (Zp l) x) := fun x => by
      rw [hc₀, map_sum, _root_.sum_apply, mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [map_smul, smul_apply, smul_eq_mul,
        pairing_partialInverse Bc J hskew hJ3 hJij (fun i => k i H) l Z x]
      ring
    set M : E →L[ℝ] E := -(1 / 2 : ℝ) • ∑ i, (J i ∘L J i + k i H • J i)
    simp only [neg_smul, map_neg, map_smul, map_sum, smul_eq_mul, hNc] at h
    simp only [hL, hτsum]
    have hflip : ∀ b l, Bc (Zp l) (β Z (Zp b)) = Bc (β Z (Zp b)) (Zp l) := fun b l => hsym _ _
    simp only [mul_sub, sum_sub_distrib, hflip, mul_sum] at h
    simp only [mul_add, add_mul, sum_add_distrib, mul_sum, sum_mul]
    have e1 : ∀ (F : ι → ι → ℝ) (a : ℝ), a * ∑ b, ∑ l, F b l = ∑ b, ∑ l, a * F b l :=
      fun F a => by simp [mul_sum]
    have e2 : ∀ (F : ι → ℝ) (a : ℝ), a * ∑ b, F b = ∑ b, a * F b := fun F a => mul_sum _ _ _
    have h' := congrArg (fun r => (2 / Real.pi) * r) h
    simp only [mul_add, mul_sub, mul_neg, e1, e2] at h'
    have f1 : ∀ b l, (s l * ((2 * Real.pi)⁻¹ * α b H') * Bc (β Z (Zp b)) (Zp l)) *
        (k b H * k l H) = 2 / Real.pi * (1 / 2 * (α b H' * k b H *
          (1 / 2 * (s l * (k l H * Bc (β Z (Zp b)) (Zp l)))))) := fun b l => by
      field_simp
    have f2 : ∀ b l, -(2 / Real.pi) * (1 / 4 * α b H' * (s l * Bc (J l Z) (β Z (Zp b)))) *
        k b H = -(2 / Real.pi * (1 / 2 * (α b H' * k b H *
          (1 / 2 * (s l * Bc (J l Z) (β Z (Zp b))))))) := fun b l => by ring
    have f3 : ∀ b, -(2 / Real.pi) * g (some b) * k b H =
        -(2 / Real.pi * (g (some b) * k b H)) := fun b => by ring
    simp only [k] at f1 f2 f3 h'
    simp only [f1, f2, f3, sum_neg_distrib]
    linarith
  refine add_eq_of_cot_identity L ⟨X₀, hX₀⟩ (fun i => by
      rw [hL]; exact mul_pos (by positivity) (hα i))
    (fun i j r hr => hprop i j r fun x hx => ?_) τ h12 h23 (fun a b l h => ?_) s hid
    (hLadd a b l hl) (show τ a b l ≠ 0 by simpa [τ, Zp] using hne)
  · have h := LinearMap.congr_fun hr ⟨x, hx⟩
    rw [LinearMap.smul_apply, hL, hL, smul_eq_mul, mul_left_comm] at h
    exact mul_left_cancel₀ hπ h
  · rcases add_or_of_pairing_ne_zero Bc hB hX₀ α J hα hJij hbr (hJJZp a) (hJJZp b) (hJJZp l) h
      with h | h | h
    · exact Or.inl (hLadd a b l h)
    · exact Or.inr (Or.inl (hLadd b l a h))
    · exact Or.inr (Or.inr (hLadd a l b h))

include hB hsym hpos habel hmax hX₀ hα hprop hskew hJ3 hJij hJt hdec hbr htwo hZt hZ hγc h0 hadd
  hγ in
/-- **The limit of counterexamples.**  If vectors `c n` tend to `c₀` and are orthogonal to the
fixed vectors of the regular elements `γ (ε n) * exp x` and to `(1 - Ad γ (ε n)) t`, then
`c₀ = ∑ s i • J i Z` with `s` additive along every triangle with non-zero pairing of the parts
of `Z`. -/
theorem exists_additive_of_limit {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝[≠] 0))
    (hε0 : ∀ n, ε n ≠ 0) {c : ℕ → E} {c₀ : E} (hc : Tendsto c atTop (𝓝 c₀))
    (hfix : ∀ n, ∀ x ∈ t, ∀ δ : ℝ → G, δ 0 = 1 →
      (∀ w s, HasDerivAt (fun r => chartAd 𝓘(ℝ, E) (δ r) w)
        (-structureForm 𝓘(ℝ, E) G x (chartAd 𝓘(ℝ, E) (δ s) w)) s) →
      (∀ u v, chartAd 𝓘(ℝ, E) (γ (ε n) * δ 1) u = u → chartAd 𝓘(ℝ, E) (γ (ε n) * δ 1) v = v →
        structureForm 𝓘(ℝ, E) G u v = 0) →
      ∀ Y, chartAd 𝓘(ℝ, E) (γ (ε n) * δ 1) Y = Y → Bc (c n) Y = 0)
    (hperp : ∀ n, ∀ h ∈ t, Bc (c n) (h - chartAd 𝓘(ℝ, E) (γ (ε n)) h) = 0) :
    (∀ h ∈ t, Bc c₀ (structureForm 𝓘(ℝ, E) G Z h) = 0) ∧ ∃ s : ι → ℝ,
      c₀ = ∑ i, s i • J i Z ∧ ∀ a b l, (∀ h ∈ t, α l h = α a h + α b h) →
        Bc (structureForm 𝓘(ℝ, E) G (J a (J a Z)) (J b (J b Z))) (J l (J l Z)) ≠ 0 →
          s l = s a + s b := by
  classical
  have hε' : Tendsto ε atTop (𝓝 0) := hε.mono_right nhdsWithin_le_nhds
  have happ : ∀ {u : ℕ → E} {u₀ : E}, Tendsto u atTop (𝓝 u₀) →
      Tendsto (fun n => Bc (c n) (u n)) atTop (𝓝 (Bc c₀ u₀)) := fun {u u₀} hu =>
    ((continuous_fst.clm_apply continuous_snd).tendsto (Bc c₀, u₀)).comp
      (((Bc.continuous.tendsto c₀).comp hc).prodMk_nhds hu)
  refine ⟨fun h hh => ?_, ?_⟩
  · have hslope := ((hγ h 0).tendsto_slope_zero).comp hε
    simp only [h0, chartAd_one, ContinuousLinearMap.id_apply, zero_add, Function.comp_def]
      at hslope
    have h1 := tendsto_nhds_unique (happ hslope) (tendsto_const_nhds.congr fun n => by
      rw [map_smul, ← neg_sub, map_neg, hperp n h hh, neg_zero, smul_zero])
    rwa [map_neg, neg_eq_zero] at h1
  set A : E →L[ℝ] E := -structureForm 𝓘(ℝ, E) G Z with hA
  let N : E → E →L[ℝ] E := fun H =>
    -(1 / 2 : ℝ) • ∑ i, (J i ∘L J i + Real.cot (α i H / 2) • J i)
  -- the first order of the fixed vectors
  have hAH' : ∀ H' ∈ t, A H' = ∑ i, α i H' • J i Z := fun H' hH' => by
    rw [hA, neg_apply, ← structureForm_swap, hbr H' hH']
  have hv₀ : ∀ H, ∀ H' ∈ t, N H (A H') =
      (1 / 2 : ℝ) • ∑ i, α i H' • (J i Z + Real.cot (α i H / 2) • -J i (J i Z)) := by
    intro H H' hH'
    simp only [hAH' H' hH', map_sum, map_smul, N, smul_apply, _root_.sum_apply, add_apply,
      ContinuousLinearMap.comp_apply, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single i (fun j _ hj => by simp [hJij j i hj]) (by simp), hJ3]
    module
  -- a torus point of each sort
  obtain ⟨X₁, hX₁, hX₁pos, hX₁inj⟩ := exists_injective_values α hX₀ hα hprop
  let q : ι → ℝ := fun i => α i X₁ / (2 * Real.pi)
  have hq : ∀ i, 0 < q i := fun i => div_pos (hX₁pos i) Real.two_pi_pos
  have harg : ∀ i (r : ℝ), α i (r • X₁) / 2 = Real.pi * (0 + q i * r) := fun i r => by
    rw [map_smul, smul_eq_mul]
    simp only [q]
    field_simp
    ring
  have hdense : Dense {r : ℝ | ∀ i, Real.sin (α i (r • X₁) / 2) ≠ 0} := by
    refine ((Set.countable_iUnion fun i => countable_sin_eq_zero 0 (hq i).ne').dense_compl
      ℝ).mono fun r hr i => ?_
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hr
    rw [harg]
    exact hr i
  obtain ⟨r₁, hr₁⟩ := hdense.nonempty
  have key := fun H' (hH' : H' ∈ t) H (hH : H ∈ t) (hHreg : ∀ i, Real.sin (α i H / 2) ≠ 0) =>
    tendsto_pairing_expansion Bc hB hsym hpos habel hmax α J hJ3 hJij hdec hbr hγc h0 hadd hγ
      hε hε0 hc hfix hH hHreg hH' (N H) A rfl hA
  have hct : ∀ H' ∈ t, Bc c₀ H' = 0 := fun H' hH' => by
    refine tendsto_nhds_unique (happ (tendsto_const_nhds (x := H'))) ?_
    have h := ((key H' hH' _ (t.smul_mem r₁ hX₁) hr₁).1.mul hε').neg
    rw [mul_zero, neg_zero] at h
    refine h.congr fun n => ?_
    field_simp [hε0 n]
  -- first order
  have hcZp : ∀ i, Bc c₀ (-J i (J i Z)) = 0 := by
    let w : ι → ℝ := fun i => α i X₀ * Bc c₀ (-J i (J i Z))
    have hconst : ∀ r : ℝ, (∀ i, Real.sin (α i (r • X₁) / 2) ≠ 0) →
        ∑ i, w i * Real.cot (α i (r • X₁) / 2) = ∑ i, w i * Real.cot (α i (r₁ • X₁) / 2) := by
      intro r hr
      have h := tendsto_nhds_unique (key X₀ hX₀ _ (t.smul_mem r hX₁) hr).1
        (key X₀ hX₀ _ (t.smul_mem r₁ hX₁) hr₁).1
      simp only [hv₀ _ X₀ hX₀, map_smul, map_sum, map_add, smul_eq_mul, mul_add,
        sum_add_distrib] at h
      have e : ∀ H : E, ∑ i, w i * Real.cot (α i H / 2) =
          ∑ i, α i X₀ * (Real.cot (α i H / 2) * Bc c₀ (-J i (J i Z))) :=
        fun H => sum_congr rfl fun i _ => by simp only [w]; ring
      rw [e, e]
      simp only [map_smul, smul_eq_mul]
      linarith
    have h := eq_zero_of_sum_cot_eq_const univ (fun _ => 0) q w (fun i _ => hq i)
      (fun i _ l _ hil _ => hX₁inj i l (by
        simpa [q, div_left_inj' Real.two_pi_pos.ne'] using hil))
      fun m => ⟨_, hdense.mono fun r hr => by
        refine Eq.trans ?_ (hconst r hr)
        exact sum_congr rfl fun i _ => by rw [harg, zero_mul]⟩
    exact fun i => (mul_eq_zero.1 (h i (mem_univ i))).resolve_left (hα i).ne'
  choose s hs using fun i =>
    exists_smul_turn Bc hsym hpos J hskew hJ3 htwo (hZ i) (hcZp i)
  have hc₀ : c₀ = ∑ i, s i • J i Z :=
    (eq_sum_planes_of_orthogonal Bc hsym hpos J hskew hJt hdec fun h hh => by
      rw [hsym]; exact hct h hh).trans (sum_congr rfl fun i _ => hs i)
  refine ⟨s, hc₀, fun a b l hl hne => add_eq_of_second_order Bc hB hsym hpos α J hX₀ hα hprop
    hskew hJ3 hJij hJt hdec hbr hZt s hc₀ (fun H' hH' => ?_) hl hne⟩
  -- second order
  refine ⟨fun n o => o.elim
    ((ε n)⁻¹ * (-(Bc (c n) H') / ε n - (1 / 2) * ∑ i, α i H' * Bc (c n) (J i Z)))
    fun i => -((ε n)⁻¹ * ((1 / 2) * (α i H' * Bc (c n) (-J i (J i Z))))),
    fun H hH hHreg N' hN' => ?_⟩
  have h2 := (key H' hH' H hH hHreg).2
  have hq2 : A (N H (A H')) - (1 / 2 : ℝ) • A (A H') = -(1 / 2 : ℝ) • ∑ b,
      (α b H' * Real.cot (α b H / 2)) • structureForm 𝓘(ℝ, E) G Z (-J b (J b Z)) := by
    rw [hv₀ _ H' hH', hAH' H' hH']
    simp only [hA, map_smul, map_sum, map_add, neg_apply, smul_add, sum_add_distrib, smul_sum,
      smul_smul]
    rw [add_sub_cancel_left]
    simp only [smul_neg, sum_neg_distrib]
    simp
  rw [hq2] at h2
  subst hN'
  refine h2.congr fun n => ?_
  simp only [Option.elim, hv₀ _ H' hH', map_smul, map_sum, map_add, smul_eq_mul, mul_sub, mul_add,
    sum_add_distrib, mul_sum, neg_mul, sum_neg_distrib]
  rw [← sub_sub, ← sub_eq_add_neg]
  congr 1
  exact sum_congr rfl fun i _ => by ring

include hB hsym hpos habel hmax in
/-- **Small generic elements are good.**  For some one-parameter subgroup and all small `ε ≠ 0`,
a vector orthogonal to the fixed vectors of every regular `γ ε * exp x`, `x ∈ t`, is
`h - Ad (γ ε) h` for some `h ∈ t`. -/
theorem exists_eventually_goodPair :
    ∃ γ : ℝ → G, Continuous γ ∧ γ 0 = 1 ∧ ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ c : E,
      (∀ x ∈ t, ∀ δ : ℝ → G, δ 0 = 1 →
        (∀ w s, HasDerivAt (fun r => chartAd 𝓘(ℝ, E) (δ r) w)
          (-structureForm 𝓘(ℝ, E) G x (chartAd 𝓘(ℝ, E) (δ s) w)) s) →
        (∀ u v, chartAd 𝓘(ℝ, E) (γ ε * δ 1) u = u → chartAd 𝓘(ℝ, E) (γ ε * δ 1) v = v →
          structureForm 𝓘(ℝ, E) G u v = 0) →
        ∀ Y, chartAd 𝓘(ℝ, E) (γ ε * δ 1) Y = Y → Bc c Y = 0) →
      ∃ h ∈ t, c = h - chartAd 𝓘(ℝ, E) (γ ε) h := by
  classical
  set β := structureForm 𝓘(ℝ, E) G with hβ
  obtain ⟨X₀, hX₀, hreg⟩ := exists_regular_vector Bc hB hpos habel hmax
  obtain ⟨n, α, J, hα, hprop, hJ0, hskew, hJ3, hJij, hJt, hdec, hbr, htwo⟩ :=
    exists_rotations Bc hB hsym hpos habel hmax hX₀ fun y hy => (hreg y).1 hy
  obtain ⟨Z, hZt, hZ, hgen⟩ :=
    exists_generic_vector (G := G) Bc hpos hX₀ α J hα hprop hskew hJij hJt hdec hJ0
  obtain ⟨γ, hγc, h0, hadd, -, hγ⟩ := exists_oneParameter (G := G) Z
  refine ⟨γ, hγc, h0, ?_⟩
  by_contra hcon
  obtain ⟨ε, hε, hbad⟩ := exists_seq_forall_of_frequently
    ((not_eventually.1 hcon).and_eventually (eventually_mem_nhdsWithin (s := {0}ᶜ)))
  have hne : ∀ m, ε m ≠ 0 := fun m => (hbad m).2
  replace hbad := fun m => (hbad m).1
  push Not at hbad
  -- normalised counterexamples orthogonal to the trivial ones
  have hex : ∀ m, ∃ c : E, ‖c‖ = 1 ∧
      (∀ x ∈ t, ∀ δ : ℝ → G, δ 0 = 1 →
        (∀ w s, HasDerivAt (fun r => chartAd 𝓘(ℝ, E) (δ r) w)
          (-β x (chartAd 𝓘(ℝ, E) (δ s) w)) s) →
        (∀ u v, chartAd 𝓘(ℝ, E) (γ (ε m) * δ 1) u = u →
          chartAd 𝓘(ℝ, E) (γ (ε m) * δ 1) v = v → β u v = 0) →
        ∀ Y, chartAd 𝓘(ℝ, E) (γ (ε m) * δ 1) Y = Y → Bc c Y = 0) ∧
      ∀ h ∈ t, Bc c (h - chartAd 𝓘(ℝ, E) (γ (ε m)) h) = 0 := by
    intro m
    obtain ⟨c, hc, hcne⟩ := hbad m
    let W : Submodule ℝ E :=
      t.map (LinearMap.id - (chartAd 𝓘(ℝ, E) (γ (ε m))).toLinearMap)
    obtain ⟨w, ⟨h₁, hh₁, rfl⟩, hw⟩ := exists_orthogonal_sub
      (Bc.toLinearMap₁₂ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) hpos W c
    simp only [LinearMap.sub_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe] at hw ⊢
    set c' := c - (h₁ - chartAd 𝓘(ℝ, E) (γ (ε m)) h₁) with hc'
    have hc'0 : ‖c'‖ ≠ 0 := norm_ne_zero_iff.2 fun h => hcne h₁ hh₁ (sub_eq_zero.1 h)
    have hfix' : ∀ x ∈ t, ∀ δ : ℝ → G, δ 0 = 1 →
        (∀ w s, HasDerivAt (fun r => chartAd 𝓘(ℝ, E) (δ r) w)
          (-β x (chartAd 𝓘(ℝ, E) (δ s) w)) s) →
        (∀ u v, chartAd 𝓘(ℝ, E) (γ (ε m) * δ 1) u = u →
          chartAd 𝓘(ℝ, E) (γ (ε m) * δ 1) v = v → β u v = 0) →
        ∀ Y, chartAd 𝓘(ℝ, E) (γ (ε m) * δ 1) Y = Y → Bc c' Y = 0 := by
      intro x hx δ hδ0 hδ hr Y hY
      have hh := chartAd_oneParameter_apply_of_structureForm_eq_zero Bc hB hpos
        (habel x hx h₁ hh₁) hδ0 hδ 1
      have e1 : Bc (chartAd 𝓘(ℝ, E) (γ (ε m)) h₁) Y = Bc h₁ Y := by
        conv_lhs => rw [← hY, chartAd_mul, ContinuousLinearMap.comp_apply, hB]
        nth_rw 1 [← hh]
        rw [hB]
      rw [hc', map_sub, map_sub, sub_apply, sub_apply, e1, sub_self, sub_zero]
      exact hc x hx δ hδ0 hδ hr Y hY
    refine ⟨‖c'‖⁻¹ • c', by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc'0],
      fun x hx δ hδ0 hδ hr Y hY => ?_, fun h hh => ?_⟩
    · rw [map_smul, smul_apply, hfix' x hx δ hδ0 hδ hr Y hY, smul_zero]
    · rw [map_smul, smul_apply]
      exact smul_eq_zero.2 (Or.inr (hw _ ⟨h, hh, rfl⟩))
  choose c hc1 hcfix hcperp using hex
  obtain ⟨c₀, hc₀mem, φ, hφ, hlim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq
    fun m => mem_sphere_zero_iff_norm.2 (hc1 m)
  obtain ⟨hcZ, s, hcs, hadd'⟩ := exists_additive_of_limit Bc hB hsym hpos habel hmax α J hX₀ hα
    hprop hskew hJ3 hJij hJt hdec hbr htwo hZt hZ hγc h0 hadd hγ
    (hε.comp hφ.tendsto_atTop) (fun m => hne (φ m)) hlim (fun m => hcfix (φ m))
    fun m => hcperp (φ m)
  obtain ⟨X, hX, hD⟩ := exists_eq_structureForm_of_additive Bc hB hsym hpos hmax hX₀ α J hα hprop
    hskew hJij hJt hdec hbr s fun a b l hab hne => hadd' a b l hab (hgen a b l hab hne)
  refine ne_of_gt (hpos c₀ (ne_zero_of_mem_unit_sphere ⟨c₀, hc₀mem⟩)) ?_
  nth_rw 2 [hcs.trans (hD Z)]
  rw [structureForm_swap 𝓘(ℝ, E) G X Z, map_neg, hcZ X hX, neg_zero]

include hB hsym hpos habel hmax in
/-- **A good pair**: some `b` such that a vector orthogonal to the fixed vectors of every regular
`b * exp x`, `x ∈ t`, is `h - Ad b h` for some `h ∈ t`. -/
theorem exists_goodPair :
    ∃ b : G, ∀ c : E,
      (∀ x ∈ t, ∀ δ : ℝ → G, δ 0 = 1 →
        (∀ w s, HasDerivAt (fun r => chartAd 𝓘(ℝ, E) (δ r) w)
          (-structureForm 𝓘(ℝ, E) G x (chartAd 𝓘(ℝ, E) (δ s) w)) s) →
        (∀ u v, chartAd 𝓘(ℝ, E) (b * δ 1) u = u → chartAd 𝓘(ℝ, E) (b * δ 1) v = v →
          structureForm 𝓘(ℝ, E) G u v = 0) →
        ∀ Y, chartAd 𝓘(ℝ, E) (b * δ 1) Y = Y → Bc c Y = 0) →
      ∃ h ∈ t, c = h - chartAd 𝓘(ℝ, E) b h := by
  obtain ⟨γ, -, -, hev⟩ := exists_eventually_goodPair Bc hB hsym hpos habel hmax
  obtain ⟨ε, hε⟩ := hev.exists
  exact ⟨γ ε, hε⟩

end Goldman.CompactErgodicity
