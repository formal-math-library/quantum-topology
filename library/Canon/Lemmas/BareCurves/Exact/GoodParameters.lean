/-
Finitely many parameters for the means over the sheets of steady curves.
-/
import Canon.Lemmas.BareCurves.Exact.Gap
import Canon.Lemmas.BareCurves.Exact.SteadyCurves

/-!
# Parameters for the means over sheets

## Main definition

* `BareCurves.SheetSystem.IsGood`: parameters that are good at a map.

## Main results

* `BareCurves.SheetSystem.IsGood.eventually`: they are good for near maps with the same domain.
* `BareCurves.SheetSystem.exists_finset_isGood`: finitely many are enough for all steady curves.
-/

open AlgebraicTopology Filter Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.SheetSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : ℝ → EndoField E X} {m₀ : ℕ}

/-- **Parameters** for the means over the sheets in all windows. -/
abbrev Parameter {L : Set X} {Λ : Family σ J J₀ L} {D : Labels σ J L Λ.number (Fin m₀ → ℝ)}
    (S : SheetSystem Λ D) : Type :=
  {j : Fin S.number → ℕ × ℝ // ∀ e, 0 < (j e).2}

/-- The parameters `j` are **good** at the map `u`: the links of its points have gaps, and the
functions are near their means over the sheets. -/
structure IsGood {L : Set X} {Λ : Family σ J J₀ L} {D : Labels σ J L Λ.number (Fin m₀ → ℝ)}
    (S : SheetSystem Λ D) (μ : ℝ → ∀ u : BareMap L, Measure u.carrier) (r : ℝ) (j : S.Parameter)
    (t : ℝ) (u : BareMap L) : Prop where
  hasGap : ∀ e, Sheets.HasGap (S.a e) (S.κ e) μ (j.1 e).1 (-3) ((j.1 e).2 / 8) (j.1 e).2 t u
  variance_lt : Sheets.variance S.a S.κ S.ζ μ S.f j.1 t u < r

variable [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  {Λ : Family σ J J₀ (range i)} {D : Labels σ J (range i) Λ.number (Fin m₀ → ℝ)}
  {S : SheetSystem Λ D} {R₀ : Fin m₀ → EndoField E X}
  {μ : ℝ → ∀ u : BareMap (range i), Measure u.carrier}
  (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i)
  (hc : IsClosed (range i)) (hJ : ∀ t, IsAlmostComplexStructure (J t))
  (hσ : ∀ t, (σ t).IsTamed (J t)) (hμ : HasLimits σ J μ)

include hw hi hc hJ hσ hμ

/-- Good parameters are good for near maps with the same domain, too. -/
theorem IsGood.eventually (hD : Λ.IsLabelledBy D) {r : ℝ}
    {j : S.Parameter} {t : ℝ} {u : BareMap (range i)}
    (h : S.IsGood μ r j t u) (P : Finset u.carrier) : ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P,
      eulerCharacteristic u.carrier ≤ eulerCharacteristic q.2.1.carrier →
        S.IsGood μ r j q.1 q.2.1 := by
  filter_upwards [eventually_all.2 fun e => (h.hasGap e).eventually hw hJ hσ hi hc
    (S.isWindowSystem.isWeight e) (S.isWindowSystem.isWindow e) hμ P,
    (Sheets.isMapContinuous_variance S.isWindowSystem hμ S.isBranchFunction hD hσ j.2 t u
      P).eventually (gt_mem_nhds h.variance_lt)] with q h1 h2 h3
  exact ⟨fun e => h1 e h3, h2⟩

variable {δ ε η r : ℝ} {K : Set X} {n m : ℤ}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} [T2Space X]

/-- **Finitely many parameters** are enough for all steady curves with the Euler characteristic `m`
where the function `ρ` is not small. -/
theorem exists_finset_isGood (h : Λ.IsNear R₀ D δ)
    (hR : IsSmallTemplate σ J (range i) S.template S.bound δ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 100)
    (hε : 20 * δ ≤ ε) (hK : IsCompact K) (hε' : IsCurveScale σ J 𝒜 n K ε)
    (hμ' : ∀ t (u : BareMap (range i)), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
      (∀ p, 0 ≤ areaDensity (σ t) u p) → IsAreaMeasure u (σ t) (μ t u))
    (hgood : ∀ t u J', IsNearCurve σ J 𝒜 n ε t u J' → (μ t u).IsOpenPosMeasure →
      ∃ j, S.IsGood μ r j t u) {ρ : ℝ → BareMap (range i) → ℝ}
    (hρ : IsMapContinuous σ J (range i) ρ) {c : ℝ}
    (hm : ∀ t u k s g, S.IsSteady R₀ μ 𝒜 n ε η t u k s g → c ≤ ρ t u →
      eulerCharacteristic u.carrier ≤ m) :
    ∃ I : Finset S.Parameter, ∀ t u k s g, S.IsSteady R₀ μ 𝒜 n ε η t u k s g → c ≤ ρ t u →
      eulerCharacteristic u.carrier = m → Nonempty u.carrier → ∃ j ∈ I, S.IsGood μ r j t u := by
  by_contra! hcon
  choose t u k s g hu hρu hχ hne hI using hcon
  let l : Ultrafilter (ULift.{1} (Finset S.Parameter)) := Ultrafilter.of (map ULift.up atTop)
  have hl (j) : {x | j ∈ x.down} ∈ l := Ultrafilter.of_le _ (mem_map.2
    ((eventually_ge_atTop {j}).mono fun _ hI => Finset.singleton_subset_iff.1 hI))
  have (x : ULift.{1} (Finset S.Parameter)) : Nonempty (u x.down).carrier := hne x.down
  obtain ⟨t₀, v, P, ψ, k₀, s₀, g₀, hv, hlim⟩ := exists_isSteady h hR hJ hσ hδ hδ' hε hK hε' hμ hμ' l
    fun x => hu x.down
  have hb := hlim.tendsto
  have hvm : eulerCharacteristic v.carrier ≤ m :=
    hm _ _ _ _ _ hv (ge_of_tendsto ((hρ t₀ v P).comp hb) (.of_forall fun x => hρu x.down))
  have hvc := hv.isNearCurve
  have hμv := hμ' t₀ v hvc.isHolomorphic.1 ((hε'.isNearlyHolomorphic hvc).areaDensity_nonneg (hJ _)
    (hσ _))
  have hsm := h.contMDiff_mixedBranch hR hJ hσ hδ hδ' hvc.mem_Icc v k₀ hv.mem_Icc
    (y := fun p e => S.β e (v.toFun p) * g₀ e p)
    (contMDiff_pi_space.2 fun e => S.contMDiff_mul hvc.isHolomorphic.1 e (hv.eventually_eq e))
    fun p e => S.abs_mul_le e _ (hv.abs_le e p)
  obtain ⟨j, hj⟩ := hgood _ _ _ hvc (hε'.isOpenPosMeasure hvc hsm hμv)
  obtain ⟨x, h1, h2⟩ := Ultrafilter.nonempty_of_mem (inter_mem (hl j) (hb.eventually
    (hj.eventually hw hi hc hJ hσ hμ h.isLabelledBy P)))
  exact hI _ j h1 (h2 (hvm.trans (hχ x.down).ge))

end BareCurves.SheetSystem
