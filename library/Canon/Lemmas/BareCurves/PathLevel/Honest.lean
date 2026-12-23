/-
Paths of perturbations that do not depend on the point of the domain near their solutions.
-/
import Canon.Lemmas.BareCurves.CompactMaps
import Canon.Lemmas.BareCurves.Freezing.Shell
import Canon.Lemmas.BareCurves.LabelOrders
import Canon.Lemmas.BareCurves.MeanSolutions
import Canon.Lemmas.BareCurves.PathLevel.LabelMeans
import Canon.Lemmas.BareCurves.PathLevel.MixedChange
import Canon.Lemmas.BareCurves.PathLevel.MixedLabels
import Canon.Lemmas.BareCurves.PathLevel.TemplateBounds

/-!
# Structures that do not depend on the point

The almost complex structures of a perturbation depend on the point of the domain.  Near solutions
that are injective they need not: the coefficients of the structures are functions on the target.

## Main result

* `BareCurves.exists_forall_isGivenBy`: paths whose labels do not depend on the point.
-/

open AlgebraicTopology Filter Function Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : ℝ → EndoField E X} {L : Set X} {V : Type} [NormedAddCommGroup V] {w : X → V}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}

section Cutoff

variable [FiniteDimensional ℝ E] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [IsManifold (𝓡 3) ∞ M]

/-- **Cut-off functions** of maps. -/
theorem exists_isMapContinuous_cutoff (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    {S A G : Set (ℝ × BareMap (range i))}
    (hS : ∀ g : Ultrafilter (ℝ × BareMap (range i)), S ∈ g → ∃ x ∈ S, ↑g ≤ nearbyAt σ J x.1 x.2)
    (hA : ∀ g : Ultrafilter (ℝ × BareMap (range i)), A ∈ g → ∃ x ∈ A, ↑g ≤ nearbyAt σ J x.1 x.2)
    (h₁ : ∀ x ∈ S, IsNearlyHolomorphic (σ x.1) (J x.1) x.2)
    (h₂ : ∀ x ∈ S, ∀ p ∈ (𝓡∂ 2).interior x.2.carrier,
      ∀ᶠ q in 𝓝[≠] p, Injective (curveDeriv (E := E) x.2.toFun q)) (hAS : A ⊆ S)
    (hG : IsOpen[mapTopology σ J (range i)] G) (hAG : A ⊆ G) {f g : ℝ → BareMap (range i) → ℝ}
    (hf : IsMapContinuous σ J (range i) f) (hfA : ∀ x ∈ A, 0 < f x.1 x.2)
    (hg : IsMapContinuous σ J (range i) g) (hgA : ∀ x ∈ A, g x.1 x.2 = 0) :
    ∃ G', IsOpen[mapTopology σ J (range i)] G' ∧ S ⊆ G' ∧ ∀ c > 0,
      ∃ s : ℝ → BareMap (range i) → ℝ, IsMapContinuous σ J (range i) s ∧
        (∀ x ∈ A, s x.1 x.2 = 1) ∧ (∃ r > 0, ∀ t u, 0 < s t u → r < f t u ∧ g t u < c) ∧
        ∀ x ∈ G', x ∈ G ∨ s x.1 x.2 ≤ 0 := by
  obtain ⟨q, hq, hq', hqA, hqB⟩ := exists_isMapContinuous_zero_one hw hJ hσ hσ' hi hc hA
    (exists_le_nearbyAt_diff hS hG) (fun x hx => h₁ x (hx.elim (fun h => hAS h) fun h => h.1))
    (fun x hx => h₂ x (hx.elim (fun h => hAS h) fun h => h.1)) fun t u v hu hv huv => hv.2 (by
      have h3 := mem_map.1 (mem_iSup.1 (nearbyAt_le_of_isIsomorphic ((isomorphism _).symm huv)
        (mem_nearbyAt_of_isOpen hG (hAG hu))) ∅)
      simpa using prod_mono (pure_le_nhds t) (pure_le_nearly (h₁ _ hv.1) ∅) h3)
  let := mapTopology σ J (range i)
  have hf' := isMapContinuous_iff.1 hf
  have hg' := isMapContinuous_iff.1 hg
  have hq'' := isMapContinuous_iff.1 hq
  obtain ⟨r, hr, hrA⟩ := (isCompact_of_forall_ultrafilter hA).exists_forall_le' hf'.continuousOn hfA
  refine ⟨G ∪ interior {x | q x.1 x.2 = 0}, hG.union isOpen_interior, fun x hx =>
    or_iff_not_imp_left.2 fun hxG => mem_interior_iff_mem_nhds.2 (hqB x ⟨hx, hxG⟩), fun c hc0 => ?_⟩
  refine ⟨fun t u => min (q t u) (min (2 * f t u / r - 1) (2 - 2 * g t u / c)),
    isMapContinuous_iff.2 (hq''.min ((((hf'.const_mul 2).div_const r).sub continuous_const).min
      (continuous_const.sub ((hg'.const_mul 2).div_const c)))), fun x hx => ?_,
    ⟨r / 2, half_pos hr, fun t u h => ?_⟩,
    fun x hx => hx.imp_right fun h => ?_⟩
  · have h1 : q x.1 x.2 = 1 := (hqA x hx).self_of_nhds
    have h2 : 1 ≤ f x.1 x.2 / r := (one_le_div hr).2 (hrA x hx)
    beta_reduce
    rw [h1, hgA x hx, mul_div_assoc]
    exact min_eq_left (le_min (by linarith) (by norm_num))
  · obtain ⟨-, h1, h2⟩ : 0 < q t u ∧ 0 < 2 * f t u / r - 1 ∧ 0 < 2 - 2 * g t u / c := by
      simpa using h
    rw [sub_pos, lt_div_iff₀ hr] at h1
    rw [sub_pos, div_lt_iff₀ hc0] at h2
    exact ⟨by linarith, by linarith⟩
  · have h1 : x ∈ {x : ℝ × BareMap (range i) | q x.1 x.2 = 0} := interior_subset h
    exact (min_le_left _ _).trans_eq h1

end Cutoff

section Top

variable [FiniteDimensional ℝ E] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [IsManifold (𝓡 3) ∞ M]
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {K : Set X}
  {a ε₀ : ℝ}

/-- **Structures that do not depend on the point.**  A small path of perturbations is given by
labels that are locally constant near its solutions.  There it changes as little as one likes into a
path whose labels do not depend on the point of the domain, and which has the same solutions. -/
theorem exists_forall_isGivenBy (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) (hK : IsCompact K)
    (hε₀ : 0 < ε₀) (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ J₀ : ℝ → EndoField E X, (∀ t, IsSmoothFamily J₀ t) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, IsWithin (σ t) (J t) δ x (J₀ t x) (J t x)) →
      ∀ Γ : Family σ J J₀ (range i),
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) δ x (Γ.branch t u k p x) (J t x)) →
      ∀ (m : ℤ) (O : Set X) (ρ : ℝ → BareMap (range i) → ℝ) (N : ℕ) (R : Fin N → EndoField E X)
        (W : Fin N → Set X) (D : Labels σ J (range i) Γ.number (Fin N → ℝ)), n ≤ m →
      IsMapContinuous σ J (range i) ρ → Γ.IsExact 𝒜 m (Icc 0 1) O ρ R W D →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x,
        IsWithin (σ t) (J t) δ x (∑ j, D.label t u k p j • R j x) 0) →
      -- nothing need change at the solutions in `U`
      ∀ U, IsOpen[mapTopology σ J (range i)] U →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ.solutions 𝒜 m t, (t, u) ∈ U ∨ t ∈ Ioo (0 : ℝ) 1 ∧ 0 < ρ t u ∧
        ∀ p q, u.toFun p = u.toFun q → p = q ∨ u.toFun p ∈ range i) →
      ∃ G, IsOpen[mapTopology σ J (range i)] G ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ.solutions 𝒜 m t, (t, u) ∈ G) ∧
      ∀ r > 0, ∃ (Γ' : Family σ J J₀ (range i)) (h : Γ'.number = Γ.number)
        (ρ' : ℝ → BareMap (range i) → ℝ) (N' : ℕ) (R' : Fin N' → EndoField E X)
        (W' : Fin N' → Set X) (D' : Labels σ J (range i) Γ'.number (Fin N' → ℝ)),
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x,
          IsWithin (σ t) (J t) ε x (Γ'.branch t u k p x) (J t x)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ u, IsNearlyHolomorphic (σ t) (J t) u → ∀ k,
          IsMeanWithin (σ t) (J t) r u (Γ'.branch t u k) (Γ.branch t u (Fin.cast h k))) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, Γ'.solutions 𝒜 m t = Γ.solutions 𝒜 m t) ∧
        (∀ t u, ρ t u ≤ 0 → ∀ k, Γ'.branch t u k = Γ.branch t u (Fin.cast h k)) ∧
        (∃ C, IsCompact C ∧ C ⊆ O ∧ ∀ t u k p, ∀ x ∉ C,
          Γ'.branch t u k p x = Γ.branch t u (Fin.cast h k) p x) ∧
        -- the new labels
        IsMapContinuous σ J (range i) ρ' ∧ Γ'.IsGivenBy O ρ' R' W' D' ∧
        (∀ t u, 0 < ρ' t u → ∀ k p q, D'.label t u k p = D'.label t u k q) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x,
          IsWithin (σ t) (J t) ε x (∑ j, D'.label t u k p j • R' j x) 0) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ.solutions 𝒜 m t, (t, u) ∈ U ∨ 0 < ρ' t u) ∧
        -- near the solutions
        ∀ q ∈ G, ∀ k,
          (m ≤ eulerCharacteristic q.2.carrier → ∀ p, Γ'.branch q.1 q.2 k p (q.2.toFun p) =
            Γ.branch q.1 q.2 (Fin.cast h k) p (q.2.toFun p)) ∧
          ∀ J' : EndoField E X, (∀ p, ∀ x ∈ connectedComponent (q.2.toFun p),
              Γ.branch q.1 q.2 (Fin.cast h k) p x = J' x) →
            ∀ p, ∀ x ∈ connectedComponent (q.2.toFun p), Γ'.branch q.1 q.2 k p x = J' x := by
  have := hw.isEmbedding.t2Space
  have hJ' (t) := (hJ t).isAlmostComplexStructure
  obtain ⟨μ, hμ, hμ'⟩ := exists_areaMeasures hw hJ hσ hσ' hi hc
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_solutions hw hJ hσ hσ' hi hc hK hε₀ hA
  obtain ⟨ε₂, hε₂, h1'⟩ := exists_forall_of_isMeanWithin hw hJ hσ hσ' hi hc hK hε₀ hA
  obtain ⟨δ, hδ, hδ1, hδ1', hδε, hδ2⟩ : ∃ δ > 0, 20 * δ ≤ ε₁ ∧ 20 * δ ≤ ε₂ ∧ 20 * δ ≤ ε ∧
      20 * δ ≤ 1 / 100 := by
    refine ⟨min (min ε₁ ε₂) (min ε (1 / 100)) / 20, by positivity, ?_⟩
    rw [mul_div_cancel₀ _ (by norm_num)]
    simp
  refine ⟨δ, hδ, fun J₀ hJ₀ hJ₀J Γ hΓ m O ρ N R W D hm hρ hΓD hD U hU hS => ?_⟩
  -- the solutions
  obtain ⟨hcpt, hprop⟩ := h1 J₀ Γ (fun t ht u k p x =>
    isWithin_mono (hσ t) hδ.le (by linarith) (hΓ t ht u k p x)) m hm
  let S : Set (ℝ × BareMap (range i)) := {x | x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2 ∈ Γ.solutions 𝒜 m x.1}
  have hS' (g : Ultrafilter (ℝ × BareMap (range i))) (hg : S ∈ g) :
      ∃ x ∈ S, ↑g ≤ nearbyAt σ J x.1 x.2 := by
    obtain ⟨t, ht, u, hu, h⟩ := hcpt g hg
    exact ⟨(t, u), ⟨ht, hu⟩, h⟩
  have hSU := exists_le_nearbyAt_diff hS' hU
  have hgood (x) (hx : x ∈ S \ U) := (hS x.1 hx.1.1 x.2 hx.1.2).resolve_left hx.2
  -- the means of the labels
  obtain ⟨r₀, hr₀0, hr₀⟩ := hΓD.exists_isUnit
  have hB (t u k p) : ‖D.label t u k p‖ ≤ r₀⁻¹ := (hr₀ t u k p _ (by simpa using hr₀0.le)).1
  obtain ⟨A, ζ, b, e, G, hζ, hζ0, hζ1, he, hRe, hb, hbC, hG, hSG, h2⟩ := exists_forall_mean_eq hw
    hJ' hσ hi hc hμ hμ' hΓD.isWindowed hB hSU (fun x hx => (hprop x.1 hx.1.1 x.2 hx.1.2).1)
    (fun x hx => (hprop x.1 hx.1.1 x.2 hx.1.2).2.2) (fun x hx => ⟨(hgood x hx).2.2,
      hΓD.eulerCharacteristic_eq x.1 hx.1.1 x.2 hx.1.2 (hgood x hx).2.1⟩)
    fun x hx => hΓD.exists_isMapOpen x.1 hx.1.1 x.2 hx.1.2 (hgood x hx).2.1
  have hmix {t} (ht : t ∈ Icc (0 : ℝ) 1) (u k p) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (y x : X) :
      IsWithin (σ t) (J t) δ x
        (∑ j, ((1 - s) * D.label t u k p j + s * ∑ l, ζ l y * b l t u k j) • R j x) 0 :=
    isWithin_mixed (hσ t) hδ.le (hD t ht u k · x) (hbC · t u k) (hζ0 · y) (hζ1 y) hs p
  -- the distance of the labels from their means
  let v : ℝ → BareMap (range i) → Fin Γ.number → ℝ := fun t u k =>
    ∑ l, ∑ j, e l j * ∫ p, ζ l (u.toFun p) * (D.label t u k p j - b l t u k j) ^ 2 ∂μ t u
  have hv : D.IsContinuous v := fun t u k P => tendsto_finsetSum _ fun l _ =>
    tendsto_finsetSum _ fun j _ => (Labels.isContinuous_integral_mul hμ hB (hζ l).continuous (hb l)
      (G := fun x => (x.1 j - x.2 j) ^ 2) (by fun_prop) t u k P).const_mul _
  have hvsum : IsMapContinuous σ J (range i) fun t u => ∑ k, v t u k := fun t u P => by
    refine Metric.tendsto_nhds.2 fun ε' hε' => ?_
    have hε'' : 0 < ε' / (Γ.number + 1) := by positivity
    filter_upwards [hv.eventually_exists_perm t u P isOpen_univ (subset_univ _) hε''] with q ⟨π, hπ⟩
    calc dist (∑ k, v q.1 q.2.1 k) (∑ k, v t u k)
        = dist (∑ k, v q.1 q.2.1 (π k)) (∑ k, v t u k) := by
          rw [Equiv.sum_comp π (v q.1 q.2.1)]
      _ ≤ ∑ k, dist (v q.1 q.2.1 (π k)) (v t u k) := dist_sum_sum_le _ _ _
      _ ≤ ∑ _k : Fin Γ.number, ε' / (Γ.number + 1) := Finset.sum_le_sum fun k _ => (hπ k).1.le
      _ < ε' := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc,
            div_lt_iff₀ (by positivity)]
          linarith
  have hv0 (t u k) : 0 ≤ v t u k := Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (by obtain h | h := he l j <;> simp [h])
      (integral_nonneg fun p => mul_nonneg (hζ0 l _) (sq_nonneg _))
  have hvS (x) (hx : x ∈ S \ U) (k) : v x.1 x.2 k = 0 := by
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun j _ => ?_
    obtain h | h := he l j
    · rw [h, zero_mul]
    have h3 (p) : ζ l (x.2.toFun p) * (D.label x.1 x.2 k p j - b l x.1 x.2 k j) ^ 2 = 0 := by
      by_cases h4 : ζ l (x.2.toFun p) = 0
      · rw [h4, zero_mul]
      · rw [((h2 x (hSG hx)).2 k l).1 (hΓD.eulerCharacteristic_eq x.1 hx.1.1 x.2 hx.1.2
          (hgood x hx).2.1) j (h ▸ one_ne_zero) p h4, sub_self, zero_pow two_ne_zero, mul_zero]
    simp only [h3, integral_zero, mul_zero]
  have hf : IsMapContinuous σ J (range i) fun t u => min (ρ t u) (min t (1 - t)) :=
    fun t u P => (hρ t u P).min (tendsto_fst.min (tendsto_const_nhds.sub tendsto_fst))
  obtain ⟨G', hG', hSG', h3⟩ := exists_isMapContinuous_cutoff hw hJ hσ hσ' hi hc hS' hSU
    (fun x hx => (hprop x.1 hx.1 x.2 hx.2).1) (fun x hx => (hprop x.1 hx.1 x.2 hx.2).2.2)
    sdiff_subset hG hSG hf (fun x hx => by
      have h4 := hgood x hx
      exact lt_min h4.2.1 (lt_min h4.1.1 (sub_pos.2 h4.1.2))) hvsum
    fun x hx => Finset.sum_eq_zero fun k _ => hvS x hx k
  -- solutions for structures that are near in the mean
  obtain ⟨η, hη, hηG⟩ := h1' Γ (fun t ht u k p x => isWithin_mono (hσ t) hδ.le (by linarith)
    (hΓ t ht u k p x)) (fun t u => m ≤ eulerCharacteristic u.carrier → (t, u) ∈ G')
    fun t ht u hu P => by
      by_cases hmu : m ≤ eulerCharacteristic u.carrier
      · exact (hG' (t, u) (hSG' ⟨ht, hu.1, hmu, hu.2.2⟩) P).mono fun _ h _ _ => h
      · exact .of_forall fun q h h' => absurd (h'.trans h) hmu
  refine ⟨G', hG', fun t ht u hu => hSG' ⟨ht, hu⟩, fun r' hr' => ?_⟩
  obtain ⟨r, hr, hrr, hrη⟩ : ∃ r > 0, r ≤ r' ∧ r ≤ η := ⟨min r' η, by positivity, by simp⟩
  obtain ⟨C, hC, hRC⟩ := hΓD.isWindowed.isTemplate.exists_forall_isWithin_mul_norm hJ hσ hσ'
  obtain ⟨c, hc0, hcr⟩ : ∃ c > 0, (10 * C) ^ 2 * (A * N) * c ≤ r ^ 2 := by
    refine ⟨r ^ 2 / ((10 * C) ^ 2 * (A * N) + 1), by positivity, ?_⟩
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith [sq_nonneg r]
  obtain ⟨s, hs, hsS, ⟨r₁, hr₁, hsr⟩, hsG⟩ := h3 c hc0
  have hs0 {t u} (h : s t u ≤ 0) : max 0 (min 1 (2 * s t u)) = 0 :=
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hs01 (t u) : max 0 (min 1 (2 * s t u)) ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hpos {t u} (h : 0 < s t u) : r₁ < ρ t u ∧ t ∈ Icc (0 : ℝ) 1 := by
    have h3 := (hsr t u h).1
    obtain ⟨h5, h6⟩ := lt_min_iff.1 (h3.trans_le (min_le_right _ _))
    have h4 := h3.trans_le (min_le_left _ _)
    exact ⟨h4, (hr₁.trans h5).le, by linarith⟩
  obtain ⟨Γ', h, N', R', W', D', hΓ', h4, h5, h7, h6⟩ := hΓD.toIsGivenBy.exists_mixed hJ hσ hσ' hJ₀
    hρ (fun t ht u k p x => isWithin_mono (hσ t) hδ.le (by linarith) (hD t ht u k p x)) hζ hζ0 hζ1
    hb hbC
    (s := fun t u => max 0 (min 1 (2 * s t u)))
    (fun t u P => tendsto_const_nhds.max (tendsto_const_nhds.min ((hs t u P).const_mul 2))) hs01 hr₁
    (fun t u h => hs0 (not_lt.1 fun h' => (hpos h').1.not_ge h))
    fun t ht u => hs0 (not_lt.1 fun h' => ht (hpos h').2)
  have hnear (t) (ht : t ∈ Icc (0 : ℝ) 1) (u k p x) :
      IsWithin (σ t) (J t) (20 * δ) x (Γ'.branch t u k p x) (J t x) := by
    by_cases h8 : s t u ≤ 0
    · rw [h4 t u (hs0 h8)]
      exact isWithin_mono (hσ t) hδ.le (by linarith) (hΓ t ht u _ p x)
    · rw [h6 t u (hr₁.trans (hpos (not_le.1 h8)).1)]
      have h9 := hmix ht u (Fin.cast h k) p (hs01 t u) x x
      exact (isWithin_conjugateStructure_conjugateStructure (hJ' t) (hσ t)
        ((hJ₀ t).isAlmostComplexStructure.comp_self x) hδ.le (by linarith) (hJ₀J t ht x) h9 h9
          (isWithin_self (hσ t) 0 x _)).1
  have hmean (t) (ht : t ∈ Icc (0 : ℝ) 1) (u) (hu : IsNearlyHolomorphic (σ t) (J t) u) (k) :
      IsMeanWithin (σ t) (J t) r u (Γ'.branch t u k) (Γ.branch t u (Fin.cast h k)) := by
    by_cases h8 : s t u ≤ 0
    · rw [h4 t u (hs0 h8)]
      exact .of_isWithin fun p => isWithin_self (hσ t) r _ _
    intro μ₁ hμ₁
    have := hμ.1 t u
    obtain ⟨g, hg, hgr, hgw⟩ := exists_isWithin_mixed (hJ' t) (hσ t)
      (hJ₀ t).isAlmostComplexStructure hδ.le (by linarith) (hJ₀J t ht) hC (hRC t ht)
      (fun l => (hζ l).continuous) hζ0 hζ1 he hRe (D.contMDiff t u (Fin.cast h k)).continuous
      (hD t ht u _) (b := fun l => b l t u (Fin.cast h k)) (hs01 t u)
      (fun p x => hmix ht u _ p (hs01 t u) x x) (μ := μ t u)
    refine ⟨g, hg, ?_, fun p => ?_⟩
    · have h9 : 0 ≤ area u (σ t) := hμ₁.real_univ ▸ measureReal_nonneg
      have h10 := (Finset.single_le_sum (f := v t u) (fun k _ => hv0 t u k)
        (Finset.mem_univ (Fin.cast h k))).trans (hsr t u (not_le.1 h8)).2.le
      calc ∫ p, g p ^ 2 ∂μ₁ = ∫ p, g p ^ 2 ∂μ t u := (hμ₁.2 _ (hg.pow 2)).trans ((hμ' t u hu.1
            (hu.areaDensity_nonneg (hJ' t) (hσ t))).2 _ (hg.pow 2)).symm
        _ ≤ (10 * C) ^ 2 * (A * N) * v t u (Fin.cast h k) := hgr
        _ ≤ (10 * C) ^ 2 * (A * N) * c := mul_le_mul_of_nonneg_left h10 (by positivity)
        _ ≤ r ^ 2 := hcr
        _ ≤ r ^ 2 * (1 + area u (σ t)) := by nlinarith [sq_nonneg r]
    · have h9 := hr₁.trans (hpos (not_le.1 h8)).1
      rw [h6 t u h9, hΓD.branch_eq t u h9]
      exact hgw p
  have hval (q) (hq : q ∈ G') (k) :
      (m ≤ eulerCharacteristic q.2.carrier → ∀ p, Γ'.branch q.1 q.2 k p (q.2.toFun p) =
        Γ.branch q.1 q.2 (Fin.cast h k) p (q.2.toFun p)) ∧
      ∀ J' : EndoField E X, (∀ p, ∀ x ∈ connectedComponent (q.2.toFun p),
          Γ.branch q.1 q.2 (Fin.cast h k) p x = J' x) →
        ∀ p, ∀ x ∈ connectedComponent (q.2.toFun p), Γ'.branch q.1 q.2 k p x = J' x := by
    by_cases h8 : s q.1 q.2 ≤ 0
    · rw [h4 q.1 q.2 (hs0 h8)]
      exact ⟨fun _ _ => rfl, fun _ h => h⟩
    obtain ⟨hρq, hqt⟩ := hpos (not_le.1 h8)
    obtain ⟨h9, h10⟩ := h2 q ((hsG q hq).resolve_right h8)
    have h11 (p x) := h6 q.1 q.2 (hr₁.trans hρq) k p x
    have h12 (p) := hΓD.branch_eq q.1 q.2 (hr₁.trans hρq) (Fin.cast h k) p
    refine ⟨fun hmq p => ?_, fun J' hJ'' p x hx => ?_⟩
    · rw [h11, h12]
      refine congrArg (conjugateStructure (E := E) (structureAt (J₀ q.1) (q.2.toFun p)))
        (Finset.sum_congr rfl fun j _ => ?_)
      by_cases hR : R j (q.2.toFun p) = 0
      · rw [show structureAt (R j) (q.2.toFun p) = 0 from hR, smul_zero, smul_zero]
      obtain ⟨h13, h14⟩ := hRe j _ hR
      have h15 : ∑ l, ζ l (q.2.toFun p) * b l q.1 q.2 (Fin.cast h k) j =
          D.label q.1 q.2 (Fin.cast h k) p j := by
        rw [← one_mul (D.label q.1 q.2 _ p j), ← h13, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases h16 : ζ l (q.2.toFun p) = 0
        · rw [h16, zero_mul, zero_mul]
        · rw [(h10 _ l).1 (h9.antisymm hmq) j (h14 l h16 ▸ one_ne_zero) p h16]
      rw [h15]
      congr 1
      ring
    · have h13 (p) : IsUnit (1 + ∑ j, D.label q.1 q.2 (Fin.cast h k) p j • structureAt (R j) x) :=
        isUnit_one_add_of_isWithin (hσ q.1) hδ.le (by linarith) (hD q.1 hqt q.2 _ p x)
      have h14 (p) (hp : x ∈ connectedComponent (q.2.toFun p)) :=
        (congrFun (h12 p) x).symm.trans (hJ'' p x hp)
      exact (h11 p x).trans (conjugateStructure_mixed_eq (R := fun j => structureAt (R j) x) (h13 p)
        (isUnit_one_add_of_isWithin (hσ q.1) hδ.le (by linarith) (hmix hqt q.2 _ p (hs01 _ _) x x))
        (h14 p hx) fun j hj => ⟨(hRe j x hj).1, fun l hl => (h10 _ l).2 x j hj hl ⟨p, hx⟩ _ _
          fun p' hp' => (conjugateStructure_sum_eq_iff (h13 p')).1 (h14 p' hp')⟩)
  choose C₁ hC₁ hCO hRC₁ using hΓD.isWindowed.exists_support
  refine ⟨Γ', h, fun t u => s t u - 1 / 2, N', R', W', D', fun t ht u k p x =>
    isWithin_mono (hσ t) (by positivity) hδε (hnear t ht u k p x),
    fun t ht u hu k => (hmean t ht u hu k).mono hr.le hrr, fun t ht => ext fun u => ⟨?_, ?_⟩,
    fun t u h8 => h4 t u (hs0 (not_lt.1 fun h' => ?_)), ⟨⋃ j, C₁ j, isCompact_iUnion hC₁,
      iUnion_subset fun j => (hCO j).trans inter_subset_right, fun t u k p x hx => ?_⟩,
    fun t u P => (hs t u P).sub tendsto_const_nhds, ⟨hΓ'.isWindowed, hΓ'.exists_isUnit,
      fun t u h8 => hΓ'.branch_eq t u ?_⟩, fun t u h8 => h5 t u ?_, fun t ht u k p x => ?_,
    fun t ht u hu => or_iff_not_imp_left.2 fun h8 => ?_, hval⟩
  · rintro ⟨⟨k, hk⟩, hmu, hu⟩
    have h8 := (h1 J₀ Γ' (fun t ht u k p x => isWithin_mono (hσ t) (by positivity) hδ1
      (hnear t ht u k p x)) m hm).2 t ht u ⟨⟨k, hk⟩, hmu, hu⟩
    have h9 := hηG t u _ (Fin.cast h k) ⟨ht, Γ'.comp_self t u k, fun p => isWithin_mono (hσ t)
      (by positivity) hδ1' (hnear t ht u k p _), hk, hm.trans hmu, hu⟩
      ((hmean t ht u h8.1 k).mono hr.le hrη) hmu
    exact ⟨⟨Fin.cast h k, (isHolomorphic_congr ((hval _ h9 k).1 hmu)).1 hk⟩, hmu, hu⟩
  · rintro ⟨⟨k, hk⟩, hmu, hu⟩
    exact ⟨⟨Fin.cast h.symm k, (isHolomorphic_congr ((hval (t, u) (hSG' ⟨ht, ⟨k, hk⟩, hmu, hu⟩)
      (Fin.cast h.symm k)).1 hmu)).2 hk⟩, hmu, hu⟩
  · exact (hr₁.trans (hpos h').1).not_ge h8
  · by_cases h8 : s t u ≤ 0
    · rw [h4 t u (hs0 h8)]
    · have h9 := hr₁.trans (hpos (not_le.1 h8)).1
      rw [h6 t u h9, hΓD.branch_eq t u h9]
      refine congrArg (conjugateStructure (E := E) (structureAt (J₀ t) x))
        (Finset.sum_congr rfl fun j _ => ?_)
      rw [show structureAt (R j) x = 0 from hRC₁ j x fun h => hx (mem_iUnion.2 ⟨j, h⟩), smul_zero,
        smul_zero]
  · exact hr₁.trans (hpos (by linarith)).1
  · rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · exact (congrArg (IsWithin (σ t) (J t) ε x · 0) (h7 t u k p x)).mpr (isWithin_mono (hσ t) hδ.le
      (by linarith) (hmix ht u (Fin.cast h k) p (hs01 t u) x x))
  · have h9 := hsS (t, u) ⟨⟨ht, hu⟩, h8⟩
    norm_num [h9]

end Top

end BareCurves
