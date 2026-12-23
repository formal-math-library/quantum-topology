/-
Lemmas only: partitions of unity for the solutions of a family of equations.
-/
import Canon.Lemmas.BareCurves.Exact.Simple
import Canon.Lemmas.BareCurves.Exact.SolutionLimits
import Canon.Lemmas.BareCurves.Freezing.Shell

/-!
# Partitions of unity for solutions

The solutions where a continuous function of maps is large are compact.  For open sets around them,
there are finitely many continuous functions of maps which have the sum one near the solutions, and
each of which is zero near the solutions outside of one of the sets.

## Main results

* `BareCurves.IsTamedFamily.exists_isMapContinuous_zero_one`: Urysohn's lemma for compact sets of
  maps.
* `BareCurves.IsTamedFamily.exists_partition`: partitions of unity for compact sets of curves.
* `BareCurves.Family.exists_le_of_solutions_mem`: the solutions are compact.
* `BareCurves.Family.exists_partition`: the partition of unity for the solutions.
-/

open AlgebraicTopology Filter Function Manifold Metric Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}

/-- **Urysohn's lemma for compact sets of curves** `A` and `B`, with one parameter at most. -/
theorem IsTamedFamily.exists_isMapContinuous_zero_one (h : IsTamedFamily w σ J J₀ i)
    {A B : Set (T × BareMap (range i))}
    (hA : ∀ g : Ultrafilter (T × BareMap (range i)), A ∈ g → ∃ x ∈ A, ∃ P,
      ↑g ≤ (𝓝 x.1 ×ˢ nearly (σ x.1) (J x.1) x.2 P).map fun q => (q.1, q.2.1))
    (hB : ∀ g : Ultrafilter (T × BareMap (range i)), B ∈ g → ∃ x ∈ B, ∃ P,
      ↑g ≤ (𝓝 x.1 ×ˢ nearly (σ x.1) (J x.1) x.2 P).map fun q => (q.1, q.2.1))
    (h₁ : ∀ x ∈ A ∪ B, IsNearlyHolomorphic (σ x.1) (J x.1) x.2)
    (h₂ : ∀ x ∈ A ∪ B, ∀ p ∈ (𝓡∂ 2).interior x.2.carrier,
      ∀ᶠ q in 𝓝[≠] p, Injective (curveDeriv (E := E) x.2.toFun q))
    (hAB : ∀ t u v, (t, u) ∈ A → (t, v) ∈ B → ¬u.IsIsomorphic v) :
    ∃ q : T → BareMap (range i) → ℝ, IsMapContinuous σ J (range i) q ∧
      (∀ t u, q t u ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ A, ∀ᶠ y in @nhds _ (mapTopology σ J (range i)) x, q y.1 y.2 = 1) ∧
        ∀ x ∈ B, ∀ᶠ y in @nhds _ (mapTopology σ J (range i)) x, q y.1 y.2 = 0 := by
  obtain ⟨τ, hτ⟩ := (finrank_le_iff_exists_linearMap (R := ℝ) (M := T) (M' := ℝ)).1
    (by simpa using h.finrank_le_one)
  obtain ⟨π, hπ⟩ := τ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hτ)
  have hπτ (t) : π (τ t) = t := LinearMap.congr_fun hπ t
  have hc : Continuous π := π.continuous_of_finiteDimensional
  have hτ' (t) (u : BareMap (range i)) (P) : Tendsto (Prod.map τ id) (𝓝 t ×ˢ nearly (σ t) (J t) u P)
      (𝓝 (τ t) ×ˢ nearly (σ (π (τ t))) (J (π (τ t))) u P) := by
    rw [hπτ]
    exact (τ.continuous_of_finiteDimensional.tendsto _).prodMap tendsto_id
  let φ : T × BareMap (range i) → ℝ × BareMap (range i) := Prod.map τ id
  have hφ {C : Set (T × BareMap (range i))}
      (hC : ∀ g : Ultrafilter (T × BareMap (range i)), C ∈ g → ∃ x ∈ C, ∃ P,
        ↑g ≤ (𝓝 x.1 ×ˢ nearly (σ x.1) (J x.1) x.2 P).map fun q => (q.1, q.2.1))
      (g : Ultrafilter (ℝ × BareMap (range i))) (hg : φ '' C ∈ g) :
      ∃ x ∈ φ '' C, ↑g ≤ nearbyAt (fun s => σ (π s)) (fun s => J (π s)) x.1 x.2 := by
    obtain ⟨x, hx, P, hP⟩ := hC _ (Ultrafilter.ofComapInfPrincipal_mem hg)
    refine ⟨φ x, mem_image_of_mem φ hx, le_iSup_of_le P ?_⟩
    rw [← Ultrafilter.ofComapInfPrincipal_eq_of_map hg]
    exact (map_mono hP).trans (by rw [map_map]; exact tendsto_map.comp (hτ' x.1 x.2 P))
  have hφ' {x} (hx : x ∈ φ '' A ∪ φ '' B) : ∃ y ∈ A ∪ B, φ y = x := by rwa [← image_union] at hx
  obtain ⟨q, hq, hq', hqA, hqB⟩ := BareCurves.exists_isMapContinuous_zero_one
    (σ := fun s => σ (π s)) (J := fun s => J (π s)) h.isSmoothEmbedding
    (fun s => IsSmoothFamily.comp (h.isSmoothFamily (π s)) univ_mem
      π.toContinuousLinearMap.contDiff.contDiffOn) (fun s => h.isTamed _)
    (fun s K hK ε hε => (hc.tendsto s).eventually (h.isContinuousFamily _ K hK ε hε))
    (fun s => h.isLagrangianEmbedding _) h.isClosed_range (hφ hA) (hφ hB)
    (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := hφ' hx
      change IsNearlyHolomorphic (σ (π (τ y.1))) (J (π (τ y.1))) y.2
      rw [hπτ]
      exact h₁ y hy)
    (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := hφ' hx
      exact h₂ y hy) fun s u v hu hv => by
        obtain ⟨⟨t, u'⟩, hu, hu'⟩ := hu
        obtain ⟨⟨t', v'⟩, hv, hv'⟩ := hv
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hu'
        obtain ⟨ht, rfl⟩ := Prod.ext_iff.1 hv'
        obtain rfl := hτ ht
        exact hAB _ _ _ hu hv
  let := mapTopology σ J (range i)
  let := mapTopology (fun s => σ (π s)) (fun s => J (π s)) (range i)
  have hF : Continuous φ := ⟨fun U hU x hx P => (hτ' x.1 x.2 P).eventually (hU _ hx P)⟩
  exact ⟨fun t => q (τ t), fun t u P => (hq (τ t) u P).comp (hτ' t u P), fun t => hq' _,
    fun x hx => (hF.tendsto x).eventually (hqA _ (mem_image_of_mem φ hx)),
    fun x hx => (hF.tendsto x).eventually (hqB _ (mem_image_of_mem φ hx))⟩

/-- **A partition of unity** for a compact set `S` of curves of one Euler characteristic, and for
open sets `G x` around them. -/
theorem IsTamedFamily.exists_partition (h : IsTamedFamily w σ J J₀ i)
    {S : Set (T × BareMap (range i))}
    (hS : ∀ g : Ultrafilter (T × BareMap (range i)), S ∈ g → ∃ x ∈ S, ∃ P,
      ↑g ≤ (𝓝 x.1 ×ˢ nearly (σ x.1) (J x.1) x.2 P).map fun q => (q.1, q.2.1))
    (h₁ : ∀ x ∈ S, IsNearlyHolomorphic (σ x.1) (J x.1) x.2)
    (h₂ : ∀ x ∈ S, ∀ p ∈ (𝓡∂ 2).interior x.2.carrier,
      ∀ᶠ q in 𝓝[≠] p, Injective (curveDeriv (E := E) x.2.toFun q)) {m : ℤ}
    (hχ : ∀ x ∈ S, eulerCharacteristic x.2.carrier = m)
    {G : T × BareMap (range i) → Set (T × BareMap (range i))}
    (hG : ∀ x ∈ S, IsMapOpen σ J (G x) ∧ x ∈ G x) :
    ∃ (r : ℕ) (v : Fin r → T × BareMap (range i)) (f : T → BareMap (range i) → Fin r → ℝ),
      (∀ b, v b ∈ S) ∧ IsMapContinuous σ J (range i) f ∧ (∀ t u b, 0 ≤ f t u b) ∧
      (∀ t u, ∑ b, f t u b ≤ 1) ∧ ∀ x ∈ S,
        (∀ᶠ q in nearLevel σ J x.1 x.2, ∑ b, f q.1 q.2 b = 1) ∧
          ∀ b, x ∈ G (v b) ∨ ∀ᶠ q in nearLevel σ J x.1 x.2, f q.1 q.2 b = 0 := by
  have hG' {x y} (hx : x ∈ S) (hy : y ∈ S) (hxy : y ∈ G x) (P) : {z | z ∈ S → z ∈ G x} ∈
      (𝓝 y.1 ×ˢ nearly (σ y.1) (J y.1) y.2 P).map fun q => (q.1, q.2.1) :=
    mem_map.2 (((hG x hx).1 y hxy P).mono fun q hq hS => hq ((hχ y hy).trans (hχ _ hS).symm).le)
  -- a function for each curve
  have key (x : S) : ∃ q : T → BareMap (range i) → ℝ, IsMapContinuous σ J (range i) q ∧
      (∀ t u, q t u ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ y in @nhds _ (mapTopology σ J (range i)) x.1, q y.1 y.2 = 1) ∧
        ∀ y ∈ S, y ∉ G x.1 →
          ∀ᶠ y in @nhds _ (mapTopology σ J (range i)) y, q y.1 y.2 = 0 := by
    obtain ⟨⟨t, u⟩, hx⟩ := x
    have hpure {v : BareMap (range i)} (hv : (t, v) ∈ S) (huv : u.IsIsomorphic v) :
        pure (t, v) ≤ (𝓝 t ×ˢ nearly (σ t) (J t) u ∅).map fun q => (q.1, q.2.1) := by
      obtain ⟨e, he, h'⟩ := huv
      have h1 : pure (t, (⟨v, e⟩ : Σ v : BareMap (range i), u.carrier → v.carrier)) ≤
          𝓝 t ×ˢ nearly (σ t) (J t) u ∅ := by
        rw [← prod_pure_pure]
        exact prod_mono (pure_le_nhds t) (le_inf (BareMap.pure_le_exactApproach he h' ∅)
          (le_principal_iff.2 (mem_pure.2 (h₁ _ hv))))
      exact map_mono h1
    obtain ⟨q, hq, hq01, hq1, hq0⟩ := h.exists_isMapContinuous_zero_one (A := {(t, u)})
      (B := {y ∈ S | y ∉ G (t, u)})
      (fun g hg => by
        obtain ⟨x, rfl, rfl⟩ := g.eq_pure_of_finite_mem (finite_singleton _) hg
        exact ⟨(t, u), rfl, ∅, hpure hx
          ⟨.refl _ _ _, BorderedRiemannSurface.isBiholomorphism_refl, rfl⟩⟩)
      (fun g hg => by
        obtain ⟨y, hy, P, hP⟩ := hS g (mem_of_superset hg fun y hy => hy.1)
        refine ⟨y, ⟨hy, fun hyG => ?_⟩, P, hP⟩
        obtain ⟨z, hz, hz'⟩ := g.nonempty_of_mem (inter_mem (hP (hG' hx hy hyG P)) hg)
        exact hz'.2 (hz hz'.1))
      (by
        rintro y (rfl | hy)
        exacts [h₁ _ hx, h₁ _ hy.1])
      (by
        rintro y (rfl | hy)
        exacts [h₂ _ hx, h₂ _ hy.1])
      fun s u' v hs hv huv => by
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (mem_singleton_iff.1 hs)
        exact hv.2 (hpure hv.1 huv (hG' hx hx (hG _ hx).2 ∅) hv.1)
    exact ⟨q, hq, hq01, hq1 _ rfl, fun y hy hyG => hq0 y ⟨hy, hyG⟩⟩
  choose q hq hq01 hq1 hq0 using key
  -- finitely many of them
  let := mapTopology σ J (range i)
  have hS' : IsCompact S := isCompact_iff_ultrafilter_le_nhds.2 fun g hg => by
    obtain ⟨x, hx, P, hP⟩ := hS g (le_principal_iff.1 hg)
    exact ⟨x, hx, le_nhds_iff.2 fun U hU hU' => hP (hU' x hU P)⟩
  obtain ⟨F, hF⟩ := hS'.elim_nhds_subcover'
    (fun x hx => {y | ∀ᶠ z : T × BareMap (range i) in 𝓝 y, q ⟨x, hx⟩ z.1 z.2 = 1})
    fun x hx => eventually_eventually_nhds.2 (hq1 ⟨x, hx⟩)
  have hle (t u) : nearLevel σ J t u ≤ 𝓝 (t, u) :=
    _root_.nhds_mono (t₁ := levelTopology σ J (range i)) (t₂ := mapTopology σ J (range i))
      fun U hU y hy P => (hU y hy P).mono fun _ h _ => h
  let e := F.equivFin
  have h0 (t u b) : 0 ≤ q (e.symm b) t u := (hq01 _ t u).1
  have hsum (t u) : ∑ b, q (e.symm b) t u / max 1 (∑ b, q (e.symm b) t u) =
      (∑ b, q (e.symm b) t u) / max 1 (∑ b, q (e.symm b) t u) := (Finset.sum_div ..).symm
  refine ⟨F.card, fun b => (e.symm b).1.1,
    fun t u b => q (e.symm b) t u / max 1 (∑ b, q (e.symm b) t u), fun b => (e.symm b).1.2,
    fun t u P => tendsto_pi_nhds.2 fun b => (hq _ t u P).div
      (tendsto_const_nhds.max (tendsto_finsetSum _ fun b' _ => hq _ t u P)) (by positivity),
    fun t u b => div_nonneg (h0 t u b) (by positivity), fun t u => ?_, fun x hx => ⟨?_,
    fun b => or_iff_not_imp_left.2 fun hb => ?_⟩⟩
  · rw [hsum]
    exact div_le_one_of_le₀ (le_max_right _ _) (by positivity)
  · obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hF hx)
    filter_upwards [hle x.1 x.2 hxz] with y hy
    have h1 := Finset.single_le_sum (fun b _ => h0 y.1 y.2 b) (Finset.mem_univ (e ⟨z, hz⟩))
    rw [e.symm_apply_apply, hy] at h1
    rw [hsum, max_eq_right h1, div_self (by positivity)]
  · filter_upwards [hle x.1 x.2 (hq0 _ x hx hb)] with y hy
    rw [hy, zero_div]

section Solutions

variable {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {m : ℤ}
  {A : Set T} {ε₁ : ℝ} (h : IsTamedFamily w σ J J₀ i) (hlim : HasCurveLimits σ J 𝒜 m A ε₁)
  {Λ : Family σ J J₀ (range i)} {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε < ε₁)
  (hΛ : ∀ t ∈ A, ∀ u k p x, IsWithin (σ t) (J t) ε x (Λ.branch t u k p x) (J t x))
  {ρ : T → BareMap (range i) → ℝ} (hρ : IsMapContinuous σ J (range i) ρ)

include h hε₀ hε hΛ

omit [FiniteDimensional ℝ T] [FiniteDimensional ℝ V] in
/-- Solutions are curves for structures near `J`. -/
theorem Family.isCurveWithin_of_mem_solutions {t : T} (ht : t ∈ A) {u : BareMap (range i)}
    (hu : u ∈ Λ.solutions 𝒜 m t) {k : Fin Λ.number} (hk : u.IsHolomorphic (Λ.branch t u k)) :
    IsCurveWithin σ J 𝒜 m A ε₁ t u (Λ.branch t u k) where
  mem := ht
  comp_self := Λ.comp_self t u k
  isWithin p := isWithin_mono (h.isTamed t) hε₀ hε.le (hΛ t ht u k p _)
  isHolomorphic := hk
  le_eulerCharacteristic := hu.2.1
  exists_hasClass := hu.2.2

include hlim hρ

omit [FiniteDimensional ℝ T] [FiniteDimensional ℝ V] in
/-- **The solutions are compact**, where `ρ` is at least `c`. -/
theorem Family.exists_le_of_solutions_mem {c : ℝ} {g : Ultrafilter (T × BareMap (range i))}
    (hg : {q | q.1 ∈ A ∧ q.2 ∈ Λ.solutions 𝒜 m q.1 ∧ c ≤ ρ q.1 q.2} ∈ g) :
    ∃ t ∈ A, ∃ u ∈ Λ.solutions 𝒜 m t, c ≤ ρ t u ∧ ∃ P,
      ↑g ≤ (𝓝 t ×ˢ nearly (σ t) (J t) u P).map fun q => (q.1, q.2.1) := by
  have : Nonempty (Fin Λ.number) := ⟨⟨0, Λ.number_pos⟩⟩
  choose! k hk using fun (q : T × BareMap (range i)) (hq : q.2 ∈ Λ.solutions 𝒜 m q.1) => hq.1
  obtain ⟨t, ht, u, hu, P, l, rfl, hl⟩ := hlim.exists_mem_solutions h Λ g Prod.fst Prod.snd
    (fun q => Λ.branch q.1 q.2 (k q)) k
    (mem_of_superset hg fun q hq =>
      Λ.isCurveWithin_of_mem_solutions h hε₀ hε hΛ hq.1 hq.2.1 (hk q hq.2.1))
    fun δ _ => .of_forall fun q p x => isWithin_self (h.isTamed _) δ x _
  refine ⟨t, ht, u, hu, ge_of_tendsto ((hρ t u P).comp hl) ?_, P, ?_⟩
  · exact mem_of_superset hg fun q hq => hq.2.2
  · exact (map_mono (m := fun q : T × Σ v : BareMap (range i), u.carrier → v.carrier =>
      (q.1, q.2.1)) hl).trans' (by rw [map_map]; rfl)

/-- **A partition of unity** for the solutions where `ρ` is at least `c`, and for open sets `G x`
around them. -/
theorem Family.exists_partition {c : ℝ}
    (hχ : ∀ t ∈ A, ∀ u ∈ Λ.solutions 𝒜 m t, c ≤ ρ t u → eulerCharacteristic u.carrier = m)
    {G : T × BareMap (range i) → Set (T × BareMap (range i))}
    (hG : ∀ t ∈ A, ∀ u ∈ Λ.solutions 𝒜 m t, c ≤ ρ t u →
      IsMapOpen σ J (G (t, u)) ∧ (t, u) ∈ G (t, u)) :
    ∃ (r : ℕ) (v : Fin r → T × BareMap (range i)) (f : T → BareMap (range i) → Fin r → ℝ),
      (∀ b, (v b).1 ∈ A ∧ (v b).2 ∈ Λ.solutions 𝒜 m (v b).1 ∧ c ≤ ρ (v b).1 (v b).2) ∧
      IsMapContinuous σ J (range i) f ∧ (∀ t u b, 0 ≤ f t u b) ∧ (∀ t u, ∑ b, f t u b ≤ 1) ∧
      ∀ t ∈ A, ∀ u ∈ Λ.solutions 𝒜 m t, c ≤ ρ t u →
        (∀ᶠ q in nearLevel σ J t u, ∑ b, f q.1 q.2 b = 1) ∧
          ∀ b, (t, u) ∈ G (v b) ∨ ∀ᶠ q in nearLevel σ J t u, f q.1 q.2 b = 0 := by
  obtain ⟨r, v, f, hv, hf, hf0, hf1, hf2⟩ := h.exists_partition
    (S := {q | q.1 ∈ A ∧ q.2 ∈ Λ.solutions 𝒜 m q.1 ∧ c ≤ ρ q.1 q.2}) (fun g hg => by
      obtain ⟨t, ht, u, hu, hρu, hg⟩ := Λ.exists_le_of_solutions_mem h hlim hε₀ hε hΛ hρ hg
      exact ⟨(t, u), ⟨ht, hu, hρu⟩, hg⟩)
    (fun x hx => by
      obtain ⟨k, hk⟩ := hx.2.1.1
      exact hlim.isNearlyHolomorphic _ _ _
        (Λ.isCurveWithin_of_mem_solutions h hε₀ hε hΛ hx.1 hx.2.1 hk))
    (fun x hx p hp => by
      obtain ⟨k, hk⟩ := hx.2.1.1
      exact eventually_injective_curveDeriv_of_isHolomorphic
        (fun p a => DFunLike.congr_fun (Λ.comp_self _ _ k p _) a)
        ((Λ.contMDiff _ _ k).comp (contMDiff_id.prodMk hk.1)) hk hp)
    (fun x hx => hχ _ hx.1 _ hx.2.1 hx.2.2) fun x hx => hG _ hx.1 _ hx.2.1 hx.2.2
  exact ⟨r, v, f, hv, hf, hf0, hf1, fun t ht u hu hρu => hf2 (t, u) ⟨ht, hu, hρu⟩⟩

end Solutions

end BareCurves
