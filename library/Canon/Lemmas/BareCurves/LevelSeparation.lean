/-
Functions that separate the solutions of different Euler characteristics.
-/
import Canon.Lemmas.BareCurves.CriticalPoints
import Canon.Lemmas.BareCurves.CurveExtension
import Canon.Lemmas.BareCurves.Value.SplitValue

/-!
# Separation of solutions by their Euler characteristics

Curves near a given one have at most its Euler characteristic.  If the solutions of a perturbation
with larger Euler characteristics are regular, no other solutions are near them.  So a continuous
function of the map separates them from the other solutions.

## Main results

* `BareCurves.eventually_eulerCharacteristic_le`: the Euler characteristic of nearby maps.
* `BareCurves.exists_forall_separated`: the function.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {K : Set X} {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hJ : IsAlmostComplexStructure J)
  (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
  (hK : IsCompact K)

include hw hJ hσ hi hc hK

/-- **Nearly holomorphic maps near `u`** have at most its Euler characteristic. -/
theorem eventually_eulerCharacteristic_le (u : BareMap (range i)) : ∀ᶠ v in nearby σ J u,
    (∀ p, v.toFun p ∈ K) → eulerCharacteristic v.carrier ≤ eulerCharacteristic u.carrier := by
  obtain ⟨r, hr, h⟩ := exists_forall_forall_le_norm_sub hw hc hK
  refine mem_iSup.2 fun P => mem_map.2 ?_
  obtain ⟨W, hW, hPW, U, hU, hu, hle⟩ := exists_eulerCharacteristic_le_of_isCloseOff
    hw.isEmbedding.continuous hr u P
  filter_upwards [(eventually_isCloseOff tendsto_id hW hPW hU hu).filter_mono inf_le_left,
    mem_inf_of_right (mem_principal_self _)] with q hq hq' hqK
  exact hle q.1 q.2 hq fun p => h σ J hJ hσ hi q.1 ∅ (Sheets.neBot_nearly (σ := fun _ => σ)
    (J := fun _ => J) (t := 0) hq') p (hqK p)

variable [T2Space X] [SecondCountableTopology X] {o : Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {a ε₀ : ℝ}

/-- **Separation.**  If the solutions with Euler characteristic greater than `m` are regular, a
continuous function of the map is zero near them and one near the other solutions. -/
theorem exists_forall_separated (hε₀ : 0 < ε₀) (hA : IsConfined σ J 𝒜 n K a ε₀) :
    ∃ ε > 0, ∀ m : ℤ, n ≤ m → ∀ Λ : StaticFamily σ J (range i), Λ.IsSmall ε →
      IsRegularFor closes 𝒜 (m + 1) Λ →
        ∃ R : BareMap (range i) → ℝ, (∀ u, R u ∈ Icc (0 : ℝ) 1) ∧
          (∀ u P, Tendsto (fun q => R q.1) (nearly σ J u P) (𝓝 (R u))) ∧
          (∀ u ∈ Λ.solutions 𝒜 (m + 1) (), ∀ᶠ v in nearby σ J u, R v = 0) ∧
          ∀ u ∈ Λ.solutions 𝒜 n (), eulerCharacteristic u.carrier ≤ m →
            ∀ᶠ v in nearby σ J u, R v = 1 := by
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_forall_exists_le_nearby hw hJ hσ hi hc hK hε₀ hA
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_eventually_isIsomorphic (closes := closes) hJ hσ hi hc hK
    hε₀ hA
  obtain ⟨ε₃, hε₃, h₃⟩ := exists_isNearlyHolomorphic_of_isWithin hJ hσ (range i) hK
  obtain ⟨ε, hε, hε0, hε1, hε2, hε3⟩ : ∃ ε > 0, ε ≤ ε₀ ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ :=
    ⟨min (min ε₀ ε₁) (min ε₂ ε₃), by positivity, by simp⟩
  refine ⟨ε, hε, fun m hm Λ hΛ hreg => ?_⟩
  have hsmall {r : ℝ} (h : ε ≤ r) : Λ.IsSmall r := fun t u k p x =>
    isWithin_mono hσ hε.le h (hΛ t u k p x)
  have hconf (u) (hu : u ∈ Λ.solutions 𝒜 n ()) (p) : u.toFun p ∈ K := by
    obtain ⟨⟨k, hk⟩, hn, hu'⟩ := hu
    exact (hA u _ (fun p => hsmall hε0 () u k p _) hk hn hu').1 p
  have hnear (u) (hu : u ∈ Λ.solutions 𝒜 n ()) : IsNearlyHolomorphic σ J u := by
    obtain ⟨k, hk⟩ := hu.1
    exact h₃ u _ (fun p => hsmall hε3 () u k p _) hk (hconf u hu)
  have hcrit (u) (hu : u ∈ Λ.solutions 𝒜 n ()) (p) (hp : p ∈ (𝓡∂ 2).interior u.carrier) :
      ∀ᶠ q in 𝓝[≠] p, Function.Injective (curveDeriv (E := E) u.toFun q) := by
    obtain ⟨⟨k, hk⟩, -⟩ := hu
    exact eventually_injective_curveDeriv_of_isHolomorphic
      (fun p a => DFunLike.congr_fun (Λ.comp_self () u k p _) a)
      ((Λ.contMDiff () u k).comp (contMDiff_id.prodMk hk.1)) hk hp
  let f (u : BareMap (range i)) : ℝ := if m + 1 ≤ eulerCharacteristic u.carrier then 0 else 1
  have hf (u) (hu : u ∈ Λ.solutions 𝒜 n ()) :
      ∀ᶠ v in nearby σ J u, v ∈ Λ.solutions 𝒜 n () → f u = f v := by
    by_cases hu' : m + 1 ≤ eulerCharacteristic u.carrier
    · have h5 : u ∈ Λ.solutions 𝒜 (m + 1) () := ⟨hu.1, hu', hu.2.2⟩
      filter_upwards [h₂ Λ (hsmall hε2) u hu (hreg u h5).1 (hreg u h5).2] with v hv hv'
      obtain ⟨e, -⟩ := hv hv'
      simp only [f, eulerCharacteristic_eq_of_homeomorph e.toHomeomorph]
    · filter_upwards [eventually_eulerCharacteristic_le hw hJ hσ hi hc hK u] with v hv hv'
      have h6 := hv (hconf v hv')
      simp only [f, if_neg hu', if_neg (by linarith : ¬ m + 1 ≤ eulerCharacteristic v.carrier)]
  obtain ⟨G, hG, hGf, -⟩ := exists_tendsto_eq_of_isTamed hw hJ hσ hi hc (h₁ Λ (hsmall hε1)) hnear
    hcrit (fun u hu => tendsto_const_nhds.congr' (eventually_inf_principal.2 (hf u hu))) zero_le_one
      fun u _ => by
        simp only [f]
        split_ifs <;> simp
  have hG' (u) : Tendsto G (nearby σ J u) (𝓝 (G u)) := tendsto_iSup.2 fun P => hG u P
  refine ⟨fun v => max 0 (min 1 (3 * G v - 1)), fun u => ⟨le_max_left _ _, by simp⟩,
    fun u P => ?_, fun u hu => ?_, fun u hu hum => ?_⟩
  · exact tendsto_const_nhds.max (tendsto_const_nhds.min (((hG u P).const_mul 3).sub_const 1))
  · have h4 : G u = 0 := (hGf u ⟨hu.1, by linarith [hu.2.1], hu.2.2⟩).trans (if_pos hu.2.1)
    filter_upwards [(h4 ▸ hG' u).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 3)] with v hv
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  · have h4 : G u = 1 := (hGf u hu).trans (if_neg (by simpa using hum))
    filter_upwards [(h4 ▸ hG' u).eventually_const_lt (by norm_num : (2 / 3 : ℝ) < 1)] with v hv
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]

end BareCurves
