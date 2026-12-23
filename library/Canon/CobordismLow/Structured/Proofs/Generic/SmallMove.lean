import Canon.CobordismLow.Structured.Proofs.Generic.MoveFamily
import Canon.CobordismLow.Structured.Proofs.Generic.Stable

/-!
# Small moves fit

Given a family of bordisms and a compact set of points and parameters whose times lie in the box,
every change supported there that is small together with its derivative along the fibres gives a
move, also over parameters mapping to those of the family, and all pullbacks of it fit.

## Main results

* `CobordismLow.Generic.exists_smallMove`.
-/

open CategoryTheory Opposite Set Filter Canon Canon.Bordism
open scoped Topology ContDiff

noncomputable section

namespace CobordismLow.Generic

open DimensionOne (pullFamily)

variable {n m N : ℕ} {k : Fin n → ℕ} {b : SimplexCategory}

/-- Near the identity, linear maps composed with a move by a small vector keep a part of a family
submersive over the intervals, uniformly over a compact set of times and parameters. -/
theorem eventually_submersive (σ : BordismFamily n m k b.len) (hN : IsChartBound σ N)
    {K : Set ((Fin n → ℝ) × TopologicalSimplex b.len)} (hK : IsCompact K)
    (hKbox : K ⊆ σ.intervals.box) :
    ∀ᶠ z : ((Fin N → ℝ) × (Fin n → ℝ)) ×
        (((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ)) in 𝓝 0,
      ∀ β, ∀ p ∈ σ.part β, timeParam p ∈ K → ∀ i j,
        p.1.2 i + z.1.2 i ∈ Icc ((σ.intervals i).lo j p.2) ((σ.intervals i).hi j p.2) →
          ∀ w : Fin n → ℝ, ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ
            {e | (e, p.2) ∈ inclPoint N ⁻¹' σ.part β} (projLinear n N p.1)),
            ∀ j', i ≤ j' → (v + z.2 v).2 j' = w j' := by
  refine eventually_all.2 fun β => ?_
  have hNβ : ∀ p ∈ σ.part β, ∀ j, N ≤ j → p.1.1 j = 0 :=
    fun p hp => hN.zero p (mem_iUnion.2 ⟨β, hp⟩)
  refine (((σ.isBordismFamily β).proper K hK hKbox).eventually_forall_of_forall_eventually
    (P := fun z p => ∀ i j, p ∈ σ.part β →
      p.1.2 i + z.1.2 i ∈ Icc ((σ.intervals i).lo j p.2) ((σ.intervals i).hi j p.2) →
        ∀ w : Fin n → ℝ, ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ
          {e | (e, p.2) ∈ inclPoint N ⁻¹' σ.part β} (projLinear n N p.1)),
          ∀ j', i ≤ j' → (v + z.2 v).2 j' = w j')
    fun p hp => eventually_all.2 fun i => eventually_all.2 fun j => ?_).mono
    fun z hz p hp hpK i j => hz p ⟨hp, hpK⟩ i j hp
  let X := (((Fin N → ℝ) × (Fin n → ℝ)) ×
    (((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ))) × Point n b.len
  by_cases hij : p.1.2 i ∈ Icc ((σ.intervals i).lo j p.2) ((σ.intervals i).hi j p.2)
  · let τ : ((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] {j' : Fin n // i ≤ j'} → ℝ :=
      (ContinuousLinearMap.pi fun j' => ContinuousLinearMap.proj (R := ℝ) j'.1).comp
        (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin n → ℝ))
    let q : X → ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len := fun z =>
        (projLinear n N z.2.1, z.2.2)
    let A : X → ((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] {j' : Fin n // i ≤ j'} → ℝ := fun z =>
      τ.comp (ContinuousLinearMap.id ℝ _ + z.1.2)
    have h := eventually_tangent_surjects (hN.part β) (q := q) (A := A)
      (x₀ := ((0 : ((Fin N → ℝ) × (Fin n → ℝ)) ×
        (((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ))), p)) (by fun_prop)
            (by fun_prop)
      (show inclPoint N (projLinear n N p.1, p.2) ∈ σ.part β by
        rw [inclPoint_projLinear (hNβ p hp.1)]; exact hp.1) fun w => by
      obtain ⟨e, he, hew⟩ := (σ.isBordismFamily β).submersive p hp.1 i j hij
        fun j' => if h : i ≤ j' then w ⟨j', h⟩ else 0
      rw [← inclPoint_projLinear (hNβ p hp.1), verticalTangent_inclPoint hNβ] at he
      obtain ⟨v, hv, rfl⟩ := he
      refine ⟨v, by simpa [q] using hv, funext fun j' => ?_⟩
      have := hew j'.1 j'.2
      simp only [j'.2, dite_true] at this
      simpa [A, τ, inclLinear] using this
    filter_upwards [h] with z hz hzm _ w
    obtain ⟨v, hv, hvw⟩ := hz (show inclPoint N (projLinear n N z.2.1, z.2.2) ∈ σ.part β by
      rw [inclPoint_projLinear (hNβ z.2 hzm)]; exact hzm) fun j' => w j'.1
    exact ⟨v, hv, fun j' hj' => congrFun hvw ⟨j', hj'⟩⟩
  · have hc : Continuous fun z : X => (z.2.1.2 i + z.1.1.2 i, z.2.2) := by fun_prop
    have hcl : IsClosed {r : ℝ × TopologicalSimplex b.len |
        r.1 ∈ Icc ((σ.intervals i).lo j r.2) ((σ.intervals i).hi j r.2)} :=
      (isClosed_le (((σ.intervals i).continuous_lo j).comp continuous_snd) continuous_fst).inter
        (isClosed_le continuous_fst (((σ.intervals i).continuous_hi j).comp continuous_snd))
    filter_upwards [(hcl.isOpen_compl.preimage hc).eventually_mem
      (x := ((0 : ((Fin N → ℝ) × (Fin n → ℝ)) ×
        (((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ))), p))
            (fun hmem => hij (by simpa using hmem))] with z hz _ hzi
    exact absurd hzi hz

/-- **Small moves fit.** Changes supported over a compact part of the box which are small with
their derivatives along the fibres give moves, and all pullbacks of these fit the pullbacks of the
family. -/
theorem exists_smallMove (σ : BordismFamily n m k b.len) (hN : IsChartBound σ N)
    {T : Set (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len)} (hT : IsCompact T)
    (hTbox : ∀ q ∈ T, (q.1.2, q.2) ∈ σ.intervals.box) :
    ∃ ε > 0, ∀ {Q : Type} [TopologicalSpace Q] (u : C(Q, TopologicalSimplex b.len))
      (g : ((Fin N → ℝ) × (Fin n → ℝ)) × Q → (Fin N → ℝ) × (Fin n → ℝ)),
      IsSmoothAlongFibres g univ → (∀ q, (q.1, u q.2) ∉ T → g q = 0) →
      (∀ q, ‖g q‖ ≤ ε) → (∀ q, ‖fibreDeriv g q‖ ≤ ε) →
        ∃ F : Move n N Q, F.change = g ∧ ∀ (a : SimplexCategory)
            (w : C(TopologicalSimplex a.len, Q)),
          (F.pull w).Fits (pullFamily (u.comp w) σ) := by
  let K : Set ((Fin n → ℝ) × TopologicalSimplex b.len) := (fun q => (q.1.2, q.2)) '' T
  have hK : IsCompact K := hT.image (by fun_prop)
  have hKbox : K ⊆ σ.intervals.box := by
    rintro _ ⟨q, hq, rfl⟩
    exact hTbox q hq
  obtain ⟨η, hη, hηball⟩ := Metric.eventually_nhds_iff.1 (eventually_submersive σ hN hK hKbox)
  refine ⟨min (1 / 2) (η / 2), by positivity, fun {Q} _ u g hg hgT hg₀ hg₁ => ?_⟩
  let F : Move n N Q := Move.ofContracting g hg
    (fun s x x' => by
      refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun y => g (y, s))
        (fun y _ => ?_) (fun y _ => ?_) convex_univ trivial trivial
      · exact (hg.1 (y, s) trivial).differentiableAt (by simp)
      · exact (hg₁ (y, s)).trans (min_le_left _ _))
    ⟨_, hg₀⟩
  refine ⟨F, rfl, fun a w => ⟨?_, fun β p hp i j hij => ?_, hN.pull _⟩⟩
  · refine ⟨((Prod.fst '' K) ×ˢ univ) ∩ Prod.map id (u.comp w) ⁻¹' K,
      ((hK.image continuous_fst).prod isCompact_univ).inter_right
        (hK.isClosed.preimage (continuous_id.prodMap (u.comp w).continuous)),
      fun q hq i => hKbox hq.2 i, Move.SupportedIn.keepsTimes _ (fun q hq => ?_) _⟩
    refine hgT (q.1, w q.2) fun h => hq ?_
    exact ⟨⟨⟨_, ⟨_, h, rfl⟩, rfl⟩, trivial⟩, ⟨_, h, rfl⟩⟩
  · intro v₀
    have hp' : (p.1, u (w p.2)) ∈ σ.part β := hp
    have hNβ : ∀ p' ∈ σ.part β, ∀ j, N ≤ j → p'.1.1 j = 0 :=
      fun p' h => hN.zero p' (mem_iUnion.2 ⟨β, h⟩)
    set q : ((Fin N → ℝ) × (Fin n → ℝ)) × Q := (projLinear n N p.1, w p.2) with hq
    set D := fibreDeriv g q with hD
    have hv : ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ
        {e | (e, u (w p.2)) ∈ inclPoint N ⁻¹' σ.part β} (projLinear n N p.1)),
        ∀ j', i ≤ j' → (v + D v).2 j' = v₀ j' := by
      by_cases hpK : timeParam (p.1, u (w p.2)) ∈ K
      · refine hηball (y := (g q, D)) ?_ β _ hp' hpK i j ?_ v₀
        · rw [dist_zero_right, Prod.norm_def]
          exact (max_le ((hg₀ q).trans (min_le_right _ _))
            ((hg₁ q).trans (min_le_right _ _))).trans_lt (half_lt_self hη)
        · exact hij
      · have hout : (projLinear n N p.1, u (w p.2)) ∉ T := fun h => hpK ⟨_, h, rfl⟩
        have hev : (fun y => g (y, w p.2)) =ᶠ[𝓝 q.1] fun _ => 0 :=
          ((hT.isClosed.preimage (Continuous.prodMk_left (u (w p.2)))).isOpen_compl.eventually_mem
            hout).mono fun y hy => hgT (y, w p.2) hy
        have hz : g q = 0 := hgT q hout
        obtain ⟨e, he, hew⟩ := (σ.isBordismFamily β).submersive _ hp' i j
          (by
            have h : (F.pull w).change (projLinear n N p.1, p.2) = 0 := hz
            rw [Move.time_apply, h] at hij
            simpa [pullFamily, DimensionOne.pullGrid] using hij) v₀
        rw [← inclPoint_projLinear (hNβ _ hp'), verticalTangent_inclPoint hNβ] at he
        obtain ⟨v, hv, rfl⟩ := he
        refine ⟨v, hv, fun j' hj' => ?_⟩
        rw [hD, fibreDeriv, hev.fderiv_eq, fderiv_const_apply]
        simpa [inclLinear] using hew j' hj'
    obtain ⟨v, hv, hvw⟩ := hv
    refine ⟨(F.pull w).tangentMap p (inclLinear n N v), Submodule.mem_map_of_mem ?_,
      fun j' hj' => ?_⟩
    · obtain ⟨x, hx⟩ := exists_inclPoint (hNβ _ hp')
      show inclLinear n N v ∈ verticalTangent (σ.part β) (p.1, u (w p.2))
      rw [← hx, verticalTangent_inclPoint hNβ]
      rw [inclPoint_eq] at hx
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hx
      simp only at h₁ h₂
      rw [← h₁, projLinear_inclLinear, ← h₂] at hv
      exact Submodule.mem_map_of_mem hv
    · rw [← hvw j' hj']
      show (inclLinear n N v + inclLinear n N (fibreDeriv (F.pull w).change
        (projLinear n N p.1, p.2) (projLinear n N (inclLinear n N v)))).2 j' = _
      rw [← map_add, projLinear_inclLinear]
      rfl

end CobordismLow.Generic
