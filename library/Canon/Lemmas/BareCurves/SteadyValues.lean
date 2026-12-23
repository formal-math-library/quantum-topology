/-
Values of curves are constant near clean solutions.
-/
import Canon.Lemmas.BareCurves.Crossings
import Canon.Lemmas.BareCurves.Motion
import Canon.Lemmas.BareCurves.NearCurveMaps
import Canon.Lemmas.BareCurves.NearlyHolomorphic

/-!
# Values of curves near clean solutions

Solutions of a path of perturbations that are near a clean solution are parametrised by its domain,
with derivatives.  So a function of curves with the relations at the nodes is constant there, and so
is the Euler characteristic of the domain.

## Main results

* `BareCurves.IsCurveValue.eventually_eq`: the value near a clean curve.
* `BareCurves.exists_forall_eventually_exists_isOrientedDiffeo`: solutions near a clean one.
* `BareCurves.exists_forall_eventually_eq`: the value near a clean solution.
* `BareCurves.exists_forall_eventually_eulerCharacteristic_eq`: the Euler characteristic.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Manifold.Orientation (𝓡 3) M}

/-- The value is constant near a clean curve. -/
theorem IsCurveValue.eventually_eq {V : Type*} [AddCommGroup V] {J : ℝ → EndoField E X}
    {T : ℝ × BareMap (range i) → V} (hT : IsCurveValue J i o T) {t : ℝ} {u : BareMap (range i)}
    (hu : IsClean E u) (hu' : IsEdgeHolomorphic (J t) u.toFun) :
    ∀ᶠ q in 𝓝 t ×ˢ nearTangent E u.toFun, ∀ (v : BareMap (range i)) (e : u.carrier → v.carrier),
      IsEdgeHolomorphic (J q.1) v.toFun → IsOrientedDiffeo e → v.toFun ∘ e = q.2 →
        T (q.1, v) = T (t, u) := by
  let f (q : ℝ × Σ v : BareMap (range i), u.carrier → v.carrier) : ℝ × (u.carrier → X) :=
    (q.1, q.2.1.toFun ∘ q.2.2)
  have hf : Tendsto f (comap f (𝓝 t ×ˢ nearTangent E u.toFun) ⊓
      𝓟 {q | IsEdgeHolomorphic (J q.1) q.2.1.toFun ∧ IsOrientedDiffeo q.2.2})
      (𝓝 t ×ˢ nearTangent E u.toFun) := tendsto_comap.mono_left inf_le_left
  have h := hT.clean t u hu hu' _ hf.fst (mem_inf_of_right (mem_principal_self _))
    ((tendsto_nearTangent_iff hu.1).1 hf.snd)
  refine (eventually_comap.1 (eventually_inf_principal.1 h)).mono fun q hq v e hv he h => ?_
  exact hq (q.1, ⟨v, e⟩) (Prod.ext rfl h) ⟨hv, he⟩

variable [FiniteDimensional ℝ E] [T2Space X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J : ℝ → EndoField E X} {K : Set X}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {a ε₀ : ℝ}

variable (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t))
  (hσ' : IsContinuousFamily σ J) (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i)
  (hc : IsClosed (range i)) (hK : IsCompact K) (hε₀ : 0 < ε₀)
  (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀)

include hJ hσ hσ' hi hc hK hε₀ hA

/-- **Solutions near a clean one are parametrised by its domain**, with derivatives. -/
theorem exists_forall_eventually_exists_isOrientedDiffeo :
    ∃ ε > 0, ∀ (J₀ : ℝ → EndoField E X) (Γ : Family σ J J₀ (range i)),
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) ε x (Γ.branch t u k p x) (J t x)) →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ.solutions 𝒜 n t, IsClean E u → HasModel Γ t u →
        ∀ 𝒰 ∈ 𝓝 t ×ˢ nearTangent E u.toFun, ∀ᶠ q in near (Γ.solutions 𝒜 n) t u,
          ∃ e : u.carrier → q.2.carrier, IsOrientedDiffeo e ∧ (q.1, q.2.toFun ∘ e) ∈ 𝒰 := by
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_forall_symm_of_tendsto hJ hσ hσ' hi hK hε₀ hA
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_near_le hJ hσ hσ' hK hε₀ hA
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun J₀ Γ hΓ t ht u hu hclean ⟨N, J', b, hJ', hb, hbJ⟩ 𝒰 h𝒰
    => ?_⟩
  have hsmall {δ : ℝ} (hδ : min ε₁ ε₂ ≤ δ) (s) (hs : s ∈ Icc (0 : ℝ) 1) (u k p x) :
      IsWithin (σ s) (J s) δ x (Γ.branch s u k p x) (J s x) :=
    isWithin_mono (hσ s) (lt_min hε₁ hε₂).le hδ (hΓ s hs u k p x)
  have hle := h₂ J₀ Γ (hsmall (min_le_right _ _)) t ht u
  have hsol : ∀ᶠ q in near (Γ.solutions 𝒜 n) t u, q.2 ∈ Γ.solutions 𝒜 n q.1 :=
    mem_inf_of_right (mem_principal_self _)
  -- solutions near `u` belong to one of the branches that `u` solves
  have h3 : ∀ᶠ q in near (Γ.solutions 𝒜 n) t u, ∃ k, u.IsHolomorphic (Γ.branch t u k) ∧
      q.2.IsHolomorphic fun _ => J' k (b q) := by
    filter_upwards [h₁ J₀ Γ (hsmall (min_le_left _ _)) t ht u hu _ J' b (hb.mono_left hle) hJ',
      hle hbJ, hsol] with q h3 ⟨π, hπ⟩ ⟨⟨j, hj⟩, _⟩
    have h4 := h3 π hπ j hj
    exact ⟨π.symm j, h4, (isHolomorphic_congr (hπ _ h4)).1 (by rwa [π.apply_symm_apply])⟩
  have h5 (k) (hk : u.IsHolomorphic (Γ.branch t u k)) : ∀ᶠ q in near (Γ.solutions 𝒜 n) t u,
      q.2.IsHolomorphic (fun _ => J' k (b q)) →
        ∃ e : u.carrier → q.2.carrier, IsOrientedDiffeo e ∧ (q.1, q.2.toFun ∘ e) ∈ 𝒰 := by
    obtain ⟨hJk, hσk, huk⟩ := hJ' k hk
    have hJk' : ∀ᶠ e in 𝓝 (b (t, u)), IsAlmostComplexStructure (J' k e) := by
      obtain ⟨O, hO, hO', -⟩ := hJk
      exact mem_of_superset hO hO'
    obtain ⟨N₁, hN₁, 𝒰₁, h𝒰₁, h4⟩ := mem_prod_iff.1 h𝒰
    obtain ⟨N₂, hN₂, 𝒰₂, h𝒰₂, h5⟩ := mem_prod_iff.1
      (eventually_isOrientedDiffeo hJk hclean.2.2.1 huk)
    refine eventually_inf_principal.2 (mem_iSup.2 fun P => mem_map.2 ?_)
    let l : Filter (ℝ × Σ v : BareMap (range i), u.carrier → v.carrier) :=
      (𝓝[Icc 0 1] t ×ˢ u.exactApproach P) ⊓ 𝓟 {q | q.2.1 ∈ Γ.solutions 𝒜 n q.1 ∧
        q.2.1.IsHolomorphic fun _ => J' k (b (q.1, q.2.1))}
    have hl : ∀ᶠ q in l, q.2.1 ∈ Γ.solutions 𝒜 n q.1 ∧
        q.2.1.IsHolomorphic fun _ => J' k (b (q.1, q.2.1)) :=
      mem_inf_of_right (mem_principal_self _)
    have hlb := (hb.mono_left hle).comp (tendsto_near inf_le_left (hl.mono fun q hq => hq.1))
    have h6 := exists_diffeomorph_of_approach (l := l) (J' := fun q => J' k (b (q.1, q.2.1)))
      (v := Prod.snd) (hi t) hc hJk'.self_of_nhds hσk huk hclean (hlb.eventually hJk')
      (hJk.tendsto_structureAt hlb) (hJk.exists_lipschitzOnWith hlb)
      (tendsto_snd.mono_left inf_le_left) (hl.mono fun q hq => hq.2) (inter_mem h𝒰₁ h𝒰₂)
    have h7 : ∀ᶠ q in l, ∃ e : u.carrier → q.2.1.carrier,
        IsOrientedDiffeo e ∧ (q.1, q.2.1.toFun ∘ e) ∈ 𝒰 := by
      filter_upwards [h6, hl, hlb hN₂, (tendsto_fst.mono_left inf_le_left).mono_right
        nhdsWithin_le_nhds hN₁] with q ⟨e, he⟩ hq h8 h9
      exact ⟨e, h5 (mk_mem_prod h8 he.2) q.2.1 e hq.2 rfl, h4 (mk_mem_prod h9 he.1)⟩
    exact (eventually_inf_principal.1 h7).mono fun q hq h8 h9 => hq ⟨h8, h9⟩
  have h6 : ∀ᶠ q in near (Γ.solutions 𝒜 n) t u, ∀ k, u.IsHolomorphic (Γ.branch t u k) →
      q.2.IsHolomorphic (fun _ => J' k (b q)) →
        ∃ e : u.carrier → q.2.carrier, IsOrientedDiffeo e ∧ (q.1, q.2.toFun ∘ e) ∈ 𝒰 :=
    eventually_all.2 fun k => by
      by_cases hk : u.IsHolomorphic (Γ.branch t u k)
      · exact (h5 k hk).mono fun q hq _ => hq
      · exact .of_forall fun q h => absurd h hk
  filter_upwards [h3, h6] with q ⟨k, hk, hq⟩ h using h k hk hq

/-- **Values of curves are constant near clean solutions.** -/
theorem exists_forall_eventually_eq :
    ∃ ε > 0, ∀ (J₀ : ℝ → EndoField E X) (Γ : Family σ J J₀ (range i)),
      (∀ t m, J₀ t (i m) = J t (i m)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) ε x (Γ.branch t u k p x) (J t x)) →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ.solutions 𝒜 n t, IsClean E u → HasModel Γ t u →
        ∀ T : ℝ × BareMap (range i) → ℚ, IsCurveValue J i o T →
          ∀ᶠ q in near (Γ.solutions 𝒜 n) t u, T q = T (t, u) := by
  obtain ⟨ε, hε, h⟩ := exists_forall_eventually_exists_isOrientedDiffeo hJ hσ hσ' hi hc hK hε₀ hA
  refine ⟨ε, hε, fun J₀ Γ hJ₀ hΓ t ht u hu hclean hmodel T hT => ?_⟩
  have hedge (s) (v) (hv : v ∈ Γ.solutions 𝒜 n s) : IsEdgeHolomorphic (J s) v.toFun :=
    isEdgeHolomorphic_of_mem_solutions (by rintro _ ⟨m, rfl⟩; exact hJ₀ s m) hv
  have hsol : ∀ᶠ q in near (Γ.solutions 𝒜 n) t u, q.2 ∈ Γ.solutions 𝒜 n q.1 :=
    mem_inf_of_right (mem_principal_self _)
  filter_upwards [h J₀ Γ hΓ t ht u hu hclean hmodel _ (hT.eventually_eq hclean (hedge t u hu)),
    hsol] with q ⟨e, he, hq⟩ hqs using hq q.2 e (hedge _ _ hqs) he rfl

/-- Solutions near a clean one have its Euler characteristic. -/
theorem exists_forall_eventually_eulerCharacteristic_eq :
    ∃ ε > 0, ∀ (J₀ : ℝ → EndoField E X) (Γ : Family σ J J₀ (range i)),
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) ε x (Γ.branch t u k p x) (J t x)) →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ.solutions 𝒜 n t, IsClean E u → HasModel Γ t u →
        ∀ᶠ q in near (Γ.solutions 𝒜 n) t u,
          eulerCharacteristic q.2.carrier = eulerCharacteristic u.carrier := by
  obtain ⟨ε, hε, h⟩ := exists_forall_eventually_exists_isOrientedDiffeo hJ hσ hσ' hi hc hK hε₀ hA
  refine ⟨ε, hε, fun J₀ Γ hΓ t ht u hu hclean hmodel => ?_⟩
  filter_upwards [h J₀ Γ hΓ t ht u hu hclean hmodel univ univ_mem] with q ⟨_, ⟨⟨Φ, _⟩, _⟩, _⟩
  exact (eulerCharacteristic_eq_of_homeomorph Φ.toHomeomorph).symm

end BareCurves
