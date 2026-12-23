/-
Lemmas only: solutions on charts in general position are clean or transverse.
-/
import Canon.Lemmas.BareCurves.Exact.CleanPosition
import Canon.Lemmas.BareCurves.Exact.GenericCharts
import Canon.Lemmas.BareCurves.Exact.NearLevel
import Canon.Lemmas.BareCurves.Exact.TransverseCharts

/-!
# Solutions in general position

## Main result

* `BareCurves.Family.IsSimple.isTransverseWith_of_isGeneric`: solutions of simple families on charts
  in general position are clean or transverse.
-/

open AlgebraicTopology Filter Function Manifold Metric Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {N : ℕ}
  {R : Fin N → EndoField E X} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {w : X → V}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {m : ℤ} {A : Set T}

/-- **Solutions on charts in general position** are clean, or they have a node that comes apart, and
they are transverse. -/
theorem Family.IsSimple.isTransverseWith_of_isGeneric (h : IsTamedFamily w σ J J₀ i)
    (hT : finrank ℝ T ≤ 1) {Λ : Family σ J J₀ (range i)} {O : Set X} (hO : Disjoint O (range i))
    {ρ : T → BareMap (range i) → ℝ} (hρ : IsMapContinuous σ J (range i) ρ) {c₀ c : ℝ}
    {W : Fin N → Set X} {D a : Labels σ J (range i) Λ.number (Fin N → ℝ)}
    {κ f : T → BareMap (range i) → Fin N → ℝ} (hs : Λ.IsSimple 𝒜 m A O ρ c₀ R W D a κ)
    (hf : IsMapContinuous σ J (range i) f) {τ : Fin N → ℝ}
    (hκ : ∀ t u, c ≤ ρ t u → ∀ j, κ t u j = max 0 (f t u j - τ j)) {t : T} (ht : t ∈ A)
    {u : BareMap (range i)} (hu : u ∈ Λ.solutions 𝒜 m t) (hc₀u : c₀ ≤ ρ t u) (hcu : c < ρ t u)
    (hD : ∀ k p x, IsWithin (σ t) (J t) (1 / 2) x (∑ j, D.label t u k p j • R j x) 0)
    (hchart : ∀ l, u.IsHolomorphic (Λ.branch t u l) → ∃ α : SolutionChart i R J₀ a 6,
      (∀ z ∈ ball 0 α.r, ∀ᶠ z' in 𝓝 z,
        IsNearlyHolomorphic (σ (α.t + (α.y z).1)) (J (α.t + (α.y z).1)) (α.v z')) ∧
      ∃ z ∈ ball 0 α.r, α.coeff z = κ t u ∧ (∀ j, j ∈ range α.β ↔ κ t u j ≠ 0) ∧
        α.IsCurve z t u l ∧ α.IsGeneric (fun z => f (α.t + (α.y z).1) (α.v z)) z τ) :
    (IsClean E u ∧ (finrank ℝ T = 0 → IsTransverseWith Λ R D O t u univ fun _ => False)) ∨
      (finrank ℝ T = 1 ∧ (∀ k < 6, defects (E := E) i u.toFun k = ∅) ∧
        (nodes i u.toFun).Nonempty ∧ IsTransverseWith Λ R D O t u {v | (nodes i v.toFun).Nonempty}
          (IsMovingNode i u.toFun)) := by
  -- the curves of the charts
  have hcurve {α : SolutionChart i R J₀ a 6} {z} (hz : z ∈ ball 0 α.r)
      (hv : ∀ᶠ z' in 𝓝 z,
        IsNearlyHolomorphic (σ (α.t + (α.y z).1)) (J (α.t + (α.y z).1)) (α.v z')) {l}
      (hα : α.IsCurve z t u l) : (∀ k < 6, defects (E := E) i u.toFun k = ∅) ∧
        ((nodes i (α.v z).toFun).Nonempty ↔ (nodes i u.toFun).Nonempty) ∧
        ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] {G : T → BareMap (range i) → Y},
          IsMapContinuous σ J (range i) G → G (α.t + (α.y z).1) (α.v z) = G t u := by
    obtain ⟨rfl, g, hg, hgu, -⟩ := hα
    refine ⟨fun k hk => ?_, ?_, fun hG => ?_⟩
    · rw [← defects_comp_eq_empty_iff g, hgu]
      exact (defects_comp_eq_empty_iff (α.θ z)).1 (α.defects_eq_empty z hz k hk)
    · rw [← hgu, nodes_comp]
      exact g.surjective.nonempty_preimage
    · exact (hG.eq_of_isIsomorphic ⟨g.symm, hg.symm, by
        rw [← hgu]
        exact funext fun q => congrArg u.toFun (g.apply_symm_apply q)⟩ hv.self_of_nhds).symm
  obtain ⟨⟨l₀, hl₀⟩, -⟩ := id hu
  obtain ⟨α₀, hv₀, z₀, hz₀, -, hβ₀, hα₀, hgen₀⟩ := hchart l₀ hl₀
  obtain ⟨hdef, hnodes, hG₀⟩ := hcurve hz₀ (hv₀ z₀ hz₀) hα₀
  have hclean (hn : nodes i u.toFun = ∅) : IsClean E u :=
    isClean_of_nodes_eq_empty (Λ.comp_self t u l₀) hl₀ (hdef 1 (by norm_num)) hn
  have hκ0 (hτ : ∀ j ∉ range α₀.β, f (α₀.t + (α₀.y z₀).1) (α₀.v z₀) j ≠ τ j) (j)
      (hj : κ t u j = 0) : ∀ᶠ q in nearLevel σ J t u, κ q.1 q.2 j = 0 := by
    have h1 := hτ j fun h => (hβ₀ j).1 h hj
    rw [hG₀ hf] at h1
    have h2 : f t u j < τ j := by
      refine h1.lt_of_le ?_
      have h3 := hκ t u hcu.le j
      rw [hj] at h3
      exact sub_nonpos.1 (max_eq_left_iff.1 h3.symm)
    have h4 : ∀ᶠ y : Fin N → ℝ in 𝓝 (f t u), y j < τ j :=
      (continuous_apply j).continuousAt.eventually (gt_mem_nhds h2)
    filter_upwards [hf.eventually_nearLevel h4, hρ.eventually_nearLevel (lt_mem_nhds hcu)] with q
      h5 h6
    rw [hκ _ _ h6.le, max_eq_left (sub_neg.2 h5).le]
  have ha (j) (hj : κ t u j ≠ 0) : a.IsDiscreteAt W t u j :=
    (hs.isDiscreteAt t ht u hu hc₀u j).resolve_left fun h1 => hj (self_of_nearLevel h1)
  have hκβ {α : SolutionChart i R J₀ a 6} {z} (hβ : ∀ j, j ∈ range α.β ↔ κ t u j ≠ 0)
      (hG : κ (α.t + (α.y z).1) (α.v z) = κ t u) :
      ∀ j ∈ range α.β, κ (α.t + (α.y z).1) (α.v z) j ≠ 0 := fun j hj => by
    rw [hG]
    exact (hβ j).1 hj
  obtain h0 | h1 : finrank ℝ T = 0 ∨ finrank ℝ T = 1 := by omega
  · obtain ⟨hn, hτ, -⟩ := hgen₀.nodes_eq_empty h0 rfl
    refine .inl ⟨hclean (not_nonempty_iff_eq_empty.1 fun h1 => (hnodes.2 h1).ne_empty hn),
      fun _ => isTransverseWith_of_solutionChart h hs.isWindowed hO hs.isMapContinuous hs.label_eq
        hD hdef (hκ0 hτ) ha fun l hl => ?_⟩
    obtain ⟨α, hv, z, hz, he, hβ, hα, hgen⟩ := hchart l hl
    obtain ⟨-, -, hG⟩ := hcurve hz (hv z hz) hα
    obtain ⟨-, -, B, hB⟩ := hgen.nodes_eq_empty h0 rfl
    refine ⟨α, z, hz, he, hβ, hα, B, B.surjective, ?_, fun b hb hb' => ?_⟩
    · exact SolutionChart.hasFDerivWithinAt_coeff_sub hz (hv z hz) hf hρ hκ (by rwa [hG hρ])
        (hκβ hβ (hG hs.isMapContinuous)) hB.hasFDerivWithinAt
    · exact absurd ((map_eq_zero_iff B B.injective).1 hb') hb
  · by_cases hn : (nodes i u.toFun).Nonempty
    swap
    · exact .inl ⟨hclean (not_nonempty_iff_eq_empty.1 hn), fun h0 => by omega⟩
    refine .inr ⟨h1, hdef, hn, isTransverseWith_of_solutionChart h hs.isWindowed hO
      hs.isMapContinuous hs.label_eq hD hdef
      (hκ0 (hgen₀.isMovingNode h1 rfl (hnodes.2 hn)).1) ha fun l hl => ?_⟩
    obtain ⟨α, hv, z, hz, he, hβ, hα, hgen⟩ := hchart l hl
    obtain ⟨-, hnodes, hG⟩ := hcurve hz (hv z hz) hα
    obtain ⟨-, B, hB, hB', hη⟩ := hgen.isMovingNode h1 rfl (hnodes.2 hn)
    refine ⟨α, z, hz, he, hβ, hα, B, hB, ?_, fun b hb hb' g hg hgu η hgη => ?_⟩
    · exact SolutionChart.hasFDerivWithinAt_coeff_sub hz (hv z hz) hf hρ hκ (by rwa [hG hρ])
        (hκβ hβ (hG hs.isMapContinuous)) hB'
    · have h2 := hη b hb hb'
      have h3 : (fun p => (α.v z).toFun (α.θ z p)) = u.toFun ∘ (α.θ z).trans g := by
        rw [← hgu]
        rfl
      rw [h3] at h2
      convert h2.of_comp using 1
      refine funext fun q => ?_
      obtain ⟨p, rfl⟩ := ((α.θ z).trans g).surjective q
      exact (hgη p).trans (congrArg _ (((α.θ z).trans g).symm_apply_apply p).symm)

end BareCurves
