/-
The solutions of small paths of perturbations are compact sets of maps.
-/
import Canon.Lemmas.BareCurves.LevelSeparation
import Canon.Lemmas.BareCurves.MapTopology

/-!
# Compact sets of maps

## Main results

* `BareCurves.isCompact_of_forall_ultrafilter`: compact sets of maps are compact in the topology of
  maps.
* `BareCurves.exists_forall_solutions`: **the solutions of a small path** with Euler characteristics
  at least `m` are a compact set of maps.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J : ℝ → EndoField E X}

section Compact

variable {L : Set X}

/-- Open sets of maps contain the maps near their members. -/
theorem mem_nearbyAt_of_isOpen {U : Set (ℝ × BareMap L)} (hU : IsOpen[mapTopology σ J L] U)
    {x : ℝ × BareMap L} (hx : x ∈ U) : U ∈ nearbyAt σ J x.1 x.2 :=
  mem_iSup.2 fun P => mem_map.2 (hU x hx P)

/-- Closed parts of compact sets of maps. -/
theorem exists_le_nearbyAt_diff {S U : Set (ℝ × BareMap L)}
    (hS : ∀ g : Ultrafilter (ℝ × BareMap L), S ∈ g → ∃ x ∈ S, ↑g ≤ nearbyAt σ J x.1 x.2)
    (hU : IsOpen[mapTopology σ J L] U) (g : Ultrafilter (ℝ × BareMap L)) (hg : S \ U ∈ g) :
    ∃ x ∈ S \ U, ↑g ≤ nearbyAt σ J x.1 x.2 := by
  obtain ⟨x, hx, hgx⟩ := hS g (mem_of_superset hg sdiff_subset)
  refine ⟨x, ⟨hx, fun hxU => ?_⟩, hgx⟩
  obtain ⟨y, hy, hy'⟩ := g.nonempty_of_mem (inter_mem (hgx (mem_nearbyAt_of_isOpen hU hxU)) hg)
  exact hy'.2 hy

/-- Compact sets of maps are compact in the topology of maps. -/
theorem isCompact_of_forall_ultrafilter {S : Set (ℝ × BareMap L)}
    (hS : ∀ g : Ultrafilter (ℝ × BareMap L), S ∈ g → ∃ x ∈ S, ↑g ≤ nearbyAt σ J x.1 x.2) :
    @IsCompact _ (mapTopology σ J L) S := by
  let := mapTopology σ J L
  refine isCompact_iff_ultrafilter_le_nhds.2 fun g hg => ?_
  obtain ⟨x, hx, hgx⟩ := hS g (le_principal_iff.1 hg)
  exact ⟨x, hx, le_nhds_iff.2 fun U hxU hU => hgx (mem_nearbyAt_of_isOpen hU hxU)⟩

end Compact

variable [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {K : Set X}
  {a ε₀ : ℝ}

/-- **The solutions of a small path** are a compact set of nearly holomorphic maps, whose critical
points are isolated. -/
theorem exists_forall_solutions (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) (hK : IsCompact K)
    (hε₀ : 0 < ε₀) (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀) :
    ∃ ε > 0, ∀ (J₀ : ℝ → EndoField E X) (Γ : Family σ J J₀ (range i)),
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) ε x (Γ.branch t u k p x) (J t x)) →
      ∀ m, n ≤ m → (∀ g : Ultrafilter (ℝ × BareMap (range i)),
        (∀ᶠ x in (g : Filter (ℝ × BareMap (range i))),
          x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2 ∈ Γ.solutions 𝒜 m x.1) →
            ∃ t ∈ Icc (0 : ℝ) 1, ∃ u ∈ Γ.solutions 𝒜 m t, ↑g ≤ nearbyAt σ J t u) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ.solutions 𝒜 m t, IsNearlyHolomorphic (σ t) (J t) u ∧
          (∀ p, u.toFun p ∈ K) ∧ ∀ p ∈ (𝓡∂ 2).interior u.carrier,
            ∀ᶠ q in 𝓝[≠] p, Injective (curveDeriv (E := E) u.toFun q) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_forall_isCompactPath hw hJ hσ hσ' hi hc hK hε₀ hA
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_near_le (L := range i) hJ hσ hσ' hK hε₀ hA
  obtain ⟨ε₃, hε₃, h₃⟩ := exists_forall_isNearlyHolomorphic_of_isNearCurve (L := range i) hJ hσ hσ'
    hK hε₀ hA
  obtain ⟨ε, hε, hε1, hε2, hε3⟩ : ∃ ε > 0, ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ :=
    ⟨min ε₁ (min ε₂ ε₃), by positivity, by simp⟩
  refine ⟨ε, hε, fun J₀ Γ hΓ m hm => ?_⟩
  have hsmall {r : ℝ} (h : ε ≤ r) (t) (ht : t ∈ Icc (0 : ℝ) 1) (u k p x) :
      IsWithin (σ t) (J t) r x (Γ.branch t u k p x) (J t x) :=
    isWithin_mono (hσ t) hε.le h (hΓ t ht u k p x)
  have hprop (t) (ht : t ∈ Icc (0 : ℝ) 1) (u) (hu : u ∈ Γ.solutions 𝒜 m t) :
      IsNearlyHolomorphic (σ t) (J t) u ∧ (∀ p, u.toFun p ∈ K) ∧
        ∀ p ∈ (𝓡∂ 2).interior u.carrier,
          ∀ᶠ q in 𝓝[≠] p, Injective (curveDeriv (E := E) u.toFun q) := by
    obtain ⟨⟨k, hk⟩, hχ, hcl⟩ := hu
    obtain ⟨h4, h5⟩ := h₃ t u _ ⟨ht, Γ.comp_self _ _ k, fun p => hsmall hε3 t ht _ _ _ _, hk,
      hm.trans hχ, hcl⟩
    exact ⟨h4, h5, fun p hp => eventually_injective_curveDeriv_of_isHolomorphic
      (fun p a => DFunLike.congr_fun (Γ.comp_self t u k p _) a)
      ((Γ.contMDiff t u k).comp (contMDiff_id.prodMk hk.1)) hk hp⟩
  refine ⟨fun g hg => ?_, hprop⟩
  obtain ⟨t, ht, hgt⟩ := isCompact_Icc.ultrafilter_le_nhds (g.map Prod.fst)
    (le_principal_iff.2 (Ultrafilter.mem_map.2 (hg.mono fun x hx => hx.1)))
  obtain ⟨v, hv, hgv⟩ := h₁ J₀ Γ (hsmall hε1) t ht g
    (tendsto_nhdsWithin_iff.2 ⟨hgt, hg.mono fun x hx => hx.1⟩)
    (hg.mono fun x hx => ⟨hx.2.1, hm.trans hx.2.2.1, hx.2.2.2⟩)
  have hgv' := hgv.trans (h₂ J₀ Γ (hsmall hε2) t ht v)
  obtain ⟨x, hx, hx'⟩ := g.nonempty_of_mem (inter_mem (hgv' ((tendsto_snd.mono_left
    (nearbyAt_le t v)).eventually (eventually_eulerCharacteristic_le hw
      (hJ t).isAlmostComplexStructure (hσ t) (hi t) hc hK v))) hg)
  exact ⟨t, ht, v, ⟨hv.1, hx'.2.2.1.trans (hx (hprop x.1 hx'.1 x.2 hx'.2).2.1), hv.2.2⟩, hgv'⟩

end BareCurves
