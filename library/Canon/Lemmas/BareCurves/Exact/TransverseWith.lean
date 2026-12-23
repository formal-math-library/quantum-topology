/-
Lemmas only: solutions that are transverse with templates are transverse.
-/
import Canon.Lemmas.BareCurves.Exact.Basic
import Canon.Lemmas.BareCurves.Exact.Setting

/-!
# Transverse solutions with templates

Where a family of perturbations is given by labels, solutions that are transverse with templates are
transverse: the almost complex structures near them are those of the family, moved by the templates.

## Main result

* `BareCurves.IsTransverseWith.isTransverseAt`
-/

open Filter Manifold Module Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {N : ℕ} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The directions of a curve do not fill the space. -/
private theorem exists_notMem_range_curveDeriv {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] (hE : finrank ℝ E = 6)
    (u : S → X) (p : S) : ∃ x : E, x ∉ range (curveDeriv (E := E) u p) := by
  by_contra! h
  have h1 := LinearMap.finrank_range_le (curveDeriv (E := E) u p).toLinearMap
  rw [LinearMap.range_eq_top.2 h, finrank_top, hE, finrank_euclideanSpace_fin] at h1
  omega

variable [FiniteDimensional ℝ E] [T2Space X] [IsManifold (𝓡 3) ∞ M] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {w : X → V} {O : Set X} {R : Fin N → EndoField E X}
  {W : Fin N → Set X}

/-- **From templates to structures**: solutions that are transverse with templates are
transverse. -/
theorem IsTransverseWith.isTransverseAt (h : IsTamedFamily w σ J J₀ i) {Λ : Family σ J J₀ (range i)}
    {ρ : T → BareMap (range i) → ℝ} (hρ : IsMapContinuous σ J (range i) ρ)
    {D : Labels σ J (range i) Λ.number (Fin N → ℝ)} (hg : Λ.IsGivenBy O ρ R W D) {t : T}
    {u : BareMap (range i)} (hρu : 0 < ρ t u) {C : Set (BareMap (range i))}
    {G : (u.carrier → E) → Prop} (hu : IsTransverseWith Λ R D O t u C G) :
    IsTransverseAt Λ D O t u C G := by
  obtain ⟨m, R', κ, hκ, hu⟩ := hu
  refine ⟨m, fun k e => movedField (R' k) (J₀ (t + e.1)) (κ t u + e.2), fun s v => κ s v - κ t u,
    fun s v P => (hκ s v P).sub_const _, sub_self _, fun k hk => ?_⟩
  obtain ⟨⟨W', hW⟩, hD, d, r, y, v, θ, hθ, hv, B, hB, hB', hG⟩ := hu k hk
  refine ⟨fun P => ?_, ?_, d, r, y, v, θ, hθ, fun hS => ?_, B, hB, ?_, hG⟩
  · -- the branches near `u`
    have h1 : ∀ᶠ x in D.near t u k P, 0 < ρ x.1.1 x.1.2.1 :=
      (tendsto_fst.mono_left inf_le_left).eventually ((hρ t u P).eventually (lt_mem_nhds hρu))
    filter_upwards [hD P, h1] with x hx hρx hχ p
    rw [hg.branch_eq _ _ hρx, add_sub_cancel, add_sub_cancel]
    exact congrArg (conjugateStructure (E := E) _) (hx hχ p)
  · -- the support of the templates
    obtain ⟨K, hK, hKi, hRK⟩ := hW.isTemplate.exists_support
    choose K' hK' hKW hRK' using hW.exists_support
    refine ⟨K ∩ ⋃ j, K' j, hK.isClosed.inter (isClosed_iUnion_of_finite fun j => (hK' j).isClosed),
      hKi.mono_left inter_subset_left, fun x hx => ?_, .of_forall fun e x hx => movedField_eq
        fun j => .inr ?_⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hx.2
      exact (hKW j hj).2
    · by_contra h
      exact hx ⟨by_contra fun h' => h (hRK j x h'), mem_iUnion.2 ⟨j, by_contra fun h' =>
        h (hRK' j x h')⟩⟩
  · -- a velocity across the curve
    obtain ⟨p, -, hp⟩ := hv hS
    obtain ⟨x, hx⟩ := exists_notMem_range_curveDeriv (E := E)
      ((h.isLagrangianEmbedding t).2.1.trans (by simp)) u.toFun p
    obtain ⟨a, b, hb⟩ := hp x
    refine ⟨a, p, fun ⟨b', hb'⟩ => hx ⟨b + b', ?_⟩⟩
    rw [map_add, hb, hb', sub_add_cancel]
  · exact (funext fun z => by abel : (fun z => (y z).2 - (κ (t + (y z).1) (v z) - κ t u)) =
      fun z => κ t u + (y z).2 - κ (t + (y z).1) (v z)) ▸ hB'

end BareCurves
