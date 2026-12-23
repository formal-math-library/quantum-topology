/-
The support of a small perturbation may be cut to a compact set.
-/
import Canon.Lemmas.BareCurves.Chain.Move
import Canon.Lemmas.BareCurves.CutStructure
import Canon.Lemmas.BareCurves.NearComponents
import Canon.Lemmas.BareCurves.UniqueWeight
import Canon.Lemmas.FurtherProofs.SkeinCount.ConstantPerturbation

/-!
# Perturbations that are cut off

All solutions of a small perturbation lie in one compact set.  So the perturbation may be cut off
outside of this set: the solutions and their weights stay.

## Main definition

* `BareCurves.Family.cut`: the perturbation, cut off by a function.

## Main result

* `BareCurves.exists_forall_exists_cut`: the support of a small perturbation may be cut to a compact
  set.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

section Cut

variable {L : Set X} {δ : ℝ} {θ : X → ℝ} (Λ : StaticFamily σ J L)
  (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 4)
  (hΛ : Λ.IsSmall δ) (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ θ) (hθ' : ∀ x, θ x ∈ Icc (0 : ℝ) 1)

/-- **The perturbation** `Λ`, cut off by the function `θ`. -/
def Family.cut : StaticFamily σ J L where
  number := Λ.number
  number_pos := Λ.number_pos
  branch t u k p := cutStructure J θ (Λ.branch t u k p)
  comp_self t u k p x := cutStructure_comp_self hJ hδ hδ' (hΛ t u k p x) (hθ' x) hσ
  contMDiff t u k q := contMDiffAt_cutStructure (hθ q.2) hJ (Λ.contMDiff t u k q)
    (isUnit_add_of_isWithin hJ hσ hδ hδ' (hΛ t u k q.1 q.2))
    (isUnit_one_add_cutCoefficient hJ hδ hδ' (hΛ t u k q.1 q.2) (hθ' q.2) hσ)
  exists_support := by
    obtain ⟨K, hK, hKL, h⟩ := Λ.exists_support
    exact ⟨K, hK, hKL, fun t u k p x hx => cutStructure_eq_left (.inr (h t u k p x hx))⟩
  continuity t u P O hO hPO K hK ε hε := by
    have h1 := eventually_all.2 fun k => eventually_forall_isWithin_conjugateStructure hJ hσ
      (A := fun _ => J) (B := fun p => cutCoefficient J θ (Λ.branch t u k p))
      (hO.isClosed_compl.isCompact.prod hK)
      (fun q _ => (hJ.contMDiff q.2).comp q contMDiffAt_snd)
      (fun q _ => contMDiffAt_cutCoefficient (hθ q.2) hJ (Λ.contMDiff t u k q)
        (isUnit_add_of_isWithin hJ hσ hδ hδ' (hΛ t u k q.1 q.2)))
      (fun q _ => isUnit_one_add_cutCoefficient hJ hδ hδ' (hΛ t u k q.1 q.2) (hθ' q.2) hσ) hε
    obtain ⟨ε', h1, hε'⟩ := (h1.and self_mem_nhdsWithin).exists
    have hε' : 0 < ε' := hε'
    filter_upwards [Λ.continuity t u P O hO hPO K hK (min (1 / 4) (ε' / 2)) (by positivity)]
      with q ⟨τ, hτ⟩
    have h2 (k p x) := isUnit_one_add_cutCoefficient hJ hδ hδ' (hΛ q.1 q.2.1 k p x) (hθ' x) hσ
    refine ⟨τ, fun k p hp x hx => h1 k (p, x) ⟨hp, hx⟩ _ _ (h2 (τ k) (q.2.2 p) x)
      (isWithin_self hσ _ x _) (isWithin_mono hσ (by positivity) ?_ (isWithin_cutCoefficient hJ hσ
        (by positivity) (min_le_left _ _) (isWithin_mono hσ hδ hδ' (hΛ _ _ k p x))
          (hτ k p hp x hx) (hθ' x)))⟩
    linarith [min_le_right (1 / 4) (ε' / 2)]

/-- The cut perturbation is small. -/
theorem Family.isSmall_cut : (Λ.cut hJ hσ hδ hδ' hΛ hθ hθ').IsSmall (2 * δ) := fun t u k p x =>
  isWithin_cutStructure hJ hδ hδ' (hΛ t u k p x) (hθ' x) hσ

/-- The branches do not change where the function is one. -/
theorem Family.cut_branch_eq {x : X} (hx : θ x = 1) (u : BareMap L) (k : Fin Λ.number)
    (p : u.carrier) : (Λ.cut hJ hσ hδ hδ' hΛ hθ hθ').branch () u k p x = Λ.branch () u k p x :=
  cutStructure_eq_right hJ hσ hδ hδ' (hΛ () u k p x) (Λ.comp_self () u k p x) hx

end Cut

variable [T2Space X] [SecondCountableTopology X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop} {K : Set X}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {a ε₀ : ℝ}

/-- **The support of a small perturbation may be cut** to a compact set; the solutions and their
weights stay. -/
theorem exists_forall_exists_cut (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
    (hK : IsCompact K) (hε₀ : 0 < ε₀) (hA : IsConfined σ J 𝒜 n K a ε₀) :
    ∃ C, IsCompact C ∧ ∀ δ > 0, ∃ ε > 0, ∀ Λ : StaticFamily σ J (range i), Λ.IsSmall ε →
      ∃ Λ' : StaticFamily σ J (range i), Λ'.IsSmall δ ∧
        (∃ C' ⊆ C, IsCompact C' ∧ Disjoint C' (range i) ∧
          ∀ u k p, ∀ x ∉ C', Λ'.branch () u k p x = J x) ∧
        Λ'.solutions 𝒜 n () = Λ.solutions 𝒜 n () ∧
        ∀ u ∈ Λ.solutions 𝒜 n (), ∀ w, HasWeight closes Λ () u w → HasWeight closes Λ' () u w := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := X) 𝓘(ℝ, E)
  obtain ⟨C, hC, hKC⟩ := exists_compact_superset hK
  obtain ⟨θ, hθ1, hθ0, hθ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, E)
    hK.isClosed hKC
  have hθK {x : X} (hx : x ∈ K) : ∀ᶠ y in 𝓝 x, θ y = 1 := eventually_nhdsSet_iff_forall.1 hθ1 x hx
  refine ⟨C, hC, fun δ hδ => ?_⟩
  obtain ⟨ε, hε, hε', h1, h2⟩ : ∃ ε > 0, ε ≤ 1 / 4 ∧ 2 * ε ≤ δ ∧ 2 * ε ≤ ε₀ :=
    ⟨min (1 / 4) (min (δ / 2) (ε₀ / 2)), by positivity, min_le_left _ _, by
      linarith [min_le_right (1 / 4) (min (δ / 2) (ε₀ / 2)), min_le_left (δ / 2) (ε₀ / 2)], by
      linarith [min_le_right (1 / 4) (min (δ / 2) (ε₀ / 2)), min_le_right (δ / 2) (ε₀ / 2)]⟩
  refine ⟨ε, hε, fun Λ hΛ => ?_⟩
  let Λ' := Λ.cut hJ hσ hε.le hε' hΛ θ.contMDiff hθ
  have hΛ' : Λ'.IsSmall (2 * ε) := Λ.isSmall_cut hJ hσ hε.le hε' hΛ θ.contMDiff hθ
  have key {Λ₁ : StaticFamily σ J (range i)} (h : Λ₁.IsSmall (2 * ε)) {u : BareMap (range i)}
      (hu : u ∈ Λ₁.solutions 𝒜 n ()) (p : u.carrier) : u.toFun p ∈ K := by
    obtain ⟨⟨k, hk⟩, hχ, hu⟩ := hu
    exact (hA u _ (fun p => isWithin_mono hσ (by positivity) h2 (h () u k p _)) hk hχ hu).1 p
  have heq {u : BareMap (range i)} (hu : ∀ p, u.toFun p ∈ K) (k : Fin Λ.number) :
      u.IsHolomorphic (Λ'.branch () u k) ↔ u.IsHolomorphic (Λ.branch () u k) :=
    isHolomorphic_congr fun p => Λ.cut_branch_eq hJ hσ hε.le hε' hΛ θ.contMDiff hθ
      (hθK (hu p)).self_of_nhds u k p
  have hsol : Λ'.solutions 𝒜 n () = Λ.solutions 𝒜 n () := by
    refine Set.ext fun u => ⟨fun hu => ?_, fun hu => ?_⟩
    · exact ⟨hu.1.imp fun k => (heq (key hΛ' hu) k).1, hu.2⟩
    · exact ⟨hu.1.imp fun k => (heq (key (fun t u k p x => isWithin_mono hσ hε.le (by linarith)
        (hΛ t u k p x)) hu) k).2, hu.2⟩
  refine ⟨Λ', fun t u k p x => isWithin_mono hσ (by positivity) h1 (hΛ' t u k p x), ?_, hsol, ?_⟩
  · obtain ⟨C', hC', hCL, h3⟩ := Λ.exists_support
    refine ⟨C ∩ C', inter_subset_left, hC.inter_right hC', hCL.mono_left inter_subset_right,
      fun u k p x hx => cutStructure_eq_left ?_⟩
    by_cases hx' : x ∈ C
    · exact .inr (h3 () u k p x fun h => hx ⟨hx', h⟩)
    · exact .inl (hθ0 x hx')
  · classical
    intro u hu w hw
    have hu' := key (fun t u k p x => isWithin_mono hσ hε.le (by linarith) (hΛ t u k p x)) hu
    obtain ⟨J', s, ⟨hJ', O, huO, hO, hOJ⟩, hs, rfl⟩ := hw.exists_eq
    have := ChartedSpace.locallyConnectedSpace E X
    set U : Set X := ⋃ p, connectedComponent (u.toFun p) with hU
    have hU' : IsClopen U := isClopen_iUnion_connectedComponent u.toFun
    have hA' (k) (hk : u.IsHolomorphic (Λ.branch () u k)) :
        IsAlmostComplexStructure (U.piecewise (J' k ()) J) :=
      isAlmostComplexStructure_piecewise hU' (hJ' k hk).self_of_nhds hJ
    have hA'' (k) (hk : u.IsHolomorphic (Λ.branch () u k)) (x) :
        IsWithin σ J ε x (U.piecewise (J' k ()) J x) (J x) := by
      by_cases hx : x ∈ U
      · obtain ⟨p, hp⟩ := mem_iUnion.1 hx
        rw [piecewise_eq_of_mem _ _ _ hx, ← (hs k hk).1 p x hp]
        exact hΛ () u k p x
      · rw [piecewise_eq_of_notMem _ _ _ hx]
        exact isWithin_mono hσ le_rfl hε.le (isWithin_self hσ _ x _)
    refine ⟨fun k _ => cutStructure J θ (U.piecewise (J' k ()) J), s,
      ⟨fun k hk => .of_forall fun _ => isAlmostComplexStructure_cutStructure hJ hσ hε.le hε'
        (hA' k ((heq hu' k).1 hk)) (hA'' k ((heq hu' k).1 hk)) θ.contMDiff hθ,
      O ∩ {q | ⋃ p, connectedComponent (q.2.toFun p) = U}, ⟨huO, hU.symm⟩, fun q hq P => ?_,
      fun q hq => (hOJ q hq.1).imp fun π hπ k hk p x hx => ?_⟩,
      hu.1.imp fun k => (heq hu' k).2, fun k hk => ?_, ?_⟩
    · filter_upwards [hO q hq.1 P, tendsto_snd.eventually
        (mem_inf_of_left (eventually_iUnion_connectedComponent q.2 P))] with q' h1 h2
      exact ⟨h1, h2.trans hq.2⟩
    · have hx' : x ∈ U := hq.2 ▸ mem_iUnion.2 ⟨p, hx⟩
      have h3 : Λ.branch q.1 q.2 (π k) p x = U.piecewise (J' k ()) J x :=
        (hπ k ((heq hu' k).1 hk) p x hx).trans (piecewise_eq_of_mem _ _ _ hx').symm
      show cutStructure J θ (Λ.branch q.1 q.2 (π k) p) x = _
      simp only [cutStructure, cutCoefficient, h3]
      rfl
    · have hk' := (heq hu' k).1 hk
      refine (hs k hk').2.congr ?_
      filter_upwards [hθ1.filter_mono (nhdsSet_mono (range_subset_iff.2 hu')),
        hU'.isOpen.mem_nhdsSet.2 (range_subset_iff.2 fun p => mem_iUnion.2
          ⟨p, mem_connectedComponent⟩)] with x hx hx'
      exact (cutStructure_eq_right hJ hσ hε.le hε' (hA'' k hk' x) ((hA' k hk').comp_self x)
        hx).trans (piecewise_eq_of_mem _ _ _ hx')
    · exact congrArg (fun m : ℤ => (m : ℚ) / Λ.number) (finsum_congr fun k =>
        finsum_congr_Prop (propext (heq hu' k).symm) fun _ => rfl)

end BareCurves
