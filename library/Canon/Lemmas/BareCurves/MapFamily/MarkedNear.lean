/-
Holomorphic maps near one of a family with marked points are in the family.
-/
import Canon.Lemmas.BareCurves.ApproachGraph
import Canon.Lemmas.BareCurves.MapFamily.Marked
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicMaps

/-!
# Maps near a family with marked points

Let a holomorphic map be near one of a family with marked points, off finitely many points of its
domain.  Then it is isomorphic to a near map of the family with the same marks.

## Main result

* `BareCurves.IsMarkedFamily.eventually_exists_mem`
-/

open Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- A condition near the diagonal and near the graph of a map `w` holds there uniformly. -/
theorem exists_nhdsSet_diagonal_graph {P S X : Type*} [TopologicalSpace P] [TopologicalSpace S]
    [CompactSpace S] [T2Space S] [TopologicalSpace X] {w : S → X} (hw : Continuous w) {e₀ : P}
    {R : P → S → S → X → Prop}
    (h : ∀ p, ∀ᶠ z : P × S × S × X in 𝓝 (e₀, p, p, w p), R z.1 z.2.1 z.2.2.1 z.2.2.2) :
    ∃ D ∈ 𝓝ˢ (diagonal S), ∃ U : Set (S × X), IsOpen U ∧ (∀ p, (p, w p) ∈ U) ∧
      ∀ᶠ e in 𝓝 e₀, ∀ p p' x, (p, p') ∈ D → (p', x) ∈ U → R e p p' x := by
  have hD : IsCompact (diagonal S) := isClosed_diagonal.isCompact
  have hΓ : IsCompact (range fun p => (p, w p)) := isCompact_range (continuous_id.prodMk hw)
  have h1 : ∀ᶠ z : P × (S × S) × S × X in
      𝓝 e₀ ×ˢ 𝓝ˢ (diagonal S) ×ˢ 𝓝ˢ (range fun p => (p, w p)),
        z.2.1.2 = z.2.2.1 → R z.1 z.2.1.1 z.2.1.2 z.2.2.2 := by
    rw [← hD.nhdsSet_prod_eq hΓ, ← nhdsSet_singleton,
      ← isCompact_singleton.nhdsSet_prod_eq (hD.prod hΓ), eventually_nhdsSet_iff_forall]
    rintro ⟨e, ⟨p, p'⟩, _⟩ ⟨he, hp, q, rfl⟩
    obtain rfl : e = e₀ := he
    obtain rfl : p = p' := hp
    by_cases hpq : p = q
    · subst hpq
      have h2 : Continuous fun z : P × (S × S) × S × X => (z.1, z.2.1.1, z.2.1.2, z.2.2.2) := by
        fun_prop
      filter_upwards [(h2.tendsto (e, (p, p), (p, w p))).eventually (h p)] with z hz _ using hz
    · filter_upwards [(isClosed_eq (f := fun z : P × (S × S) × S × X => z.2.1.2)
        (g := fun z => z.2.2.1) (by fun_prop) (by fun_prop)).isOpen_compl.mem_nhds hpq]
        with z hz hz' using absurd hz' hz
  obtain ⟨O, hO, N, hN, h2⟩ := mem_prod_iff.1 h1
  obtain ⟨D, hD', V, hV, h3⟩ := mem_prod_iff.1 hN
  obtain ⟨U, hU, hΓU, hUV⟩ := mem_nhdsSet_iff_exists.1 hV
  refine ⟨D, hD', U, hU, fun p => hΓU ⟨p, rfl⟩, ?_⟩
  filter_upwards [hO] with e he p p' x hp hx
  exact h2 (mk_mem_prod he (h3 (mk_mem_prod hp (hUV hx)))) rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]
  {K F : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {J' : P → S → EndoField E X} {Q : Set S} {r : ℝ}
  {j : K → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {y : K × F → P}
  {w : K × F → S → X} {H : S → X → EuclideanSpace ℝ (Fin 2)} {x : K × F} [T2Space X]
  [CompactSpace S]
  (h : IsMarkedFamily i J' Q r j y w H) (hx : x ∈ ball 0 r) (v : BareMap (range i))
  (θ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier) (hθ : Straightens (j x.1) θ) (hv : v.toFun ∘ θ = w x)
  {O : Set (K × F)} (hO : O ∈ 𝓝 x) {D : Set (S × S)} (hD : D ∈ 𝓝ˢ (diagonal S))
  (A : Finset v.carrier)

include h hx hθ hv hO hD

/-- A solution near one of the family is isomorphic to a near one, by a map with given values on
`Q`. -/
private theorem exists_eventually_mem : ∃ D' ∈ 𝓝ˢ (diagonal S),
    ∀ᶠ q in 𝓝 (y x) ×ˢ v.exactApproach A,
      ∀ θ' : v.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.1.carrier, ⇑θ' = q.2.2 →
      q.2.1.IsHolomorphic (fun x => J' q.1 (θ.symm (θ'.symm x))) → ∀ s : S → q.2.1.carrier,
        (∀ p ∈ Q, (p, θ.symm (θ'.symm (s p))) ∈ D') → ∃ x' ∈ O, y x' = q.1 ∧
          ∃ e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.1.carrier, Straightens (j x'.1) e ∧ q.2.1.toFun ∘ e = w x' ∧
            (∀ p ∈ Q, e p = s p) ∧ ∀ p, (p, θ.symm (θ'.symm (e p))) ∈ D := by
  obtain ⟨D₂, hD₂, h1⟩ := h.isSolutionFamily.exists_mem x hx O hO
  rw [nhds_prod_eq] at h1
  obtain ⟨O₁, hO₁, N, hN, h1⟩ := mem_prod_iff.1 h1
  have hw : Continuous (w x) := (h.isSolutionFamily.isMapSolution x hx).contMDiff.continuous
  obtain ⟨D₁, hD₁, U, hU, hUw, h2⟩ := exists_nhdsSet_diagonal_graph (e₀ := y x)
    (R := fun e p p' z => (p, z) ∈ D₂ ∧ J' e p z = J' e p' z ∧
      (J' e p' z).comp (J' e p' z) = -ContinuousLinearMap.id ℝ _) hw fun p => by
    have h3 : Continuous fun z : P × S × S × X => (z.1, z.2.1, z.2.2.2) := by fun_prop
    have h4 : Continuous fun z : P × S × S × X => (z.1, z.2.2.1, z.2.2.2) := by fun_prop
    obtain ⟨N', hN', hJ, -⟩ := (h.isSheetFamily x hx).1 p
    filter_upwards [(h3.tendsto (y x, p, p, w x p)).eventually ((h.isSheetFamily x hx).2 p),
      (h4.tendsto (y x, p, p, w x p)).eventually ((h.isSheetFamily x hx).2 p),
      ((continuous_snd.comp h3).tendsto (y x, p, p, w x p)).eventually
        (nhds_le_nhdsSet (mem_range_self p) hD₂),
      (continuous_fst.tendsto (y x, p, p, w x p)).eventually hN'] with z hz hz' hzD hzN
    refine ⟨hzD, hz.trans hz'.symm, ?_⟩
    rw [show J' z.1 z.2.2.1 z.2.2.2 = J' z.1 p z.2.2.2 from hz']
    exact (hJ z.1 hzN).comp_self _
  have hx1 : x.1 ∈ ball (0 : K) r :=
    mem_ball_zero_iff.2 ((norm_fst_le x).trans_lt (mem_ball_zero_iff.1 hx))
  obtain ⟨W, hW, hAW, D', hD', h3⟩ := h.isSlice.exists_map x.1 hx1 θ hθ O₁ hO₁ A A.finite_toSet
    (D₁ ∩ D) (inter_mem hD₁ hD)
  have hc : Continuous fun z : v.carrier × X => (θ.symm z.1, z.2) :=
    (θ.symm.continuous.comp continuous_fst).prodMk continuous_snd
  have h4 : ∀ᶠ q in v.exactApproach A, BareMap.IsExactOff W univ q.2 :=
    mem_iInf_of_mem W (mem_iInf_of_mem ⟨hW, hAW⟩ (mem_iInf_of_mem univ
      (mem_iInf_of_mem ⟨isOpen_univ, fun _ => mem_univ _⟩ (mem_principal_self _))))
  have h5 (p : v.carrier) : (θ.symm p, v.toFun p) ∈ U := by
    have h6 := hUw (θ.symm p)
    rwa [← hv, comp_apply, θ.apply_symm_apply] at h6
  refine ⟨D', hD', ?_⟩
  filter_upwards [prod_mem_prod (inter_mem hN h2) (inter_mem h4
    (eventually_forall_mem_of_approach v A (hU.preimage hc) h5))]
    with ⟨e, v', ψ⟩ ⟨⟨he, he'⟩, hc, hg⟩ θ' hψ hv' s hs
  obtain ⟨m, hm, e₁, he₁, hes, heD⟩ := h3 θ' s (hc.1.imp fun _ h => ⟨h.1, hψ ▸ h.2.2⟩) hs
  have h6 (p : S) := he' p (θ.symm (θ'.symm (e₁ p))) (v'.toFun (e₁ p)) (heD p).1 (by
    have h7 := hg θ'.toHomeomorph hψ (θ'.symm (e₁ p))
    rwa [show θ'.toHomeomorph (θ'.symm (e₁ p)) = e₁ p from θ'.apply_symm_apply _] at h7)
  have h7 : IsMapSolution (range i) (J' e) (j m) (v'.toFun ∘ e₁) := by
    refine ⟨hv'.1.comp e₁.contMDiff, fun p hp => v'.mapsTo_boundary
      ((BorderedRiemannSurface.apply_mem_boundary_iff e₁ p).2 hp), fun p b => ?_⟩
    rw [curveDeriv_comp]
    refine (congrArg (curveDeriv (E := E) v'.toFun (e₁ p)) (he₁ p b)).trans ?_
    exact (hv'.curveDeriv_turn (h6 p).2.2 _).trans
      (congrArg (fun L : E →L[ℝ] E => L _) (h6 p).2.1.symm)
  obtain ⟨a, ha, hya, hwa⟩ := h1 (mk_mem_prod hm he) _ h7 fun p => (h6 p).1
  exact ⟨(m, a), ha, hya, e₁, he₁, hwa.symm, hes, fun p => (heD p).2⟩

/-- **A solution near one of the family** is isomorphic to a near one with the same marks. -/
theorem IsMarkedFamily.eventually_exists_mem : ∀ᶠ q in 𝓝 (y x) ×ˢ v.exactApproach A,
    ∀ θ' : v.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.1.carrier, ⇑θ' = q.2.2 →
      q.2.1.IsHolomorphic (fun x => J' q.1 (θ.symm (θ'.symm x))) →
        ∃ x' ∈ O, y x' = q.1 ∧ (∀ p ∈ Q, H p (w x' p) = H p (w x p)) ∧
          ∃ e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.1.carrier, Straightens (j x'.1) e ∧
            q.2.1.toFun ∘ e = w x' ∧ ∀ p, (p, θ.symm (θ'.symm (e p))) ∈ D := by
  obtain ⟨D', hD', h1⟩ := exists_eventually_mem h hx v θ hθ hv hO hD A
  obtain ⟨D₁, hD₁, U, hU, hUS, h2⟩ := exists_nhdsSet_diagonal_graph (e₀ := ())
    (R := fun _ p _ z => (p, z) ∈ D') (continuous_id (X := S)) fun p => by
    have h3 : Continuous fun z : Unit × S × S × S => (z.2.1, z.2.2.2) := by fun_prop
    exact (h3.tendsto ((), p, p, p)).eventually (nhds_le_nhdsSet (mem_diagonal p) hD')
  have h2 := h2.self_of_nhds
  have hO' : {x' | ∀ q ∈ Q, ∃ p ∈ {p | (q, p) ∈ D₁}, H q (w x' p) = H q (w x q)} ∈ 𝓝 x :=
    (h.finite.eventually_all).2 fun q hq => h.isMarking.eventually_exists_eq q hq x hx _
      ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (nhds_le_nhdsSet (mem_diagonal q) hD₁))
  have hU' : U ∈ 𝓝ˢ (diagonal S) := hU.mem_nhdsSet.2 (diagonal_subset_iff.2 hUS)
  obtain ⟨D'', hD'', h3⟩ := exists_eventually_mem h hx v θ hθ hv hO' hU' A
  filter_upwards [h1, h3] with q h1 h3 θ' hθ' hq
  obtain ⟨x₁, hx₁, -, e₁, -, he₁, -, heU⟩ := h3 θ' hθ' hq (θ' ∘ θ) fun p _ => by
    simpa using subset_of_mem_nhdsSet hD'' (mem_diagonal p)
  choose! p hp hpH using hx₁
  obtain ⟨x₂, hx₂, hy, e₂, he, he₂, hes, heD⟩ := h1 θ' hθ' hq (e₁ ∘ p) fun a ha =>
    h2 _ _ _ (hp a ha) (heU (p a))
  refine ⟨x₂, hx₂, hy, fun a ha => ?_, e₂, he, he₂, heD⟩
  rw [← hpH a ha, ← he₁, ← he₂, comp_apply, comp_apply, hes a ha, comp_apply]

end BareCurves
