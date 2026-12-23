/-
Lemmas only: surfaces near a given one, with their tangent planes.
-/
import Canon.Lemmas.BareCurves.Hits
import Canon.Lemmas.BareCurves.Linear.Turn
import Canon.Lemmas.BareCurves.Surfaces
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.ClosedTerm

/-!
# Surfaces near a given one

## Main results

* `BareCurves.tendsto_nearTangent_iff`: surfaces tend to `u` with their tangent planes if and only
  if they do so locally.
* `BareCurves.tendsto_nearTangent`: the members of a smooth family do.
* `BareCurves.eventually_hasComplexPlaneAt`: near a holomorphic immersion, complex tangent planes
  have the right orientation.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

section Manifold

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- Surfaces tend to `u` with their tangent planes if and only if they do so locally. -/
theorem tendsto_nearTangent_iff {T : Type*} {l : Filter T} {f : T → S → X} {u : S → X}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) : Tendsto f l (nearTangent E u) ↔
      TendsC1 (𝓡∂ 2) 𝓘(ℝ, E) l f u univ := by
  have : LocallyCompactSpace (TangentBundle (𝓡∂ 2) S) :=
    Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2).tangent
  simp only [nearTangent, tendsto_iInf, tendsto_principal]
  refine ⟨fun h ξ _ V hV => ?_, fun h q hq => ?_⟩
  · obtain ⟨V', hVV, hV', hξ⟩ := mem_nhds_iff.1 hV
    obtain ⟨K, hK, hξK, hKV⟩ := exists_compact_subset
      (hV'.preimage (hu.continuous_tangentMap (by simp))) hξ
    exact mem_map.2 (mem_of_superset (prod_mem_prod (h (K, V') ⟨hK, hV', hKV⟩)
      (mem_interior_iff_mem_nhds.1 hξK)) fun q hq => hVV (hq.1 hq.2))
  · have h1 := hq.1.mem_prod_nhdsSet_of_forall fun ξ hξ =>
      h ξ (mem_univ _) (hq.2.1.mem_nhds (hq.2.2 hξ))
    exact eventually_prod_principal_iff.1 (prod_mono le_rfl principal_le_nhdsSet h1)

/-- The members of a smooth family tend to each other with their tangent planes. -/
theorem tendsto_nearTangent {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {w : P → S → X}
    {O : Set P} {e₀ : P} (hO : O ∈ 𝓝 e₀) (hw : ContMDiffOn (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun q : P × S => w q.1 q.2) (O ×ˢ univ)) : Tendsto w (𝓝 e₀) (nearTangent E (w e₀)) := by
  have hs {e : P} (he : O ∈ 𝓝 e) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (w e) := fun p =>
    (hw.contMDiffAt (x := (e, p)) (prod_mem_nhds he univ_mem)).comp p
      (contMDiffAt_const.prodMk contMDiffAt_id)
  rw [tendsto_nearTangent_iff (hs hO)]
  intro ξ _
  obtain ⟨O', hO'O, hO', he⟩ := mem_nhds_iff.1 hO
  have hU := (hO'.prod (isOpen_univ (X := S)))
  have h1 := (hw.mono (prod_mono_left hO'O)).continuousOn_tangentMapWithin (by simp)
    hU.uniqueMDiffOn
  let g (q : P × TangentBundle (𝓡∂ 2) S) : TangentBundle (𝓘(ℝ, P).prod (𝓡∂ 2)) (P × S) :=
    (equivTangentBundleProd 𝓘(ℝ, P) P (𝓡∂ 2) S).symm (⟨q.1, 0⟩, q.2)
  have hg : Continuous g := by
    refine (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp ?_
    exact ((Bundle.contMDiff_zeroSection (IB := 𝓘(ℝ, P)) (n := 0) ℝ
      (TangentSpace 𝓘(ℝ, P) (M := P))).continuous.comp continuous_fst).prodMk continuous_snd
  have h2 : ContinuousAt (fun q => tangentMapWithin (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E)
      (fun q : P × S => w q.1 q.2) (O' ×ˢ univ) (g q)) (e₀, ξ) :=
    (h1.continuousAt ((hU.preimage (FiberBundle.continuous_proj _ _)).mem_nhds
      ⟨he, mem_univ _⟩)).comp (f := g) hg.continuousAt
  have h3 {q : P × TangentBundle (𝓡∂ 2) S} (hq : q.1 ∈ O') :
      tangentMapWithin (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) (fun q : P × S => w q.1 q.2) (O' ×ˢ univ)
        (g q) = tangentMap (𝓡∂ 2) 𝓘(ℝ, E) (w q.1) q.2 := by
    have h4 : MDifferentiableAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) (fun q : P × S => w q.1 q.2)
        (q.1, q.2.1) := (hw.contMDiffAt (prod_mem_nhds (mem_of_superset (hO'.mem_nhds hq) hO'O)
          univ_mem)).mdifferentiableAt (by simp)
    have h5 := mfderiv_comp q.2.1 h4 (f := fun p : S => (q.1, p))
      ((mdifferentiableAt_const (c := q.1)).prodMk mdifferentiableAt_id)
    rw [tangentMapWithin, mfderivWithin_of_isOpen hU ⟨hq, mem_univ _⟩]
    have h6 := h5.trans (congrArg _ (mfderiv_prod_right (I := 𝓘(ℝ, P)) (I' := 𝓡∂ 2)))
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E =>
      (⟨w q.1 q.2.1, L q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) h6.symm
  rw [ContinuousAt, h3 he, nhds_prod_eq] at h2
  refine h2.congr' (mem_of_superset (prod_mem_prod (hO'.mem_nhds he) univ_mem) fun q hq => h3 hq.1)

end Manifold

/-- A complex line that is close to an oriented one has the same orientation. -/
private theorem exists_pos_of_independent {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] E} {J : E →L[ℝ] E}
    (hJ : ∀ v, J (J v) = -v) (hD : ∀ v, J (D v) ∈ range D) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : LinearIndependent ℝ ![D x, D (turn x)])
    (hc : ∀ a c : ℝ, J (D x) = a • D x + c • D (turn x) → 0 < c) :
    Function.Injective D ∧ ∀ v, v ≠ 0 → ∃ v', J (D v) = D v' ∧ 0 < v 1 * v' 0 - v 0 * v' 1 := by
  have hx0 : x ≠ 0 := fun h => hx.ne_zero 0 (by simp [h])
  have hx1 : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    rw [← Fin.sum_univ_two fun k => x k ^ 2, ← EuclideanSpace.real_norm_sq_eq]
    positivity
  have h1 (v : EuclideanSpace ℝ (Fin 2)) : ∃ a b : ℝ, v = a • x + b • turn x :=
    ⟨(v 0 * x 0 + v 1 * x 1) / (x 0 ^ 2 + x 1 ^ 2),
      (v 0 * x 1 - v 1 * x 0) / (x 0 ^ 2 + x 1 ^ 2), by
        ext k
        fin_cases k <;> simp [turn] <;> field_simp <;> ring⟩
  have hi : Function.Injective D := (injective_iff_map_eq_zero D).2 fun v hv => by
    obtain ⟨a, b, rfl⟩ := h1 v
    rw [map_add, map_smul, map_smul] at hv
    obtain ⟨rfl, rfl⟩ := LinearIndependent.pair_iff.1 hx a b hv
    simp
  refine ⟨hi, fun v hv => ?_⟩
  obtain ⟨x', hx'⟩ := hD x
  obtain ⟨a, c, rfl⟩ := h1 x'
  have hc0 := hc a c (by rw [← hx', map_add, map_smul, map_smul])
  obtain ⟨α, β, rfl⟩ := h1 v
  obtain ⟨t, rfl⟩ : ∃ t, β = c * t := ⟨β / c, by field_simp⟩
  obtain ⟨s, rfl⟩ : ∃ s, α = s + a * t := ⟨α - a * t, by ring⟩
  refine ⟨s • (a • x + c • turn x) - t • x, ?_, ?_⟩
  · have h2 : (s + a * t) • x + (c * t) • turn x = s • x + t • (a • x + c • turn x) := by module
    rw [h2, map_add, map_smul, map_smul, hx', map_add, map_smul, map_smul, hJ, map_sub, map_smul,
      map_smul, hx', smul_neg, sub_eq_add_neg]
  · have h2 : 0 < s ^ 2 + t ^ 2 := by
      by_contra! h
      obtain rfl : s = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
      obtain rfl : t = 0 := by nlinarith [sq_nonneg t]
      simp at hv
    have h3 := mul_pos hc0 (mul_pos h2 hx1)
    refine h3.trans_eq ?_
    simp [turn]
    ring

section Near

variable [BorderedRiemannSurface S] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {J' : P → EndoField E X} {e₀ : P} {u : S → X}

/-- The vectors that are constant in a chart vary continuously. -/
private theorem tendsto_tangentCoordChange (p : S) (b : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun q => (⟨q, tangentCoordChange (𝓡∂ 2) p q q b⟩ : TangentBundle (𝓡∂ 2) S)) (𝓝 p)
      (𝓝 ⟨p, b⟩) := by
  let e := trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) p
  have hp : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  have h1 := (e.toOpenPartialHomeomorph.continuousAt_symm (x := (p, b)) (by simp [e])).tendsto.comp
    (continuousAt_id.prodMk continuousAt_const : ContinuousAt (fun q => (q, b)) p).tendsto
  have h2 {q} (hq : q ∈ (extChartAt (𝓡∂ 2) p).source) :
      e.toOpenPartialHomeomorph.symm (q, b) = ⟨q, tangentCoordChange (𝓡∂ 2) p q q b⟩ := by
    have h3 : e ⟨q, tangentCoordChange (𝓡∂ 2) p q q b⟩ = (q, b) := by
      refine Prod.ext rfl (Eq.trans ?_ (tangentCoordChange_self (v := b) hq))
      exact tangentCoordChange_comp ⟨⟨hq, mem_extChartAt_source q⟩, hq⟩
    rw [← h3]
    exact e.toOpenPartialHomeomorph.left_inv (by simpa [e] using hq)
  rw [h2 (mem_extChartAt_source p), tangentCoordChange_self (mem_extChartAt_source p)] at h1
  refine h1.congr' (mem_of_superset (extChartAt_source_mem_nhds (I := 𝓡∂ 2) p) fun q hq => h2 hq)

/-- Near a holomorphic curve the maps are oriented like holomorphic curves. -/
private theorem eventually_independent (hJ : IsSmoothFamily J' e₀)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {p : S}
    (hi : Function.Injective (curveDeriv (E := E) u p))
    (hh : ∀ v, curveDeriv (E := E) u p (turn v) = structureAt (J' e₀) (u p) (curveDeriv u p v)) :
    ∀ᶠ r in (𝓝 e₀ ×ˢ nearTangent E u) ×ˢ 𝓝 p, ∃ x, LinearIndependent ℝ
      ![curveDeriv (E := E) r.1.2 r.2 x, curveDeriv r.1.2 r.2 (turn x)] ∧ ∀ a c : ℝ,
        structureAt (J' r.1.1) (r.1.2 r.2) (curveDeriv r.1.2 r.2 x) =
          a • curveDeriv r.1.2 r.2 x + c • curveDeriv r.1.2 r.2 (turn x) → 0 < c := by
  set x₀ := u p with hx₀
  have hx := mem_extChartAt_source (I := 𝓘(ℝ, E)) x₀
  have h0 : TendsC1 (𝓡∂ 2) 𝓘(ℝ, E) (𝓝 e₀ ×ˢ nearTangent E u) Prod.snd u univ :=
    (tendsto_nearTangent_iff hu).1 tendsto_snd
  have h1 (b : EuclideanSpace ℝ (Fin 2)) : Tendsto (fun r : (P × (S → X)) × S =>
      tangentMap (𝓡∂ 2) 𝓘(ℝ, E) r.1.2 ⟨r.2, tangentCoordChange (𝓡∂ 2) p r.2 r.2 b⟩)
      ((𝓝 e₀ ×ˢ nearTangent E u) ×ˢ 𝓝 p) (𝓝 (tangentMap (𝓡∂ 2) 𝓘(ℝ, E) u ⟨p, b⟩)) :=
    (h0 ⟨p, b⟩ (mem_univ _)).comp
      (tendsto_fst.prodMk ((tendsto_tangentCoordChange p b).comp tendsto_snd))
  have h2 (z : E) : ContinuousAt (fun z : TangentBundle 𝓘(ℝ, E) X =>
      tangentCoordChange 𝓘(ℝ, E) z.1 x₀ z.1 z.2) ⟨x₀, z⟩ :=
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).continuousAt (by simp)).snd
  have h3 (b : EuclideanSpace ℝ (Fin 2)) : Tendsto (fun r : (P × (S → X)) × S =>
      tangentCoordChange 𝓘(ℝ, E) (r.1.2 r.2) x₀ (r.1.2 r.2)
        (curveDeriv r.1.2 r.2 (tangentCoordChange (𝓡∂ 2) p r.2 r.2 b)))
      ((𝓝 e₀ ×ˢ nearTangent E u) ×ˢ 𝓝 p) (𝓝 (curveDeriv u p b)) := by
    have h4 := (h2 (curveDeriv u p b)).tendsto.comp (h1 b)
    rwa [tangentCoordChange_self hx] at h4
  have hw : Tendsto (fun r : (P × (S → X)) × S => r.1.2 r.2) ((𝓝 e₀ ×ˢ nearTangent E u) ×ˢ 𝓝 p)
      (𝓝 x₀) :=
    ((FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E) (M := X))).tendsto _).comp (h1 0)
  let N := inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) Prod.snd Prod.snd
    (fun q : P × X => J' q.1 q.2) (e₀, x₀)
  have hN : ContinuousAt N (e₀, x₀) := by
    obtain ⟨O, hO, -, hJO⟩ := hJ
    exact ((contMDiffAt_hom_bundle _).1
      (hJO.contMDiffAt (x := (e₀, x₀)) (prod_mem_nhds hO univ_mem))).2.continuousAt
  have hNq {q : P × X} (h2 : q.2 ∈ (extChartAt 𝓘(ℝ, E) x₀).source) (a : E) :
      N q (tangentCoordChange 𝓘(ℝ, E) q.2 x₀ q.2 a) =
        tangentCoordChange 𝓘(ℝ, E) q.2 x₀ q.2 (structureAt (J' q.1) q.2 a) := by
    have h3 := mem_extChartAt_source (I := 𝓘(ℝ, E)) q.2
    have h4 : tangentCoordChange 𝓘(ℝ, E) x₀ q.2 q.2 (tangentCoordChange 𝓘(ℝ, E) q.2 x₀ q.2 a) =
        a := by
      rw [tangentCoordChange_comp ⟨⟨h3, h2⟩, h3⟩, tangentCoordChange_self h3]
    have h5 := inTangentCoordinates_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (x₀ := (e₀, x₀)) (x := q)
      Prod.snd Prod.snd (fun q : P × X => J' q.1 q.2) (by rwa [← extChartAt_source 𝓘(ℝ, E)])
        (by rwa [← extChartAt_source 𝓘(ℝ, E)])
    refine (congrArg (fun L : E →L[ℝ] E => L (tangentCoordChange 𝓘(ℝ, E) q.2 x₀ q.2 a)) h5).trans ?_
    exact congrArg (fun e => tangentCoordChange 𝓘(ℝ, E) q.2 x₀ q.2 (structureAt (J' q.1) q.2 e)) h4
  -- an area form that is positive on the complex line of the curve at `p`
  set A := structureAt (J' e₀) x₀
  set b := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hA (a : E) : A (A a) = -a := by
    obtain ⟨O, hO, hO', -⟩ := hJ
    exact congrArg (fun L : E →L[ℝ] E => L a) ((hO' e₀ (mem_of_mem_nhds hO)).comp_self x₀)
  have hNA (a : E) : N (e₀, x₀) a = A a := by
    have := hNq (q := (e₀, x₀)) hx a
    rwa [tangentCoordChange_self hx, tangentCoordChange_self hx] at this
  have hb : curveDeriv (E := E) u p b ≠ 0 := fun h => by
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) (hi (h.trans (map_zero _).symm))
    simp [b] at h3
  obtain ⟨f, hf⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hb
  let Q (x : E × E) : ℝ := f (A x.1) * f x.2 - f x.1 * f (A x.2)
  have hQ : Continuous Q := by fun_prop
  have hQ0 : 0 < Q (curveDeriv u p b, A (curveDeriv u p b)) := by
    have h4 : 0 < f (curveDeriv u p b) ^ 2 := by positivity
    simp only [Q, hA, map_neg]
    nlinarith [sq_nonneg (f (A (curveDeriv u p b)))]
  have h4 := ((hQ.tendsto _).comp ((h3 b).prodMk_nhds (h3 (turn b)))).eventually_const_lt
    ((hh b).symm ▸ hQ0)
  have hN' : Tendsto (fun r : (P × (S → X)) × S => N (r.1.1, r.1.2 r.2))
      ((𝓝 e₀ ×ˢ nearTangent E u) ×ˢ 𝓝 p) (𝓝 (N (e₀, x₀))) :=
    hN.tendsto.comp ((tendsto_fst.comp tendsto_fst).prodMk_nhds hw)
  have hN'' := (isBoundedBilinearMap_apply.continuous.tendsto _).comp (hN'.prodMk_nhds (h3 b))
  have h5 := ((hQ.tendsto _).comp ((h3 b).prodMk_nhds hN'')).eventually_const_lt
    ((hNA (curveDeriv u p b)).symm ▸ hQ0)
  filter_upwards [h4, h5, tendsto_snd.eventually (extChartAt_source_mem_nhds (I := 𝓡∂ 2) p),
    hw.eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x₀)] with r h4 h5 h6 h7
  simp only [Function.comp_apply] at h4 h5
  rw [tangentCoordChange_turn h6 (mem_extChartAt_source r.2)] at h4
  rw [hNq (q := (r.1.1, r.1.2 r.2)) h7] at h5
  set x := tangentCoordChange (𝓡∂ 2) p r.2 r.2 b
  set T := tangentCoordChange 𝓘(ℝ, E) (r.1.2 r.2) x₀ (r.1.2 r.2)
  refine ⟨x, LinearIndependent.pair_iff.2 fun s t h => ?_, fun a c h => ?_⟩
  · have h8 := congrArg T h
    rw [map_add, map_smul, map_smul, map_zero] at h8
    have h9 : t * Q (T (curveDeriv r.1.2 r.2 x), T (curveDeriv r.1.2 r.2 (turn x))) = 0 := by
      have h10 := congrArg (fun y => Q (T (curveDeriv r.1.2 r.2 x), y)) h8
      simp only [Q, map_add, map_smul, smul_eq_mul, map_zero] at h10 ⊢
      linarith
    obtain rfl := (mul_eq_zero.1 h9).resolve_right h4.ne'
    refine ⟨?_, rfl⟩
    have h10 := congrArg (fun y => Q (y, T (curveDeriv r.1.2 r.2 (turn x)))) h8
    simp only [Q, map_smul, smul_eq_mul, map_zero, zero_smul, add_zero] at h10
    refine (mul_eq_zero.1 (?_ : s * Q (T (curveDeriv r.1.2 r.2 x),
      T (curveDeriv r.1.2 r.2 (turn x))) = 0)).resolve_right h4.ne'
    simp only [Q]
    linarith
  · rw [h, map_add, map_smul, map_smul] at h5
    refine pos_of_mul_pos_left (?_ : 0 < c * Q (T (curveDeriv r.1.2 r.2 x),
      T (curveDeriv r.1.2 r.2 (turn x)))) h4.le
    simp only [Q, map_add, map_smul, smul_eq_mul] at h5 ⊢
    linarith

/-- Near a holomorphic immersion, each **complex tangent plane** has the right orientation. -/
theorem eventually_forall_hasComplexPlaneAt [CompactSpace S] (hJ : IsSmoothFamily J' e₀)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (hi : ∀ p, Function.Injective (curveDeriv (E := E) u p))
    (hh : ∀ p v, curveDeriv (E := E) u p (turn v) =
      structureAt (J' e₀) (u p) (curveDeriv u p v)) :
    ∀ᶠ q in 𝓝 e₀ ×ˢ nearTangent E u, ∀ p, (∀ v, structureAt (J' q.1) (q.2 p)
      (curveDeriv q.2 p v) ∈ range (curveDeriv (E := E) q.2 p)) →
        HasComplexPlaneAt (J' q.1) q.2 p := by
  have h1 := isCompact_univ.mem_prod_nhdsSet_of_forall fun p (_ : p ∈ (univ : Set S)) =>
    eventually_independent hJ hu (hi p) (hh p)
  rw [nhdsSet_univ, mem_prod_top] at h1
  obtain ⟨O, hO, hO', -⟩ := hJ
  filter_upwards [h1, tendsto_fst.eventually hO] with q h1 h2 p hq
  obtain ⟨x, hx, hx'⟩ := h1 p
  exact exists_pos_of_independent (fun v => congrArg (fun L : E →L[ℝ] E => L v)
    ((hO' _ h2).comp_self (q.2 p))) hq hx hx'

/-- Near a holomorphic immersion, **complex tangent planes** have the right orientation. -/
theorem eventually_hasComplexPlaneAt [CompactSpace S] (hJ : IsSmoothFamily J' e₀)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (hi : ∀ p, Function.Injective (curveDeriv (E := E) u p))
    (hh : ∀ p v, curveDeriv (E := E) u p (turn v) =
      structureAt (J' e₀) (u p) (curveDeriv u p v)) :
    ∀ᶠ q in 𝓝 e₀ ×ˢ nearTangent E u, (∀ p v, structureAt (J' q.1) (q.2 p)
      (curveDeriv q.2 p v) ∈ range (curveDeriv (E := E) q.2 p)) →
        ∀ p, HasComplexPlaneAt (J' q.1) q.2 p :=
  (eventually_forall_hasComplexPlaneAt hJ hu hi hh).mono fun _ hq h p => hq p (h p)

/-- Near a holomorphic immersion, holomorphic curves have complex tangent planes also after a change
of the parametrisation. -/
theorem eventually_hasComplexPlaneAt_comp [CompactSpace S] (hJ : IsSmoothFamily J' e₀)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (hi : ∀ p, Function.Injective (curveDeriv (E := E) u p))
    (hh : ∀ p v, curveDeriv (E := E) u p (turn v) =
      structureAt (J' e₀) (u p) (curveDeriv u p v)) {L : Set X} :
    ∀ᶠ q in 𝓝 e₀ ×ˢ nearTangent E u, ∀ (v : BareMap L) (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier),
      v.IsHolomorphic (fun _ => J' q.1) → v.toFun ∘ e = q.2 →
        ∀ p, HasComplexPlaneAt (J' q.1) q.2 p := by
  have h1 := eventually_hasComplexPlaneAt hJ hu hi hh
  obtain ⟨O, hO, hO', -⟩ := hJ
  filter_upwards [h1, tendsto_fst.eventually hO] with q h1 h2 v e hv he
  refine h1 fun p x => ?_
  let A := e.mfderivToContinuousLinearEquiv (by simp) p
  have h3 (y : EuclideanSpace ℝ (Fin 2)) :
      curveDeriv (E := E) v.toFun (e p) (A y) = curveDeriv q.2 p y := by
    rw [← he]
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L y) (mfderiv_comp p
      (hv.1.mdifferentiable (by simp) _) (e.contMDiff.mdifferentiable (by simp) p))).symm
  have h4 := FurtherProofs.OoguriVafa.curveDeriv_turn_of_isHolomorphic (hO' _ h2) hv (e p) (A x)
  rw [h3 x] at h4
  refine ⟨A.symm (turn (A x)), (h3 _).symm.trans ((congrArg (fun y : EuclideanSpace ℝ (Fin 2) =>
    curveDeriv (E := E) v.toFun (e p) y) (A.apply_symm_apply (turn (A x)))).trans (h4.trans ?_))⟩
  rw [← he]
  rfl

end Near

end BareCurves
