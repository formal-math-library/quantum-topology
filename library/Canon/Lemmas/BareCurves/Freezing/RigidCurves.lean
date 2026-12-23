/-
Rigid curves are isolated solutions.
-/
import Canon.Lemmas.BareCurves.Freezing.Isolated
import Canon.Lemmas.BareCurves.Freezing.Peaks
import Canon.Lemmas.BareCurves.MapFamily.MovedChart
import Canon.Lemmas.BareCurves.Value.SplitValue
import Canon.Lemmas.Manifold.CurveCrossings

/-!
# Rigid curves are isolated

A holomorphic curve is isolated, for structures that depend on the curve through the largest values
of finitely many functions, if it is rigid for the linearised equation.

## Main results

* `BareCurves.IsChart.velocity_mem`: the velocities of a chart solve the linearised equation.
* `BareCurves.IsRigidFor.eventually_isIsomorphic`: **rigid curves are isolated**.
-/

open AlgebraicTopology Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {P V F : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {u : BareMap (range i)} {J' : P → EndoField E X} {r : ℝ} {y : V → P} {v : V → BareMap (range i)}
  {θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier}

/-- **The velocities of a chart** are fields along the curve that solve the linearised equation, up
to tangent vectors of the curve. -/
theorem IsChart.velocity_mem (h : IsChart i u (fun e _ => J' e) r y v θ)
    (hu : IsBorderedCurve (J' 0) i u.toFun) (a : V) :
    let ξ := familyVelocity E (fun z p => (v z).toFun (θ z p)) 0 a
    ξ ∈ bundleSections i u.toFun (fun _ => .id ℝ E) ∧ ∀ p b,
      sheetEquation (fun e _ => J' e) 0 u.toFun (fderiv ℝ y 0 a) ξ p b ∈
        range (curveDeriv (E := E) u.toFun p) := by
  intro ξ
  let w (z : V) (p : u.carrier) : X := (v z).toFun (θ z p)
  have hO : ball (0 : V) r ∈ 𝓝 0 := ball_mem_nhds _ h.pos
  have hw : w 0 = u.toFun := h.apply_zero.2.2
  have hy : y 0 = 0 := h.apply_zero.1
  have h1 := familyVelocity_mem_bundleSections (w := w) hO h.contMDiffOn hu.isSmoothEmbedding
    (fun z _ p hp => (v z).mapsTo_boundary
      ((BorderedRiemannSurface.apply_mem_boundary_iff (θ z) p).2 hp)) a
  refine ⟨hw ▸ h1, fun p b => ?_⟩
  have hJ := (h.isSheetFamily 0 (mem_ball_self h.pos)).1 p
  have h2 := sheetEquation_familyVelocity_mem_range (J := fun z => J' (y z)) (i := i) (w := w)
    (.comp hJ hO h.contDiffOn) hO h.contMDiffOn (by rwa [hw, hy]) (fun z hz p b => ?_) a p b
  · rwa [hw, sheetEquation_comp (J' := fun e _ => J' e) ((h.contDiffOn.contDiffAt hO
      ).differentiableAt (by simp)) fun _ => hJ, hy] at h2
  · obtain ⟨b', hb'⟩ : ∃ b', surfaceDeriv (θ z) p b' = turn (surfaceDeriv (θ z) p b) :=
      ((θ z).mfderivToContinuousLinearEquiv (by simp) p).surjective _
    obtain ⟨U, hU, h3, -⟩ := (h.isSheetFamily z hz).1 p
    refine ⟨b', ?_⟩
    show curveDeriv ((v z).toFun ∘ θ z) p b' =
      structureAt (J' (y z)) (w z p) (curveDeriv ((v z).toFun ∘ θ z) p b)
    rw [curveDeriv_comp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hb']
    exact (h.isHolomorphic z hz).curveDeriv_turn ((h3 _ (mem_of_mem_nhds hU)).comp_self _) _

omit [FiniteDimensional ℝ E] [IsManifold (𝓡 3) ∞ M] in
/-- The linearised equation in a chart for structures that may also be moved by templates. -/
theorem IsChart.sheetEquation_movedField {N : ℕ} {R : Fin N → EndoField E X} {e : P}
    {y : V → P × (Fin N → ℝ)}
    (h : IsChart i u (fun x _ => movedField R (J' (e + x.1)) x.2) r y v θ) (c : P)
    (ξ : u.carrier → E) (p : u.carrier) (b : EuclideanSpace ℝ (Fin 2)) :
    sheetEquation (fun x _ => movedField R (J' (e + x.1)) x.2) 0 u.toFun (c, 0) ξ p b =
      sheetEquation (fun e _ => J' e) e u.toFun c ξ p b := by
  have hg : HasFDerivAt (fun e' => (e' - e, (0 : Fin N → ℝ)))
      ((ContinuousLinearMap.id ℝ P).prod 0) e :=
    ((hasFDerivAt_id e).sub_const e).prodMk (hasFDerivAt_const _ e)
  have h1 := sheetEquation_comp (u := u.toFun)
    (J' := fun x _ => movedField R (J' (e + x.1)) x.2) hg.differentiableAt (fun p => by
      have h2 := (h.isSheetFamily 0 (mem_ball_self h.pos)).1 p
      rwa [h.apply_zero.1, ← Prod.mk_zero_zero, ← sub_self e] at h2) c ξ p b
  simp only [movedField_zero, add_sub_cancel, hg.fderiv, sub_self] at h1
  exact h1.symm

omit [FiniteDimensional ℝ E] [IsManifold (𝓡 3) ∞ M] in
/-- If the curve solves the equation for a structure nearby, then it is in its chart. -/
theorem IsChart.eventually_exists_isIsomorphic (h : IsChart i u (fun e _ => J' e) r y v θ)
    {O : Set V} (hO : O ∈ 𝓝 0) :
    ∀ᶠ x in 𝓝 0, u.IsHolomorphic (fun _ => J' x) → ∃ z ∈ O, y z = x ∧ u.IsIsomorphic (v z) := by
  obtain ⟨hy, he, heu⟩ := h.apply_zero
  obtain ⟨D, hD, h'⟩ := h.exists_unique
  have hu : u.toFun ∘ (θ 0).symm = (v 0).toFun := by
    rw [← heu]
    exact funext fun p => congrArg (v 0).toFun ((θ 0).apply_symm_apply p)
  have h1 := (h' D hD 0 (mem_ball_self h.pos) O hO ∅).filter_mono
    (prod_mono le_rfl (BareMap.pure_le_exactApproach he.symm hu ∅))
  rw [prod_pure, eventually_map, hy] at h1
  filter_upwards [h1] with x hx hux
  obtain ⟨z, hz, ⟨hyz, e, he, hez, -⟩, -⟩ := hx (θ 0).symm rfl hux
  exact ⟨z, hz, hyz, .symm ⟨e, he, hez⟩⟩

variable [FiniteDimensional ℝ P] [T2Space X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {w : X → F} {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
  {m : ℕ} {f : Fin m → X → ℝ} {q : Fin m → u.carrier} {B : (Fin m → ℝ) →L[ℝ] P} {e : P}

variable (h : IsRigidFor i J' e u.toFun fun ξ => B (peakDeriv u.toFun f q ξ))
  (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ w) (hJ : IsAlmostComplexStructure J)
  (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
include h hw hJ hσ hi hc

/-- **Rigid curves are isolated** solutions, uniformly in the structure.  The curve is immersed, and
passes the points of an open set once. -/
theorem IsRigidFor.eventually_isIsomorphic_of_injective
    (hu : ∀ p, Injective (curveDeriv (E := E) u.toFun p)) {O : Set u.carrier} (hO : IsOpen O)
    (hne : ∀ p, (connectedComponent p ∩ O).Nonempty)
    (hO' : ∀ p ∈ O, ∀ q, u.toFun q = u.toFun p → q = p) (hJ' : IsSmoothFamily J' e)
    (hσ' : σ.IsTamed (J' e)) (hue : u.IsHolomorphic fun _ => J' e)
    (hq : IsPeak (E := E) u.toFun f q) (Q : Finset u.carrier) :
    ∀ᶠ x in 𝓝 (e, B) ×ˢ nearly σ J u Q, u.IsHolomorphic (fun _ => J' x.1.1) →
      eulerCharacteristic u.carrier ≤ eulerCharacteristic x.2.1.carrier →
        x.2.1.IsHolomorphic (fun _ => J' (x.1.1 + x.1.2 (peakChange f u x.2.1))) →
          u.IsIsomorphic x.2.1 := by
  obtain ⟨N, R, d, r, y, v, θ, -, -, hch⟩ := exists_isChart_movedField hi hc hJ' hσ' hue hO hne hO'
  have hJe : IsAlmostComplexStructure (J' e) := by
    obtain ⟨U, hU, h1, -⟩ := hJ'
    exact h1 e (mem_of_mem_nhds hU)
  let J₁ (x : P × (Fin N → ℝ)) : EndoField E X := movedField R (J' (e + x.1)) x.2
  have hJ₁ (x : P) : J₁ (x, 0) = J' (e + x) := movedField_zero _ _
  have hb : IsBorderedCurve (J₁ 0) i u.toFun := by
    rw [← Prod.mk_zero_zero, hJ₁, add_zero]
    exact isBorderedCurve_of_isHolomorphic hi hJe hσ' hue hu
  obtain ⟨A, hA, hA'⟩ := hch.exists_hasStrictFDerivAt hq
  -- the derivative of the equation on the chart is injective
  have key (a) (ha : fderiv ℝ y 0 a = (B (A a), 0)) : a = 0 := by
    obtain ⟨h1, h2⟩ := hch.velocity_mem hb a
    have h3 := h _ h1 fun p b => by
      beta_reduce
      rw [← hA', ← hch.sheetEquation_movedField, ← ha]
      exact h2 p b
    have h4 : A a = 0 := (hA' a).trans (hq.peakDeriv_eq_zero hue.1 h3)
    rw [h4, map_zero] at ha
    have h5 (p) : familyVelocity E (fun z p => (v z).toFun (θ z p)) 0 0 p = 0 :=
      map_zero (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) (fun z => (v z).toFun (θ z p)) 0)
    exact (hch.existsUnique_velocity hb _ h1 h2).unique ⟨rfl, fun p => ⟨0, by simp⟩⟩
      ⟨by rw [map_zero, ha]; rfl, fun p => by rw [h5, sub_zero]; exact h3 p⟩
  let Φ (x : ((Fin m → ℝ) →L[ℝ] P) × (Fin d → ℝ)) : ((Fin m → ℝ) →L[ℝ] P) × P × (Fin N → ℝ) :=
    (x.1, y x.2 - (x.1 (peakChange f u (v x.2)), 0))
  obtain ⟨U, hU, hUi⟩ : ∃ U ∈ 𝓝 (B, (0 : Fin d → ℝ)), InjOn Φ U := by
    have hy : HasStrictFDerivAt y (fderiv ℝ y 0) 0 :=
      (hch.contDiffOn.contDiffAt (ball_mem_nhds _ hch.pos)).hasStrictFDerivAt (by simp)
    have h1 := (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := (B, (0 : Fin d → ℝ)))).prodMk
      ((hy.comp (B, (0 : Fin d → ℝ)) hasStrictFDerivAt_snd).sub
        ((hasStrictFDerivAt_fst.clm_apply (hA.comp (B, (0 : Fin d → ℝ))
          hasStrictFDerivAt_snd)).prodMk (hasStrictFDerivAt_const (0 : Fin N → ℝ) _)))
    refine h1.exists_nhds_injOn ((injective_iff_map_eq_zero _).2 fun ⟨b, a⟩ hba => ?_)
    obtain rfl : b = 0 := congrArg Prod.fst hba
    have h3 := congrArg Prod.snd hba
    refine Prod.ext rfl (key a ?_)
    simpa [sub_eq_zero] using h3
  obtain ⟨U₁, hU₁, U₂, hU₂, hUU⟩ := mem_nhds_prod_iff.1 hU
  let Y (x : P × ((Fin m → ℝ) →L[ℝ] P)) (v : BareMap (range i)) : P × (Fin N → ℝ) :=
    (x.1 + x.2 (peakChange f u v) - e, 0)
  let l : Filter (P × ((Fin m → ℝ) →L[ℝ] P)) := 𝓝 (e, B) ⊓ 𝓟 {x | u.IsHolomorphic fun _ => J' x.1}
  have hpu : peakChange f u u = 0 := funext fun j => sub_self _
  have h1 : ∀ᶠ x in l, ∃ z ∈ U₂, y z = (x.1 - e, 0) ∧ u.IsIsomorphic (v z) := by
    have h2 : Tendsto (fun x : P × ((Fin m → ℝ) →L[ℝ] P) => (x.1 - e, (0 : Fin N → ℝ)))
        (𝓝 (e, B)) (𝓝 0) := by
      refine Continuous.tendsto' (by fun_prop) _ _ (by simp)
    refine eventually_inf_principal.2 ?_
    filter_upwards [h2.eventually (hch.eventually_exists_isIsomorphic hU₂)] with x hx hux
    refine hx ?_
    show u.IsHolomorphic fun _ => J₁ (x.1 - e, 0)
    rwa [hJ₁, add_sub_cancel]
  have h2 := hch.eventually_isIsomorphic (Q := Q) (Y := Y) (l := l) hw hJ hσ hi hc ?_
    (fun t v v' _ hv => by simp only [Y, peakChange_eq_of_isIsomorphic hv]) ?_
  · obtain ⟨A₁, hA₁, A₂, hA₂, h3⟩ := mem_prod_iff.1 h2
    filter_upwards [prod_mem_prod (mem_inf_principal.1 hA₁) hA₂] with x hx hux hχ hxJ
    refine h3 (a := x) ⟨hx.1 hux, hx.2⟩ hχ ?_
    show x.2.1.IsHolomorphic fun _ => J₁ (Y x.1 x.2.1)
    rwa [hJ₁, add_sub_cancel]
  · have h3 := (tendsto_peakChange (fun j => (hq.contMDiff j).continuous) u u Q).mono_left
      (inf_le_left : nearly σ J u Q ≤ _)
    rw [hpu] at h3
    have h4 : Tendsto Prod.fst (l ×ˢ nearly σ J u Q) (𝓝 (e, B)) :=
      tendsto_fst.mono_right inf_le_left
    have h5 : Continuous fun x : (P × ((Fin m → ℝ) →L[ℝ] P)) × (Fin m → ℝ) =>
      (x.1.1 + x.1.2 x.2 - e, (0 : Fin N → ℝ)) := by fun_prop
    exact (h5.tendsto' ((e, B), 0) 0 (by simp)).comp (h4.prodMk_nhds (h3.comp tendsto_snd))
  · have h3 : ∀ᶠ x in l, x.2 ∈ U₁ := mem_inf_of_left (continuousAt_snd.preimage_mem_nhds hU₁)
    filter_upwards [prod_mem_prod (inter_mem h1 h3) hU₂]
      with x ⟨⟨⟨z, hz, hyz, huz⟩, hx⟩, hx2⟩ hxy
    have hx' : x.1.2 ∈ U₁ := hx
    have h4 := hUi (hUU (mk_mem_prod hx' hz)) (hUU (mk_mem_prod hx' hx2)) (Prod.ext rfl (by
      simp only [Φ, hyz, hxy, Y, ← peakChange_eq_of_isIsomorphic huz, hpu, map_zero,
        Prod.mk_sub_mk, sub_zero]
      rw [add_sub_right_comm, add_sub_cancel_right]))
    exact congrArg Prod.snd h4 ▸ huz

/-- **Rigid clean curves are isolated** solutions, uniformly in the structure. -/
theorem IsRigidFor.eventually_isIsomorphic (hu : IsClean E u) (hJ' : IsSmoothFamily J' e)
    (hσ' : σ.IsTamed (J' e)) (hue : u.IsHolomorphic fun _ => J' e)
    (hq : IsPeak (E := E) u.toFun f q) (Q : Finset u.carrier) :
    ∀ᶠ x in 𝓝 (e, B) ×ˢ nearly σ J u Q, u.IsHolomorphic (fun _ => J' x.1.1) →
      eulerCharacteristic u.carrier ≤ eulerCharacteristic x.2.1.carrier →
        x.2.1.IsHolomorphic (fun _ => J' (x.1.1 + x.1.2 (peakChange f u x.2.1))) →
          u.IsIsomorphic x.2.1 :=
  h.eventually_isIsomorphic_of_injective hw hJ hσ hi hc hu.2.2.1 isOpen_univ
    (fun p => ⟨p, mem_connectedComponent, trivial⟩) (fun _ _ _ h => hu.2.1 h) hJ' hσ' hue hq Q

end BareCurves
