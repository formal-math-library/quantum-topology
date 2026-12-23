/-
The linearised equations of nearby holomorphic curves.
-/
import Canon.Lemmas.BareCurves.Linear.Transport
import Canon.Lemmas.BareCurves.Linear.Variation
import Canon.Lemmas.Manifold.Pontryagin.Cutoff

/-!
# Nearby holomorphic curves

The linearised equation along a curve near the curve `y e₀` is carried back to `y e₀`.  There it
differs from the linearised equation of `y e₀` by an operator of order one, which tends to zero when
the nearby curve tends to `y e₀`.

## Main result

* `BareCurves.IsTransport.exists_forall_linearisedEquation`
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {J' : P → EndoField E X} {i : M → X} {e₀ : P} {y : P → S → X} {K : Set S}
  {Θ Θ' : P → S → E →L[ℝ] E}

section Moved

variable (J' e₀ y Θ Θ')

/-- The tangent vector of the surface `y e` that corresponds to `a`. -/
private def lift (e : P) (p : S) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (curveDeriv (E := E) (y e) p).toLinearMap.leftInverse ∘ₗ (Θ e p).toLinearMap ∘ₗ
    (curveDeriv (E := E) (y e₀) p).toLinearMap

/-- The linearised equation along `y e`, carried back to `y e₀`. -/
private def moved (e : P) (w : S → E) (p : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => Θ' e p (variation (J' e) (y e) (fun q => Θ e q (w q)) p
        (lift e₀ y Θ e p a) (lift e₀ y Θ e p (turn a)))
      map_add' := fun a b => by simp only [map_add, variation_add_right]
      map_smul' := fun c a => by simp only [map_smul, variation_smul_right, RingHom.id_apply] }

/-- Near the point `r` all data are smooth, and the transport is as it should be. -/
private structure IsGood (r : P × S) : Prop where
  contMDiffAt_map : ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : P × S => y q.1 q.2) r
  contMDiffAt : ∀ w : P × S → E, ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨y e₀ q.2, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) r →
    ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨y q.1 q.2, Θ q.1 q.2 (w q)⟩ : TangentBundle 𝓘(ℝ, E) X)) r
  contMDiffAt_symm : ∀ w : P × S → E, ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨y q.1 q.2, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) r →
    ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨y e₀ q.2, Θ' q.1 q.2 (w q)⟩ : TangentBundle 𝓘(ℝ, E) X)) r
  symm_apply : ∀ v, Θ' r.1 r.2 (Θ r.1 r.2 v) = v ∧ Θ r.1 r.2 (Θ' r.1 r.2 v) = v
  apply_self : Θ e₀ r.2 = ContinuousLinearMap.id ℝ E
  map_structure : ∀ v, Θ r.1 r.2 (structureAt (J' e₀) (y e₀ r.2) v) =
    structureAt (J' r.1) (y r.1 r.2) (Θ r.1 r.2 v)
  map_curveDeriv : ∀ a, ∃ b, Θ r.1 r.2 (curveDeriv (y e₀) r.2 a) = curveDeriv (y r.1) r.2 b
  injective : Function.Injective (curveDeriv (E := E) (y r.1) r.2)
  isAlmostComplexStructure : IsAlmostComplexStructure (J' r.1)
  contMDiffAt_structure : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (J' q.1 q.2)) (r.1, y r.1 r.2)

end Moved

private theorem eventually_isGood [FiniteDimensional ℝ E] [IsManifold (𝓡∂ 2) ∞ S]
    (h : IsTransport J' i e₀ y K Θ Θ') (hJ : IsSmoothFamily J' e₀)
    (hi : ∀ p, Function.Injective (curveDeriv (E := E) (y e₀) p))
    (hs : ∀ p ∈ K, ∀ᶠ r in 𝓝 (e₀, p),
      ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : P × S => y q.1 q.2) r) :
    ∀ p ∈ K, ∀ᶠ r in 𝓝 (e₀, p), IsGood J' e₀ y Θ Θ' r := fun p hp => by
  obtain ⟨O, hO, hO1, hO2⟩ := hJ
  filter_upwards [hs p hp, h.contMDiffAt p hp, h.contMDiffAt_symm p hp, h.symm_apply p hp,
    (continuousAt_snd (p := (e₀, p))).eventually (h.apply_self p hp), h.map_structure p hp,
    h.map_curveDeriv p hp, eventually_injective_curveDeriv (e := Prod.fst) (p := Prod.snd)
      (hs p hp).self_of_nhds (hi p) contMDiffAt_fst contMDiffAt_snd,
    (continuousAt_fst (p := (e₀, p))).eventually (eventually_mem_nhds_iff.2 hO)]
    with r h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hO1 _ (mem_of_mem_nhds h9),
    hO2.contMDiffAt (prod_mem_nhds h9 univ_mem)⟩

section Good

variable {r : P × S} (hr : IsGood J' e₀ y Θ Θ' r)
include hr

private theorem IsGood.curveDeriv_lift (a : EuclideanSpace ℝ (Fin 2)) :
    curveDeriv (E := E) (y r.1) r.2 (lift e₀ y Θ r.1 r.2 a) =
      Θ r.1 r.2 (curveDeriv (y e₀) r.2 a) := by
  obtain ⟨b, hb⟩ := hr.map_curveDeriv a
  have h1 : lift e₀ y Θ r.1 r.2 a = b := (congrArg _ hb).trans
    (LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.2 hr.injective) b)
  rw [h1, hb]

variable (hh : ∀ p v, curveDeriv (E := E) (y e₀) p (turn v) =
  structureAt (J' e₀) (y e₀ p) (curveDeriv (y e₀) p v))
include hh

private theorem IsGood.curveDeriv_lift_turn (a : EuclideanSpace ℝ (Fin 2)) :
    curveDeriv (E := E) (y r.1) r.2 (lift e₀ y Θ r.1 r.2 (turn a)) = structureAt (J' r.1)
      (y r.1 r.2) (curveDeriv (y r.1) r.2 (lift e₀ y Θ r.1 r.2 a)) := by
  rw [hr.curveDeriv_lift, hh, hr.map_structure, hr.curveDeriv_lift]

end Good

/-- The linearised equations, carried back, are smooth. -/
private theorem contMDiffAt_moved [FiniteDimensional ℝ E] [BorderedRiemannSurface S]
    (hy : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (y e₀)) (hh : ∀ p v, curveDeriv (E := E) (y e₀) p (turn v) =
      structureAt (J' e₀) (y e₀ p) (curveDeriv (y e₀) p v)) {v : P × TangentBundle (𝓡∂ 2) S}
    (hv : ∀ᶠ r in 𝓝 (v.1, v.2.1), IsGood J' e₀ y Θ Θ' r) {w : S → E}
    (hw : IsSmoothAlong (y e₀) w) :
    ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2).tangent) 𝓘(ℝ, E).tangent ∞ (fun q => (⟨y e₀ q.2.1,
      moved J' e₀ y Θ Θ' q.1 w q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) v := by
  have hg := hv.self_of_nhds
  have h1 : ContMDiff (𝓘(ℝ, P).prod (𝓡∂ 2).tangent) (𝓘(ℝ, P).prod (𝓡∂ 2)) ∞
      fun q : P × TangentBundle (𝓡∂ 2) S => (q.1, q.2.1) :=
    contMDiff_fst.prodMk ((Bundle.contMDiff_proj _).comp contMDiff_snd)
  have h2 : ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun r : P × S => y e₀ r.2)
    (v.1, v.2.1) := (hy.comp contMDiff_snd).contMDiffAt
  have h3 : ContMDiff (𝓘(ℝ, P).prod (𝓡∂ 2).tangent) 𝓘(ℝ, E).tangent ∞
      fun q : P × TangentBundle (𝓡∂ 2) S =>
        (⟨y e₀ q.2.1, curveDeriv (E := E) (y e₀) q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X) :=
    (hy.contMDiff_tangentMap (m := ∞) (by simp)).comp contMDiff_snd
  -- the tangent vectors of the surfaces
  have h4 {t : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
      (ht : ContMDiff (𝓘(ℝ, P).prod (𝓡∂ 2).tangent) (𝓘(ℝ, P).prod (𝓡∂ 2).tangent) ∞
        fun q : P × TangentBundle (𝓡∂ 2) S =>
          (q.1, (⟨q.2.1, t q.2.2⟩ : TangentBundle (𝓡∂ 2) S))) :
      ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2).tangent) (𝓡∂ 2).tangent ∞ (fun q =>
        (⟨q.2.1, lift e₀ y Θ q.1 q.2.1 (t q.2.2)⟩ : TangentBundle (𝓡∂ 2) S)) v := by
    refine contMDiffAt_of_curveDeriv (e := Prod.fst)
      (p := fun q : P × TangentBundle (𝓡∂ 2) S => q.2.1) hg.contMDiffAt_map
      hg.injective contMDiffAt_fst (contMDiffAt_snd.comp v h1.contMDiffAt) ?_
    refine (contMDiffAt_field_apply (I := fun r : P × S => Θ r.1 r.2) h2 hg.contMDiffAt
      h1.contMDiffAt rfl (h3.comp ht).contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [h1.continuous.continuousAt.eventually hv] with q hq
    exact congrArg (Bundle.TotalSpace.mk _) (hq.curveDeriv_lift _)
  refine contMDiffAt_field_apply (I := fun r : P × S => Θ' r.1 r.2) (f := fun r => y r.1 r.2)
    hg.contMDiffAt_map hg.contMDiffAt_symm h1.contMDiffAt rfl ?_
  refine contMDiffAt_variation (e := Prod.fst)
    (p := fun q : P × TangentBundle (𝓡∂ 2) S => q.2.1) (η := fun t p => Θ t p (w p))
    ?_ hg.contMDiffAt_structure (hg.contMDiffAt _ (hw.comp contMDiff_snd).contMDiffAt)
    contMDiffAt_fst (h4 (t := id) contMDiff_id) (h4 (t := turn)
      (contMDiff_fst.prodMk (contMDiff_turn.comp contMDiff_snd))) ?_
  · filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hv] with t ht
    exact ht.isAlmostComplexStructure
  · filter_upwards [h1.continuous.continuousAt.eventually hv] with q hq
    exact hq.curveDeriv_lift_turn hh _


section Good

variable {r : P × S} (hr : IsGood J' e₀ y Θ Θ' r) {w w' : S → E}
include hr

private theorem IsGood.contMDiffAt_slice (hw : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
    (fun q => (⟨y e₀ q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) r.2) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨y r.1 q, Θ r.1 q (w q)⟩ : TangentBundle 𝓘(ℝ, E) X)) r.2 :=
  (hr.contMDiffAt (fun q => w q.2) (hw.comp r contMDiffAt_snd)).comp r.2
    (contMDiffAt_const.prodMk contMDiffAt_id)

private theorem IsGood.moved_add (hw : IsSmoothAlong (y e₀) w) (hw' : IsSmoothAlong (y e₀) w') :
    moved J' e₀ y Θ Θ' r.1 (w + w') r.2 =
      moved J' e₀ y Θ Θ' r.1 w r.2 + moved J' e₀ y Θ Θ' r.1 w' r.2 := by
  refine ContinuousLinearMap.ext fun a => (congrArg (Θ' r.1 r.2) ?_).trans (map_add _ _ _)
  refine Eq.trans ?_ (variation_add ((hr.contMDiffAt_slice (hw r.2)).of_le (by simp))
    ((hr.contMDiffAt_slice (hw' r.2)).of_le (by simp)) _ _)
  exact congrArg (fun η => variation (J' r.1) (y r.1) η r.2 _ _) (funext fun q => map_add _ _ _)

private theorem IsGood.moved_smul (hw : IsSmoothAlong (y e₀) w) (c : ℝ) :
    moved J' e₀ y Θ Θ' r.1 (c • w) r.2 = c • moved J' e₀ y Θ Θ' r.1 w r.2 := by
  refine ContinuousLinearMap.ext fun a => (congrArg (Θ' r.1 r.2) ?_).trans (map_smul _ _ _)
  refine Eq.trans ?_ (variation_smul ((hr.contMDiffAt_slice (hw r.2)).of_le (by simp)) c _ _)
  exact congrArg (fun η => variation (J' r.1) (y r.1) η r.2 _ _) (funext fun q => map_smul _ _ _)

private theorem IsGood.moved_turn (hh : ∀ p v, curveDeriv (E := E) (y e₀) p (turn v) =
      structureAt (J' e₀) (y e₀ p) (curveDeriv (y e₀) p v)) (a : EuclideanSpace ℝ (Fin 2)) :
    moved J' e₀ y Θ Θ' r.1 w r.2 (turn a) =
      -structureAt (J' e₀) (y e₀ r.2) (moved J' e₀ y Θ Θ' r.1 w r.2 a) := by
  have h1 (v : E) : Θ' r.1 r.2 (structureAt (J' r.1) (y r.1 r.2) v) =
      structureAt (J' e₀) (y e₀ r.2) (Θ' r.1 r.2 v) := by
    rw [← (hr.symm_apply (structureAt (J' e₀) (y e₀ r.2) (Θ' r.1 r.2 v))).1, hr.map_structure,
      (hr.symm_apply v).2]
  change Θ' r.1 r.2 (variation _ _ _ _ _ (lift e₀ y Θ r.1 r.2 (turn (turn a)))) = -structureAt _ _
    (Θ' r.1 r.2 _)
  rw [turn_turn, map_neg, variation_neg hr.isAlmostComplexStructure
    (hr.curveDeriv_lift_turn hh a), map_neg, h1]

end Good

/-- **The linearised equations along nearby curves**, carried back, differ from that of the curve by
operators `G e` of order one that tend to zero. -/
theorem IsTransport.exists_forall_linearisedEquation [FiniteDimensional ℝ E]
    [BorderedRiemannSurface S] [CompactSpace S] (h : IsTransport J' i e₀ y K Θ Θ')
    (hJ : IsSmoothFamily J' e₀) (hy : IsBorderedCurve (J' e₀) i (y e₀)) (hK : IsClosed K)
    (hs : ∀ p ∈ K, ∀ᶠ r in 𝓝 (e₀, p), ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun q : P × S => y q.1 q.2) r) :
    ∃ O ∈ 𝓝 e₀, ∃ G : P → (S → E) → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E,
      (∀ e ∈ O, ∀ w w', IsSmoothAlong (y e₀) w → IsSmoothAlong (y e₀) w' →
        G e (w + w') = G e w + G e w') ∧
      (∀ e ∈ O, ∀ (c : ℝ) w, IsSmoothAlong (y e₀) w → G e (c • w) = c • G e w) ∧
      (∀ e ∈ O, ∀ w p, IsSmoothAlong (y e₀) w → w p = 0 → alongDeriv (y e₀) w p = 0 →
        G e w p = 0) ∧
      (∀ e ∈ O, ∀ w, IsSmoothAlong (y e₀) w → ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞
        (fun v : TangentBundle (𝓡∂ 2) S => (⟨y e₀ v.1, G e w v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X))) ∧
      (∀ e ∈ O, ∀ w p a, IsSmoothAlong (y e₀) w →
        G e w p (turn a) = -structureAt (J' e₀) (y e₀ p) (G e w p a)) ∧
      (∀ w, IsSmoothAlong (y e₀) w → ContinuousOn (fun q : P × TangentBundle (𝓡∂ 2) S =>
        (⟨y e₀ q.2.1, G q.1 w q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) (O ×ˢ univ)) ∧
      (∀ w, IsSmoothAlong (y e₀) w → G e₀ w = 0) ∧
      ∀ e ∈ O, ∀ {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
        [BorderedRiemannSurface S'] {v : S' → X} (φ : S → S'), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v →
        (∀ p a, curveDeriv (E := E) v p (turn a) = structureAt (J' e) (v p) (curveDeriv v p a)) →
        (∀ p ∈ K, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ φ p) → (∀ᶠ p in 𝓝ˢ K, v (φ p) = y e p) → ∀ w ξ,
        IsSmoothAlong (y e₀) w → IsSmoothAlong v ξ → (∀ᶠ p in 𝓝ˢ K, ξ (φ p) = Θ e p (w p)) →
        ∀ p ∈ K, ∀ a b, curveDeriv v (φ p) b = Θ e p (curveDeriv (y e₀) p a) →
          linearisedEquation (J' e₀) (y e₀) w p a + G e w p a =
            Θ' e p (linearisedEquation (J' e) v ξ (φ p) b) := by
  have hh := hy.isHolomorphic
  obtain ⟨O, U, hO, hU, heO, hKU, hOU⟩ := generalized_tube_lemma (isCompact_singleton (x := e₀))
    hK.isCompact (isOpen_interior (s := {r | IsGood J' e₀ y Θ Θ' r})) (by
      rintro ⟨e, p⟩ ⟨rfl, hp⟩
      exact mem_interior_iff_mem_nhds.2 (eventually_isGood h hJ hy.injective hs p hp))
  have hg {e : P} (he : e ∈ O) {p : S} (hp : p ∈ U) :
      ∀ᶠ r in 𝓝 (e, p), IsGood J' e₀ y Θ Θ' r := mem_interior_iff_mem_nhds.1 (hOU ⟨he, hp⟩)
  obtain ⟨χ, hχ, hχU, hχ1⟩ := exists_contMDiff_cutoff (I := 𝓡∂ 2) hK hU hKU
  have h0 {p : S} (hp : p ∉ U) : χ p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (hχU h)
  let G (e : P) (w : S → E) (p : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
    χ p • (moved J' e₀ y Θ Θ' e w p - linearisedEquation (J' e₀) (y e₀) w p)
  have hsm {e : P} (he : e ∈ O) {w : S → E} (hw : IsSmoothAlong (y e₀) w)
      (v : TangentBundle (𝓡∂ 2) S) : ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2).tangent) 𝓘(ℝ, E).tangent ∞
        (fun q : P × TangentBundle (𝓡∂ 2) S =>
          (⟨y e₀ q.2.1, G q.1 w q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) (e, v) := by
    have h1 : ContMDiff (𝓘(ℝ, P).prod (𝓡∂ 2).tangent) (𝓡∂ 2) ∞
        fun q : P × TangentBundle (𝓡∂ 2) S => q.2.1 := (Bundle.contMDiff_proj _).comp contMDiff_snd
    refine contMDiffAt_field_iff.2 ⟨(hy.contMDiff.comp h1).contMDiffAt, ?_⟩
    by_cases hv : v.1 ∈ tsupport χ
    · refine ((hχ.comp h1).contMDiffAt.smul ((contMDiffAt_field_iff.1 (contMDiffAt_moved
        hy.contMDiff hh (v := (e, v)) (hg he (hχU hv)) hw)).2.sub (contMDiffAt_field_iff.1
          ((contMDiff_linearisedEquation hy.isAlmostComplexStructure hw hh).comp
            contMDiff_snd).contMDiffAt).2)).congr_of_eventuallyEq (.of_forall fun q => ?_)
      exact (map_smul _ _ _).trans (congrArg _ (map_sub _ _ _))
    · refine (contMDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [h1.continuous.continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.1 hv)] with q hq
      have h2 : G q.1 w q.2.1 = 0 := (congrArg (· • _) hq).trans (zero_smul ℝ _)
      rw [h2]
      exact map_zero _
  refine ⟨O, hO.mem_nhds (heO rfl), G, fun e he w w' hw hw' => funext fun p => ?_,
    fun e he c w hw => funext fun p => ?_, fun e he w p hw hp hp' => ?_, fun e he w hw => ?_,
    fun e he w p a hw => ?_, fun w hw => ?_, fun w hw => funext fun p => ?_, ?_⟩
  · by_cases hp : p ∈ U
    · have h1 := (hg he hp).self_of_nhds.moved_add hw hw'
      simp only [G, Pi.add_apply, h1, linearisedEquation_add hw hw']
      module
    · simp [G, h0 hp]
  · by_cases hp : p ∈ U
    · have h1 := (hg he hp).self_of_nhds.moved_smul hw c
      simp only [G, Pi.smul_apply, h1, linearisedEquation_smul hw]
      module
    · simp [G, h0 hp]
  · by_cases hpU : p ∈ U
    · have h1 := (hg he hpU).self_of_nhds
      have h2 : moved J' e₀ y Θ Θ' e w p = 0 := ContinuousLinearMap.ext fun a =>
        (congrArg (Θ' e p) (variation_apply_eq_zero (fun w hw => h1.contMDiffAt_slice hw) (hw p) hp
          hp' _ _)).trans (map_zero _)
      have h3 : linearisedEquation (J' e₀) (y e₀) w p = 0 := by
        simp [linearisedEquation, hp, hp']
      simp [G, h2, h3]
    · simp [G, h0 hpU]
  · exact fun v => (hsm he hw v).comp v (contMDiffAt_const.prodMk contMDiffAt_id)
  · by_cases hp : p ∈ U
    · have h1 := (hg he hp).self_of_nhds.moved_turn (w := w) hh a
      simp only [G, smul_apply, sub_apply, h1,
        linearisedEquation_turn hy.isAlmostComplexStructure (hh p), map_smul, map_sub]
      module
    · simp [G, h0 hp]
  · exact fun q hq => (hsm hq.1 hw q.2).continuousAt.continuousWithinAt
  · by_cases hp : p ∈ U
    · have h1 := hg (heO rfl) hp
      have h2 := h1.self_of_nhds
      have h3 (a : EuclideanSpace ℝ (Fin 2)) : lift e₀ y Θ e₀ p a = a := h2.injective <| by
        rw [h2.curveDeriv_lift, h2.apply_self, ContinuousLinearMap.id_apply]
      have h4 (v : E) : Θ' e₀ p v = v := by
        simpa [h2.apply_self] using (h2.symm_apply v).1
      have h5 : moved J' e₀ y Θ Θ' e₀ w p = linearisedEquation (J' e₀) (y e₀) w p := by
        refine ContinuousLinearMap.ext fun a => (h4 _).trans ?_
        rw [h3, h3]
        refine (variation_comp (φ := id) (hasMFDerivAt_id p) ((hw p).of_le (by simp))
          (.of_forall fun _ => rfl) ?_ a (turn a)).2.symm
        filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually h1]
          with q hq
        exact (DFunLike.congr_fun hq.apply_self (w q)).symm
      simp [G, h5]
    · simp [G, h0 hp]
  · intro e he S' _ _ _ v φ hv hvJ hφ hvy w ξ hw hξ hξw p hp a b hab
    have h1 := (hg he (hKU hp)).self_of_nhds
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡∂ 2) (𝓡∂ 2) φ p
    have h2 (c c' : EuclideanSpace ℝ (Fin 2)) := variation_comp (J := J' e) (D := D)
      ((hφ p hp).mdifferentiableAt (by simp)).hasMFDerivAt ((hξ (φ p)).of_le (by simp))
      (hvy.filter_mono (nhds_le_nhdsSet hp)) (hξw.filter_mono (nhds_le_nhdsSet hp)) c c'
    have h3 : Function.Injective D := fun c c' hc => h1.injective <| by
      rw [← (h2 c c).1, ← (h2 c' c).1, hc]
    have h4 {b c : EuclideanSpace ℝ (Fin 2)}
        (hbc : curveDeriv (E := E) v (φ p) b = curveDeriv (E := E) (y e) p c) : b = D c := by
      obtain ⟨b', rfl⟩ := (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 h3 b
      exact congrArg D (h1.injective ((h2 b' c).1.symm.trans hbc))
    have h5 : b = D (lift e₀ y Θ e p a) := h4 (hab.trans (h1.curveDeriv_lift a).symm)
    have h6 : turn b = D (lift e₀ y Θ e p (turn a)) := h4 <| by
      rw [hvJ, hab, h1.curveDeriv_lift, hh, h1.map_structure,
        (hvy.filter_mono (nhds_le_nhdsSet hp)).self_of_nhds]
    have h7 : linearisedEquation (J' e) v ξ (φ p) b = variation (J' e) (y e)
        (fun q => Θ e q (w q)) p (lift e₀ y Θ e p a) (lift e₀ y Θ e p (turn a)) := by
      rw [linearisedEquation_apply, h6, h5]
      exact (h2 _ _).2
    have h8 : χ p = 1 := (hχ1.filter_mono (nhds_le_nhdsSet hp)).self_of_nhds
    rw [h7]
    simp only [G, h8, one_smul]
    exact add_sub_cancel _ _

end BareCurves

end
