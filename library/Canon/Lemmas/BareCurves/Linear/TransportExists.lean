/-
Transport of tangent vectors from a holomorphic curve to nearby curves exists.
-/
import Canon.Lemmas.BareCurves.Linear.BoundaryDirections
import Canon.Lemmas.BareCurves.Linear.ComplexFrames
import Canon.Lemmas.BareCurves.Linear.FieldMaps
import Canon.Lemmas.BareCurves.Linear.TangentLines
import Canon.Lemmas.BareCurves.Linear.Transport

/-!
# Transport to nearby curves exists

Near a point, the tangent spaces of `X` along nearby curves have complex frames that begin with a
direction of the curve and are, at the boundary, tangent to the threefold; a frame is carried to the
others.  The maps that are complex and keep the tangent planes and the threefold form vector spaces,
so these local maps are glued with cut-off functions.

## Main results

* `BareCurves.exists_isTransport`: transport exists, in a given way near a closed set.
* `BareCurves.exists_isTransport_eqOn`: a transport that is given near some points is continued.
-/

open Filter Function Manifold Manifold.BoundaryStatement Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The linear maps from the tangent space of `X` at `y e₀ p` to that at `y e p` with `q = (e, p)`
that are complex and keep the tangent planes of the surfaces and, at the boundary, the tangent
spaces of the threefold. -/
private def carriers (J' : P → EndoField E X) (i : M → X) (e₀ : P) (y : P → S → X) (q : P × S) :
    Submodule ℝ (E →L[ℝ] E) where
  carrier := {T | (∀ v, T (structureAt (J' e₀) (y e₀ q.2) v) =
      structureAt (J' q.1) (y q.1 q.2) (T v)) ∧
    (∀ a, T (curveDeriv (y e₀) q.2 a) ∈ (curveDeriv (E := E) (y q.1) q.2).range) ∧
    (q.2 ∈ (𝓡∂ 2).boundary S → ∀ m m', i m = y e₀ q.2 → i m' = y q.1 q.2 → ∀ v,
      T (threefoldDeriv i m v) ∈ (threefoldDeriv (E := E) i m').range)}
  add_mem' h h' := ⟨fun v => by simp [h.1, h'.1], fun a => add_mem (h.2.1 a) (h'.2.1 a),
    fun hq m m' hm hm' v => add_mem (h.2.2 hq m m' hm hm' v) (h'.2.2 hq m m' hm hm' v)⟩
  zero_mem' := ⟨fun v => by simp, fun a => zero_mem _, fun _ _ _ _ _ _ => zero_mem _⟩
  smul_mem' c T h := ⟨fun v => by simp [h.1], fun a => Submodule.smul_mem _ c (h.2.1 a),
    fun hq m m' hm hm' v => Submodule.smul_mem _ c (h.2.2 hq m m' hm hm' v)⟩

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The maps `Θ` are a transport near the point `p`, but perhaps not invertible. -/
private structure IsCarrierAt (J' : P → EndoField E X) (i : M → X) (e₀ : P) (y : P → S → X)
    (Θ : P → S → E →L[ℝ] E) (p : S) : Prop where
  contMDiffAt : ∀ᶠ r in 𝓝 (e₀, p), ∀ w : P × S → E,
    ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨y e₀ q.2, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) r →
    ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨y q.1 q.2, Θ q.1 q.2 (w q)⟩ : TangentBundle 𝓘(ℝ, E) X)) r
  apply_self : ∀ᶠ q in 𝓝 p, Θ e₀ q = ContinuousLinearMap.id ℝ E
  mem_carriers : ∀ᶠ q in 𝓝 (e₀, p), Θ q.1 q.2 ∈ carriers J' i e₀ y q

variable {J' : P → EndoField E X} {i : M → X} {e₀ : P} {y : P → S → X} {Θ Θ' : P → S → E →L[ℝ] E}
  {p : S}

omit [NormedSpace ℝ P] [ChartedSpace (EuclideanHalfSpace 2) S] in
private theorem tendsto_prodMk_left (e₀ : P) (p : S) :
    Tendsto (fun q => (e₀, q)) (𝓝 p) (𝓝 (e₀, p)) :=
  (continuous_const.prodMk continuous_id).tendsto p

private theorem IsCarrierAt.eventually (h : IsCarrierAt J' i e₀ y Θ p) :
    ∀ᶠ q in 𝓝 p, IsCarrierAt J' i e₀ y Θ q := by
  filter_upwards [(tendsto_prodMk_left e₀ p).eventually h.contMDiffAt.eventually_nhds,
    h.apply_self.eventually_nhds, (tendsto_prodMk_left e₀ p).eventually
      h.mem_carriers.eventually_nhds] with q h1 h2 h3
  exact ⟨h1, h2, h3⟩

private theorem IsCarrierAt.congr (h : IsCarrierAt J' i e₀ y Θ p)
    (hΘ : ∀ᶠ q in 𝓝 p, ∀ e, Θ' e q = Θ e q) : IsCarrierAt J' i e₀ y Θ' p where
  contMDiffAt := by
    filter_upwards [h.contMDiffAt, continuousAt_snd.eventually hΘ.eventually_nhds]
      with r hr hr' w hw
    exact (hr w hw).congr_of_eventuallyEq ((continuousAt_snd.eventually hr').mono fun q hq =>
      congrArg (fun T : E →L[ℝ] E => (⟨y q.1 q.2, T (w q)⟩ : TangentBundle 𝓘(ℝ, E) X)) (hq q.1))
  apply_self := by
    filter_upwards [hΘ, h.apply_self] with q hq hq'
    exact (hq e₀).trans hq'
  mem_carriers := by
    filter_upwards [continuousAt_snd.eventually hΘ, h.mem_carriers] with q hq hq'
    rwa [hq q.1]

private theorem IsCarrierAt.combine (h : IsCarrierAt J' i e₀ y Θ p)
    (h' : IsCarrierAt J' i e₀ y Θ' p) {β : S → ℝ} (hβ : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ β) :
    IsCarrierAt J' i e₀ y (fun e q => β q • Θ e q + (1 - β q) • Θ' e q) p where
  contMDiffAt := by
    filter_upwards [h.contMDiffAt, h'.contMDiffAt] with r hr hr' w hw
    have h1 := Bundle.contMDiffAt_totalSpace.1 (hr w hw)
    have h2 := Bundle.contMDiffAt_totalSpace.1 (hr' w hw)
    have h3 : ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ) ∞ (fun q : P × S => β q.2) r :=
      hβ.contMDiffAt.comp r contMDiffAt_snd
    refine Bundle.contMDiffAt_totalSpace.2 ⟨h1.1, ((h3.smul h1.2).add
      ((contMDiffAt_const (c := (1 : ℝ)).sub h3).smul h2.2)).congr_of_eventuallyEq
        (.of_forall fun q => ?_)⟩
    exact (map_add (tangentCoordChange 𝓘(ℝ, E) (y q.1 q.2) (y r.1 r.2) (y q.1 q.2)) _ _).trans
      (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))
  apply_self := by
    filter_upwards [h.apply_self, h'.apply_self] with q hq hq'
    rw [hq, hq', ← add_smul, add_sub_cancel, one_smul]
  mem_carriers := by
    filter_upwards [h.mem_carriers, h'.mem_carriers] with q hq hq'
    exact add_mem (Submodule.smul_mem _ _ hq) (Submodule.smul_mem _ _ hq')

section Glue

variable [BorderedRiemannSurface S] [CompactSpace S]

private theorem exists_isCarrierAt_glue {C : Set S} (hC : IsClosed C)
    (h : ∀ p ∈ C, IsCarrierAt J' i e₀ y Θ p) (Θ' : P → S → E →L[ℝ] E) :
    ∃ Ψ : P → S → E →L[ℝ] E, (∀ᶠ p in 𝓝ˢ C, ∀ e, Ψ e p = Θ e p) ∧
      ∀ p, IsCarrierAt J' i e₀ y Θ' p → IsCarrierAt J' i e₀ y Ψ p := by
  obtain ⟨O, hO, hCO, hOK⟩ := eventually_nhdsSet_iff_exists.1
    (eventually_nhdsSet_iff_forall.2 fun p hp => (h p hp).eventually)
  obtain ⟨β, hβ, hβO, hβC⟩ := exists_contMDiff_cutoff (I := 𝓡∂ 2) hC hO hCO
  refine ⟨fun e q => β q • Θ e q + (1 - β q) • Θ' e q, ?_, fun p h' => ?_⟩
  · filter_upwards [hβC] with p hp e
    rw [hp, one_smul, sub_self, zero_smul, add_zero]
  · by_cases hpβ : p ∈ tsupport β
    · exact (hOK p (hβO hpβ)).combine h' hβ
    · refine h'.congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hpβ] with q hq e
      simp [hq]

private theorem exists_isCarrierAt_of_local {K : Set S} (hK : IsClosed K)
    (h : ∀ p ∈ K, ∃ Θ, IsCarrierAt J' i e₀ y Θ p) : ∃ Θ, ∀ p ∈ K, IsCarrierAt J' i e₀ y Θ p := by
  suffices h : ∃ C : Set S, IsClosed C ∧ K ⊆ C ∧ ∃ Θ, ∀ p ∈ C, IsCarrierAt J' i e₀ y Θ p by
    obtain ⟨C, -, hKC, Θ, hΘ⟩ := h
    exact ⟨Θ, fun p hp => hΘ p (hKC hp)⟩
  refine hK.isCompact.induction_on (p := fun A => ∃ C : Set S, IsClosed C ∧
      A ⊆ C ∧ ∃ Θ, ∀ p ∈ C, IsCarrierAt J' i e₀ y Θ p)
    ⟨∅, isClosed_empty, subset_rfl, 0, by simp⟩
    (fun _ _ hAB ⟨C, hC, hBC, h⟩ => ⟨C, hC, hAB.trans hBC, h⟩) ?_ fun p hp => ?_
  · rintro A B ⟨C, hC, hAC, Θ, hΘ⟩ ⟨C', hC', hBC', Θ', hΘ'⟩
    obtain ⟨Ψ, h1, h2⟩ := exists_isCarrierAt_glue hC hΘ Θ'
    exact ⟨C ∪ C', hC.union hC', union_subset_union hAC hBC', Ψ, fun p hp => hp.elim
      (fun hp => (hΘ p hp).congr (h1.eventually_nhdsSet.self_of_nhdsSet p hp))
      fun hp => h2 p (hΘ' p hp)⟩
  · obtain ⟨Θ, hΘ⟩ := h p hp
    obtain ⟨C, hC, hCc, hCΘ⟩ := exists_mem_nhds_isClosed_subset hΘ.eventually
    exact ⟨C, mem_nhdsWithin_of_mem_nhds hC, C, hCc, subset_rfl, Θ, fun q hq => hCΘ hq⟩

end Glue

section Local

variable [BorderedRiemannSurface S]

/-- The differentials of a smooth family of maps carry smooth vector fields to smooth fields. -/
theorem contMDiffAt_curveDeriv_family
    (hs : ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : P × S => y q.1 q.2) (e₀, p))
    {a : S → EuclideanSpace ℝ (Fin 2)} (ha : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2).tangent ∞
      (fun q => (⟨q, a q⟩ : TangentBundle (𝓡∂ 2) S)) p) :
    ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E).tangent ∞ (fun q => (⟨y q.1 q.2,
      curveDeriv (E := E) (y q.1) q.2 (a q.2)⟩ : TangentBundle 𝓘(ℝ, E) X)) (e₀, p) := by
  have h1 : ContMDiffAt ((𝓘(ℝ, P).prod (𝓡∂ 2)).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (uncurry fun (q : P × S) p => y q.1 p) ((e₀, p), p) :=
    ContMDiffAt.comp (g := fun q : P × S => y q.1 q.2)
      (f := fun r : (P × S) × S => (r.1.1, r.2)) ((e₀, p), p) hs
        ((contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd)
  have h2 := ContMDiffAt.mfderiv (m := ∞) (fun (q : P × S) p => y q.1 p) Prod.snd h1 contMDiffAt_snd
    (by simp)
  have h3 := ha.comp (e₀, p) (contMDiffAt_snd (I := 𝓘(ℝ, P)) (J := 𝓡∂ 2))
  exact ContMDiffAt.clm_apply_of_inCoordinates (E₁ := (TangentSpace (𝓡∂ 2) : S → Type))
    (E₂ := (TangentSpace 𝓘(ℝ, E) : X → Type)) (b₁ := Prod.snd) (b₂ := fun q : P × S => y q.1 q.2)
    (ϕ := fun q => mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (y q.1) q.2) (v := fun q => a q.2) h2 h3 hs

omit [BorderedRiemannSurface S] in
private theorem contMDiffAt_structureAt_family {r : P × S} {O : Set P} (hO : O ∈ 𝓝 r.1)
    (hJ : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (J' q.1 q.2)) (O ×ˢ univ))
    (hs : ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : P × S => y q.1 q.2) r)
    {f : P × S → E} (hf : ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨y q.1 q.2, f q⟩ : TangentBundle 𝓘(ℝ, E) X)) r) :
    ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E).tangent ∞ (fun q =>
      (⟨y q.1 q.2, structureAt (J' q.1) (y q.1 q.2) (f q)⟩ : TangentBundle 𝓘(ℝ, E) X)) r :=
  ContMDiffAt.clm_bundle_apply (ContMDiffAt.comp r
    (hJ.contMDiffAt (x := (r.1, y r.1 r.2)) (prod_mem_nhds hO univ_mem))
      (contMDiffAt_fst.prodMk hs)) hf

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [BorderedRiemannSurface S]
  [IsManifold 𝓘(ℝ, E) ∞ X] in
private theorem comp_inverse_mem_carriers {q : P × S} {f f' : Fin 3 → E}
    (h₀ : ∀ v, structureAt (J' e₀) (y e₀ q.2) (structureAt (J' e₀) (y e₀ q.2) v) = -v)
    (h : ∀ v, structureAt (J' q.1) (y q.1 q.2) (structureAt (J' q.1) (y q.1 q.2) v) = -v)
    (hi : (coordMap f fun k => structureAt (J' e₀) (y e₀ q.2) (f k)).IsInvertible)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ≠ 0) (hf : f 2 = curveDeriv (y e₀) q.2 a)
    (hf' : f' 2 = curveDeriv (y q.1) q.2 a) (hu : ∀ v, curveDeriv (E := E) (y e₀) q.2 (turn v) =
      structureAt (J' e₀) (y e₀ q.2) (curveDeriv (y e₀) q.2 v))
    (hh : ∀ a, ∃ b, structureAt (J' q.1) (y q.1 q.2) (curveDeriv (y q.1) q.2 a) =
      curveDeriv (y q.1) q.2 b)
    (hr : ∀ m v w, threefoldDeriv (E := E) i m v =
      structureAt (J' e₀) (i m) (threefoldDeriv i m w) → v = 0)
    (hb : q.2 ∈ (𝓡∂ 2).boundary S → ∀ m, i m = y e₀ q.2 → ∀ k,
      f k ∈ (threefoldDeriv (E := E) i m).range)
    (hb' : q.2 ∈ (𝓡∂ 2).boundary S → ∀ m, i m = y q.1 q.2 → ∀ k,
      f' k ∈ (threefoldDeriv (E := E) i m).range) :
    (coordMap f' fun k => structureAt (J' q.1) (y q.1 q.2) (f' k)).comp
      (coordMap f fun k => structureAt (J' e₀) (y e₀ q.2) (f k)).inverse ∈
        carriers J' i e₀ y q := by
  set J₀ := structureAt (J' e₀) (y e₀ q.2)
  set J₁ := structureAt (J' q.1) (y q.1 q.2)
  set F := coordMap f fun k => J₀ (f k)
  set F' := coordMap f' fun k => J₁ (f' k)
  refine ⟨fun v => ?_, fun b => ?_, fun hq m m' hm hm' v => ?_⟩
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← coordMap_I_smul h,
      hi.inverse_apply_eq.2 (show J₀ v = F (Complex.I • F.inverse v) by
        rw [coordMap_I_smul h₀, hi.self_apply_inverse])]
  · obtain ⟨s, t, rfl⟩ := exists_eq_smul_add_smul_turn ha b
    obtain ⟨c, hc⟩ := hh a
    have h1 : F.inverse (curveDeriv (y e₀) q.2 (s • a + t • turn a)) = Pi.single 2 ⟨s, t⟩ := by
      refine hi.inverse_apply_eq.2 ?_
      simp [F, coordMap_apply, Fin.sum_univ_three, hf, hu]
    refine ⟨s • a + t • c, ?_⟩
    rw [ContinuousLinearMap.comp_apply, h1]
    simp [F', coordMap_apply, Fin.sum_univ_three, hf', J₁, hc]
  · choose w hw using hb hq m hm
    choose w' hw' using hb' hq m' hm'
    set z := F.inverse (threefoldDeriv i m v)
    have h1 : threefoldDeriv i m v = ∑ k, ((z k).re • f k + (z k).im • J₀ (f k)) :=
      (hi.self_apply_inverse _).symm.trans (coordMap_apply _ _ _)
    have h2 (x : Fin 3 → ℝ) : threefoldDeriv i m (∑ k, x k • w k) = ∑ k, x k • f k := by
      simp only [map_sum, map_smul]
      exact Finset.sum_congr rfl fun k _ => congrArg _ (hw k)
    have h3 : threefoldDeriv i m (v - ∑ k, (z k).re • w k) =
        J₀ (threefoldDeriv i m (∑ k, (z k).im • w k)) := by
      rw [map_sub, h1, h2, h2, Finset.sum_add_distrib, add_sub_cancel_left, map_sum]
      simp only [map_smul]
    have h4 : J₀ (threefoldDeriv i m (∑ k, (z k).im • w k)) = 0 := by
      rw [← h3, hr m (v - ∑ k, (z k).re • w k) _ (by rw [hm]; exact h3), map_zero]
    have h5 : (fun k => ((z k).im : ℂ)) = 0 := by
      refine hi.injective ((?_ : _ = (0 : E)).trans (map_zero F).symm)
      have h5 := h₀ (threefoldDeriv i m (∑ k, (z k).im • w k))
      rw [h4, map_zero, zero_eq_neg, h2] at h5
      simp [F, coordMap_apply, h5]
    refine ⟨∑ k, (z k).re • w' k, ?_⟩
    have h6 (k) : (z k).im = 0 := Complex.ofReal_eq_zero.1 (congrFun h5 k)
    have h7 : F' z = ∑ k, (z k).re • f' k := by simp [F', coordMap_apply, h6]
    refine Eq.trans ?_ h7.symm
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (hw' k)

private theorem exists_localField (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (hs : ContinuousAt (fun q : P × S => y q.1 q.2) (e₀, p)) {v : E}
    (hv : p ∈ (𝓡∂ 2).boundary S → ∃ m, i m = y e₀ p ∧ v ∈ (threefoldDeriv (E := E) i m).range) :
    ∃ g : X → E, g (y e₀ p) = v ∧ ∀ᶠ q : P × S in 𝓝 (e₀, p),
      (ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : P × S => y q.1 q.2) q →
        ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E).tangent ∞
          (fun q => (⟨y q.1 q.2, g (y q.1 q.2)⟩ : TangentBundle 𝓘(ℝ, E) X)) q) ∧
      (q.2 ∈ (𝓡∂ 2).boundary S → ∀ m, i m = y q.1 q.2 →
        g (y q.1 q.2) ∈ (threefoldDeriv (E := E) i m).range) := by
  by_cases hp : p ∈ (𝓡∂ 2).boundary S
  · obtain ⟨m₀, hm₀, v, rfl⟩ := hv hp
    obtain ⟨c, hc, v₀, U, hU, hUc, hv₀, hUb⟩ := exists_chartField_eq_threefoldDeriv hi m₀ v
    rw [hm₀] at hU hv₀
    refine ⟨chartField c v₀, hv₀, ?_⟩
    filter_upwards [hs.preimage_mem_nhds hU] with q hq
    refine ⟨fun h => contMDiffAt_chartField hc v₀ h (hUc hq), fun _ m hm => ?_⟩
    obtain ⟨w, hw⟩ := hUb m (hm ▸ hq)
    exact ⟨w, (hm ▸ hw).symm⟩
  · have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (y e₀ p)
    obtain ⟨v₀, hv₀⟩ := exists_chartField_eq hc (mem_chart_source E (y e₀ p)) v
    refine ⟨_, hv₀, ?_⟩
    filter_upwards [hs.preimage_mem_nhds ((chartAt E (y e₀ p)).open_source.mem_nhds
      (mem_chart_source E _)), continuousAt_snd.preimage_mem_nhds
        (((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).isOpen_compl.mem_nhds hp)] with q hq hqb
    exact ⟨fun h => contMDiffAt_chartField hc v₀ h hq, fun h => absurd h hqb⟩

omit [BorderedRiemannSurface S] in
private theorem contMDiffAt_coordMap {n : ℕ} {q₀ : P × S} {f f' : P × S → Fin n → E}
    (hf : ∀ k, ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨y q.1 q.2, f q k⟩ : TangentBundle 𝓘(ℝ, E) X)) q₀)
    (hf' : ∀ k, ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨y q.1 q.2, f' q k⟩ : TangentBundle 𝓘(ℝ, E) X)) q₀)
    (hs : ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : P × S => y q.1 q.2) q₀)
    (c : Fin n → ℂ) : ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨y q.1 q.2, coordMap (f q) (f' q) c⟩ : TangentBundle 𝓘(ℝ, E) X)) q₀ := by
  have h1 (r : ℝ) : ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) ∞ (fun _ => r) q₀ :=
    contMDiffAt_const
  refine Bundle.contMDiffAt_totalSpace.2 ⟨hs, (contMDiffAt_finsetSum (t := Finset.univ) fun k _ =>
    ((h1 (c k).re).smul (Bundle.contMDiffAt_totalSpace.1 (hf k)).2).add
      ((h1 (c k).im).smul (Bundle.contMDiffAt_totalSpace.1 (hf' k)).2)).congr_of_eventuallyEq
        (.of_forall fun q => ?_)⟩
  change tangentCoordChange 𝓘(ℝ, E) (y q.1 q.2) (y q₀.1 q₀.2) (y q.1 q.2)
    (coordMap (f q) (f' q) c) = _
  rw [coordMap_apply, map_sum]
  simp only [map_add, map_smul]
  rfl

private theorem exists_isCarrierAt [IsManifold (𝓡 3) ∞ M] [FiniteDimensional ℝ E]
    (hJ : IsSmoothFamily J' e₀) (hy : IsBorderedCurve (J' e₀) i (y e₀)) {p₀ : S}
    (hs : ∀ᶠ r in 𝓝 (e₀, p₀),
      ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : P × S => y q.1 q.2) r)
    (hh : ∀ᶠ q in 𝓝 (e₀, p₀), ∀ a, ∃ b,
      structureAt (J' q.1) (y q.1 q.2) (curveDeriv (y q.1) q.2 a) = curveDeriv (y q.1) q.2 b)
    (hb : ∀ᶠ q in 𝓝 (e₀, p₀), q.2 ∈ (𝓡∂ 2).boundary S → y q.1 q.2 ∈ range i) :
    ∃ Θ, IsCarrierAt J' i e₀ y Θ p₀ := by
  have hJ₀ (x : X) (v : E) : structureAt (J' e₀) x (structureAt (J' e₀) x v) = -v :=
    structureAt_structureAt hy.isAlmostComplexStructure x v
  -- a vector field on the surface
  let a (q : S) : EuclideanSpace ℝ (Fin 2) :=
    tangentCoordChange (𝓡∂ 2) p₀ q q (EuclideanSpace.single 1 1)
  have ha : ∀ᶠ p in 𝓝 p₀, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2).tangent ∞
      (fun q => (⟨q, a q⟩ : TangentBundle (𝓡∂ 2) S)) p ∧ a p ≠ 0 ∧
        (p ∈ (𝓡∂ 2).boundary S → ∃ r, a p = EuclideanSpace.single 1 r) := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡∂ 2) p₀] with p hp
    refine ⟨Bundle.contMDiffAt_totalSpace.2 ⟨contMDiffAt_id,
      (contMDiffAt_comp_coordChange hp).clm_apply contMDiffAt_const⟩, fun h => ?_, fun hb => ?_⟩
    · have h1 : tangentCoordChange (𝓡∂ 2) p p₀ p (a p) = EuclideanSpace.single 1 1 :=
        (tangentCoordChange_comp ⟨⟨hp, mem_extChartAt_source p⟩, hp⟩).trans
          (tangentCoordChange_self hp)
      rw [h, map_zero] at h1
      simpa using congrArg (· 1) h1
    · rw [extChartAt_source] at hp
      exact (exists_tangentCoordChange_single hp hb).imp fun r hr => hr.2
  -- frames along the curves, at the boundary tangent to the threefold
  have ht : curveDeriv (E := E) (y e₀) p₀ (a p₀) ≠ 0 := fun h =>
    ha.self_of_nhds.2.1 (hy.injective p₀ (h.trans (map_zero _).symm))
  obtain ⟨V, hV, hVb⟩ : ∃ V : Submodule ℝ E,
      V ⊔ V.map (structureAt (J' e₀) (y e₀ p₀)).toLinearMap = ⊤ ∧ (p₀ ∈ (𝓡∂ 2).boundary S →
        ∃ m, i m = y e₀ p₀ ∧ V ≤ (threefoldDeriv (E := E) i m).range) := by
    by_cases hp : p₀ ∈ (𝓡∂ 2).boundary S
    · obtain ⟨m, hm⟩ := hy.mapsTo hp
      refine ⟨(threefoldDeriv i m).range, Submodule.eq_top_iff'.2 fun e => ?_,
        fun _ => ⟨m, hm, le_rfl⟩⟩
      obtain ⟨v, w, rfl⟩ := hy.exists_add_structureAt_eq m e
      exact hm ▸ Submodule.add_mem_sup ⟨v, rfl⟩ ⟨_, ⟨w, rfl⟩, rfl⟩
    · exact ⟨⊤, top_sup_eq _, fun h => absurd h hp⟩
  obtain ⟨b, hbV, c, hcV, hF₀⟩ := exists_isInvertible_coordMap (hJ₀ (y e₀ p₀)) hy.finrank_eq hV ht
  have hs₀ := hs.self_of_nhds.continuousAt
  obtain ⟨g, hg, hg'⟩ := exists_localField (v := b) hy.isSmoothEmbedding hs₀ fun hp =>
    (hVb hp).imp fun m hm => ⟨hm.1, hm.2 hbV⟩
  obtain ⟨g', hg₂, hg₂'⟩ := exists_localField (v := c) hy.isSmoothEmbedding hs₀ fun hp =>
    (hVb hp).imp fun m hm => ⟨hm.1, hm.2 hcV⟩
  let f (q : P × S) : Fin 3 → E :=
    ![g (y q.1 q.2), g' (y q.1 q.2), curveDeriv (y q.1) q.2 (a q.2)]
  have hfb : ∀ᶠ q in 𝓝 (e₀, p₀), q.2 ∈ (𝓡∂ 2).boundary S → ∀ m, i m = y q.1 q.2 → ∀ k,
      f q k ∈ (threefoldDeriv (E := E) i m).range := by
    filter_upwards [hg', hg₂', hb.eventually_nhds, hs, continuousAt_snd.eventually ha]
      with q hq hq' hbq hsq haq hqb m hm k
    fin_cases k
    · exact hq.2 hqb m hm
    · exact hq'.2 hqb m hm
    · obtain ⟨r, hr⟩ := haq.2.2 hqb
      have h3 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ (y q.1) q.2 :=
        ContMDiffAt.comp (g := fun q : P × S => y q.1 q.2) (f := fun p => (q.1, p)) q.2 hsq
          (contMDiffAt_const.prodMk contMDiffAt_id)
      obtain ⟨w, hw⟩ := exists_threefoldDeriv_eq_of_eventually hy.isSmoothEmbedding
        (h3.mdifferentiableAt (by simp)) hqb ((tendsto_prodMk_left q.1 q.2).eventually hbq) hm
          (EuclideanSpace.single 0 r)
      refine ⟨w, hw.trans (congrArg _ (Eq.trans ?_ hr.symm))⟩
      ext j
      fin_cases j <;> simp [insertZero]
  -- the linear maps that carry frames to frames
  let F (q : P × S) : (Fin 3 → ℂ) →L[ℝ] E :=
    coordMap (f q) fun k => structureAt (J' q.1) (y q.1 q.2) (f q k)
  obtain ⟨O, hO, hJO, hJc⟩ := hJ
  have hFs : ∀ᶠ r in 𝓝 (e₀, p₀), ∀ c, ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨y q.1 q.2, F q c⟩ : TangentBundle 𝓘(ℝ, E) X)) r := by
    filter_upwards [hs, continuousAt_snd.eventually ha, hg', hg₂',
      continuousAt_fst.eventually (eventually_eventually_nhds.2 hO)] with r hr har hgr hgr' hOr c
    have h1 (k) : ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E).tangent ∞
        (fun q => (⟨y q.1 q.2, f q k⟩ : TangentBundle 𝓘(ℝ, E) X)) r := by
      fin_cases k
      exacts [hgr.1 hr, hgr'.1 hr, contMDiffAt_curveDeriv_family hr har.1]
    exact contMDiffAt_coordMap h1 (fun k => contMDiffAt_structureAt_family hOr hJc hr (h1 k)) hr c
  have hFi : ∀ᶠ q in 𝓝 (e₀, p₀), (F q).IsInvertible :=
    eventually_isInvertible_field hFs.self_of_nhds (by
      have h1 : f (e₀, p₀) = ![b, c, curveDeriv (y e₀) p₀ (a p₀)] := by simp only [f, hg, hg₂]
      simp only [F, h1]
      exact hF₀)
  have hp : Tendsto (fun q : P × S => (e₀, q.2)) (𝓝 (e₀, p₀)) (𝓝 (e₀, p₀)) :=
    (continuous_const.prodMk continuous_snd).tendsto (e₀, p₀)
  refine ⟨fun e p => (F (e, p)).comp (F (e₀, p)).inverse, ?_,
    ((tendsto_prodMk_left e₀ p₀).eventually hFi).mono fun q hq => hq.self_comp_inverse, ?_⟩
  · filter_upwards [hFs, hp.eventually hFs, hp.eventually hFi] with r hr hr' hri w hw
    have h1 (c) : ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E).tangent ∞
        (fun q : P × S => (⟨y e₀ q.2, F (e₀, q.2) c⟩ : TangentBundle 𝓘(ℝ, E) X)) r :=
      ContMDiffAt.comp r (f := fun q : P × S => (e₀, q.2)) (hr' c)
        (contMDiffAt_const.prodMk contMDiffAt_snd)
    exact contMDiffAt_clm_apply_field hr
      (contMDiffAt_inverse_apply_field (B := fun q : P × S => F (e₀, q.2)) h1 hri hw)
  · filter_upwards [hh, hfb, hp.eventually hfb, hp.eventually hFi, continuousAt_snd.eventually ha,
      continuousAt_fst.eventually (eventually_mem_set.2 hO)] with q hhq hbq hbq' hFq haq hOq
    exact comp_inverse_mem_carriers (hJ₀ _) (structureAt_structureAt (hJO q.1 hOq) _) hFq
      haq.2.1 rfl rfl (hy.isHolomorphic q.2) hhq hy.isTotallyReal hbq' hbq

end Local

/-- Linear maps with the properties of a transport and the inverse maps are a transport. -/
theorem isTransport_inverse [FiniteDimensional ℝ E] {K : Set S}
    (hy : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (y e₀))
    (h1 : ∀ p ∈ K, ∀ᶠ r in 𝓝 (e₀, p), ∀ w : P × S → E,
      ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E).tangent ∞
        (fun q => (⟨y e₀ q.2, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) r →
      ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E).tangent ∞
        (fun q => (⟨y q.1 q.2, Θ q.1 q.2 (w q)⟩ : TangentBundle 𝓘(ℝ, E) X)) r)
    (h2 : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, Θ e₀ q = ContinuousLinearMap.id ℝ E)
    (h3 : ∀ p ∈ K, ∀ᶠ q in 𝓝 (e₀, p), ∀ v, Θ q.1 q.2 (structureAt (J' e₀) (y e₀ q.2) v) =
      structureAt (J' q.1) (y q.1 q.2) (Θ q.1 q.2 v))
    (h4 : ∀ p ∈ K, ∀ᶠ q in 𝓝 (e₀, p), ∀ a, ∃ b,
      Θ q.1 q.2 (curveDeriv (y e₀) q.2 a) = curveDeriv (y q.1) q.2 b)
    (h5 : ∀ p ∈ K, ∀ᶠ q in 𝓝 (e₀, p), q.2 ∈ (𝓡∂ 2).boundary S → ∀ m v, i m = y e₀ q.2 →
      ∃ m' v', i m' = y q.1 q.2 ∧ Θ q.1 q.2 (threefoldDeriv i m v) = threefoldDeriv i m' v') :
    IsTransport J' i e₀ y K Θ fun e p => (Θ e p).inverse := by
  have hg (r : P × S) : ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : P × S => y e₀ q.2) r :=
    (hy.contMDiffAt (x := r.2)).comp r contMDiffAt_snd
  have h6 (p) (hp : p ∈ K) : ∀ᶠ q : P × S in 𝓝 (e₀, p), (Θ q.1 q.2).IsInvertible :=
    eventually_isInvertible_of_field (T := fun q : P × S => Θ q.1 q.2) (hg _)
      (h1 p hp).self_of_nhds (by rw [(h2 p hp).self_of_nhds]; exact ⟨.refl ℝ E, rfl⟩)
  refine ⟨h1, fun p hp => ?_, h2, fun p hp => ?_, h3, h4, h5⟩
  · filter_upwards [h1 p hp, h6 p hp] with r hr hr' w hw
    exact contMDiffAt_inverse_of_field (T := fun q : P × S => Θ q.1 q.2) (hg r) hr hr' hw
  · filter_upwards [h6 p hp] with q hq v
    exact ⟨hq.inverse_apply_self v, hq.self_apply_inverse v⟩

/-- **Transport to nearby curves.** Tangent vectors of `X` along a curve are carried to those along
nearby curves, in a given way near a closed set `Z`. -/
theorem exists_isTransport [IsManifold (𝓡 3) ∞ M] [FiniteDimensional ℝ E] [BorderedRiemannSurface S]
    [CompactSpace S] {K : Set S} (hJ : IsSmoothFamily J' e₀) (hy : IsBorderedCurve (J' e₀) i (y e₀))
    (hK : IsClosed K) (hs : ∀ p ∈ K, ∀ᶠ r in 𝓝 (e₀, p),
      ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : P × S => y q.1 q.2) r)
    (hh : ∀ p ∈ K, ∀ᶠ q in 𝓝 (e₀, p), ∀ a, ∃ b,
      structureAt (J' q.1) (y q.1 q.2) (curveDeriv (y q.1) q.2 a) = curveDeriv (y q.1) q.2 b)
    (hb : ∀ p ∈ K, ∀ᶠ q in 𝓝 (e₀, p), q.2 ∈ (𝓡∂ 2).boundary S → y q.1 q.2 ∈ range i) {Z : Set S}
    (hZ : IsClosed Z) (hZK : Z ⊆ K) {Θ₀ Θ₀' : P → S → E →L[ℝ] E}
    (h₀ : IsTransport J' i e₀ y Z Θ₀ Θ₀') :
    ∃ Θ Θ' : P → S → E →L[ℝ] E, IsTransport J' i e₀ y K Θ Θ' ∧
      ∀ p ∈ Z, ∀ᶠ q in 𝓝 (e₀, p), Θ q.1 q.2 = Θ₀ q.1 q.2 ∧ Θ' q.1 q.2 = Θ₀' q.1 q.2 := by
  obtain ⟨Θ₁, h₁⟩ := exists_isCarrierAt_of_local hK fun p hp =>
    exists_isCarrierAt hJ hy (hs p hp) (hh p hp) (hb p hp)
  have h2 (p) (hp : p ∈ Z) : IsCarrierAt J' i e₀ y Θ₀ p := by
    refine ⟨h₀.contMDiffAt p hp, h₀.apply_self p hp, ?_⟩
    filter_upwards [h₀.map_structure p hp, h₀.map_curveDeriv p hp, h₀.map_threefoldDeriv p hp]
      with q hq hq' hq''
    refine ⟨hq, fun a => (hq' a).imp fun b hb => hb.symm, fun hqb m m' hm hm' v => ?_⟩
    obtain ⟨m₂, w, hm₂, hw⟩ := hq'' hqb m v hm
    obtain rfl := hy.isSmoothEmbedding.isEmbedding.injective (hm₂.trans hm'.symm)
    exact ⟨w, hw.symm⟩
  obtain ⟨Θ, h3, h4⟩ := exists_isCarrierAt_glue hZ h2 Θ₁
  have h5 (p) (hp : p ∈ K) := h4 p (h₁ p hp)
  have h6 := isTransport_inverse (K := K) hy.contMDiff (fun p hp => (h5 p hp).contMDiffAt)
    (fun p hp => (h5 p hp).apply_self) (fun p hp => (h5 p hp).mem_carriers.mono fun q hq => hq.1)
    (fun p hp => (h5 p hp).mem_carriers.mono fun q hq a => (hq.2.1 a).imp fun b hb => hb.symm)
    fun p hp => by
      filter_upwards [(h5 p hp).mem_carriers, hb p hp] with q hq hq' hqb m v hm
      obtain ⟨m', hm'⟩ := hq' hqb
      obtain ⟨w, hw⟩ := hq.2.2 hqb m m' hm hm' v
      exact ⟨m', w, hm', hw.symm⟩
  refine ⟨Θ, _, h6, fun p hp => ?_⟩
  have h8 : ∀ᶠ q : P × S in 𝓝 (e₀, p), ∀ e, Θ e q.2 = Θ₀ e q.2 :=
    (continuousAt_snd (p := (e₀, p))).eventually (p := fun x => ∀ e, Θ e x = Θ₀ e x)
      (h3.eventually_nhdsSet.self_of_nhdsSet p hp)
  filter_upwards [h8, h₀.symm_apply p hp, h6.symm_apply p (hZK hp)] with q hq hq' hq''
  refine ⟨hq q.1, ContinuousLinearMap.ext fun v => ?_⟩
  rw [← (hq' v).2, ← hq, (hq'' _).1, hq, (hq' v).2]

/-- Transport is a local notion. -/
theorem isTransport_of_forall {K : Set S} (h : ∀ p ∈ K, ∃ Θ₁ Θ₁', IsTransport J' i e₀ y {p} Θ₁ Θ₁' ∧
      ∀ᶠ q in 𝓝 (e₀, p), Θ q.1 q.2 = Θ₁ q.1 q.2 ∧ Θ' q.1 q.2 = Θ₁' q.1 q.2) :
    IsTransport J' i e₀ y K Θ Θ' := by
  choose! Θ₁ Θ₁' h₁ h₂ using h
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_,
    fun p hp => ?_, fun p hp => ?_⟩
  · filter_upwards [(h₁ p hp).contMDiffAt p rfl, (h₂ p hp).eventually_nhds] with r hr hr' w hw
    exact (hr w hw).congr_of_eventuallyEq (hr'.mono fun q hq =>
      congrArg (fun T : E →L[ℝ] E => (⟨y q.1 q.2, T (w q)⟩ : TangentBundle 𝓘(ℝ, E) X)) hq.1)
  · filter_upwards [(h₁ p hp).contMDiffAt_symm p rfl, (h₂ p hp).eventually_nhds] with r hr hr' w hw
    exact (hr w hw).congr_of_eventuallyEq (hr'.mono fun q hq =>
      congrArg (fun T : E →L[ℝ] E => (⟨y e₀ q.2, T (w q)⟩ : TangentBundle 𝓘(ℝ, E) X)) hq.2)
  · filter_upwards [(h₁ p hp).apply_self p rfl, (tendsto_prodMk_left e₀ p).eventually (h₂ p hp)]
      with q hq hq'
    exact hq'.1.trans hq
  · filter_upwards [(h₁ p hp).symm_apply p rfl, h₂ p hp] with q hq hq'
    rwa [hq'.1, hq'.2]
  · filter_upwards [(h₁ p hp).map_structure p rfl, h₂ p hp] with q hq hq'
    rwa [hq'.1]
  · filter_upwards [(h₁ p hp).map_curveDeriv p rfl, h₂ p hp] with q hq hq'
    rwa [hq'.1]
  · filter_upwards [(h₁ p hp).map_threefoldDeriv p rfl, h₂ p hp] with q hq hq'
    rwa [hq'.1]

/-- **Transport in a given way near some points.**  A transport that is given on the neighbourhood
`C` of the points of `N`, but perhaps not at these points, is continued to the other points. -/
theorem exists_isTransport_eqOn [IsManifold (𝓡 3) ∞ M] [FiniteDimensional ℝ E]
    [BorderedRiemannSurface S] [CompactSpace S] (hJ : IsSmoothFamily J' e₀)
    (hy : IsBorderedCurve (J' e₀) i (y e₀)) {N C : Set S} (hC : IsClosed C) (hN : N ⊆ interior C)
    (hs : ∀ p ∉ N, ∀ᶠ r in 𝓝 (e₀, p),
      ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : P × S => y q.1 q.2) r)
    (hh : ∀ p ∉ N, ∀ᶠ q in 𝓝 (e₀, p), ∀ a, ∃ b,
      structureAt (J' q.1) (y q.1 q.2) (curveDeriv (y q.1) q.2 a) = curveDeriv (y q.1) q.2 b)
    (hb : ∀ p ∉ N, ∀ᶠ q in 𝓝 (e₀, p), q.2 ∈ (𝓡∂ 2).boundary S → y q.1 q.2 ∈ range i)
    {Θ₀ Θ₀' : P → S → E →L[ℝ] E} (h₀ : IsTransport J' i e₀ y (C \ N) Θ₀ Θ₀') :
    ∃ Θ Θ' : P → S → E →L[ℝ] E, IsTransport J' i e₀ y Nᶜ Θ Θ' ∧
      ∀ p ∈ C, ∀ e, Θ e p = Θ₀ e p ∧ Θ' e p = Θ₀' e p := by
  classical
  have hK {p} (hp : p ∈ (interior C)ᶜ) : p ∉ N := fun h => hp (hN h)
  obtain ⟨Θ₁, Θ₁', h₁, h₂⟩ := exists_isTransport hJ hy isOpen_interior.isClosed_compl
    (fun p hp => hs p (hK hp)) (fun p hp => hh p (hK hp)) (fun p hp => hb p (hK hp))
    (hC.inter isOpen_interior.isClosed_compl) inter_subset_right
    (h₀.mono fun p hp => ⟨hp.1, hK hp.2⟩)
  refine ⟨fun e p => if p ∈ C then Θ₀ e p else Θ₁ e p,
    fun e p => if p ∈ C then Θ₀' e p else Θ₁' e p, isTransport_of_forall fun p hp => ?_,
    fun p hp e => ⟨if_pos hp, if_pos hp⟩⟩
  by_cases hpC : p ∈ C
  · refine ⟨Θ₀, Θ₀', h₀.mono (singleton_subset_iff.2 ⟨hpC, hp⟩), ?_⟩
    by_cases hpi : p ∈ interior C
    · filter_upwards [continuousAt_snd.preimage_mem_nhds (mem_interior_iff_mem_nhds.1 hpi)]
        with q hq
      exact ⟨if_pos hq, if_pos hq⟩
    · filter_upwards [h₂ p ⟨hpC, hpi⟩] with q hq
      exact ⟨ite_eq_left_iff.2 fun _ => hq.1, ite_eq_left_iff.2 fun _ => hq.2⟩
  · refine ⟨Θ₁, Θ₁', h₁.mono (singleton_subset_iff.2 fun h => hpC (interior_subset h)), ?_⟩
    filter_upwards [continuousAt_snd.preimage_mem_nhds (hC.isOpen_compl.mem_nhds hpC)] with q hq
    exact ⟨if_neg hq, if_neg hq⟩

end BareCurves
