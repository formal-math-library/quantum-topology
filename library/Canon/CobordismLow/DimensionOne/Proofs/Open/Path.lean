import Canon.CobordismLow.DimensionOne.Proofs.Open.Flow
import Canon.CobordismLow.DimensionOne.Proofs.Setting
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart

/-!
# The paths of a framing

A path in a member follows the framing when its velocity is the framing vector.  The velocity is
tested by linear forms, and in finitely many coordinates the paths are those of a tangent field.

## Main definitions

* `CobordismLow.DimensionOne.IsFramingPath`: paths following a framing.

## Main results

* `CobordismLow.DimensionOne.IsFramingPath.eqOn`: a path is determined by one of its points.
-/

open Set Filter Topology Canon.Bordism

namespace CobordismLow.DimensionOne

variable {a : SimplexCategory} {T : Set (Point 1 a.len)} (φ : Framing T)

open scoped Classical in
/-- The vector of a framing at a point, zero outside the family. -/
noncomputable def framingVec (p : Point 1 a.len) : Canon.Bordism.Ambient 1 :=
  if h : p ∈ T then φ.vec ⟨p, h⟩ 0 else 0

/-- At a point of the family it is the vector of the framing. -/
theorem framingVec_of_mem {p : Point 1 a.len} (h : p ∈ T) : framingVec φ p = φ.vec ⟨p, h⟩ 0 :=
  dif_pos h

/-- The framing in the first `N` coordinates. -/
noncomputable def coordField (N : ℕ)
    (q : ((Fin N → ℝ) × (Fin 1 → ℝ)) × Canon.TopologicalSimplex a.len) :
    (Fin N → ℝ) × (Fin 1 → ℝ) :=
  projLinear 1 N (framingVec φ (inclPoint N q))

/-- A path in the member at `s` whose velocity is the vector of the framing. -/
def IsFramingPath (s : Canon.TopologicalSimplex a.len) (γ : ℝ → Canon.Bordism.Ambient 1)
    (X : Set ℝ) : Prop :=
  ∀ x ∈ X, (γ x, s) ∈ T ∧ ∀ L : Canon.Bordism.Ambient 1 →L[ℝ] ℝ,
    HasDerivWithinAt (fun y ↦ L (γ y)) (L (framingVec φ (γ x, s))) X x

variable {φ} {s : Canon.TopologicalSimplex a.len} {γ η : ℝ → Canon.Bordism.Ambient 1}
  {X Y : Set ℝ}

/-- A path stays in the family. -/
theorem IsFramingPath.mem (h : IsFramingPath φ s γ X) {x : ℝ} (hx : x ∈ X) : (γ x, s) ∈ T :=
  (h x hx).1

/-- A path restricts to smaller sets. -/
theorem IsFramingPath.mono (h : IsFramingPath φ s γ X) (hY : Y ⊆ X) : IsFramingPath φ s γ Y :=
  fun x hx ↦ ⟨(h x (hY hx)).1, fun L ↦ ((h x (hY hx)).2 L).mono hY⟩

/-- A path stays one after a translation of the flow time. -/
theorem IsFramingPath.comp_add (h : IsFramingPath φ s γ X) (c : ℝ) :
    IsFramingPath φ s (fun x ↦ γ (x + c)) ((fun x ↦ x + c) ⁻¹' X) := fun x hx ↦
  ⟨(h (x + c) hx).1, fun L ↦ by
    simpa [Function.comp_def] using ((h (x + c) hx).2 L).scomp x
      ((hasDerivWithinAt_id x ((fun x ↦ x + c) ⁻¹' X)).add_const c) (mapsTo_preimage _ X)⟩

/-- The time along a path changes with the time of the framing. -/
theorem IsFramingPath.hasDerivWithinAt_time (h : IsFramingPath φ s γ X) {x : ℝ} (hx : x ∈ X) :
    HasDerivWithinAt (fun y ↦ (γ y).2 0) ((φ.vec ⟨(γ x, s), h.mem hx⟩ 0).2 0) X x := by
  have := (h x hx).2 ((ContinuousLinearMap.proj 0).comp
    (ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin 1 → ℝ)))
  simpa [framingVec_of_mem φ (h.mem hx)] using this

section Coordinates

variable {N : ℕ}

/-- A point of the family is included from the first `N` coordinates. -/
theorem inclLinear_projLinear_of_mem (hN : ∀ p ∈ T, ∀ j, N ≤ j → p.1.1 j = 0) {p : Point 1 a.len}
    (hp : p ∈ T) : inclLinear 1 N (projLinear 1 N p.1) = p.1 := by
  have := inclPoint_projLinear (hN p hp)
  rw [inclPoint_eq] at this
  exact congrArg Prod.fst this

/-- The vectors of a framing lie in the coordinates of the family. -/
theorem inclLinear_projLinear_framingVec (φ : Framing T)
    (hN : ∀ p ∈ T, ∀ j, N ≤ j → p.1.1 j = 0) {p : Point 1 a.len} (hp : p ∈ T) :
    inclLinear 1 N (projLinear 1 N (framingVec φ p)) = framingVec φ p := by
  obtain ⟨q, rfl⟩ := exists_inclPoint (hN p hp)
  have h : φ.vec ⟨_, hp⟩ 0 ∈ verticalTangent T (inclPoint N q) :=
    φ.span_eq ⟨_, hp⟩ ▸ Submodule.subset_span (mem_range_self 0)
  rw [verticalTangent_inclPoint hN] at h
  obtain ⟨v, -, hv⟩ := h
  replace hv : inclLinear 1 N v = φ.vec ⟨_, hp⟩ 0 := hv
  rw [framingVec_of_mem φ hp, ← hv, projLinear_inclLinear]

variable (hN : ∀ p ∈ T, ∀ j, N ≤ j → p.1.1 j = 0)
  (hS : IsFibrewiseSubmanifold 1 (inclPoint N ⁻¹' T))

include hN in
/-- Point of the coordinates under a point of the family. -/
theorem mem_preimage_inclPoint_iff {e : Canon.Bordism.Ambient 1} (he : (e, s) ∈ T) :
    ((projLinear 1 N e, s) : _ × _) ∈ inclPoint N ⁻¹' T := by
  rw [mem_preimage, inclPoint_projLinear (hN (e, s) he)]
  exact he

include hN hS in
/-- In coordinates a framing is a tangent field. -/
theorem isTangentField_coordField :
    IsTangentField (inclPoint N ⁻¹' T) (coordField φ N) where
  submanifold := hS
  continuousOn := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((projLinear 1 N).continuous.comp ((continuous_apply 0).comp (φ.continuous_vec.comp
      (((continuous_inclPoint N).comp continuous_subtype_val).subtype_mk fun q ↦ q.2)))).congr
      fun q ↦ ?_
    simp [coordField, Set.domRestrict, framingVec_of_mem φ q.2]
  mem_tangent q hq := by
    have h : framingVec φ (inclPoint N q) ∈ verticalTangent T (inclPoint N q) := by
      rw [framingVec_of_mem φ hq]
      exact φ.span_eq ⟨_, hq⟩ ▸ Submodule.subset_span (mem_range_self 0)
    rw [verticalTangent_inclPoint hN] at h
    obtain ⟨v, hv, hve⟩ := h
    replace hve : inclLinear 1 N v = framingVec φ (inclPoint N q) := hve
    rwa [coordField, ← hve, projLinear_inclLinear]
  ne_zero q hq h := by
    refine (φ.linearIndependent ⟨_, hq⟩).ne_zero 0 ?_
    rw [← framingVec_of_mem φ hq, ← inclLinear_projLinear_framingVec φ hN hq,
      show projLinear 1 N (framingVec φ (inclPoint N q)) = 0 from h, map_zero]

include hN in
/-- In coordinates a path of a framing is a path of the tangent field. -/
theorem IsFramingPath.isFlowPath (h : IsFramingPath φ s γ X) :
    IsFlowPath (inclPoint N ⁻¹' T) (coordField φ N) s (fun x ↦ projLinear 1 N (γ x)) X := by
  refine fun x hx ↦ ⟨mem_preimage_inclPoint_iff hN (h.mem hx), ?_⟩
  have hp : inclPoint N (projLinear 1 N (γ x), s) = ((γ x, s) : Point 1 a.len) :=
    inclPoint_projLinear (hN _ (h.mem hx))
  rw [coordField, hp]
  refine HasDerivWithinAt.prodMk (f₁ := fun y ↦ (projLinear 1 N (γ y)).1)
    (f₁' := (projLinear 1 N (framingVec φ (γ x, s))).1)
    (f₂ := fun y ↦ (projLinear 1 N (γ y)).2)
    (f₂' := (projLinear 1 N (framingVec φ (γ x, s))).2) ?_ ?_
  · exact hasDerivWithinAt_pi.2 fun j ↦ (h x hx).2 (((ContinuousLinearMap.proj j).comp
      (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin 1 → ℝ))).comp (projLinear 1 N))
  · exact hasDerivWithinAt_pi.2 fun j ↦ (h x hx).2 (((ContinuousLinearMap.proj j).comp
      (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin 1 → ℝ))).comp (projLinear 1 N))

include hN in
/-- A path of the tangent field in coordinates gives a path of the framing. -/
theorem IsFlowPath.isFramingPath {g : ℝ → (Fin N → ℝ) × (Fin 1 → ℝ)}
    (h : IsFlowPath (inclPoint N ⁻¹' T) (coordField φ N) s g X) :
    IsFramingPath φ s (fun x ↦ inclLinear 1 N (g x)) X := by
  intro x hx
  have hx' : ((inclLinear 1 N (g x), s) : Point 1 a.len) ∈ T := by
    have := (h x hx).1
    rwa [mem_preimage, inclPoint_eq] at this
  refine ⟨hx', fun L ↦ ?_⟩
  have hd := (L.comp (inclLinear 1 N)).hasFDerivAt.comp_hasDerivWithinAt x (h x hx).2
  rw [coordField, inclPoint_eq, ContinuousLinearMap.comp_apply,
    inclLinear_projLinear_framingVec φ hN hx'] at hd
  exact hd

include hN in
/-- A path is continuous. -/
theorem IsFramingPath.continuousOn_of_forall_eq_zero (h : IsFramingPath φ s γ X) :
    ContinuousOn γ X :=
  ((inclLinear 1 N).continuous.comp_continuousOn fun x hx ↦
    ((h.isFlowPath hN) x hx).2.continuousWithinAt).congr
    fun _ hx ↦ (inclLinear_projLinear_of_mem hN (h.mem hx)).symm

end Coordinates

/-- A path in a family of bordisms is continuous. -/
theorem IsFramingPath.continuousOn {m : ℕ} {k : Fin 1 → ℕ} {σ : BordismFamily 1 m k a.len}
    {φ : Framing σ.total} (h : IsFramingPath φ s γ X) : ContinuousOn γ X :=
  h.continuousOn_of_forall_eq_zero σ.isBordismFamily_total.exists_chart.choose_spec.1

/-- Two flow paths on a connected set of times which agree once agree everywhere. -/
theorem IsFlowPath.eqOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Type*} [MetricSpace P] {S : Set (E × P)} {v : E × P → E}
    (hv : IsTangentField S v) {s : P} {γ η : ℝ → E} {X : Set ℝ} (hX : IsPreconnected X)
    (hγ : IsFlowPath S v s γ X) (hη : IsFlowPath S v s η X) {x₀ : ℝ} (hx₀ : x₀ ∈ X)
    (he : γ x₀ = η x₀) : EqOn γ η X := by
  have : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.1 hX
  have hcl : IsClosed {x : X | γ x = η x} :=
    isClosed_eq
      (continuousOn_iff_continuous_domRestrict.1 fun x hx ↦ (hγ x hx).2.continuousWithinAt)
      (continuousOn_iff_continuous_domRestrict.1 fun x hx ↦ (hη x hx).2.continuousWithinAt)
  have hop : IsOpen {x : X | γ x = η x} := by
    refine isOpen_iff_mem_nhds.2 fun x (hx : γ x = η x) ↦ ?_
    obtain ⟨W, δ, τ, F, hW, hpW, -, -, -, hF, hpairs, hτ⟩ := hv.exists_flowBox (hγ x x.2).1
    have h₁ : ∀ᶠ y in 𝓝[X] (x : ℝ), (γ y, s) ∈ W :=
      ((hγ x x.2).2.continuousWithinAt.prodMk continuousWithinAt_const).preimage_mem_nhdsWithin
        (hW.mem_nhds hpW)
    have h₂ : ∀ᶠ y in 𝓝[X] (x : ℝ), (η y, s) ∈ W :=
      ((hη x x.2).2.continuousWithinAt.prodMk continuousWithinAt_const).preimage_mem_nhdsWithin
        (hW.mem_nhds (hx ▸ hpW))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (h₁.and h₂)
    set Z := Metric.ball (x : ℝ) ε ∩ X
    have hd : ∀ y ∈ Z, HasDerivWithinAt (fun y ↦ τ (γ y, s) - τ (η y, s)) 0 Z y := fun y hy ↦ by
      have := ((hτ s γ X hγ y hy.2 (hball hy).1).sub (hτ s η X hη y hy.2 (hball hy).2)).mono
        (inter_subset_right : Z ⊆ X)
      simpa [Pi.sub_def] using this
    rw [mem_nhds_subtype]
    refine ⟨Metric.ball x ε, Metric.ball_mem_nhds _ hε, fun y hy ↦ ?_⟩
    have hyZ : (y : ℝ) ∈ Z := ⟨hy, y.2⟩
    have hxZ : (x : ℝ) ∈ Z := ⟨Metric.mem_ball_self hε, x.2⟩
    have hconst := ((convex_ball _ _).inter hX.ordConnected.convex
      ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y ↦ τ (γ y, s) - τ (η y, s)) (C := 0) hd (fun _ _ ↦ by simp) hxZ hyZ
    simp only [zero_mul, norm_le_zero_iff, hx, sub_self, sub_zero] at hconst
    obtain ⟨-, h⟩ := hpairs _ ⟨(hball hyZ).1, (hγ y y.2).1⟩ _ ⟨(hball hyZ).2, (hη y y.2).1⟩ rfl
    have h0 : τ (η y, s) - τ (γ y, s) = 0 := by linarith
    rw [h0, (hF _ ⟨(hball hyZ).1, (hγ y y.2).1⟩).1] at h
    exact h
  intro x hx
  have huniv : {x : X | γ x = η x} = univ :=
    (isClopen_iff.1 ⟨hcl, hop⟩).resolve_left fun h ↦ h.subset (show (⟨x₀, hx₀⟩ : X) ∈ _ from he)
  exact huniv.ge (mem_univ (⟨x, hx⟩ : X))

/-- Two paths on a connected set of times which agree once agree everywhere. -/
theorem IsFramingPath.eqOn {m : ℕ} {k : Fin 1 → ℕ} {σ : BordismFamily 1 m k a.len}
    {φ : Framing σ.total} (hγ : IsFramingPath φ s γ X) (hη : IsFramingPath φ s η X)
    (hX : IsPreconnected X) {x₀ : ℝ} (hx₀ : x₀ ∈ X) (he : γ x₀ = η x₀) : EqOn γ η X := by
  obtain ⟨N, hN, hS⟩ := σ.isBordismFamily_total.exists_chart
  intro x hx
  have h := IsFlowPath.eqOn (isTangentField_coordField hN hS) hX (hγ.isFlowPath hN)
    (hη.isFlowPath hN) hx₀ (congrArg (projLinear 1 N) he) hx
  calc γ x = inclLinear 1 N (projLinear 1 N (γ x)) :=
        (inclLinear_projLinear_of_mem hN (hγ.mem hx)).symm
    _ = inclLinear 1 N (projLinear 1 N (η x)) := congrArg (inclLinear 1 N) h
    _ = η x := inclLinear_projLinear_of_mem hN (hη.mem hx)

end CobordismLow.DimensionOne
