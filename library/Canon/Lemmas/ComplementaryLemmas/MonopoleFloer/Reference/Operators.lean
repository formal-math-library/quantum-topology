/-
Operators along paths of the blow-up that are switched to other complex linear operators.
-/
import Canon.Lemmas.Supplements.Monopole.GluingSign
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SwitchFamily

/-!
# Other reference operators

The operators that orient a critical point are complex linear early on.  There is a choice in this:
the operators `A s c` join the extended operator of the point `c` for `s = 0` to some complex linear
operator for `s = 1`.  Each choice gives orientations of the critical points and signs of the
trajectories between them.

## Main definitions

* `ComplementaryLemmas.MonopoleReference.operatorAlong A γ s`: the operator `d/dt + A` along a path.
* `ComplementaryLemmas.MonopoleReference.IsSign he u A γ b f g σ`: the sign of a path for the choice `A`.

## Main results

* `ComplementaryLemmas.MonopoleReference.operatorAlong_eq_iff`: the equation in the sections.
* `ComplementaryLemmas.MonopoleReference.isSign_deformedHessian`: the official signs.
-/

open Set Module Filter Topology UniformSpace MeasureTheory Manifold MonopoleFloer
open FarTopology.InstantonClosed (FrameFields contMDiff_timeDeriv contMDiff_slice
  hasDerivAt_timePartial)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SingularInstanton (Border TransportSign)
open FurtherProofs.MonopoleKnot
open FurtherProofs.InstantonKnot (SolvesPath switchTime)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace ComplementaryLemmas.MonopoleReference

section Definitions

variable {Y : Type*} (A : ℝ → BlownUp Y → Extended Y → Extended Y)

/-- The operator `d/dt + A` along the path `γ`, with the parameter `s` at each time. -/
def operatorAlong (γ : ℝ → BlownUp Y) (s : ℝ → ℝ) (v : ExtendedPath Y) : ExtendedPath Y :=
  fun t => extendedTimeDeriv v t + A (s t) (γ t) (v t)

/-- The operator that orients the point `c`: it has the parameter one before the time `-1`, and the
parameter zero after the time `0`. -/
def operatorAt (c : BlownUp Y) : ExtendedPath Y → ExtendedPath Y :=
  operatorAlong A (fun _ => c) fun t => Real.smoothTransition (-t)

/-- The operators that move the switch from before `γ` to after it. -/
def movedSwitch (γ : ℝ → BlownUp Y) (T r : ℝ) : ExtendedPath Y → ExtendedPath Y :=
  operatorAlong A (fun t => γ (t - T + 2 * r * T))
    fun t => Real.smoothTransition (-(t + T - 2 * r * T))

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The border `b` late followed by `f` early is carried to the border `c` early followed by `g`
late with the sign `σ`, along the operators that move the switch past `γ`. -/
def Glues (γ : ℝ → BlownUp Y) (b c f g : Border (ExtendedPath Y) (ExtendedPath Y)) (σ : ℤ) : Prop :=
  ∃ T₀ : ℝ, ∀ T ≥ T₀,
    TransportSign (movedSwitch A γ T) (weightedPaths Y) (weightedPaths Y) (evalForms Y)
      ((b.transport (shift T) (shift (-T))).append (f.transport (shift (-T)) (shift T)))
      ((c.transport (shift (-T)) (shift T)).append (g.transport (shift T) (shift (-T)))) σ

variable [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The border `c` is a complex framing of the operator with the parameter one along `γ`. -/
def IsComplexEnd (γ : ℝ → BlownUp Y) (c : Border (ExtendedPath Y) (ExtendedPath Y)) : Prop :=
  c.IsComplexFraming (operatorAlong A γ fun _ => 1) (fun v t => extendedI he u (v t))
    (fun v t => extendedI he u (v t)) (weightedPaths Y) (weightedPaths Y) (evalForms Y)

/-- The sign of the path `γ` for the borders `b`, `f` and `g` of the path and of its ends, if the
operators `A` orient the ends. -/
def IsSign (γ : ℝ → BlownUp Y) (b f g : Border (ExtendedPath Y) (ExtendedPath Y)) (σ : ℤ) : Prop :=
  IsUnit σ ∧ (∃ c, IsComplexEnd A he u γ c ∧ Glues A γ b c f g σ) ∧
    ∀ c τ, IsComplexEnd A he u γ c → IsUnit τ → Glues A γ b c f g τ → τ = σ

/-- **The official signs** are those for the official operators. -/
theorem isSign_deformedHessian [MeasurableSpace Y] [BorelSpace Y]
    {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} {γ : ℝ → BlownUp Y}
    {b f g : Border (ExtendedPath Y) (ExtendedPath Y)} {σ : ℤ} :
    IsSign (deformedHessian he u q) he u γ b f g σ ↔
      Supplements.IsGluingSign he u q γ b f g σ :=
  .rfl

end Definitions

section Sections

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

variable (Y) in
/-- The smooth paths of extended variations. -/
def smoothExtendedPaths : Submodule ℝ (ExtendedPath Y) where
  carrier := {v | ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => (v p.1).1 p.2) ∧
    IsSmoothFamily fun t => (v t).2}
  zero_mem' := ⟨contMDiff_const, contMDiff_const, contMDiff_const⟩
  add_mem' h h' := ⟨h.1.add h'.1, h.2.1.add h'.2.1, h.2.2.add h'.2.2⟩
  smul_mem' c _ h := ⟨contMDiff_const.mul h.1,
    (c • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp h.2.1,
    (c • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp h.2.2⟩

theorem slowPaths_le_smooth (δ : ℝ) : slowPaths Y δ ≤ smoothExtendedPaths Y := fun _ h =>
  ⟨h.1, h.2.1⟩

variable [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The sections of a smooth path. -/
def smoothSections : smoothExtendedPaths Y →ₗ[ℝ] ℝ → FrameFields he SpinorPair where
  toFun v t := .mk he (extendedSection (v.1 t))
    (contMDiff_slice (isSmoothFamily_extendedSection_iff.2 v.2) t)
  map_add' v w := funext fun t => FrameFields.ext' (map_add extendedSection (v.1 t) (w.1 t))
  map_smul' c v := funext fun t => FrameFields.ext' (map_smul extendedSection c (v.1 t))

/-- The values of the sections. -/
theorem coe_smoothSections (v : smoothExtendedPaths Y) (t : ℝ) :
    ⇑(smoothSections he v t) = extendedSection (v.1 t) := rfl

end Sections

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
  {A : ℝ → BlownUp Y → Extended Y → Extended Y}
  {K : ℝ → End ℝ (FrameFields he SpinorPair)} {γ : ℝ → BlownUp Y} {s : ℝ → ℝ}
  (hK : ∀ t (v : FrameFields he SpinorPair),
    extendedSection (A (s t) (γ t) (extendedSection.symm ⇑v)) = ⇑(K t v - freeOperator hn v))

include hu hu0 hK

/-- The values of the operator on a smooth path. -/
private theorem exists_solvesPath (v : smoothExtendedPaths Y) :
    ∃ f, SolvesPath (freeOperator hn) K f (smoothSections he v) ∧
      ∀ t, extendedSection (operatorAlong A γ s v t) = ⇑(f t) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hv := isSmoothFamily_extendedSection_iff.2 v.2
  let g (t : ℝ) : FrameFields e.isFrame SpinorPair :=
    .mk e.isFrame _ (contMDiff_slice (contMDiff_timeDeriv hv) t)
  have hT := solvableOperator_freeOperator hu hu0 hn
  refine ⟨fun t => g t + (K t (smoothSections e.isFrame v t) -
    freeOperator hn (smoothSections e.isFrame v t)), fun t => ?_, fun t => ?_⟩
  · have h := (isJetScale_freeOperator hu hu0 hn hT).hasDerivAt_embed
      (p := smoothSections e.isFrame v) hv (v := g t) (hasDerivAt_timePartial hv t) 0
    simp only [hT.embed_zero] at h
    have h1 (a b c : FrameFields e.isFrame SpinorPair) : a = a + (b - c) + c - b := by abel
    exact h.congr_deriv (congrArg _ (h1 _ _ _))
  · rw [operatorAlong, map_add, FrameFields.coe_add, ← hK, coe_smoothSections,
      extendedSection.symm_apply_apply]
    exact congrArg (· + _) (funext fun y => extendedSection_extendedTimeDeriv
      (hasDerivAt_timePartial hv t y))

/-- **The equation of the operator** on smooth paths in the sections. -/
theorem operatorAlong_eq_iff (v w : smoothExtendedPaths Y) : operatorAlong A γ s v = w ↔
    SolvesPath (freeOperator hn) K (smoothSections he w) (smoothSections he v) := by
  obtain ⟨f, hf, hfv⟩ := exists_solvesPath hu hu0 hK v
  have h (t : ℝ) : operatorAlong A γ s v t = w.1 t ↔ f t = smoothSections he w t := by
    rw [← extendedSection.injective.eq_iff, hfv, ← coe_smoothSections he]
    exact DFunLike.coe_injective.eq_iff
  refine ⟨fun h' => ?_, fun h' => funext fun t => (h t).2 (congrFun (hf.unique h') t)⟩
  rwa [← funext fun t => (h t).1 (congrFun h' t)]

/-- The operator is linear on smooth paths. -/
theorem isLinearMap_operatorAlong :
    IsLinearMap ℝ fun v : smoothExtendedPaths Y => operatorAlong A γ s v where
  map_add v w := by
    obtain ⟨f, hf, hfv⟩ := exists_solvesPath hu hu0 hK v
    obtain ⟨g, hg, hgw⟩ := exists_solvesPath hu hu0 hK w
    obtain ⟨k, hk, hkvw⟩ := exists_solvesPath hu hu0 hK (v + w)
    rw [map_add] at hk
    refine funext fun t => extendedSection.injective ?_
    rw [hkvw, hk.unique (hf.add hg), Pi.add_apply, Pi.add_apply, map_add, hfv, hgw]
    rfl
  map_smul c v := by
    obtain ⟨f, hf, hfv⟩ := exists_solvesPath hu hu0 hK v
    obtain ⟨k, hk, hkv⟩ := exists_solvesPath hu hu0 hK (c • v)
    rw [map_smul] at hk
    refine funext fun t => extendedSection.injective ?_
    rw [hkv, hk.unique (hf.smul c), Pi.smul_apply, Pi.smul_apply, map_smul, hfv]
    rfl

end ComplementaryLemmas.MonopoleReference
