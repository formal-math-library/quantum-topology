/-
Branes with the opposite orientation.
-/
import Canon.Geometry.SkeinCount.Crossing
import Canon.Geometry.SkeinCount.CurveSpace
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.NegativeJacobian
import Canon.Lemmas.Manifold.OrientedBoundarySumMap
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.SkeinCount.Invariance.Nodal

/-!
# Branes with the opposite orientation

The reflection of `ℂ³` in the third coordinate carries the models of crossings to themselves and
exchanges the orientations of `ℝ³`.  So a crossing of a brane is one of the brane with the opposite
orientation.  The smoothed curves lie on the other side of the reflected model, and their weights
change sign relative to those of the crossing curves, as do the signs of the Euler characteristics.

## Main definitions and results

* `AdditionalLemmas.reverse`: the branes with the opposite orientation.
* `AdditionalLemmas.signed`: the weights times the signs of the Euler characteristics.
* `AdditionalLemmas.isStandardDegeneration_reverse`: standard degenerations for both orientations.
-/

open Set Filter Topology SkeinsOnBranes
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

/-- The branes with the opposite orientation, and their chains with theirs. -/
abbrev reverse (B : RadialBraneFamily σ IM M) : RadialBraneFamily σ IM M :=
  { B with
    orientation := -B.orientation
    chainOrientation := -B.chainOrientation
    boundaryOrientation := -B.boundaryOrientation
    preserves_inl := Manifold.Orientation.preserves_neg_neg_iff.2 B.preserves_inl
    preserves_inr := Manifold.Orientation.preserves_neg_neg_iff.2 B.preserves_inr
    isBoundary := B.isBoundary.neg }

theorem reverse_reverse (B : RadialBraneFamily σ IM M) : reverse (reverse B) = B := by
  have key (o) (p) (q) (h₁) (h₂) (h₃) (ho : o = B.orientation) (hp : p = B.chainOrientation)
      (hq : q = B.boundaryOrientation) :
      ({ B with
          orientation := o
          chainOrientation := p
          boundaryOrientation := q
          preserves_inl := h₁
          preserves_inr := h₂
          isBoundary := h₃ } : RadialBraneFamily σ IM M) = B := by
    subst ho hp hq
    rfl
  exact key _ _ _ _ _ _ (Manifold.Orientation.neg_neg _) (Manifold.Orientation.neg_neg _)
    (Manifold.Orientation.neg_neg _)

/-- The reflection of `ℂ³` in the third coordinate. -/
def reflection : (Fin 3 → ℂ) ≃L[ℝ] (Fin 3 → ℂ) :=
  .piCongrRight fun i => if i = 2 then .neg ℝ else .refl ℝ ℂ

theorem reflection_apply (z : Fin 3 → ℂ) : reflection z = ![z 0, z 1, -z 2] := by
  funext i
  fin_cases i <;> simp [reflection]

/-- The reflection is the square of a linear map. -/
theorem det_reflection_pos : 0 < (reflection : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ)).det := by
  let A : (Fin 3 → ℂ) →ₗ[ℝ] (Fin 3 → ℂ) :=
    { toFun := fun z => ![z 0, z 1, Complex.I * z 2]
      map_add' := fun z w => by
        funext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun r z => by
        funext i
        fin_cases i <;> simp [mul_left_comm] }
  have h : LinearMap.det ((reflection : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ)) :
      (Fin 3 → ℂ) →ₗ[ℝ] (Fin 3 → ℂ)) = LinearMap.det A * LinearMap.det A := by
    rw [← LinearMap.det_comp]
    refine congrArg _ (LinearMap.ext fun z => (reflection_apply z).trans ?_)
    simp [A, ← mul_assoc]
  refine lt_of_le_of_ne ((mul_self_nonneg _).trans_eq h.symm) (Ne.symm ?_)
  exact (LinearEquiv.isUnit_det' reflection.toLinearEquiv).ne_zero

/-- A reflected chart is a chart for the opposite orientation. -/
theorem isAdaptedChart_reverse {B : RadialBraneFamily σ IM M} {s : ℝ} {U : Set X}
    {Φ : X → Fin 3 → ℂ} (h : B.IsAdaptedChart s U Φ) :
    (reverse B).IsAdaptedChart s U (reflection ∘ Φ) := by
  obtain ⟨hU, hbij, hΦ, hor, hL, hξ, hc, hu, hco⟩ := h
  have hd {x} (hx : x ∈ U) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ x :=
    (hΦ.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hr (z) : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) reflection z :=
    reflection.toContinuousLinearMap.mdifferentiableAt
  refine ⟨hU, (bijOn_univ.2 reflection.bijective).comp hbij,
    reflection.contDiff.contMDiff.comp_contMDiffOn hΦ, fun x hx =>
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_).comp (hor x hx) (hr _) (hd hx),
    fun x hx => (hL x hx).trans ?_, fun m hm => ?_, fun w hw => ?_, fun x hx hxL h0 h1 => ?_,
    fun w hw hwL => ?_⟩
  · rw [reflection.fderiv]
    exact det_reflection_pos
  · simp [reflection_apply, Fin.forall_fin_succ]
  · obtain ⟨r, hr0, hr'⟩ := hξ m hm
    refine ⟨-r, neg_ne_zero.2 hr0, ?_⟩
    have h1 := mfderiv_comp m (hr (Φ (B.map s m))) ((hd hm).comp m
      ((B.isLagrangian s).1.contMDiff.mdifferentiableAt (by simp)))
    rw [reflection.mfderiv_eq] at h1
    refine (DFunLike.congr_fun h1 _).trans ((congrArg reflection hr').trans ?_)
    rw [reflection_apply]
    funext i
    fin_cases i <;> simp
  · simpa [reflection_apply] using hc w hw
  · exact hu x hx hxL (by simpa [reflection_apply] using h0) (by simpa [reflection_apply] using h1)
  · have hf := hco w hw hwL
    let R : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
      (Matrix.toLin' (Matrix.diagonal ![1, 1, 1, -1])).toContinuousLinearMap
    have hR (v : Fin 4 → ℝ) : R v = ![v 0, v 1, v 2, -v 3] := by
      funext i
      fin_cases i <;> simp [R, Matrix.mulVec_diagonal]
    have hdet (z) : (fderiv ℝ R z).det < 0 := by
      rw [R.fderiv]
      show LinearMap.det (Matrix.toLin' (Matrix.diagonal ![(1 : ℝ), 1, 1, -1])) < 0
      simp [LinearMap.det_toLin', Fin.prod_univ_four]
    have hfd := not_not.1 fun hn => mt (PiLp.single_eq_zero_iff 2 (0 : Fin 4)).1
      (one_ne_zero (α := ℝ)) (hf.choose.injective ((hf.choose_spec.1 _).trans
        ((DFunLike.congr_fun (mfderiv_zero_of_not_mdifferentiableAt hn) _).trans
          (map_zero hf.choose).symm)))
    have key := ((Manifold.Orientation.preservesAt_ofModel_neg_of_det_neg _ (hdet _)).comp hf
      R.mdifferentiableAt hfd).neg
    rw [Manifold.Orientation.neg_neg] at key
    convert key using 1
    funext v
    simp [hR, reflection_apply]

variable {P Ω R : Type*} [TopologicalSpace Ω] [Ring R] {B : RadialBraneFamily σ IM M} {time : P → ℝ}
  {curve : Ω → NodalMap E X} {moduli : P → Set Ω} {w : P → Ω → R}

theorem isMovingChart_reverse {γ : ℝ → P} {T : Set ℝ} {U : ℝ → Set X} {Φ : ℝ → X → Fin 3 → ℂ}
    (h : IsMovingChart B.toBraneFamily time γ T U Φ) :
    IsMovingChart (reverse B).toBraneFamily time γ T U fun t => reflection ∘ Φ t := by
  obtain ⟨hch, hU, hc⟩ := h
  refine ⟨fun t ht => isAdaptedChart_reverse (hch t ht), hU, ((reflection.continuous.prodMap
    reflection.continuous).comp_continuousOn hc).congr fun q hq => Prod.ext rfl ?_⟩
  have h1 := mfderiv_comp q.2.proj (I' := 𝓘(ℝ, Fin 3 → ℂ)) (g := reflection)
    reflection.mdifferentiableAt (((hch q.1 hq.1).2.2.1.contMDiffAt
      ((hch q.1 hq.1).1.mem_nhds hq.2)).mdifferentiableAt (by simp))
  rw [reflection.mfderiv_eq] at h1
  exact DFunLike.congr_fun h1 q.2.2

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
theorem isModelPiece_reflection {u : NodalMap E X} {U : Set X} {Φ : X → Fin 3 → ℂ} {ι : Type}
    {D : Set ℂ} {f f' : ι → ℂ → Fin 3 → ℂ} (h : u.IsModelPiece U Φ D f)
    (hf : ∀ i z, reflection (f i z) = f' i z) : u.IsModelPiece U (reflection ∘ Φ) D f' := by
  obtain ⟨ψ, h1, h2, h3⟩ := h
  exact ⟨ψ, h1, h2, fun i => ⟨(h3 i).1, fun z hz =>
    (congrArg reflection ((h3 i).2.1 z hz)).trans (hf i z), (h3 i).2.2⟩⟩

variable (curve w) in
/-- The weights times the signs of the Euler characteristics. -/
def signed (l : P) (c : Ω) : R :=
  (curve c).smoothedEuler.negOnePow • w l c

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace Ω] in
theorem signed_signed : signed curve (signed curve w) = w := by
  funext l c
  show (curve c).smoothedEuler.negOnePow • (curve c).smoothedEuler.negOnePow • w l c = w l c
  rw [smul_smul, Int.units_mul_self, one_smul]

/-- **A standard degeneration is one for the opposite orientation** if its models are symmetric. -/
theorem isStandardDegeneration_reverse (hcurve : HasCurveTopology curve) {γ : ℝ → P} {t₀ : ℝ}
    {c₀ : Ω} {node : Sym2 (curve c₀).carrier} {ι κ : Type} {D : Set ℂ} {f : ℝ → ι → ℂ → Fin 3 → ℂ}
    {D' : ℝ → Set ℂ} {k : ℝ → κ → ℂ → Fin 3 → ℂ} (hn : (curve c₀).nodes = ∅)
    (hnode : node.IsDiag ∨ ∃ x ∈ node, x ∈ (𝓡∂ 2).boundary (curve c₀).carrier)
    (hf : ∀ t i z, reflection (f t i z) = f (-t) i z) (hk : ∀ r i z, reflection (k r i z) = k r i z)
    (h : IsStandardDegeneration B.toBraneFamily time curve moduli w γ t₀ c₀ node D f D' k) :
    IsStandardDegeneration (reverse B).toBraneFamily time curve moduli (signed curve w)
    γ t₀ c₀ node D f
      D' k := by
  obtain ⟨a, b, O, r, T, W, ε, g, U, Φ, rfl, hiso, hac, hbc, hO, hr, hg, hΦ, hU, hall⟩ := h
  obtain ⟨T₁, hT₁, hT₁o, ht₀⟩ := eventually_nhds_iff.1
    ((hac.eventually (hcurve.1.eventually_eq _)).and
      (eventually_nhdsWithin_iff.1 (hbc.eventually (hcurve.1.eventually_eq _))))
  have hneg (x : ℝ) : -ε • -x = ε • x := by rw [Units.neg_smul, smul_neg, neg_neg]
  have hT : T ∩ T₁ ⊆ T := inter_subset_left
  refine ⟨a, b, O, r, T ∩ T₁, (curve (a t₀)).smoothedEuler.negOnePow • W, -ε, fun t => -g t, U,
    fun t => reflection ∘ Φ t, rfl, hiso, hac, by simpa only [hneg] using hbc, hO, hr, ?_,
    isMovingChart_reverse ?_, hU, fun t ht => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hg
    exact ⟨h1.inter hT₁o, ⟨h2, ht₀⟩, (h3.mono hT).neg, h4.symm.imp (fun h => (h.mono hT).neg)
      fun h => (h.mono hT).neg, neg_eq_zero.2 h5, by rwa [deriv.fun_neg, neg_ne_zero]⟩
  · refine ⟨fun t ht => hΦ.1 t ht.1, ?_, hΦ.2.2.mono fun q hq => ⟨hq.1.1, hq.2⟩⟩
    convert (hT₁o.preimage continuous_fst).inter hΦ.2.1 using 1
    ext q
    exact ⟨fun h => ⟨h.1.2, h.1.1, h.2⟩, fun h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hall t ht.1
    refine ⟨h1, by simpa only [hneg] using h2, isModelPiece_reflection h3 (hf _), fun h => ?_,
      fun h => ?_⟩
    · show (curve (a t)).smoothedEuler.negOnePow • w (γ t) (a t) = _
      rw [(hT₁ t ht.2).1, h4 h]
    · rw [hneg] at h
      refine ⟨?_, by simpa only [abs_neg] using isModelPiece_reflection (h5 h).2 (hk _)⟩
      show (curve (b t)).smoothedEuler.negOnePow • w (γ t) (b t) = _
      rw [(hT₁ t ht.2).2 h.le, hiso.smoothedEuler_eq_sub_one hn hnode, (h5 h).1, Int.negOnePow_sub,
        Int.negOnePow_one, smul_smul, smul_smul]
      congr 1
      simp [mul_comm]

end AdditionalLemmas
