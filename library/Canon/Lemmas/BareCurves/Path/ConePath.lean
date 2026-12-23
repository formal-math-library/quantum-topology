/-
Paths of almost complex structures that are compatible with the form of the cone.
-/
import Canon.Lemmas.BareCurves.Path.ConeEnergy

/-!
# Paths that are compatible with the form of the cone

The form of the cone is degenerate on the zero section of the resolved conifold.  To tame almost
complex structures that are compatible with it, and standard near the zero section, we add a small
multiple of the area form of the line, cut off near a threefold.

## Main definitions and results

* `BareCurves.conePullback`: the form of the cone on the tangent spaces.
* `BareCurves.IsConePath e J J' r C`: the paths.
* `BareCurves.IsConePath.exists_isEnergyBound`: they are tamed, and the area bounds the energy.
-/

open ConifoldTransition Manifold Set SkeinCount
open ConifoldTransition.ResolvedConifoldTest (areaForm coneForm standardForm
  standardForm_isKahlerForm)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {e : X → Coord} {J : EndoField E X}

/-- The form of the cone on the tangent spaces of a manifold over the resolved conifold. -/
def conePullback (e : X → Coord) (x : X) : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ :=
  coneForm.compContinuousLinearMap (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x)

/-- The values of this form. -/
theorem conePullback_apply (e : X → Coord) (x : X) (v w : TangentSpace 𝓘(ℝ, E) x) :
    conePullback e x ![v, w] = coneForm ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x w] :=
  congrArg coneForm (funext fun i => by fin_cases i <;> rfl)

/-- The form of the cone is invariant under the complex structure. -/
theorem IsStandard.conePullback_map (hJ : IsStandard e J) (x : X) (v w : TangentSpace 𝓘(ℝ, E) x) :
    conePullback e x ![J x v, J x w] = conePullback e x ![v, w] := by
  rw [conePullback_apply, conePullback_apply]
  exact (congrArg₂ (fun a b => coneForm ![a, b]) (hJ x v) (hJ x w)).trans
    (coneForm_map_complexStructure _ _ _)

/-- The form of the cone on the lines of the complex structure. -/
theorem IsStandard.conePullback_self (hJ : IsStandard e J) (x : X) (v : TangentSpace 𝓘(ℝ, E) x) :
    conePullback e x ![v, J x v] = level (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v) := by
  rw [conePullback_apply]
  exact (congrArg (fun a => coneForm ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v, a]) (hJ x v)).trans
    (coneForm_complexStructure _ _)

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The almost complex structures `J' t` are compatible with the form of the cone.  They agree with
`J` where the level is less than `r`, and elsewhere this form bounds the energy, with the constant
`C`. -/
structure IsConePath (e : X → Coord) (J : EndoField E X) (J' : ℝ → EndoField E X) (r C : ℝ) :
    Prop where
  isSmoothFamily : ∀ t, IsSmoothFamily J' t
  eq_of_lt : ∀ t x, level (e x) < r → J' t x = J x
  map_apply : ∀ t x (v w : TangentSpace 𝓘(ℝ, E) x),
    conePullback e x ![J' t x v, J' t x w] = conePullback e x ![v, w]
  sq_norm_le : ∀ t x, r ≤ level (e x) → ∀ v : TangentSpace 𝓘(ℝ, E) x,
    ‖(show Coord from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v)‖ ^ 2 ≤ C * conePullback e x ![v, J' t x v]

variable [FiniteDimensional ℝ E] (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e)
  (hr : range e = resolvedConifold) (hJ : IsStandard e J)

include he hr hJ

/-- The complex structure is smooth. -/
theorem IsStandard.isAlmostComplexStructure : IsAlmostComplexStructure J := by
  obtain ⟨A, hA, hA'⟩ := exists_isAlmostComplexStructure he hr (A := complexLinear)
    (fun y _ => contDiff_complexLinear.contDiffAt)
    (fun y v hv => complexStructure_mem_tangent hv) fun y v hv => complexLinear_complexLinear hv
  rwa [show J = A from funext fun x => ContinuousLinearMap.ext fun v =>
    he.isImmersion.injective_mfderiv (by simp) x ((hJ x v).trans (hA' x v).symm)]

/-- The form of the cone bounds the energy of the complex structure off the zero section. -/
theorem IsStandard.sq_norm_le {r : ℝ} (hr0 : 0 < r) {x : X} (hx : r ≤ level (e x))
    (v : TangentSpace 𝓘(ℝ, E) x) : ‖(show Coord from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v)‖ ^ 2 ≤
      max 2 (4 / r) * conePullback e x ![v, J x v] :=
  (sq_norm_le_coneForm hr0 hx ((range_mfderiv_eq he hr x).le (mem_range_self v))).trans_eq
    (congrArg (max 2 (4 / r) * ·) ((coneForm_complexStructure _ _).trans
      (hJ.conePullback_self x v).symm))

/-- The form of the cone is positive on the lines of the complex structure off the zero section. -/
theorem IsStandard.conePullback_pos {x : X} (hx : (e x).2 ≠ 0) {v : TangentSpace 𝓘(ℝ, E) x}
    (hv : v ≠ 0) : 0 < conePullback e x ![v, J x v] := by
  have h1 := StatementNotions.CurveArea.norm_snd_sq_le (e x)
  have h2 : 0 < level (e x) := by nlinarith [norm_pos_iff.2 hx]
  have h3 : (show Coord from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v) ≠ 0 := fun h =>
    hv (he.isImmersion.injective_mfderiv (by simp) x (h.trans (map_zero _).symm))
  exact pos_of_mul_pos_right ((pow_pos (norm_pos_iff.2 h3) 2).trans_le
    (hJ.sq_norm_le he hr h2 le_rfl v)) (by positivity)

variable {J' : ℝ → EndoField E X} {r C : ℝ} (h : IsConePath e J J' r C) (hC : 0 < C)

include h hC

omit he hr [FiniteDimensional ℝ E] in
/-- The form of the cone is not negative along the path. -/
theorem IsConePath.nonneg (t : ℝ) (x : X) (v : TangentSpace 𝓘(ℝ, E) x) :
    0 ≤ conePullback e x ![v, J' t x v] := by
  rcases lt_or_ge (level (e x)) r with hx | hx
  · rw [h.eq_of_lt t x hx, hJ.conePullback_self]
    exact level_nonneg _
  · exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h.sq_norm_le t x hx v)) hC

/-- The form of the cone is positive along the path, off the zero section. -/
theorem IsConePath.pos (t : ℝ) {x : X} (hx : (e x).2 ≠ 0) {v : TangentSpace 𝓘(ℝ, E) x}
    (hv : v ≠ 0) : 0 < conePullback e x ![v, J' t x v] := by
  rcases lt_or_ge (level (e x)) r with hxr | hxr
  · rw [h.eq_of_lt t x hxr]
    exact hJ.conePullback_pos he hr hx hv
  · have h3 : (show Coord from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v) ≠ 0 := fun h =>
      hv (he.isImmersion.injective_mfderiv (by simp) x (h.trans (map_zero _).symm))
    exact pos_of_mul_pos_right ((pow_pos (norm_pos_iff.2 h3) 2).trans_le
      (h.sq_norm_le t x hxr v)) hC.le

/-- **The sum of the form of the cone and a small multiple of a cut area form** tames the structures
of the path and bounds the energy. -/
theorem IsConePath.exists_isEnergyBound {τ : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ}
    {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (hτ : IsCutArea τ F)
    (hτr : ∀ x ∈ resolvedConifold, level x < r → ∀ u ∈ resolvedConifoldTangent x,
      ∀ v ∈ resolvedConifoldTangent x, τ x ![u, v] = areaForm x ![u, v]) :
    ∃ a₀ > (0 : ℝ), ∀ a ∈ Ioc 0 a₀, ∀ σ : SymplecticForm 𝓘(ℝ, E) X,
      IsRestriction e σ (fun x => coneForm + a • τ x) →
        (∀ t, σ.IsTamed (J' t)) ∧ ∃ M, ∀ t x, IsEnergyBound σ (J' t) e M x := by
  obtain ⟨B, hB⟩ := hτ.exists_le
  have hmx (x : X) := hr.le (mem_range_self x)
  have hac (t : ℝ) : IsAlmostComplexStructure (J' t) := by
    obtain ⟨O, hO, h1, -⟩ := h.isSmoothFamily t
    exact h1 t (mem_of_mem_nhds hO)
  have hJJ (t : ℝ) (x : X) (v : E) : J' t x (J' t x v) = -v :=
    congrArg (· v) ((hac t).comp_self x)
  refine ⟨1 / (2 * C * (|B| + 1)), by positivity, fun a ha σ hσ => ?_⟩
  have ha0 := ha.1
  have key (t : ℝ) (x : X) : (∀ v w : E, |σ.toFun x ![v, w]| ≤
      3 * √(σ.toFun x ![v, J' t x v]) * √(σ.toFun x ![w, J' t x w])) ∧ ∀ v : E,
        ‖(show Coord from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v)‖ ^ 2 ≤
          2 * (max C (max 2 (1 / a))) * σ.toFun x ![v, J' t x v] := by
    let D : E →L[ℝ] Coord := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x
    let A : E →L[ℝ] E := J' t x
    have hD (v : E) : D v ∈ resolvedConifoldTangent (e x) :=
      (range_mfderiv_eq he hr x).le (mem_range_self v)
    obtain ⟨g, hgσ⟩ : ∃ g : E [⋀^Fin 2]→L[ℝ] ℝ, g = σ.toFun x := ⟨_, rfl⟩
    have hg (v w : E) : g ![v, w] = coneForm ![D v, D w] + a * τ (e x) ![D v, D w] :=
      hgσ ▸ hσ x v w
    rw [← hgσ]
    -- it is enough to find an invariant form nearby
    suffices h : ∃ (f : E [⋀^Fin 2]→L[ℝ] ℝ) (b C' : ℝ), 0 ≤ b ∧ 0 ≤ C' ∧
        C' ≤ max C (max 2 (1 / a)) ∧ b * C' ≤ 1 / 2 ∧ (∀ v w, f ![A v, A w] = f ![v, w]) ∧
          (∀ v, ‖D v‖ ^ 2 ≤ C' * f ![v, A v]) ∧ (∀ v, 0 ≤ f ![v, A v]) ∧
            ∀ v w, |g ![v, w] - f ![v, w]| ≤ b * (‖D v‖ * ‖D w‖) by
      obtain ⟨f, b, C', hb, hC0, hCC, hbC, hf, hD, hf0, hg⟩ := h
      obtain ⟨h1, h2, h3⟩ := energy_of_abs_sub_le (hJJ t x) hf hb hC0 hbC hD hf0 hg
      refine ⟨h2, fun v => (h3 v).trans (mul_le_mul_of_nonneg_right (by linarith) ?_)⟩
      exact (mul_nonneg_iff_of_pos_left two_pos).1 ((hf0 v).trans (h1 v))
    rcases lt_or_ge (level (e x)) r with hx | hx
    · have hg' (v w : E) : g ![v, w] = standardForm a (e x) ![D v, D w] := by
        rw [hg, hτr _ (hmx x) hx _ (hD v) _ (hD w)]
        rfl
      obtain ⟨-, h1, -⟩ := (standardForm_isKahlerForm a ha0).2 (e x) (hmx x)
      have hA (v : E) : D (A v) = complexStructure (e x) (D v) :=
        (congrArg (fun A : E →L[ℝ] E => D (A v)) (h.eq_of_lt t x hx)).trans (hJ x v)
      have h2 (v : E) : ‖D v‖ ^ 2 ≤ max 2 (1 / a) * g ![v, A v] := by
        rw [hg', hA]
        exact sq_norm_le_standardForm ha0 (hD v)
      refine ⟨g, 0, max 2 (1 / a), le_rfl, by positivity, le_max_right _ _, by simp,
        fun v w => ?_, h2, fun v => ?_, fun v w => by simp⟩
      · rw [hg', hg', hA, hA, h1 _ (hD v) _ (hD w)]
      · exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h2 v)) (by positivity)
    · refine ⟨conePullback e x, a * (|B| + 1), C, by positivity, hC.le, le_max_left _ _, ?_,
        h.map_apply t x, h.sq_norm_le t x hx, h.nonneg hJ hC t x, fun v w => ?_⟩
      · have h4 := (le_div_iff₀ (by positivity)).1 ha.2
        linarith
      · have h4 : g ![v, w] - conePullback (E := E) e x ![v, w] = a * τ (e x) ![D v, D w] :=
          sub_eq_of_eq_add' ((hg v w).trans (congrArg (· + _) (conePullback_apply e x v w).symm))
        refine (congrArg abs h4).trans_le ?_
        rw [abs_mul, abs_of_pos ha0, mul_assoc]
        refine mul_le_mul_of_nonneg_left ((hB _ (hmx x) _ (hD v) _ (hD w)).trans ?_) ha0.le
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_abs_self B).trans (by linarith)) (by positivity)
  have h0 (t : ℝ) (x : X) (v : E) : 0 ≤ σ.toFun x ![v, J' t x v] :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans ((key t x).2 v)) (by positivity)
  refine ⟨fun t => ⟨hac t, fun x v hv => ?_⟩,
    max 3 (2 * max C (max 2 (1 / a))), fun t x => ⟨fun v w => ((key t x).1 v w).trans ?_,
      fun v => ((key t x).2 v).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (h0 t x v))⟩⟩
  · have h1 : (show Coord from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v) ≠ 0 := fun h =>
      hv (he.isImmersion.injective_mfderiv (by simp) x (h.trans (map_zero _).symm))
    exact pos_of_mul_pos_right ((pow_pos (norm_pos_iff.2 h1) 2).trans_le ((key t x).2 v))
      (by positivity)
  · gcongr
    exact le_max_left _ _

end BareCurves
