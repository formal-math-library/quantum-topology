/-
The linearised equation with the column of a parameter near spliced paths, bordered by a window
pairing: one bound for long necks.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingTermLipschitz
import Canon.InstantonFloer.Closed.Proofs.Generic.Linearise
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedAdjointBound
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentAdjoint

/-!
# The bordered equation with a column near spliced paths

Let two moving perturbations rest at a perturbation and zero outside an interval, let the equation
along a solution with the column of a parameter be uniquely solvable and let a regular trajectory
of index one of the perturbation end or start at its end.  Along all connections near a long
spliced path, for nearby perturbations and columns, the equation with the column, bordered by the
pairing with vectors near the velocity of the trajectory on a window at its time, is then bounded
below with one constant and solvable for all values.

## Main results

* `FarTopology.InstantonClosed.exists_solve_of_near_columnFunctional`: a nearby function.
* `FarTopology.InstantonClosed.exists_bound_gluedColumn_before`,
  `FarTopology.InstantonClosed.exists_bound_gluedColumn_after`: a bordered piece and one with a
  column.
* `FarTopology.InstantonClosed.exists_norm_movingPathTerm_sub_element_le`: nearby perturbations.
* `FarTopology.InstantonClosed.exists_bound_columnWindow_before`,
  `FarTopology.InstantonClosed.exists_bound_columnWindow_after`: the bound.
-/

open Set Module Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

section Functional

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H} {B : ℝ → H →L[ℝ] H}

/-- **A nearby function beside a column.**  A bound below by a function and solvability for its
values persist, with twice the bound, for a function whose difference from it is small against
the bound. -/
theorem exists_solve_of_near_columnFunctional {col : ℝ →ᵇ H} {c δ : ℝ} {Q q : (ℝ →ᵇ H) →L[ℝ] ℝ}
    (hc : 0 ≤ c)
    (hlow : ∀ (f : ℝ →ᵇ H) (p : ℝ) (v : ℝ →ᵇ H), IsWeakPath i A B ⇑(f - p • col) v →
      |p| + ‖v‖ ≤ c * (‖f‖ + |Q v|))
    (hex : ∀ (f : ℝ →ᵇ H) (y : ℝ), ∃ (p : ℝ) (v : ℝ →ᵇ H),
      IsWeakPath i A B ⇑(f - p • col) v ∧ Q v = y)
    (hq : ∀ v, |q v - Q v| ≤ δ * ‖v‖) (hδ : 2 * (c * δ) ≤ 1) :
    (∀ (f : ℝ →ᵇ H) (p : ℝ) (v : ℝ →ᵇ H), IsWeakPath i A B ⇑(f - p • col) v →
      |p| + ‖v‖ ≤ 2 * c * (‖f‖ + |q v|)) ∧
    ∀ (f : ℝ →ᵇ H) (y : ℝ), ∃ (p : ℝ) (v : ℝ →ᵇ H),
      IsWeakPath i A B ⇑(f - p • col) v ∧ q v = y := by
  have hlow' : ∀ (f : ℝ →ᵇ H) (p : ℝ) (v : ℝ →ᵇ H), IsWeakPath i A B ⇑(f - p • col) v →
      |p| + ‖v‖ ≤ 2 * c * (‖f‖ + |q v|) := fun f p v hv => by
    have h1 : |Q v| ≤ |q v| + δ * ‖v‖ := by
      linarith [abs_sub_abs_le_abs_sub (Q v) (q v), abs_sub_comm (q v) (Q v), hq v]
    nlinarith [hlow f p v hv, mul_le_mul_of_nonneg_left h1 hc,
      mul_le_mul_of_nonneg_right hδ (norm_nonneg v), abs_nonneg p]
  refine ⟨hlow', fun f y => ?_⟩
  obtain ⟨p₁, k, hk, hk1⟩ := hex 0 1
  obtain ⟨p₀, v₀, hv₀, -⟩ := hex f 0
  have hkq : q k ≠ 0 := fun h0 => by
    have h := hlow' 0 p₁ k hk
    rw [h0, norm_zero, abs_zero, add_zero, mul_zero] at h
    rw [norm_le_zero_iff.1 (by linarith [abs_nonneg p₁] : ‖k‖ ≤ 0), map_zero] at hk1
    exact zero_ne_one hk1
  set r := (y - q v₀) / q k
  refine ⟨p₀ + r * p₁, v₀ + r • k, ?_, by simp [r, hkq]⟩
  convert hv₀.add (hk.smul r) using 1
  all_goals funext t
  all_goals simp [add_smul, smul_smul]
  all_goals abel

/-- One small radius for several bounds. -/
theorem exists_radius_le_of_bounds {x y N : ℝ} (hx : 0 < x) (hy : 0 < y) (hN : 0 ≤ N) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ x ∧ ε ≤ y ∧ ε * N ≤ y := by
  refine ⟨min (min x y) (y / (N + 1)), lt_min (lt_min hx hy) (by positivity),
    (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hN).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

variable [CompleteSpace H] {A₀ A₁ : ℝ → S →ₗ[ℝ] H} {B₀ B₁ : ℝ →ᵇ (H →L[ℝ] H)} {col₀ : ℝ →ᵇ H}
  {Q : (ℝ →ᵇ H) →L[ℝ] ℝ} {R₀ : (ℝ →ᵇ H) × ℝ →L[ℝ] (ℝ →ᵇ H) × (Fin 0 → ℝ)}
  {R₁ : (ℝ →ᵇ H) × (Fin 0 → ℝ) →L[ℝ] (ℝ →ᵇ H) × ℝ}

/-- The solution with a nearby column. -/
theorem exists_near_columnPiece {col : ℝ →ᵇ H}
    (hR₁ : IsSolutionOperator i A₁ B₁ ((ContinuousLinearMap.id ℝ ℝ).smulRight col₀) 0 0 R₁)
    (h : ‖R₁‖ * ‖col - col₀‖ ≤ 1 / 2) :
    ∃ R', IsSolutionOperator i A₁ B₁ ((ContinuousLinearMap.id ℝ ℝ).smulRight col)
      (0 : _ →L[ℝ] (Fin 0 → ℝ)) 0 R' ∧ ‖R'‖ ≤ 2 * ‖R₁‖ := by
  have hn : ‖(ContinuousLinearMap.id ℝ ℝ).smulRight col -
      (ContinuousLinearMap.id ℝ ℝ).smulRight col₀‖ ≤ ‖col - col₀‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun p => by
      simp [← smul_sub, norm_smul, mul_comm]
  obtain ⟨R', hR', hnR, -⟩ := hR₁.exists_near (B' := B₁)
    (Ψ' := (ContinuousLinearMap.id ℝ ℝ).smulRight col) (by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) h
      rwa [sub_self, norm_zero, zero_add])
  exact ⟨R', hR', hnR⟩

variable (h₀ : IsSolutionOperator i A₀ B₀ 0 Q 0 R₀)
  (h₁ : IsSolutionOperator i A₁ B₁ ((ContinuousLinearMap.id ℝ ℝ).smulRight col₀) 0 0 R₁)

include h₀ h₁

/-- **The glued bound, bordered piece first.**  For a long neck an equation near a bordered piece
and a piece with a column, for nearby columns and functions, is bounded below by the function with
one constant and solvable for all its values. -/
theorem exists_bound_gluedColumn_before : ∃ c L ε : ℝ, 0 ≤ c ∧ 0 < L ∧ 0 < ε ∧
    ∀ (A : ℝ → S →ₗ[ℝ] H) (B : ℝ →ᵇ (H →L[ℝ] H)) (col : ℝ →ᵇ H) (q : (ℝ →ᵇ H) →L[ℝ] ℝ)
      (a₀ a₁ : ℝ), (∀ φ, Continuous fun t => A t φ) →
      (∀ t, t ≤ (a₀ + a₁) / 2 + L → A t = A₀ (t - a₀)) →
      (∀ t, (a₀ + a₁) / 2 - L ≤ t → A t = A₁ (t - a₁)) →
      (∀ t, t ≤ (a₀ + a₁) / 2 + L → ‖B t - B₀ (t - a₀)‖ ≤ ε) →
      (∀ t, (a₀ + a₁) / 2 - L ≤ t → ‖B t - B₁ (t - a₁)‖ ≤ ε) →
      ‖col - col₀‖ ≤ ε → (∀ t, t ≤ L - (a₁ - a₀) / 2 → col t = 0) →
      (∀ v w : ℝ →ᵇ H, (∀ t, t ≤ (a₁ - a₀) / 2 - L → v t = w t) → Q v = Q w) →
      (∀ v, |q v - Q (shiftPath a₀ v)| ≤ ε * ‖v‖) →
      (∀ (f : ℝ →ᵇ H) (p : ℝ) (v : ℝ →ᵇ H),
        IsWeakPath i A B ⇑(f - p • shiftPath (-a₁) col) v → |p| + ‖v‖ ≤ c * (‖f‖ + |q v|)) ∧
      ∀ (f : ℝ →ᵇ H) (y : ℝ), ∃ (p : ℝ) (v : ℝ →ᵇ H),
        IsWeakPath i A B ⇑(f - p • shiftPath (-a₁) col) v ∧ q v = y := by
  set c₀ := max ‖R₀‖ (2 * ‖R₁‖)
  have hc₀ : 0 ≤ c₀ := (norm_nonneg R₀).trans (le_max_left _ _)
  obtain ⟨L, ε, η, hL, hε, hη, hglue⟩ := exists_gluedOperator_at (i := i) (S := S) (H := H)
    (P := Fin 0 → ℝ) (P' := ℝ) (Y := ℝ) (Y' := Fin 0 → ℝ) hc₀
  set c := 2 * (24 * c₀)
  have hc : 0 ≤ c := by positivity
  refine ⟨2 * c, L, min ε (min (1 / (2 * ‖R₁‖ + 1)) (1 / (2 * c + 1))), by positivity, hL,
    lt_min hε (lt_min (by positivity) (by positivity)),
    fun A B col q a₀ a₁ hA hAl hAr hl hr hcol hcols hQ hq => ?_⟩
  obtain ⟨R', hR', hnR'⟩ := exists_near_columnPiece h₁ (col := col) <| by
    refine (mul_le_mul_of_nonneg_left (hcol.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (norm_nonneg _)).trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  obtain ⟨R, hR, hn⟩ := hglue A A₀ A₁ B B₀ B₁ 0 ((ContinuousLinearMap.id ℝ ℝ).smulRight col) Q 0 0
    0 R₀ R' a₀ a₁ h₀ hR' (le_max_left _ _) (hnR'.trans (le_max_right _ _)) hA hAl hAr
    (fun t ht => (hl t ht).trans (min_le_left _ _)) (fun t ht => (hr t ht).trans (min_le_left _ _))
    (fun p t _ => by simp [Subsingleton.elim p 0]; positivity)
    (fun p t ht => by simp [hcols t ht]; positivity) hQ (fun v w _ => by simp)
  have happ : ∀ x : (Fin 0 → ℝ) × ℝ,
      ((shiftPath (-a₀)).comp (0 : (Fin 0 → ℝ) →L[ℝ] ℝ →ᵇ H)).coprod
        ((shiftPath (-a₁)).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight col)) x =
          x.2 • shiftPath (-a₁) col :=
    fun x => BoundedContinuousFunction.ext fun t => by simp
  refine exists_solve_of_near_columnFunctional hc (Q := Q.comp (shiftPath a₀))
    (δ := min ε (min (1 / (2 * ‖R₁‖ + 1)) (1 / (2 * c + 1)))) (fun f p v hv => ?_) (fun f y => ?_)
    hq ?_
  · have h := hR.norm_add_norm_le hn (f := f) (v := v) (p := ((0 : Fin 0 → ℝ), p))
      (by rw [happ]; exact hv)
    simp [Prod.norm_mk, norm_of_subsingleton, c] at h ⊢
    linarith
  · obtain ⟨h1, h2⟩ := hR.apply (f, (y, 0))
    rw [happ] at h1
    exact ⟨_, _, h1, by simpa [Subsingleton.elim (R (f, y, 0)).2.1 0] using congrArg Prod.fst h2⟩
  · have h := mul_le_mul_of_nonneg_left
      ((min_le_right ε (min (1 / (2 * ‖R₁‖ + 1)) (1 / (2 * c + 1)))).trans (min_le_right _ _)) hc
    rw [mul_one_div] at h
    have h1 : c / (2 * c + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      linarith
    linarith

/-- **The glued bound, piece with a column first.** -/
theorem exists_bound_gluedColumn_after : ∃ c L ε : ℝ, 0 ≤ c ∧ 0 < L ∧ 0 < ε ∧
    ∀ (A : ℝ → S →ₗ[ℝ] H) (B : ℝ →ᵇ (H →L[ℝ] H)) (col : ℝ →ᵇ H) (q : (ℝ →ᵇ H) →L[ℝ] ℝ)
      (a₀ a₁ : ℝ), (∀ φ, Continuous fun t => A t φ) →
      (∀ t, t ≤ (a₀ + a₁) / 2 + L → A t = A₁ (t - a₀)) →
      (∀ t, (a₀ + a₁) / 2 - L ≤ t → A t = A₀ (t - a₁)) →
      (∀ t, t ≤ (a₀ + a₁) / 2 + L → ‖B t - B₁ (t - a₀)‖ ≤ ε) →
      (∀ t, (a₀ + a₁) / 2 - L ≤ t → ‖B t - B₀ (t - a₁)‖ ≤ ε) →
      ‖col - col₀‖ ≤ ε → (∀ t, (a₁ - a₀) / 2 - L ≤ t → col t = 0) →
      (∀ v w : ℝ →ᵇ H, (∀ t, L - (a₁ - a₀) / 2 ≤ t → v t = w t) → Q v = Q w) →
      (∀ v, |q v - Q (shiftPath a₁ v)| ≤ ε * ‖v‖) →
      (∀ (f : ℝ →ᵇ H) (p : ℝ) (v : ℝ →ᵇ H),
        IsWeakPath i A B ⇑(f - p • shiftPath (-a₀) col) v → |p| + ‖v‖ ≤ c * (‖f‖ + |q v|)) ∧
      ∀ (f : ℝ →ᵇ H) (y : ℝ), ∃ (p : ℝ) (v : ℝ →ᵇ H),
        IsWeakPath i A B ⇑(f - p • shiftPath (-a₀) col) v ∧ q v = y := by
  set c₀ := max ‖R₀‖ (2 * ‖R₁‖)
  have hc₀ : 0 ≤ c₀ := (norm_nonneg R₀).trans (le_max_left _ _)
  obtain ⟨L, ε, η, hL, hε, hη, hglue⟩ := exists_gluedOperator_at (i := i) (S := S) (H := H)
    (P := ℝ) (P' := Fin 0 → ℝ) (Y := Fin 0 → ℝ) (Y' := ℝ) hc₀
  set c := 2 * (24 * c₀)
  have hc : 0 ≤ c := by positivity
  refine ⟨2 * c, L, min ε (min (1 / (2 * ‖R₁‖ + 1)) (1 / (2 * c + 1))), by positivity, hL,
    lt_min hε (lt_min (by positivity) (by positivity)),
    fun A B col q a₀ a₁ hA hAl hAr hl hr hcol hcols hQ hq => ?_⟩
  obtain ⟨R', hR', hnR'⟩ := exists_near_columnPiece h₁ (col := col) <| by
    refine (mul_le_mul_of_nonneg_left (hcol.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (norm_nonneg _)).trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  obtain ⟨R, hR, hn⟩ := hglue A A₁ A₀ B B₁ B₀ ((ContinuousLinearMap.id ℝ ℝ).smulRight col) 0 0 Q 0
    0 R' R₀ a₀ a₁ hR' h₀ (hnR'.trans (le_max_right _ _)) (le_max_left _ _) hA hAl hAr
    (fun t ht => (hl t ht).trans (min_le_left _ _)) (fun t ht => (hr t ht).trans (min_le_left _ _))
    (fun p t ht => by simp [hcols t ht]; positivity)
    (fun p t _ => by simp [Subsingleton.elim p 0]; positivity) (fun v w _ => by simp) hQ
  have happ : ∀ x : ℝ × (Fin 0 → ℝ),
      ((shiftPath (-a₀)).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight col)).coprod
        ((shiftPath (-a₁)).comp (0 : (Fin 0 → ℝ) →L[ℝ] ℝ →ᵇ H)) x =
          x.1 • shiftPath (-a₀) col :=
    fun x => BoundedContinuousFunction.ext fun t => by simp
  refine exists_solve_of_near_columnFunctional hc (Q := Q.comp (shiftPath a₁))
    (δ := min ε (min (1 / (2 * ‖R₁‖ + 1)) (1 / (2 * c + 1)))) (fun f p v hv => ?_) (fun f y => ?_)
    hq ?_
  · have h := hR.norm_add_norm_le hn (f := f) (v := v) (p := (p, (0 : Fin 0 → ℝ)))
      (by rw [happ]; exact hv)
    simp [Prod.norm_mk, norm_of_subsingleton, c] at h ⊢
    linarith
  · obtain ⟨h1, h2⟩ := hR.apply (f, (0, y))
    rw [happ] at h1
    exact ⟨_, _, h1, by simpa [Subsingleton.elim (R (f, 0, y)).2.2 0] using congrArg Prod.snd h2⟩
  · have h := mul_le_mul_of_nonneg_left
      ((min_le_right ε (min (1 / (2 * ‖R₁‖ + 1)) (1 / (2 * c + 1)))).trans (min_le_right _ _)) hc
    rw [mul_one_div] at h
    have h1 : c / (2 * c + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      linarith
    linarith

end Functional

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}
  {F : ℝ → OrientedFrame o} (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j)
  {a : ℝ} (ha : 0 ≤ a) (hFe : ∀ t, a ≤ |t| → F t = e)

include hF ha hFe

/-- **Nearby perturbations have nearby terms**, with one constant for all times and connections. -/
theorem exists_norm_movingPathTerm_sub_element_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (η η₁ : ℝ → P.Element) (η' η₁' : ℝ → P'.Element) (t : ℝ) {A : Form M}
      (hA : IsConnection A) (u : PairFields e),
      ‖movingPathTerm P P' F hF η η' t hA u - movingPathTerm P P' F hF η₁ η₁' t hA u‖ ≤
        C * (‖η t - η₁ t‖ + ‖η' t - η₁' t‖) * ‖u‖ := by
  obtain ⟨C₂, hC₂, htwo⟩ := exists_norm_twoGradientTerm_sub_le P P'
  obtain ⟨-, -, hi, ho⟩ := isSmoothFamily_multipliers F hF
  have hl := rest_left ha hFe
  have hr := rest_right hFe
  obtain ⟨J, hJ0, hJ⟩ := exists_norm_le_of_rays ho.continuous ha
    (fun t ht => (frameMultipliers_congr F (hl t ht)).2.2)
    (fun t ht => (frameMultipliers_congr F (hr t ht)).2.2)
  obtain ⟨I', hI'0, hI'⟩ := exists_norm_le_of_rays hi.continuous ha
    (fun t ht => (frameMultipliers_congr F (hl t ht)).2.1)
    (fun t ht => (frameMultipliers_congr F (hr t ht)).2.1)
  refine ⟨J * (C₂ * I'), by positivity, fun η η₁ η' η₁' t {A} hA u => ?_⟩
  have hA₁ := isConnection_matForm (F t) e hA
  set v := mulField (e := e) _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.1 t) u
  have hadd : twoGradientTerm P P' (η t) (η' t) hA₁ v =
      twoGradientTerm P P' (η t - η₁ t) (η' t - η₁' t) hA₁ v +
        twoGradientTerm P P' (η₁ t) (η₁' t) hA₁ v := by
    have h1 := gradientDerivEnd_add_element P (η t - η₁ t) (η₁ t) hA₁
    have h2 := gradientDerivEnd_add_element P' (η' t - η₁' t) (η₁' t)
      (isConnection_matForm e e' hA₁)
    rw [sub_add_cancel] at h1 h2
    simp only [twoGradientTerm, LinearMap.add_apply, Module.End.mul_apply,
      LinearEquiv.conj_apply_apply, h1, h2, map_add]
    abel
  have key : movingPathTerm P P' F hF η η' t hA u - movingPathTerm P P' F hF η₁ η₁' t hA u =
      -mulField (e := e) _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.2 t)
        (twoGradientTerm P P' (η t - η₁ t) (η' t - η₁' t) hA₁ v) := by
    simp only [movingPathTerm, LinearMap.neg_apply, LinearMap.add_apply, Module.End.mul_apply]
    rw [hadd, map_add]
    abel
  rw [key, norm_neg]
  refine (norm_mulField_le _ hJ0 (hJ t) _).trans ?_
  refine (mul_le_mul_of_nonneg_left (((htwo _ _ hA₁ hA₁ v).1).trans (mul_le_mul_of_nonneg_left
    (norm_mulField_le _ hI'0 (hI' t) u) (by positivity))) hJ0).trans_eq ?_
  ring

variable [ConnectedSpace M] {σ₀ : ℝ → P.Element} {σ₀' : ℝ → P'.Element} {N : ℝ}
  (hσ₀ : ∀ t, ‖σ₀ t‖ ≤ N ∧ ‖σ₀' t‖ ≤ N) {L : ℝ → Form M} (hL : ∀ t, IsConnection (L t))
  {B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  (hB₀ : ∀ t (v : PairFields e), B₀ t (v : Completion (PairFields e)) =
    (movingPathTerm P P' F hF σ₀ σ₀' t (hL t) v : Completion (PairFields e)))
  {col₀ : ℝ →ᵇ Completion (PairFields e)}
  {R₁ : (ℝ →ᵇ Completion (PairFields e)) × (Fin 0 → ℝ) →L[ℝ]
    (ℝ →ᵇ Completion (PairFields e)) × ℝ}
  (hR₁ : IsSolutionOperator toCompletion (Cylinder.movingHessian e F) B₀
    ((ContinuousLinearMap.id ℝ ℝ).smulRight col₀) 0 0 R₁)

include hσ₀ hB₀ hR₁

omit [ConnectedSpace M] hR₁ in
/-- **Nearby terms.**  Near connections and perturbations have terms near that of the solution,
and at rest near that of a trajectory. -/
theorem exists_radius_columnTerms {ε₀ : ℝ} (hε₀ : 0 < ε₀) : ∃ ρ > 0,
    ∀ (η : ℝ → P.Element) (η' : ℝ → P'.Element) (t : ℝ) {Z : Form M} (hZ : IsConnection Z)
      (X : Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ v : PairFields e, X (v : Completion (PairFields e)) =
        (movingPathTerm P P' F hF η η' t hZ v : Completion (PairFields e))) →
      ((∀ i x, ‖Z i x - L t i x‖ ≤ ρ) → ‖η t - σ₀ t‖ ≤ ρ → ‖η' t - σ₀' t‖ ≤ ρ →
        ‖X - B₀ t‖ ≤ ε₀) ∧
      ∀ {A : Form M} (hA : IsConnection A)
        (X' : Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
        (∀ v : PairFields e, X' (v : Completion (PairFields e)) =
          ((extendedHessianEnd isConnection_trivial v - hessianEnd P π hA v : PairFields e) :
            Completion (PairFields e))) →
        a < |t| → η t = π → η' t = 0 → (∀ i x, ‖Z i x - A i x‖ ≤ ρ) → ‖X - X'‖ ≤ ε₀ := by
  obtain ⟨C, hC, hClip⟩ := exists_norm_movingPathTerm_sub_le P P' hF σ₀ σ₀' ha
    (rest_left ha hFe) (rest_right hFe) (fun t => (hσ₀ t).1) (fun t => (hσ₀ t).2)
  obtain ⟨C₁, hC₁, hCel⟩ := exists_norm_movingPathTerm_sub_element_le (P := P) (P' := P') hF ha hFe
  obtain ⟨C', hC', hClip'⟩ := exists_norm_hessianEnd_sub_le P π
  set D := C + C' + 2 * C₁
  have hD : 0 ≤ D := by positivity
  set ρ := ε₀ / (D + 1)
  have hρ : 0 < ρ := by positivity
  have hρD : D * ρ ≤ ε₀ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨ρ, hρ, fun η η' t {Z} hZ X hX => ⟨fun hd hη hη' => ?_, fun {A} hA X' hX' ht h1 h2 hd =>
    ?_⟩⟩
  · refine (norm_le_of_forall_coe (mul_nonneg hD hρ.le) fun v => ?_).trans hρD
    rw [sub_apply, hX, hB₀, ← Completion.coe_sub, Completion.norm_coe]
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (movingPathTerm P P' F hF σ₀ σ₀' t hZ v) _).trans ((add_le_add
        ((hCel η σ₀ η' σ₀' t hZ v).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add hη hη') hC₁) (norm_nonneg v)))
        (hClip t (hL t) hZ ρ hρ hd v)).trans ?_)
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
    linarith [mul_nonneg hC' hρ.le, show D * ρ = C * ρ + C' * ρ + C₁ * (ρ + ρ) by ring]
  · refine le_trans (norm_le_of_forall_coe (by positivity) fun v => ?_)
      ((mul_le_mul_of_nonneg_right (by linarith : C' ≤ D) hρ.le).trans hρD)
    have hev : ∀ᶠ s in 𝓝 t, F s = e :=
      ((continuous_abs.tendsto t).eventually (eventually_gt_nhds ht)).mono
        fun s hs => hFe s hs.le
    rw [sub_apply, hX, hX', movingPathTerm_eq_of_rest P P' F hF η η' hev h2, h1,
      ← Completion.coe_sub, Completion.norm_coe, LinearMap.sub_apply, sub_sub_sub_cancel_left]
    exact hClip' hZ hA ρ hρ (fun i x => by rw [norm_sub_rev]; exact hd i x) v

/-- **The bound before.**  A trajectory followed by a solution with a parameter. -/
theorem exists_bound_columnWindow_before {α η₀ : Form M} {A : ℝ → Form M}
    (hA : IsFlowLine P π α η₀ A) (hα : IsConnection α) (hη : IsConnection η₀)
    (hreg : IsRegular P π A) (hidx : HasIndexOne P π A)
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjη : Function.Injective (hessianEnd P π hη))
    (hLη : ∀ ε > 0, ∀ᶠ t in atBot, ∀ i x, ‖L t i x - η₀ i x‖ ≤ ε)
    {χ : ℝ → ℝ} (hχ : Continuous χ) {R : ℝ} (hχs : ∀ s, R < |s| → χ s = 0)
    (hJ : ∫ s, χ s * l2Inner e (vectorField P π (A s)) (vectorField P π (A s)) ≠ 0) :
    ∃ c ε T₀ : ℝ, 0 ≤ c ∧ 0 < ε ∧ ∀ τ, T₀ ≤ τ → ∀ (η : ℝ → P.Element) (η' : ℝ → P'.Element),
      (∀ t, ‖η t - σ₀ t‖ ≤ ε ∧ ‖η' t - σ₀' t‖ ≤ ε) →
      (∀ t, a < |t| → η t = π ∧ η' t = 0) → ∀ (Z : ℝ → Form M) (hZ : ∀ t, IsConnection (Z t)),
      (∀ t i x, ‖Z t i x - preglue η₀ A L τ (t + τ) i x‖ ≤ ε) →
      ∀ (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))),
      (∀ t (v : PairFields e), B t (v : Completion (PairFields e)) =
        (movingPathTerm P P' F hF η η' t (hZ t) v : Completion (PairFields e))) →
      ∀ col : ℝ →ᵇ Completion (PairFields e), ‖col - col₀‖ ≤ ε →
      (∀ t, a < |t| → col t = 0) →
      ∀ w : ℝ → Completion (PairFields e), Continuous w → (∀ s, |s| ≤ R →
        ‖w s - ((formField e (vectorField P π (A s))
          (isConnection_vectorField P π (hA.1 s)) : PairFields e) :
            Completion (PairFields e))‖ ≤ ε) →
      (∀ (f : ℝ →ᵇ Completion (PairFields e)) (p : ℝ) (v : ℝ →ᵇ Completion (PairFields e)),
        IsWeakPath toCompletion (Cylinder.movingHessian e F) B ⇑(f - p • col) v →
          |p| + ‖v‖ ≤ c * (‖f‖ + |∫ s, χ s * ⟪v (s + -(2 * τ)), w s⟫|)) ∧
      ∀ (f : ℝ →ᵇ Completion (PairFields e)) (y : ℝ),
        ∃ (p : ℝ) (v : ℝ →ᵇ Completion (PairFields e)),
          IsWeakPath toCompletion (Cylinder.movingHessian e F) B ⇑(f - p • col) v ∧
            ∫ s, χ s * ⟪v (s + -(2 * τ)), w s⟫ = y := by
  obtain ⟨B₁, Q₁, k, R₂, hR₂, hB₁, hk, hQ₁, hQR⟩ :=
    exists_trajectoryWindowPiece e hA hα hη hreg hidx hinjα hinjη hχ hχs hJ
  simp only [frameFields_self] at hk hB₁
  obtain ⟨c, L₀, ε₀, hc, hL₀, hε₀, hglue⟩ := exists_bound_gluedColumn_before hR₂ hR₁
  obtain ⟨ρ, hρ, hterm⟩ := exists_radius_columnTerms (π := π) hF ha hFe hσ₀ hL hB₀ hε₀
  let N₁ := ∫ s, |χ s|
  have hN₁ : 0 ≤ N₁ := integral_nonneg fun s => abs_nonneg _
  obtain ⟨T₁, hT₁⟩ := exists_preglue_near_sides η₀
    (fun _ hε => eventually_norm_sub_le_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
      hA.2.2.2.2 hε) hLη (half_pos hρ) L₀
  obtain ⟨ε, hεpos, hε1, hε2, hεN⟩ := exists_radius_le_of_bounds (half_pos hρ) hε₀ hN₁
  refine ⟨c, ε, max T₁ (L₀ + |R| + a + 1), hc, hεpos,
    fun τ hτ η η' hη hηr Z hZ hnearZ B hB col hcol hcols w hw hwk => ?_⟩
  obtain ⟨hl, hr⟩ := hT₁ τ ((le_max_left _ _).trans hτ)
  have hτR : L₀ + |R| + a + 1 ≤ τ := (le_max_right _ _).trans hτ
  have hR0 := abs_nonneg R
  have hout : ∀ t, t < -a → a < |t| := fun t ht => by linarith [neg_le_abs t]
  have hnear : ∀ {t : ℝ} {X : Form M},
      (∀ i x, ‖preglue η₀ A L τ (t + τ) i x - X i x‖ ≤ ρ / 2) → ∀ i x, ‖Z t i x - X i x‖ ≤ ρ :=
    fun {t X} h i x => (norm_sub_le_norm_sub_add_norm_sub _ (preglue η₀ A L τ (t + τ) i x) _).trans
      (by linarith [hnearZ t i x, h i x])
  obtain ⟨q, hq, -⟩ := exists_windowPairing hχ hχs hw
  obtain ⟨hlow, hex⟩ := hglue (Cylinder.movingHessian e F) B col (q.comp (shiftPath (-(2 * τ))))
    (-(2 * τ)) 0
    (fun φ => by
      simpa only [movingOrderHessian_zero] using continuous_movingOrderHessian e F hF 0 φ)
    (fun t ht => by
      rw [Cylinder.movingHessian, Cylinder.movingHessian, hFe t (hout t (by linarith)).le])
    (fun t _ => by rw [sub_zero])
    (fun t ht => (hterm η η' t (hZ t) (B t) (hB t)).2 (hA.1 (t - -(2 * τ))) _ (hB₁ _)
      (hout t (by linarith)) (hηr t (hout t (by linarith))).1 (hηr t (hout t (by linarith))).2
      (hnear fun i x => by
        have h := hl (t + τ) (by linarith) i x
        rwa [show t + τ + τ = t - -(2 * τ) by ring] at h))
    (fun t ht => by
      rw [sub_zero]
      refine (hterm η η' t (hZ t) (B t) (hB t)).1 (hnear fun i x => ?_)
        ((hη t).1.trans (by linarith)) ((hη t).2.trans (by linarith))
      have h := hr (t + τ) (by linarith) i x
      rwa [add_sub_cancel_right] at h)
    (hcol.trans hε2)
    (fun t ht => hcols t (hout t (by linarith)))
    (fun v w h => hQR v w fun s hs => h s (by linarith [le_abs_self s, le_abs_self R]))
    (fun v => by
      simp only [ContinuousLinearMap.comp_apply, hq, hQ₁]
      exact (abs_windowPairing_sub_le hχ hχs k.continuous hw (fun s hs => hk s ▸ hwk s hs) _).trans
        ((mul_le_mul_of_nonneg_right hεN (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (norm_shiftPath_le _ _) hε₀.le)))
  have hshift : shiftPath (-0) col = col := BoundedContinuousFunction.ext fun t => by simp
  simp only [hshift, ContinuousLinearMap.comp_apply, hq, shiftPath_apply] at hlow hex
  exact ⟨hlow, hex⟩

/-- **The bound after.**  A solution with a parameter followed by a trajectory. -/
theorem exists_bound_columnWindow_after {η₀ γ : Form M} {A : ℝ → Form M}
    (hA : IsFlowLine P π η₀ γ A) (hη : IsConnection η₀) (hγ : IsConnection γ)
    (hreg : IsRegular P π A) (hidx : HasIndexOne P π A)
    (hinjη : Function.Injective (hessianEnd P π hη))
    (hinjγ : Function.Injective (hessianEnd P π hγ))
    (hLη : ∀ ε > 0, ∀ᶠ t in atTop, ∀ i x, ‖L t i x - η₀ i x‖ ≤ ε)
    {χ : ℝ → ℝ} (hχ : Continuous χ) {R : ℝ} (hχs : ∀ s, R < |s| → χ s = 0)
    (hJ : ∫ s, χ s * l2Inner e (vectorField P π (A s)) (vectorField P π (A s)) ≠ 0) :
    ∃ c ε T₀ : ℝ, 0 ≤ c ∧ 0 < ε ∧ ∀ τ, T₀ ≤ τ → ∀ (η : ℝ → P.Element) (η' : ℝ → P'.Element),
      (∀ t, ‖η t - σ₀ t‖ ≤ ε ∧ ‖η' t - σ₀' t‖ ≤ ε) →
      (∀ t, a < |t| → η t = π ∧ η' t = 0) → ∀ (Z : ℝ → Form M) (hZ : ∀ t, IsConnection (Z t)),
      (∀ t i x, ‖Z t i x - preglue η₀ L A τ (t - τ) i x‖ ≤ ε) →
      ∀ (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))),
      (∀ t (v : PairFields e), B t (v : Completion (PairFields e)) =
        (movingPathTerm P P' F hF η η' t (hZ t) v : Completion (PairFields e))) →
      ∀ col : ℝ →ᵇ Completion (PairFields e), ‖col - col₀‖ ≤ ε →
      (∀ t, a < |t| → col t = 0) →
      ∀ w : ℝ → Completion (PairFields e), Continuous w → (∀ s, |s| ≤ R →
        ‖w s - ((formField e (vectorField P π (A s))
          (isConnection_vectorField P π (hA.1 s)) : PairFields e) :
            Completion (PairFields e))‖ ≤ ε) →
      (∀ (f : ℝ →ᵇ Completion (PairFields e)) (p : ℝ) (v : ℝ →ᵇ Completion (PairFields e)),
        IsWeakPath toCompletion (Cylinder.movingHessian e F) B ⇑(f - p • col) v →
          |p| + ‖v‖ ≤ c * (‖f‖ + |∫ s, χ s * ⟪v (s + 2 * τ), w s⟫|)) ∧
      ∀ (f : ℝ →ᵇ Completion (PairFields e)) (y : ℝ),
        ∃ (p : ℝ) (v : ℝ →ᵇ Completion (PairFields e)),
          IsWeakPath toCompletion (Cylinder.movingHessian e F) B ⇑(f - p • col) v ∧
            ∫ s, χ s * ⟪v (s + 2 * τ), w s⟫ = y := by
  obtain ⟨B₁, Q₁, k, R₂, hR₂, hB₁, hk, hQ₁, hQR⟩ :=
    exists_trajectoryWindowPiece e hA hη hγ hreg hidx hinjη hinjγ hχ hχs hJ
  simp only [frameFields_self] at hk hB₁
  obtain ⟨c, L₀, ε₀, hc, hL₀, hε₀, hglue⟩ := exists_bound_gluedColumn_after hR₂ hR₁
  obtain ⟨ρ, hρ, hterm⟩ := exists_radius_columnTerms (π := π) hF ha hFe hσ₀ hL hB₀ hε₀
  let N₁ := ∫ s, |χ s|
  have hN₁ : 0 ≤ N₁ := integral_nonneg fun s => abs_nonneg _
  obtain ⟨T₁, hT₁⟩ := exists_preglue_near_sides η₀ hLη
    (fun _ hε => eventually_norm_sub_le_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop
      hA.2.2.2.1 hε) (half_pos hρ) L₀
  obtain ⟨ε, hεpos, hε1, hε2, hεN⟩ := exists_radius_le_of_bounds (half_pos hρ) hε₀ hN₁
  refine ⟨c, ε, max T₁ (L₀ + |R| + a + 1), hc, hεpos,
    fun τ hτ η η' hη hηr Z hZ hnearZ B hB col hcol hcols w hw hwk => ?_⟩
  obtain ⟨hl, hr⟩ := hT₁ τ ((le_max_left _ _).trans hτ)
  have hτR : L₀ + |R| + a + 1 ≤ τ := (le_max_right _ _).trans hτ
  have hR0 := abs_nonneg R
  have hout : ∀ t, a < t → a < |t| := fun t ht => ht.trans_le (le_abs_self t)
  have hnear : ∀ {t : ℝ} {X : Form M},
      (∀ i x, ‖preglue η₀ L A τ (t - τ) i x - X i x‖ ≤ ρ / 2) → ∀ i x, ‖Z t i x - X i x‖ ≤ ρ :=
    fun {t X} h i x => (norm_sub_le_norm_sub_add_norm_sub _ (preglue η₀ L A τ (t - τ) i x) _).trans
      (by linarith [hnearZ t i x, h i x])
  obtain ⟨q, hq, -⟩ := exists_windowPairing hχ hχs hw
  obtain ⟨hlow, hex⟩ := hglue (Cylinder.movingHessian e F) B col (q.comp (shiftPath (2 * τ)))
    0 (2 * τ)
    (fun φ => by
      simpa only [movingOrderHessian_zero] using continuous_movingOrderHessian e F hF 0 φ)
    (fun t _ => by rw [sub_zero])
    (fun t ht => by
      rw [Cylinder.movingHessian, Cylinder.movingHessian, hFe t (hout t (by linarith)).le])
    (fun t ht => by
      rw [sub_zero]
      refine (hterm η η' t (hZ t) (B t) (hB t)).1 (hnear fun i x => ?_)
        ((hη t).1.trans (by linarith)) ((hη t).2.trans (by linarith))
      have h := hl (t - τ) (by linarith) i x
      rwa [sub_add_cancel] at h)
    (fun t ht => (hterm η η' t (hZ t) (B t) (hB t)).2 (hA.1 (t - 2 * τ)) _ (hB₁ _)
      (hout t (by linarith)) (hηr t (hout t (by linarith))).1 (hηr t (hout t (by linarith))).2
      (hnear fun i x => by
        have h := hr (t - τ) (by linarith) i x
        rwa [show t - τ - τ = t - 2 * τ by ring] at h))
    (hcol.trans hε2)
    (fun t ht => hcols t (hout t (by linarith)))
    (fun v w h => hQR v w fun s hs => h s (by linarith [neg_abs_le s, le_abs_self R]))
    (fun v => by
      simp only [ContinuousLinearMap.comp_apply, hq, hQ₁]
      exact (abs_windowPairing_sub_le hχ hχs k.continuous hw (fun s hs => hk s ▸ hwk s hs) _).trans
        ((mul_le_mul_of_nonneg_right hεN (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (norm_shiftPath_le _ _) hε₀.le)))
  have hshift : shiftPath (-0) col = col := BoundedContinuousFunction.ext fun t => by simp
  simp only [hshift, ContinuousLinearMap.comp_apply, hq, shiftPath_apply] at hlow hex
  exact ⟨hlow, hex⟩

end FarTopology.InstantonClosed

end
