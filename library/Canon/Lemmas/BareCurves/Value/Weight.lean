/-
The weight of a solution does not depend on its parametrisation.
-/
import Canon.Lemmas.BareCurves.Approached
import Canon.Lemmas.BareCurves.GenericPath
import Canon.Lemmas.BareCurves.TameCurves
import Canon.Lemmas.FurtherProofs.SkeinCount.BareMap
import Canon.Lemmas.FurtherProofs.SkeinCount.ConstantPerturbation
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicMaps

/-!
# Weights of isomorphic solutions

## Main results

* `BareCurves.isNearlyHolomorphic_of_isWithin`: solutions of small perturbations are nearly
  holomorphic.
* `BareCurves.exists_perm_of_isBiholomorphism`: isomorphic maps solve the same equations.
* `BareCurves.HasWeight.of_isIsomorphic`: isomorphic solutions have the same weight.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Solutions of small perturbations are nearly holomorphic. -/
theorem isNearlyHolomorphic_of_isWithin {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
    {L : Set X} {u : BareMap L} {J' : u.carrier → EndoField E X} {ε : ℝ}
    (hσ : σ.IsTamed J) (h0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hσε : ∀ p, ∀ v w : TangentSpace 𝓘(ℝ, E) (u.toFun p),
      ε * |σ.toFun (u.toFun p) ![v, w]| ≤ 1 / 4 * √(σ.toFun (u.toFun p) ![v, J (u.toFun p) v]) *
        √(σ.toFun (u.toFun p) ![w, J (u.toFun p) w])) (hu : u.IsHolomorphic J')
    (hJ' : ∀ p, (J' p (u.toFun p)).comp (J' p (u.toFun p)) =
      -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (u.toFun p)))
    (h : ∀ p, IsWithin σ J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) :
    IsNearlyHolomorphic σ J u := by
  refine isNearlyHolomorphic_of_isHolomorphic hu hJ' fun p b => ?_
  let a : TangentSpace 𝓘(ℝ, E) (u.toFun p) := J' p (u.toFun p) b
  change 4 * σ.toFun (u.toFun p) ![a - J _ b, J _ (a - J _ b)] ≤ _ ∧ _ ≤
    4 * σ.toFun (u.toFun p) ![b, a]
  have h1 : a - J _ b = (J' p (u.toFun p) - J (u.toFun p)) b := rfl
  have h2 : ε ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ h0 hε 2
  have h3 := nonneg_of_isTamed hσ _ b
  have h4 := h p b
  rw [← h1] at h4
  have h5 : σ.toFun (u.toFun p) ![b, a] = σ.toFun (u.toFun p) ![b, J _ b] +
      σ.toFun (u.toFun p) ![b, a - J _ b] :=
    (congrArg (fun v : E => σ.toFun (u.toFun p) ![(b : E), v])
      (add_sub_cancel (J (u.toFun p) b : E) a).symm).trans
        (apply_two_add (E := E) (σ.toFun (u.toFun p)) b (J _ b) (a - J _ b))
  have h6 : |σ.toFun (u.toFun p) ![b, a - J _ b]| ≤ 1 / 4 * σ.toFun (u.toFun p) ![b, J _ b] := by
    obtain rfl | hε0 := h0.eq_or_lt
    · have h6 : a - J _ b = 0 := by_contra fun h => (hσ _ _ h).not_ge (by simpa using h4)
      rw [h6, (σ.toFun (u.toFun p)).map_coord_zero (m := ![b, 0]) 1 rfl, abs_zero]
      positivity
    · refine le_of_mul_le_mul_left ((hσε p b (a - J _ b)).trans ?_) hε0
      have h7 : √(σ.toFun (u.toFun p) ![a - J _ b, J _ (a - J _ b)]) ≤
          ε * √(σ.toFun (u.toFun p) ![b, J _ b]) := by
        refine Real.sqrt_le_sqrt h4 |>.trans_eq ?_
        rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq h0]
      calc _ ≤ 1 / 4 * √(σ.toFun (u.toFun p) ![b, J _ b]) *
            (ε * √(σ.toFun (u.toFun p) ![b, J _ b])) := by gcongr
        _ = ε * (1 / 4 * (√(σ.toFun (u.toFun p) ![b, J _ b]) *
            √(σ.toFun (u.toFun p) ![b, J _ b]))) := by ring
        _ = _ := by rw [Real.mul_self_sqrt h3]
  exact ⟨by linarith [mul_le_mul_of_nonneg_right h2 h3], by linarith [neg_le_of_abs_le h6]⟩

/-- Maps that are isomorphic to `u` are near `u`. -/
private theorem pure_le_nearly_symm {T : Type} [TopologicalSpace T]
    {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J : T → EndoField E X} {L : Set X} {t : T} {u v : BareMap L}
    (hv : IsNearlyHolomorphic (σ t) (J t) v) {e : v.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ u.carrier}
    (he : BorderedRiemannSurface.IsBiholomorphism e) (hve : u.toFun ∘ e = v.toFun) :
    pure (t, ⟨v, e.symm⟩) ≤ 𝓝 t ×ˢ nearly (σ t) (J t) u ∅ := by
  have hve' : v.toFun ∘ e.symm = u.toFun := by
    rw [← hve]
    exact funext fun q => congrArg u.toFun (e.apply_symm_apply q)
  rw [← prod_pure_pure]
  exact Filter.prod_mono (pure_le_nhds t) (le_inf (BareMap.pure_le_exactApproach he.symm hve' ∅)
    (by simpa using hv))

/-- **Isomorphic maps** solve the same equations, in another order. -/
theorem exists_perm_of_isBiholomorphism {T : Type} [TopologicalSpace T]
    {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {L : Set X} (Λ : Family σ J J₀ L)
    {t : T} {u v : BareMap L} (hσ : (σ t).IsTamed (J t)) (hv : IsNearlyHolomorphic (σ t) (J t) v)
    {e : v.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ u.carrier} (he : BorderedRiemannSurface.IsBiholomorphism e)
    (hve : u.toFun ∘ e = v.toFun) : ∃ π : Equiv.Perm (Fin Λ.number), ∀ k,
      v.IsHolomorphic (Λ.branch t v (π k)) ↔ u.IsHolomorphic (Λ.branch t u k) := by
  have hve' : v.toFun ∘ e.symm = u.toFun := by
    rw [← hve]
    exact funext fun q => congrArg u.toFun (e.apply_symm_apply q)
  obtain ⟨π, hπ⟩ := Λ.exists_perm_branch_eq hσ hv.isApproached he hve
    (isCompact_range v.continuous_toFun)
  have hπ (k p) : Λ.branch t v (π.symm k) p (v.toFun p) = Λ.branch t u k (e p) (v.toFun p) := by
    simpa using (hπ (π.symm k) p _ (mem_range_self p)).symm
  refine ⟨π.symm, fun k => ?_⟩
  have h7 : v.IsHolomorphic (Λ.branch t v (π.symm k)) ↔
      v.IsHolomorphic fun p => Λ.branch t u k (e p) := by
    simp only [BareMap.IsHolomorphic, hπ]
  refine h7.trans ⟨fun h => ?_, fun h => h.comp he hve (Λ.comp_self t u k)⟩
  simpa using h.comp he.symm hve' fun p => Λ.comp_self t u k (e p)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X} {o : Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop}

/-- **Isomorphic solutions** have the same weight. -/
theorem HasWeight.of_isIsomorphic {T : Type} [TopologicalSpace T]
    {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {Λ : Family σ J J₀ (range i)}
    {t : T} {u v : BareMap (range i)} {w : ℚ} (h : HasWeight closes Λ t u w)
    (hσ : (σ t).IsTamed (J t)) (hv : IsNearlyHolomorphic (σ t) (J t) v) (huv : v.IsIsomorphic u) :
    HasWeight closes Λ t v w := by
  obtain ⟨e, he, hve⟩ := huv
  obtain ⟨J', δ, ⟨h1, O, huO, hO, h2⟩, ⟨k₀, h3⟩, h4, rfl⟩ := h
  obtain ⟨π, hk⟩ := exists_perm_of_isBiholomorphism Λ hσ hv he hve
  have hv' (k) (h : v.IsHolomorphic (Λ.branch t v k)) :
      u.IsHolomorphic (Λ.branch t u (π.symm k)) := (hk _).1 (by simpa using h)
  refine ⟨fun k => J' (π.symm k), fun k => δ (π.symm k), ⟨fun k hk' => h1 _ (hv' k hk'), O,
    pure_le_nearly_symm hv he hve (hO _ huO ∅), hO, fun q hq => ?_⟩,
    ⟨π k₀, (hk k₀).2 h3⟩, fun k hk' => ?_, ?_⟩
  · obtain ⟨π', h6⟩ := h2 q hq
    exact ⟨π.symm.trans π', fun k hk' => h6 (π.symm k) (hv' k hk')⟩
  · rw [← hve]
    exact (h4 (π.symm k) (hv' k hk')).comp he
  · rw [← finsum_comp_equiv π (f := fun k => ∑ᶠ _ : v.IsHolomorphic (Λ.branch t v k), _)]
    simp [hk]

end BareCurves
