/-
Complex volume forms along a holomorphic curve.
-/
import Canon.Lemmas.BareCurves.Linear.ChartForms
import Canon.Lemmas.BareCurves.Linear.Curve
import Canon.Lemmas.BareCurves.Linear.TangentLines

/-!
# Complex volume forms along a curve

A complex volume form along an immersed holomorphic curve is complex linear in each argument, is not
zero on a complex basis, and with one tangent vector of the curve it depends only on the normal
parts of the other arguments.

## Main results

* `BareCurves.IsRealVolume.apply_ne_zero`: the values on complex bases.
* `BareCurves.IsRealVolume.apply_eq_mul`: the values on tangent vectors of the curve.
* `BareCurves.IsRealVolume.apply_proj`: the normal parts.
-/

open Function Manifold Module Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {Ω : S → E [⋀^Fin 3]→L[ℝ] ℂ} {π : S → E →L[ℝ] E}

/-- Complex volume forms are complex linear in each argument. -/
theorem IsRealVolume.apply_update (hΩ : IsRealVolume J i u Ω) (p : S) (w : Fin 3 → E)
    (k : Fin 3) :
    Ω p (update w k (structureAt J (u p) (w k))) = Complex.I * Ω p w := by
  obtain rfl | hk := eq_or_ne k 0
  · exact hΩ.map_structure p w
  · have h1 := hΩ.map_structure p (w ∘ Equiv.swap 0 k)
    have h2 : update (w ∘ Equiv.swap 0 k) 0 (structureAt J (u p) ((w ∘ Equiv.swap 0 k) 0)) =
        update w k (structureAt J (u p) (w k)) ∘ Equiv.swap 0 k := by
      funext l
      obtain rfl | hl := eq_or_ne l 0
      · simp
      · rw [update_of_ne hl, comp_apply, comp_apply, update_of_ne]
        exact fun h => hl ((Equiv.swap 0 k).injective (h.trans (Equiv.swap_apply_left 0 k).symm))
    have h3 : ∀ v : Fin 3 → E, Ω p (v ∘ Equiv.swap 0 k) = -Ω p v := fun v =>
      (Ω p).toAlternatingMap.map_swap v hk.symm
    rw [h2, h3, h3, mul_neg] at h1
    exact neg_injective h1

/-- Complex volume forms are complex linear in each argument. -/
theorem IsRealVolume.apply_update_smul (hΩ : IsRealVolume J i u Ω) (p : S) (w : Fin 3 → E)
    (k : Fin 3) (c : ℂ) :
    Ω p (update w k (c.re • w k + c.im • structureAt J (u p) (w k))) = c * Ω p w := by
  rw [(Ω p).map_update_add, (Ω p).map_update_smul, (Ω p).map_update_smul, hΩ.apply_update,
    update_eq_self]
  conv_rhs => rw [← Complex.re_add_im c, add_mul]
  simp [mul_assoc]

/-- Complex volume forms are not zero on complex bases. -/
theorem IsRealVolume.apply_ne_zero (hΩ : IsRealVolume J i u Ω)
    (hE : finrank ℝ E = 6) (p : S) {w : Fin 3 → E} (hw : ∀ c d : Fin 3 → ℝ,
      ∑ k, (c k • w k + d k • structureAt J (u p) (w k)) = 0 → c = 0 ∧ d = 0) : Ω p w ≠ 0 := by
  intro h
  let B : Fin 3 × Fin 2 → E := fun l => if l.2 = 0 then w l.1 else structureAt J (u p) (w l.1)
  have hB : LinearIndependent ℝ B := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    obtain ⟨h1, h2⟩ := hw (fun k => g (k, 0)) (fun k => g (k, 1)) (by
      rw [← hg, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun k _ => by simp [B, Fin.sum_univ_two])
    rintro ⟨k, l⟩
    fin_cases l
    exacts [congrFun h1 k, congrFun h2 k]
  let b := basisOfLinearIndependentOfCardEqFinrank hB (by simp [hE])
  have hb : ⇑b = B := coe_basisOfLinearIndependentOfCardEqFinrank hB _
  have h0 (k : Fin 3 → Fin 3) : Ω p (w ∘ k) = 0 := by
    by_cases hk : Injective k
    · have h1 := (Ω p).toAlternatingMap.map_perm w (Equiv.ofBijective k hk.bijective_of_finite)
      exact h1.trans (by rw [show (Ω p).toAlternatingMap w = 0 from h, smul_zero])
    · exact (Ω p).toAlternatingMap.map_eq_zero_of_not_injective _ fun h => hk h.of_comp
  have hs (f : Fin 3 → E) (hf : Ω p f = 0) (k : Fin 3) (x : E)
      (hx : x = f k ∨ x = structureAt J (u p) (f k)) : Ω p (update f k x) = 0 := by
    obtain rfl | rfl := hx
    · rwa [update_eq_self]
    · rw [hΩ.apply_update, hf, mul_zero]
  refine hΩ.ne_zero p (ContinuousAlternatingMap.toAlternatingMap_injective
    (b.ext_alternating fun v _ => ?_))
  have hB' (l : Fin 3 × Fin 2) : B l = w l.1 ∨ B l = structureAt J (u p) (w l.1) := by
    by_cases hl : l.2 = 0
    · exact .inl (by simp [B, hl])
    · exact .inr (by simp [B, hl])
  have h1 := hs _ (h0 fun k => (v k).1) 0 (B (v 0)) (hB' _)
  have h2 := hs _ h1 1 (B (v 1)) (hB' _)
  have h3 := hs _ h2 2 (B (v 2)) (hB' _)
  refine (congrArg (Ω p) (funext fun k => ?_)).trans h3
  fin_cases k <;> simp [hb]

/-- Complex volume forms vanish on two vectors of a complex line. -/
theorem IsRealVolume.apply_curveDeriv (hΩ : IsRealVolume J i u Ω) (hu : IsBorderedCurve J i u)
    (p : S) (v v' : EuclideanSpace ℝ (Fin 2)) (y : E) :
    Ω p ![curveDeriv u p v, curveDeriv u p v', y] = 0 := by
  obtain rfl | hv := eq_or_ne v 0
  · exact (Ω p).map_coord_zero 0 (by simp)
  · obtain ⟨s, t, rfl⟩ := exists_eq_smul_add_smul_turn hv v'
    have h := hΩ.apply_update_smul p ![curveDeriv u p v, curveDeriv u p v, y] 1 ⟨s, t⟩
    rw [(Ω p).map_eq_zero_of_eq ![curveDeriv u p v, curveDeriv u p v, y] (i := 0) (j := 1) rfl
      (by decide), mul_zero] at h
    rw [← h, map_add, map_smul, map_smul, hu.isHolomorphic]
    refine congrArg (Ω p) (funext fun k => ?_)
    fin_cases k <;> simp

/-- Complex volume forms depend on the normal parts only. -/
theorem IsRealVolume.apply_proj (hΩ : IsRealVolume J i u Ω) (hu : IsBorderedCurve J i u)
    (hπ : ∀ p x, π p x = 0 ↔ x ∈ range (curveDeriv (E := E) u p)) (hππ : ∀ p x, π p (π p x) = π p x)
    (p : S) (v : EuclideanSpace ℝ (Fin 2)) (x y : E) :
    Ω p ![curveDeriv u p v, π p x, π p y] = Ω p ![curveDeriv u p v, x, y] := by
  have h1 (x y : E) : Ω p ![curveDeriv u p v, π p x, y] = Ω p ![curveDeriv u p v, x, y] := by
    obtain ⟨v', hv'⟩ := (hπ p (π p x - x)).1 (by rw [map_sub, hππ, sub_self])
    have h2 (z : E) : update ![curveDeriv u p v, x, y] 1 z = ![curveDeriv u p v, z, y] := by
      funext k
      fin_cases k <;> simp
    have h3 := (Ω p).map_update_add ![curveDeriv u p v, x, y] 1 x (curveDeriv u p v')
    rwa [h2, h2, h2, hΩ.apply_curveDeriv hu, add_zero, hv', add_sub_cancel] at h3
  have h2 (x y : E) : Ω p ![curveDeriv u p v, x, y] = -Ω p ![curveDeriv u p v, y, x] := by
    refine Eq.trans (congrArg (Ω p) (funext fun k => ?_)) ((Ω p).toAlternatingMap.map_swap
      ![curveDeriv u p v, y, x] (i := 1) (j := 2) (by decide))
    fin_cases k <;> rfl
  rw [h1, h2, h1, ← h2]

variable [BorderedRiemannSurface S]

/-- Complex volume forms on tangent vectors of the curve, in terms of a coordinate. -/
theorem IsRealVolume.apply_eq_mul (hΩ : IsRealVolume J i u Ω) (hu : IsBorderedCurve J i u) {p q : S}
    (hp : p ∈ (extChartAt (𝓡∂ 2) q).source) (v : EuclideanSpace ℝ (Fin 2)) (x y : E) :
    Ω p ![curveDeriv u p v, x, y] =
      chartDeriv q p v * Ω p ![curveDeriv u p (unitVector q p), x, y] := by
  have h1 : v = (chartDeriv q p v).re • unitVector q p +
      (chartDeriv q p v).im • turn (unitVector q p) := by
    refine chartDeriv_injective hp ?_
    rw [map_add, map_smul, map_smul, chartDeriv_turn hp, chartDeriv_unitVector hp]
    apply Complex.ext <;> simp
  refine Eq.trans (congrArg (Ω p) (funext fun k => ?_)) (hΩ.apply_update_smul p
    ![curveDeriv u p (unitVector q p), x, y] 0 (chartDeriv q p v))
  fin_cases k
  · refine (congrArg (curveDeriv (E := E) u p) h1).trans ?_
    rw [map_add, map_smul, map_smul, hu.isHolomorphic]
    rfl
  · rfl
  · rfl

end BareCurves
