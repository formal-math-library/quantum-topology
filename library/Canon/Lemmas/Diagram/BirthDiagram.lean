/-
The diagram of a link with one more small flat component.
-/
import Canon.Lemmas.Diagram.PlaneMovie
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Knot.RegularProjection
import Canon.Lemmas.Knot.AmbientEquivalence

/-!
# The birth of a flat component in a diagram

Let a link `L₂` in `ℝ³` consist of a link `L₁` and one more component, a closed curve in a flat
piece `x₀ + A u` of a plane, such that, for an open set of directions `v`, no line of direction
`v` through the flat piece meets `L₁`.  Then `L₁` and `L₂` have plane diagrams which differ by
the birth of the new component in a round disc (`Knot.Link.exists_isBirthIn_of_flat`).

The diagrams are the projections of the two links along a direction `v` of the open set which is
regular for `L₂`, after a linear automorphism of space which makes the flat piece horizontal and
`v` vertical.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace Link

variable {n : ℕ}

/-- **General position after a linear automorphism.**  Let `v` be a regular direction of
projection for the link `L`, and let `Φ` be a linear automorphism of space which carries the
lines of direction `v`, and no other lines, to vertical lines.  Then the link `L.mapEquiv Φ` is
in general position with respect to the vertical projection. -/
theorem generalPosition_mapEquiv
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {v : EuclideanSpace ℝ (Fin 3)} (Φ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hΦ : ∀ p, Diagram.vertProj (Φ p) = 0 ↔ ∃ τ : ℝ, p = τ • v)
    (hv1 : ∀ i t, deriv (L i) t ≠ 0 → deriv (L i) t ∉ Submodule.span ℝ {v})
    (hv2 : ∀ i j s t, ∀ r : ℝ, r ≠ 0 → L i s - L j t = r • v →
      LinearIndependent ℝ ![deriv (L i) s, deriv (L j) t, v])
    (hv3 : ∀ i j k s t u, ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → L i s - L j t = a • v →
      L j t - L k u ≠ b • v) :
    (∀ i t, Diagram.vertProj (deriv (L.mapEquiv Φ i) t) ≠ 0) ∧
    (∀ i j s t, Diagram.vertProj (L.mapEquiv Φ i s) = Diagram.vertProj (L.mapEquiv Φ j t) →
      ¬ Diagram.SameParam i j s t →
      LinearIndependent ℝ ![Diagram.vertProj (deriv (L.mapEquiv Φ i) s),
        Diagram.vertProj (deriv (L.mapEquiv Φ j) t)]) ∧
    ∀ i j k s t u, Diagram.vertProj (L.mapEquiv Φ i s) = Diagram.vertProj (L.mapEquiv Φ j t) →
      Diagram.vertProj (L.mapEquiv Φ j t) = Diagram.vertProj (L.mapEquiv Φ k u) →
      Diagram.SameParam i j s t ∨ Diagram.SameParam j k t u ∨ Diagram.SameParam i k s u := by
  have hderiv : ∀ i t, deriv (L.mapEquiv Φ i) t = Φ (deriv (L i) t) := fun i t =>
    ((Φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).hasFDerivAt.comp_hasDerivAt t
      ((L.contDiff i).differentiable (by simp) t).hasDerivAt).deriv
  have hP : ∀ p q : EuclideanSpace ℝ (Fin 3), Diagram.vertProj (Φ p) = Diagram.vertProj (Φ q) →
      ∃ τ : ℝ, p - q = τ • v := by
    intro p q h
    apply (hΦ (p - q)).1
    rw [map_sub, ← Diagram.vertProjL_apply, map_sub, Diagram.vertProjL_apply,
      Diagram.vertProjL_apply, h, sub_self]
  have hpair : ∀ i j s t,
      Diagram.vertProj (L.mapEquiv Φ i s) = Diagram.vertProj (L.mapEquiv Φ j t) →
      ¬ Diagram.SameParam i j s t → ∃ r : ℝ, r ≠ 0 ∧ L i s - L j t = r • v := by
    intro i j s t h hsp
    obtain ⟨τ, hτ⟩ := hP _ _ h
    refine ⟨τ, ?_, hτ⟩
    rintro rfl
    rw [zero_smul, sub_eq_zero] at hτ
    exact hsp (L.injective hτ)
  refine ⟨fun i t h0 => ?_, fun i j s t h hsp => ?_, fun i j k s t u h h' => ?_⟩
  · rw [hderiv] at h0
    obtain ⟨τ, hτ⟩ := (hΦ _).1 h0
    exact hv1 i t (L.deriv_ne_zero i t) (Submodule.mem_span_singleton.2 ⟨τ, hτ.symm⟩)
  · obtain ⟨r, hr, hrv⟩ := hpair i j s t h hsp
    have hli := hv2 i j s t r hr hrv
    rw [hderiv, hderiv, LinearIndependent.pair_iff]
    intro a b hab
    have h1 : Diagram.vertProj (Φ (a • deriv (L i) s + b • deriv (L j) t)) = 0 := by
      rw [map_add, map_smul, map_smul, ← Diagram.vertProjL_apply, map_add, map_smul, map_smul,
        Diagram.vertProjL_apply, Diagram.vertProjL_apply]
      exact hab
    obtain ⟨τ, hτ⟩ := (hΦ _).1 h1
    rw [Fintype.linearIndependent_iff] at hli
    have h3 := hli ![a, b, -τ] (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, neg_smul]
      rw [hτ]
      abel)
    exact ⟨by simpa using h3 0, by simpa using h3 1⟩
  · by_contra hcon
    rw [not_or, not_or] at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    obtain ⟨a, ha, hav⟩ := hpair i j s t h h1
    obtain ⟨b, hb, hbv⟩ := hpair j k t u h' h2
    have hab : a + b ≠ 0 := by
      intro h0
      have h4 : L i s - L k u = (a + b) • v := by
        rw [add_smul, ← hav, ← hbv]
        abel
      rw [h0, zero_smul, sub_eq_zero] at h4
      exact h3 (L.injective h4)
    exact hv3 i j k s t u a b ha hb hab hav hbv

/-- **Linear position.**  For an injective linear map `A` of the plane into space and a vector
`v` outside its range there is a linear automorphism `Φ` of space, of positive determinant, which
carries `A u` to the horizontal vector `± (u.1, u.2, 0)`, with a sign `ε` which does not depend
on `u`, and carries the lines of direction `v`, and no other lines, to vertical lines. -/
theorem exists_linearPosition (A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hA : Function.Injective A) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∉ range A) :
    ∃ (Φ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) (ε : ℝ),
      0 < (Φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).det ∧
      (ε = 1 ∨ ε = -1) ∧
      (∀ u : ℝ × ℝ, Φ (A u) = ε • !₂[u.1, u.2, 0]) ∧
      ∀ p, Diagram.vertProj (Φ p) = 0 ↔ ∃ τ : ℝ, p = τ • v := by
  -- the inverse of the automorphism
  let Ψ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun p => A (p 0, p 1) + p 2 • v
      map_add' := fun p q => by
        show A ((p 0, p 1) + (q 0, q 1)) + (p 2 + q 2) • v =
          A (p 0, p 1) + p 2 • v + (A (q 0, q 1) + q 2 • v)
        rw [map_add, add_smul]
        abel
      map_smul' := fun a p => by
        show A (a • (p 0, p 1)) + (a * p 2) • v = a • (A (p 0, p 1) + p 2 • v)
        rw [map_smul, smul_add, mul_smul] }
  have hΨ : ∀ p, Ψ p = A (p 0, p 1) + p 2 • v := fun p => rfl
  have hinj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    rw [hΨ] at hp
    have h2 : p 2 = 0 := by
      by_contra h2
      apply hv
      refine ⟨(p 2)⁻¹ • -(p 0, p 1), ?_⟩
      rw [map_smul, map_neg, eq_neg_of_add_eq_zero_left hp, neg_neg, smul_smul,
        inv_mul_cancel₀ h2, one_smul]
    rw [h2, zero_smul, add_zero] at hp
    have h3 : (p 0, p 1) = 0 := hA (by rw [hp, map_zero])
    have h0 : p 0 = 0 := congrArg Prod.fst h3
    have h1 : p 1 = 0 := congrArg Prod.snd h3
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  let e : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearEquiv.ofInjectiveEndo Ψ hinj
  have he : ∀ p, e p = A (p 0, p 1) + p 2 • v := fun p => rfl
  let Φ₀ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    e.symm.toContinuousLinearEquiv
  have hΦ₀ : ∀ p, Φ₀ p = e.symm p := fun p => rfl
  have hA0 : A ((0 : ℝ), (0 : ℝ)) = 0 := by
    rw [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, map_zero]
  have hΦ₀A : ∀ u : ℝ × ℝ, Φ₀ (A u) = !₂[u.1, u.2, 0] := by
    intro u
    rw [hΦ₀, LinearEquiv.symm_apply_eq, he]
    simp
  have hΦ₀v : ∀ p, Diagram.vertProj (Φ₀ p) = 0 ↔ ∃ τ : ℝ, p = τ • v := by
    intro p
    constructor
    · intro h
      have h0 : (Φ₀ p) 0 = 0 := by
        have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
        simpa [Diagram.vertProj] using this
      have h1 : (Φ₀ p) 1 = 0 := by
        have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
        simpa [Diagram.vertProj] using this
      refine ⟨(Φ₀ p) 2, ?_⟩
      have h2 : p = e (Φ₀ p) := by rw [hΦ₀, LinearEquiv.apply_symm_apply]
      rw [he, h0, h1, hA0, zero_add] at h2
      exact h2
    · rintro ⟨τ, rfl⟩
      have h1 : Φ₀ (τ • v) = !₂[0, 0, τ] := by
        rw [hΦ₀, LinearEquiv.symm_apply_eq, he]
        simp [hA0]
      rw [h1]
      ext i
      fin_cases i <;> simp [Diagram.vertProj]
  have hdet : (Φ₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).det ≠ 0 :=
    (LinearEquiv.isUnit_det' e.symm).ne_zero
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · refine ⟨Φ₀.trans (ContinuousLinearEquiv.neg ℝ), -1, ?_, Or.inr rfl, fun u => ?_, fun p => ?_⟩
    · have h1 : ((Φ₀.trans (ContinuousLinearEquiv.neg ℝ) :
            EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :
            EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
          (-1 : ℝ) • (Φ₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) := by
        ext p
        simp
      rw [h1, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
        finrank_euclideanSpace_fin]
      have h2 : LinearMap.det ((Φ₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) < 0 := hneg
      nlinarith
    · show -(Φ₀ (A u)) = _
      rw [hΦ₀A, neg_one_smul]
    · have h1 : (Φ₀.trans (ContinuousLinearEquiv.neg ℝ)) p = -(Φ₀ p) := rfl
      rw [h1, ← hΦ₀v p]
      have h2 : Diagram.vertProj (-(Φ₀ p)) = -Diagram.vertProj (Φ₀ p) := by
        rw [← Diagram.vertProjL_apply, map_neg, Diagram.vertProjL_apply]
      rw [h2, neg_eq_zero]
  · exact ⟨Φ₀, 1, hpos, Or.inl rfl, fun u => by rw [hΦ₀A, one_smul], hΦ₀v⟩

/-- **The birth of a flat component in a diagram.**  Let the link `L₂` consist of the link `L₁`
and one more component `j₀`, a closed curve `x₀ + A (w t)` in a flat piece of a plane, with
`w t` in the open disc of radius `r`.  Suppose that for every direction `v` of a nonempty open
set no line of direction `v` through a point `x₀ + A u` of the flat piece, with `u` in the
closed disc of radius `r`, meets `L₁`.  Then `L₁` and `L₂` have plane diagrams `D` and `D'`
such that `D'` is `D` together with the component `j₀`, born in a round disc of radius `r`. -/
theorem exists_isBirthIn_of_flat
    (L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1))
    (j₀ : Fin (n + 1)) (h₁₂ : ∀ i t, L₂ (j₀.succAbove i) t = L₁ i t) (x₀ : EuclideanSpace ℝ (Fin 3))
    (A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (hA : Function.Injective A) (w : ℝ → ℝ × ℝ)
    (hw : ∀ t, L₂ j₀ t = x₀ + A (w t)) {r : ℝ} (hr : 0 < r)
    (hsmall : ∀ t, (w t).1 ^ 2 + (w t).2 ^ 2 < r ^ 2) (U : Set (EuclideanSpace ℝ (Fin 3)))
    (hU : IsOpen U)
    (hne : U.Nonempty)
    (hclear : ∀ v ∈ U, v ∉ range A ∧ ∀ i t (u : ℝ × ℝ) (τ : ℝ), u.1 ^ 2 + u.2 ^ 2 ≤ r ^ 2 →
      L₁ i t ≠ x₀ + A u + τ • v) :
    ∃ (D : Diagram.PlaneDiagram n) (D' : Diagram.PlaneDiagram (n + 1))
      (x : EuclideanSpace ℝ (Fin 2)), D.IsDiagramOf L₁ ∧ D'.IsDiagramOf L₂ ∧
      D.IsBirthIn D' j₀ x r := by
  -- a regular direction among the clear ones, and the linear position for it
  have hγ : ∀ i, ContDiff ℝ 2 (L₂ i) := fun i =>
    (L₂.contDiff i).of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨v, hvU, hv1, hv2, hv3⟩ :=
    (RegularProjection.dense_regular_directions hγ).inter_open_nonempty U hU hne
  obtain ⟨hvA, hline⟩ := hclear v hvU
  obtain ⟨Φ, ε, hdet, hε, hΦA, hΦv⟩ := exists_linearPosition A hA hvA
  obtain ⟨g1, g2, g3⟩ := L₂.generalPosition_mapEquiv Φ hΦv hv1 hv2 hv3
  have hεsq : ε * ε = 1 := by
    rcases hε with rfl | rfl <;> norm_num
  have hε0 : ε ≠ 0 := by
    rintro rfl
    simp at hεsq
  have hM : ∀ i, L₁.mapEquiv Φ i = L₂.mapEquiv Φ (j₀.succAbove i) := fun i => by
    funext t
    rw [mapEquiv_apply, mapEquiv_apply, h₁₂]
  have hsp : ∀ i j s t, Diagram.SameParam (j₀.succAbove i) (j₀.succAbove j) s t →
      Diagram.SameParam i j s t := fun i j s t h =>
    ⟨Fin.succAbove_right_injective h.1, h.2⟩
  have f1 : ∀ i t, Diagram.vertProj (deriv (L₁.mapEquiv Φ i) t) ≠ 0 := fun i t => by
    rw [hM]
    exact g1 _ t
  have f2 : ∀ i j s t, Diagram.vertProj (L₁.mapEquiv Φ i s) =
      Diagram.vertProj (L₁.mapEquiv Φ j t) → ¬ Diagram.SameParam i j s t →
      LinearIndependent ℝ ![Diagram.vertProj (deriv (L₁.mapEquiv Φ i) s),
        Diagram.vertProj (deriv (L₁.mapEquiv Φ j) t)] := fun i j s t h hn => by
    rw [hM i, hM j] at h ⊢
    exact g2 _ _ s t h fun h' => hn (hsp i j s t h')
  have f3 : ∀ i j k s t u, Diagram.vertProj (L₁.mapEquiv Φ i s) =
      Diagram.vertProj (L₁.mapEquiv Φ j t) → Diagram.vertProj (L₁.mapEquiv Φ j t) =
      Diagram.vertProj (L₁.mapEquiv Φ k u) → Diagram.SameParam i j s t ∨
      Diagram.SameParam j k t u ∨ Diagram.SameParam i k s u := fun i j k s t u h h' => by
    rw [hM i, hM j] at h
    rw [hM j, hM k] at h'
    rcases g3 _ _ _ s t u h h' with h3 | h3 | h3
    · exact Or.inl (hsp _ _ _ _ h3)
    · exact Or.inr (Or.inl (hsp _ _ _ _ h3))
    · exact Or.inr (Or.inr (hsp _ _ _ _ h3))
  -- the projection of the flat piece
  have hP : ∀ p q : EuclideanSpace ℝ (Fin 3), Diagram.vertProj (Φ p) = Diagram.vertProj (Φ q) →
      ∃ τ : ℝ, p - q = τ • v := by
    intro p q h
    apply (hΦv (p - q)).1
    rw [map_sub, ← Diagram.vertProjL_apply, map_sub, Diagram.vertProjL_apply,
      Diagram.vertProjL_apply, h, sub_self]
  have hflat : ∀ u : ℝ × ℝ, Diagram.vertProj (Φ (x₀ + A u)) =
      Diagram.vertProj (Φ x₀) + ε • !₂[u.1, u.2] := by
    intro u
    rw [map_add, hΦA, ← Diagram.vertProjL_apply, map_add, map_smul, Diagram.vertProjL_apply,
      Diagram.vertProjL_apply]
    congr 2
  have hnorm : ∀ a b : ℝ, ‖ε • (!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
    intro a b
    have h1 : |ε| = 1 := by
      rcases hε with rfl | rfl <;> simp
    rw [norm_smul, Real.norm_eq_abs, h1, one_mul, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Fin.sum_univ_two]
    simp
  have hD' : ∀ j t, Diagram.PlaneDiagram.ofLink (L₂.mapEquiv Φ) g1 g2 g3 j t =
      Diagram.vertProj (Φ (L₂ j t)) := fun j t => rfl
  have hD : ∀ i t, Diagram.PlaneDiagram.ofLink (L₁.mapEquiv Φ) f1 f2 f3 i t =
      Diagram.vertProj (Φ (L₁ i t)) := fun i t => rfl
  have hin : ∀ t, Diagram.vertProj (Φ (L₂ j₀ t)) ∈ ball (Diagram.vertProj (Φ x₀)) r := by
    intro t
    rw [hw, hflat, mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact lt_of_pow_lt_pow_left₀ 2 hr.le (by rw [hnorm]; exact hsmall t)
  have hout : ∀ i t, Diagram.vertProj (Φ (L₁ i t)) ∉ closedBall (Diagram.vertProj (Φ x₀)) r := by
    intro i t hmem
    rw [mem_closedBall, dist_eq_norm] at hmem
    set z : EuclideanSpace ℝ (Fin 2) := Diagram.vertProj (Φ (L₁ i t)) - Diagram.vertProj (Φ x₀)
      with hz
    have hz2 : z 0 ^ 2 + z 1 ^ 2 ≤ r ^ 2 := by
      have h1 : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
          Fin.sum_univ_two]
        simp
      rw [← h1]
      exact pow_le_pow_left₀ (norm_nonneg _) hmem 2
    have h2 : Diagram.vertProj (Φ (L₁ i t)) = Diagram.vertProj (Φ (x₀ + A (ε * z 0, ε * z 1))) := by
      rw [hflat]
      have h3 : ε • (!₂[ε * z 0, ε * z 1] : EuclideanSpace ℝ (Fin 2)) = z := by
        ext k
        fin_cases k
        · simp [← mul_assoc, hεsq]
        · simp [← mul_assoc, hεsq]
      rw [h3, hz]
      abel
    obtain ⟨τ, hτ⟩ := hP _ _ h2
    refine hline i t (ε * z 0, ε * z 1) τ ?_ ?_
    · have h4 : (ε * z 0) ^ 2 + (ε * z 1) ^ 2 = (ε * ε) * (z 0 ^ 2 + z 1 ^ 2) := by ring
      show (ε * z 0) ^ 2 + (ε * z 1) ^ 2 ≤ r ^ 2
      rw [h4, hεsq, one_mul]
      exact hz2
    · rw [← hτ]
      abel
  refine ⟨Diagram.PlaneDiagram.ofLink (L₁.mapEquiv Φ) f1 f2 f3,
    Diagram.PlaneDiagram.ofLink (L₂.mapEquiv Φ) g1 g2 g3, Diagram.vertProj (Φ x₀),
    ⟨L₁.mapEquiv Φ, (L₁.isotopic_mapEquiv_of_det_pos Φ hdet).symm,
      Diagram.PlaneDiagram.isProjectionOf_ofLink _ f1 f2 f3⟩,
    ⟨L₂.mapEquiv Φ, (L₂.isotopic_mapEquiv_of_det_pos Φ hdet).symm,
      Diagram.PlaneDiagram.isProjectionOf_ofLink _ g1 g2 g3⟩, fun i t => ?_, fun i t => ?_,
    fun t => ?_, fun i t => ?_, fun s t h => ?_⟩
  · rw [hD', hD, h₁₂]
  · rw [Diagram.PlaneDiagram.isOver_ofLink_iff, Diagram.PlaneDiagram.isOver_ofLink_iff]
    constructor
    · rintro ⟨j, t', h1, h2, h3⟩
      have hj : j ≠ j₀ := by
        rintro rfl
        apply hout i t
        have h4 : Diagram.vertProj (Φ (L₁ i t)) = Diagram.vertProj (Φ (L₂ j t')) := by
          rw [← h₁₂]
          exact h1
        rw [h4]
        exact mem_closedBall.2 (mem_ball.1 (hin t')).le
      obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
      refine ⟨j', t', ?_, fun h' => h2 ⟨congrArg _ h'.1, h'.2⟩, ?_⟩
      · rw [hM i, hM j']
        exact h1
      · rw [hM i, hM j']
        exact h3
    · rintro ⟨j', t', h1, h2, h3⟩
      refine ⟨j₀.succAbove j', t', ?_, fun h' => h2 (hsp _ _ _ _ h'), ?_⟩
      · rw [← hM i, ← hM j']
        exact h1
      · rw [← hM i, ← hM j']
        exact h3
  · rw [hD']
    exact hin t
  · rw [hD]
    exact hout i t
  · rw [hD', hD', hw, hw, hflat, hflat] at h
    have h1 : (!₂[(w s).1, (w s).2] : EuclideanSpace ℝ (Fin 2)) = !₂[(w t).1, (w t).2] :=
      smul_right_injective _ hε0 (add_left_cancel h)
    have h2 : (w s).1 = (w t).1 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h1
      simpa using this
    have h3 : (w s).2 = (w t).2 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h1
      simpa using this
    have h4 : L₂ j₀ s = L₂ j₀ t := by rw [hw, hw, Prod.ext h2 h3]
    exact (L₂.injective h4).2

end Link

end Knot
