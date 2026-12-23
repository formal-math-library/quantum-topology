/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.PeriodicQuotientCode
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.RotationDiagram
import Canon.Lemmas.Knot.PeriodicQuotientLink

/-!
# The quotient diagram of the diagram of a link invariant under a rotation

A link off the vertical axis which a rotation of prime order `p` carries to itself and whose
vertical projection is a plane diagram has as quotient a link whose vertical projection is the
image of the diagram under `z ↦ z ^ p`, again a plane diagram, covered by the first one.

## Main results

* `Diagram.planePow`: the map `z ↦ z ^ p` of the plane.
* `Diagram.exists_isProjectionOf_quotient`: the quotient link has a regular projection.
* `Diagram.mem_crossings_quotient_iff`: crossings lie over crossings.
* `Diagram.PD.IsMarking.exists_cyclicCover_of_rotation`: the code of the diagram covers the code
  of the quotient diagram.
-/

open scoped Manifold ContDiff

namespace Diagram

/-- The map `z ↦ z ^ p` of the plane. -/
noncomputable def planePow (p : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr (Complex.orthonormalBasisOneI.repr.symm x ^ p)

/-- The map `(z, h) ↦ (z ^ p, h)` projects to `z ↦ z ^ p`. -/
theorem vertProj_axisPow (p : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    vertProj (Knot.axisPow p x) = planePow p (vertProj x) := by
  rw [planePow, vertProj_eq_repr_horiz, vertProj_eq_repr_horiz, Knot.horiz_axisPow,
    LinearIsometryEquiv.symm_apply_apply]

/-- Multiplying two plane vectors by one complex number multiplies their determinant by the square
of its absolute value. -/
theorem planeDet_repr_mul (c a b : ℂ) :
    planeDet (Complex.orthonormalBasisOneI.repr (c * a))
        (Complex.orthonormalBasisOneI.repr (c * b)) =
      Complex.normSq c * planeDet (Complex.orthonormalBasisOneI.repr a)
        (Complex.orthonormalBasisOneI.repr b) := by
  simp [planeDet, Complex.normSq_apply]
  ring

variable {n k p : ℕ} {θ : ℝ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
  {D : PlaneDiagram n} {D' : PlaneDiagram k} {π : Equiv.Perm (Fin n)} {φ : Fin n → ℝ → ℝ}
  {κ : Fin n → Fin k} {ψ : Fin n → ℝ → ℝ}

/-- Over the image in the plane downstairs of a point of the link, every point of the quotient
link comes from a point of the link over the same point upstairs. -/
theorem exists_lift_of_quotient (hp : p.Prime) (hθ : Complex.exp (θ * Complex.I) ^ p = 1)
    (hθ1 : Complex.exp (θ * Complex.I) ≠ 1) (hL : ∀ i t, Knot.horiz (L i t) ≠ 0)
    (hsym : ∀ i t, Knot.rotZ θ (L i t) = L (π i) (φ i t))
    (hκ : Function.Surjective κ) (hψ : ∀ i, Function.Surjective (ψ i))
    (hq : ∀ i t, Knot.axisPow p (L i t) = L' (κ i) (ψ i t)) (i : Fin n) (s : ℝ) (c : Fin k)
    (y : ℝ) (h : vertProj (L' c y) = vertProj (L' (κ i) (ψ i s))) :
    ∃ j t, vertProj (L j t) = vertProj (L i s) ∧ SameParam (κ j) c (ψ j t) y := by
  obtain ⟨j₀, rfl⟩ := hκ c
  obtain ⟨t₀, rfl⟩ := hψ j₀ y
  rw [← hq, ← hq, vertProj_eq_repr_horiz, vertProj_eq_repr_horiz,
    EmbeddingLike.apply_eq_iff_eq, Knot.horiz_axisPow, Knot.horiz_axisPow] at h
  obtain ⟨m, -, hm⟩ := Knot.exists_iterate_rotZ_eq hp hθ hθ1 (hL j₀ t₀)
    (y := Knot.ofHoriz (Knot.horiz (L i s), L j₀ t₀ 2))
    (Knot.eq_of_horiz_eq (by rw [Knot.horiz_axisPow, Knot.horiz_axisPow, Knot.horiz_ofHoriz, h])
      (by rw [Knot.axisPow_apply_two, Knot.axisPow_apply_two, Knot.ofHoriz_apply_two]))
  have hiter : ∀ m, ∃ j t, (Knot.rotZ θ)^[m] (L j₀ t₀) = L j t := by
    intro m
    induction m with
    | zero => exact ⟨j₀, t₀, rfl⟩
    | succ m ih =>
      obtain ⟨j, t, hjt⟩ := ih
      exact ⟨π j, φ j t, by rw [Function.iterate_succ_apply', hjt, hsym]⟩
  obtain ⟨j, t, hjt⟩ := hiter m
  refine ⟨j, t, ?_, L'.injective ?_⟩
  · rw [← hjt, hm, vertProj_eq_repr_horiz, vertProj_eq_repr_horiz, Knot.horiz_ofHoriz]
  · rw [← hq, ← hq, ← hjt, Knot.axisPow_rotZ_iterate hθ]

/-- The velocity of the quotient link in the plane: the velocity upstairs times `p z ^ (p - 1)`. -/
theorem repr_mul_deriv_quotient (hq : ∀ i t, Knot.axisPow p (L i t) = L' (κ i) (ψ i t))
    (hψd : ∀ i, Differentiable ℝ (ψ i)) (i : Fin n) (t : ℝ) :
    Complex.orthonormalBasisOneI.repr
        (p * Knot.horiz (L i t) ^ (p - 1) * Knot.horiz (deriv (L i) t)) =
      deriv (ψ i) t • vertProj (deriv (L' (κ i)) (ψ i t)) := by
  have h1 := Knot.hasDerivAt_axisPow_comp p
    (((L.contDiff i).differentiable (by simp) t).hasDerivAt)
  have h2 : HasDerivAt (fun x => L' (κ i) (ψ i x))
      (deriv (ψ i) t • deriv (L' (κ i)) (ψ i t)) t :=
    (((L'.contDiff (κ i)).differentiable (by simp)) _).hasDerivAt.scomp t (hψd i t).hasDerivAt
  rw [show (fun x => Knot.axisPow p (L i x)) = fun x => L' (κ i) (ψ i x) from funext (hq i)] at h1
  rw [vertProj_eq_repr_horiz, ← map_smul, ← map_smul, ← h1.unique h2, Knot.horiz_ofHoriz]

/-- At a double point of the diagram upstairs the determinants of the velocities upstairs and
downstairs differ by a positive factor. -/
theorem planeDet_deriv_quotient (hD : D.IsProjectionOf L)
    (hq : ∀ i t, Knot.axisPow p (L i t) = L' (κ i) (ψ i t))
    (hψd : ∀ i, Differentiable ℝ (ψ i)) {i j : Fin n} {s t : ℝ} (h : D i s = D j t) :
    deriv (ψ i) s * deriv (ψ j) t *
        planeDet (vertProj (deriv (L' (κ i)) (ψ i s))) (vertProj (deriv (L' (κ j)) (ψ j t))) =
      Complex.normSq (p * Knot.horiz (L i s) ^ (p - 1)) *
        planeDet (deriv (D i) s) (deriv (D j) t) := by
  have hz : Knot.horiz (L i s) = Knot.horiz (L j t) := by
    rw [hD.1, hD.1, vertProj_eq_repr_horiz, vertProj_eq_repr_horiz,
      EmbeddingLike.apply_eq_iff_eq] at h
    exact h
  have hd : ∀ i t, deriv (D i) t = Complex.orthonormalBasisOneI.repr
      (Knot.horiz (deriv (L i) t)) := fun i t => by
    rw [funext (hD.1 i), deriv_vertProj_comp ((L.contDiff i).differentiable (by simp) t),
      vertProj_eq_repr_horiz]
  rw [← PlaneDiagram.planeDet_smul_smul, ← repr_mul_deriv_quotient hq hψd,
    ← repr_mul_deriv_quotient hq hψd, ← hz, planeDet_repr_mul, hd, hd]

/-- **The quotient diagram.**  If the projection of a link invariant under a rotation of prime
order is regular, so is the projection of the quotient link. -/
theorem exists_isProjectionOf_quotient (hp : p.Prime)
    (hθ : Complex.exp (θ * Complex.I) ^ p = 1) (hθ1 : Complex.exp (θ * Complex.I) ≠ 1)
    (hL : ∀ i t, Knot.horiz (L i t) ≠ 0) (hD : D.IsProjectionOf L)
    (hsym : ∀ i t, Knot.rotZ θ (L i t) = L (π i) (φ i t))
    (hκ : Function.Surjective κ) (hq : ∀ i t, Knot.axisPow p (L i t) = L' (κ i) (ψ i t))
    (hψd : ∀ i, Differentiable ℝ (ψ i)) (hψ : ∀ i, Function.Surjective (ψ i)) :
    ∃ D' : PlaneDiagram k, D'.IsProjectionOf L' := by
  have hL'd : ∀ c x, DifferentiableAt ℝ (L' c) x := fun c x =>
    (L'.contDiff c).differentiable (by simp) x
  have hlift := exists_lift_of_quotient hp hθ hθ1 hL hsym hκ hψ hq
  have hC : ∀ i t, (p : ℂ) * Knot.horiz (L i t) ^ (p - 1) ≠ 0 := fun i t =>
    mul_ne_zero (Nat.cast_ne_zero.2 hp.ne_zero) (pow_ne_zero _ (hL i t))
  have h1 : ∀ c x, vertProj (deriv (L' c) x) ≠ 0 := by
    intro c x h0
    obtain ⟨i, rfl⟩ := hκ c
    obtain ⟨t, rfl⟩ := hψ i x
    have h := repr_mul_deriv_quotient hq hψd i t
    rw [h0, smul_zero, ← map_zero Complex.orthonormalBasisOneI.repr,
      EmbeddingLike.apply_eq_iff_eq] at h
    refine D.deriv_ne_zero i t ?_
    rw [funext (hD.1 i), deriv_vertProj_comp ((L.contDiff i).differentiable (by simp) t),
      vertProj_eq_repr_horiz, (mul_eq_zero.1 h).resolve_left (hC i t), map_zero]
  have h2 : ∀ c c' x y, vertProj (L' c x) = vertProj (L' c' y) → ¬ SameParam c c' x y →
      LinearIndependent ℝ ![vertProj (deriv (L' c) x), vertProj (deriv (L' c') y)] := by
    intro c c' x y h hne
    obtain ⟨i, rfl⟩ := hκ c
    obtain ⟨s, rfl⟩ := hψ i x
    obtain ⟨j, t, hjt, hsp⟩ := hlift i s c' y h.symm
    have hDe : D i s = D j t := by rw [hD.1, hD.1, hjt]
    have hne' : ¬ SameParam i j s t := fun hs => hne <| by
      refine SameParam.trans (L'.injective ?_) hsp
      rw [← hq, ← hq, PlaneDiagram.link_apply_eq_of_sameParam L hs]
    have hy : deriv (L' c') y = deriv (L' (κ j)) (ψ j t) := by
      obtain ⟨rfl, e, he⟩ := hsp
      rw [sub_eq_iff_eq_add'.1 he, ← deriv_comp_add_const]
      exact congrArg (fun f => deriv f y)
        (funext fun z => (((L'.periodic (κ j)).int_mul e) z).symm)
    rw [hy]
    refine linearIndependent_of_planeDet_ne_zero fun h0 => ?_
    have h := planeDet_deriv_quotient hD hq hψd hDe
    rw [h0, mul_zero] at h
    exact mul_ne_zero (mt Complex.normSq_eq_zero.1 (hC i s))
      (D.planeDet_deriv_ne_zero hDe hne') h.symm
  have h3 : ∀ c c' c'' x y z, vertProj (L' c x) = vertProj (L' c' y) →
      vertProj (L' c' y) = vertProj (L' c'' z) →
      SameParam c c' x y ∨ SameParam c' c'' y z ∨ SameParam c c'' x z := by
    intro c c' c'' x y z h h'
    obtain ⟨i, rfl⟩ := hκ c
    obtain ⟨s, rfl⟩ := hψ i x
    obtain ⟨j, t, hjt, hsp⟩ := hlift i s c' y h.symm
    obtain ⟨l, u, hlu, hsp'⟩ := hlift i s c'' z (h.trans h').symm
    have hk : ∀ {i j s t}, SameParam i j s t → SameParam (κ i) (κ j) (ψ i s) (ψ j t) :=
      fun hs => L'.injective (by rw [← hq, ← hq, PlaneDiagram.link_apply_eq_of_sameParam L hs])
    rcases D.no_triple (i := i) (j := j) (k := l) (s := s) (t := t) (u := u)
      (by rw [hD.1, hD.1, hjt]) (by rw [hD.1, hD.1, hjt, hlu]) with hs | hs | hs
    exacts [Or.inl ((hk hs).trans hsp), Or.inr (Or.inl ((hsp.symm.trans (hk hs)).trans hsp')),
      Or.inr (Or.inr ((hk hs).trans hsp'))]
  exact ⟨PlaneDiagram.ofLink L' h1 h2 h3, PlaneDiagram.isProjectionOf_ofLink L' h1 h2 h3⟩

/-- The crossings of the diagram lie over the crossings of the quotient diagram. -/
theorem mem_crossings_quotient_iff (hp : p.Prime)
    (hθ : Complex.exp (θ * Complex.I) ^ p = 1) (hθ1 : Complex.exp (θ * Complex.I) ≠ 1)
    (hL : ∀ i t, Knot.horiz (L i t) ≠ 0) (hD : D.IsProjectionOf L)
    (hD' : D'.IsProjectionOf L') (hsym : ∀ i t, Knot.rotZ θ (L i t) = L (π i) (φ i t))
    (hκ : Function.Surjective κ) (hq : ∀ i t, Knot.axisPow p (L i t) = L' (κ i) (ψ i t))
    (hψ : ∀ i, Function.Surjective (ψ i)) (i : Fin n) (t : ℝ) :
    D' (κ i) (ψ i t) ∈ D'.crossings ↔ D i t ∈ D.crossings := by
  have hlift := exists_lift_of_quotient hp hθ hθ1 hL hsym hκ hψ hq
  have hdown : ∀ i t, planePow p (D i t) = D' (κ i) (ψ i t) := fun i t => by
    rw [hD.1, hD'.1, ← hq, vertProj_axisPow]
  have hpair : ∀ {i j : Fin n} {s t : ℝ}, D i s = D j t → ¬ SameParam i j s t →
      D' (κ i) (ψ i s) = D' (κ j) (ψ j t) ∧ ¬ SameParam (κ i) (κ j) (ψ i s) (ψ j t) := by
    intro i j s t he hne
    refine ⟨by rw [← hdown, ← hdown, he], fun hsp => hne (L.injective ?_)⟩
    have h1 := PlaneDiagram.link_apply_eq_of_sameParam L' hsp
    rw [← hq, ← hq] at h1
    refine eq_of_vertProj_eq_of_apply_two_eq (by rw [← hD.1, ← hD.1, he]) ?_
    simpa [Knot.axisPow_apply_two] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h1
  constructor
  · rintro ⟨c, c', x, y, hx, hy, hne⟩
    obtain ⟨e, z, hz, hne'⟩ : ∃ e z, D' e z = D' (κ i) (ψ i t) ∧
        ¬ SameParam e (κ i) z (ψ i t) := by
      by_cases hs : SameParam c (κ i) x (ψ i t)
      · exact ⟨c', y, hy, fun hs' => hne (hs.trans hs'.symm)⟩
      · exact ⟨c, x, hx, hs⟩
    obtain ⟨j, u, hju, hsp⟩ := hlift i t e z (by rw [← hD'.1, ← hD'.1, hz])
    refine ⟨i, j, t, u, rfl, by rw [hD.1, hD.1, hju], fun hs => hne' (hsp.symm.trans ?_)⟩
    exact L'.injective (by rw [← hq, ← hq, PlaneDiagram.link_apply_eq_of_sameParam L hs])
  · rintro ⟨j, j', s, s', hj, hj', hne⟩
    obtain ⟨he, hne'⟩ := hpair (hj.trans hj'.symm) hne
    exact ⟨_, _, _, _, by rw [← hdown, hj, hdown], by rw [← hdown, hj', hdown], hne'⟩

namespace PD

variable {P P' : PD} {o : P.Orientation} {o' : P'.Orientation} {comp : P.Dart → Fin n}
  {par : P.Dart → ℝ} {comp' : P'.Dart → Fin k} {par' : P'.Dart → ℝ}

/-- **The covering of codes of a link invariant under a rotation.**  The code of the diagram of
the link covers the code of the diagram of the quotient link, keeping the directions. -/
theorem IsMarking.exists_cyclicCover_of_rotation (hp : p.Prime)
    (hθ : Complex.exp (θ * Complex.I) ^ p = 1) (hθ1 : Complex.exp (θ * Complex.I) ≠ 1)
    (hL : ∀ i t, Knot.horiz (L i t) ≠ 0) (hD : D.IsProjectionOf L)
    (hD' : D'.IsProjectionOf L') (hsym : ∀ i t, Knot.rotZ θ (L i t) = L (π i) (φ i t))
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi)
    (hκ : Function.Surjective κ) (hκπ : ∀ i, κ (π i) = κ i)
    (hκfib : ∀ i j, κ i = κ j → ∃ m, (⇑π)^[m] i = j)
    (hq : ∀ i t, Knot.axisPow p (L i t) = L' (κ i) (ψ i t))
    (hψd : ∀ i, Differentiable ℝ (ψ i)) (hψpos : ∀ i t, 0 < deriv (ψ i) t)
    (hψ : ∀ i, Function.Surjective (ψ i))
    (hψper : ∀ i, ∃ N : ℤ, ∀ t, ψ i (t + 2 * Real.pi) = ψ i t + N * (2 * Real.pi))
    (h : P.IsMarking o D comp par) (h' : P'.IsMarking o' D' comp' par') :
    ∃ C : CyclicCover P P' p, (∀ d, o'.out (C.proj d) = o.out d) ∧
      (∀ d, planeRotation θ (D (comp ((C.deck d).1, 0)) (par ((C.deck d).1, 0))) =
        D (comp (d.1, 0)) (par (d.1, 0))) ∧
      (∀ d, SameParam (κ (comp d)) (comp' (C.proj d)) (ψ (comp d) (par d)) (par' (C.proj d))) ∧
      C.fixedLoops =
        Nat.card {i : {i : Fin n // ∀ t, D i t ∉ D.crossings} // π i.1 = i.1} := by
  have hφd : ∀ i, Differentiable ℝ (φ i) := fun i => (hφ i).differentiable (by simp)
  have hlift := exists_lift_of_quotient hp hθ hθ1 hL hsym hκ hψ hq
  have hdown : ∀ i t, planePow p (D i t) = D' (κ i) (ψ i t) := fun i t => by
    rw [hD.1, hD'.1, ← hq, vertProj_axisPow]
  have hpair : ∀ {i j : Fin n} {s t : ℝ}, D i s = D j t → ¬ SameParam i j s t →
      D' (κ i) (ψ i s) = D' (κ j) (ψ j t) ∧ ¬ SameParam (κ i) (κ j) (ψ i s) (ψ j t) := by
    intro i j s t he hne
    refine ⟨by rw [← hdown, ← hdown, he], fun hsp => hne (L.injective ?_)⟩
    have h1 := PlaneDiagram.link_apply_eq_of_sameParam L' hsp
    rw [← hq, ← hq] at h1
    refine eq_of_vertProj_eq_of_apply_two_eq (by rw [← hD.1, ← hD.1, he]) ?_
    simpa [Knot.axisPow_apply_two] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h1
  have hcross : ∀ i t, D' (κ i) (ψ i t) ∈ D'.crossings ↔ D i t ∈ D.crossings :=
    mem_crossings_quotient_iff hp hθ hθ1 hL hD hD' hsym hκ hq hψ
  refine h.exists_cyclicCover hp h' (hD.map_planeRotation hsym)
    (fun u v => by rw [planeDet_planeRotation]) (hD.isOver_planeRotation hsym hφd hpos hper)
    hφd hpos hper (planeRotation_iterate hθ) (hD.planeRotation_ne hL hθ1)
    (Knot.perm_pow_eq_one_of_rotation hθ hsym hφ hpos hper) (planePow p) (fun x => ?_)
    κ hκ hκπ hκfib ψ hdown (fun i => (hψd i).continuous)
    (fun i => strictMono_of_deriv_pos (hψpos i)) hψper hcross (fun i => ?_) ?_ ?_ ?_ ?_
  · obtain ⟨z, rfl⟩ := Complex.orthonormalBasisOneI.repr.surjective x
    rw [← Function.iterate_one (⇑(planeRotation θ)), planeRotation_iterate_repr, pow_one]
    simp only [planePow, LinearIsometryEquiv.symm_apply_apply, mul_pow, hθ, one_mul]
  · refine ⟨fun h t => mt (hcross i t).2 (h _), fun h x => ?_⟩
    obtain ⟨t, rfl⟩ := hψ i x
    exact mt (hcross i t).1 (h t)
  · rintro x ⟨c, c', y, y', hy, hy', hne⟩
    obtain ⟨i, rfl⟩ := hκ c
    obtain ⟨t, rfl⟩ := hψ i y
    refine ⟨D i t, (hcross i t).1 ?_, (hdown i t).trans hy⟩
    exact ⟨κ i, c', ψ i t, y', rfl, hy'.trans hy.symm, hne⟩
  · rintro x ⟨i, -, s, -, rfl, -, -⟩ y ⟨j, -, t, -, rfl, -, -⟩ he
    rw [hD.1, hD.1, vertProj_eq_repr_horiz, vertProj_eq_repr_horiz] at he ⊢
    simp only [planePow, LinearIsometryEquiv.symm_apply_apply,
      EmbeddingLike.apply_eq_iff_eq] at he
    obtain ⟨m, -, hm⟩ := Knot.exists_iterate_rotZ_eq hp hθ hθ1 (hL i s)
      (y := Knot.ofHoriz (Knot.horiz (L j t), L i s 2))
      (Knot.eq_of_horiz_eq
        (by rw [Knot.horiz_axisPow, Knot.horiz_axisPow, Knot.horiz_ofHoriz, he])
        (by rw [Knot.axisPow_apply_two, Knot.axisPow_apply_two, Knot.ofHoriz_apply_two]))
    refine ⟨m, ?_⟩
    rw [planeRotation_iterate_repr, ← (Knot.horiz_rotZ_iterate θ m (L i s)).1, hm,
      Knot.horiz_ofHoriz]
  · intro i t
    by_cases hc : D i t ∈ D.crossings
    · obtain ⟨j, j', u, u', hj, hj', hne⟩ := hc
      obtain ⟨e, z, hz, hne'⟩ : ∃ e z, D e z = D i t ∧ ¬ SameParam i e t z := by
        by_cases hs : SameParam i j t u
        · exact ⟨j', u', hj', fun hs' => hne (hs.symm.trans hs')⟩
        · exact ⟨j, u, hj, hs⟩
      obtain ⟨he, hne''⟩ := hpair hz.symm hne'
      rw [hD.2 _ _ _ _ hz.symm hne', hD'.2 _ _ _ _ he hne'', ← hq, ← hq,
        Knot.axisPow_apply_two, Knot.axisPow_apply_two]
    · refine iff_of_false (fun ho => hc ((hcross i t).1 ?_)) fun ho => hc ?_
      · obtain ⟨c, x, hx, hne⟩ := D'.isOver_crossing ho
        exact ⟨κ i, c, ψ i t, x, rfl, hx.symm, hne⟩
      · obtain ⟨c, x, hx, hne⟩ := D.isOver_crossing ho
        exact ⟨i, c, t, x, rfl, hx.symm, hne⟩
  · intro i j s t he
    have hk := planeDet_deriv_quotient hD hq hψd he
    rw [funext (hD'.1 (κ i)), funext (hD'.1 (κ j)),
      deriv_vertProj_comp ((L'.contDiff _).differentiable (by simp) _),
      deriv_vertProj_comp ((L'.contDiff _).differentiable (by simp) _)]
    rw [← mul_pos_iff_of_pos_left (mul_pos (hψpos i s) (hψpos j t)), hk,
      mul_pos_iff_of_pos_left (Complex.normSq_pos.2
        (mul_ne_zero (Nat.cast_ne_zero.2 hp.ne_zero) (pow_ne_zero _ (hL i s))))]

end PD

end Diagram
