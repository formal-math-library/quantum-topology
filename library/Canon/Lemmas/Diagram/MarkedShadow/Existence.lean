/-
Every core system with regular shadows has a marked shadow.
-/
import Canon.Lemmas.Diagram.MarkedShadow.Regular
import Canon.Lemmas.Diagram.MarkedShadow.Marks

/-!
# Existence of marked shadows

Let `p : M → F` be a fibred map with a smooth section from an oriented three-manifold to a
surface, and let `c` be a core system of period `2π` in `M` whose shadows on `F` are regular.
This file shows that the shadows are the curves of a marked diagram which is a marked shadow of
`c` (`Diagram.MarkedDiagram.IsMarkedShadow`).

The sign of a vertex is read off the curves: in a fibre chart, the sign of the determinant of
the velocities of the two shadows times the difference of the heights of the two branches.  It
does not depend on the fibre chart, on the order of the two branches, or on the parameters by
which they are named.  Marks with these signs (`Diagram.MarkedDiagram.exists_isAhead_iff`) make
the diagram a marked shadow.

## Main results

* `Skein.Fibred.IsFibreChart.planeDet_mul_chartHeight_sub_pos_of_vertex`: the sign of a vertex
  is well defined.
* `Diagram.MarkedDiagram.isMarkedShadow_of_isAhead_iff`: a marked diagram over the shadows whose
  vertices have the signs read off the curves is a marked shadow.
* `Skein.Fibred.IsRegularOver.exists_isMarkedShadow`: existence of a marked shadow.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ ψ' : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ} {c : Fin n → ℝ → M}

/-- **The sign of a crossing does not depend on the fibre chart.**  For two smooth curves through
different interior points of a fibre, if the determinant of the velocities of their shadows times
the difference of their heights is positive in one fibre chart, it is positive in every fibre
chart. -/
theorem IsFibreChart.planeDet_mul_chartHeight_sub_pos_of_chart (h : IsFibreChart o p e ψ)
    (h' : IsFibreChart o p e' ψ') {σ₁ σ₂ : ℝ → M} {s₁ s₂ : ℝ}
    (hσ₁ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ σ₁ s₁) (hσ₂ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ σ₂ s₂)
    (hi₁ : I.IsInteriorPoint (σ₁ s₁)) (hi₂ : I.IsInteriorPoint (σ₂ s₂))
    (hpp : p (σ₁ s₁) = p (σ₂ s₂)) (hne : σ₁ s₁ ≠ σ₂ s₂) (hs : p (σ₁ s₁) ∈ e.source)
    (hs' : p (σ₁ s₁) ∈ e'.source)
    (hpos : 0 < planeDet (deriv (fun t => e (p (σ₁ t))) s₁) (deriv (fun t => e (p (σ₂ t))) s₂) *
      (chartHeight ψ (σ₁ s₁) - chartHeight ψ (σ₂ s₂))) :
    0 < planeDet (deriv (fun t => e' (p (σ₁ t))) s₁) (deriv (fun t => e' (p (σ₂ t))) s₂) *
      (chartHeight ψ' (σ₁ s₁) - chartHeight ψ' (σ₂ s₂)) := by
  obtain ⟨L, hL⟩ := h.exists_linearEquiv_deriv h' hs hs'
  rw [hL σ₁ s₁ hσ₁ hi₁ rfl, hL σ₂ s₂ hσ₂ hi₂ hpp.symm]
  have hmap := planeDet_map (LinearMap.toContinuousLinearMap
    (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
    (deriv (fun t => e (p (σ₁ t))) s₁) (deriv (fun t => e (p (σ₂ t))) s₂)
  have hheight := h.planeDet_mul_chartHeight_sub_pos h' hs hs' hL hi₁ hi₂ rfl hpp.symm hne
  simp only [LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe] at hmap
  rw [hmap]
  set d := planeDet (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)) with hd
  set X := planeDet (deriv (fun t => e (p (σ₁ t))) s₁) (deriv (fun t => e (p (σ₂ t))) s₂)
    with hX
  set a := chartHeight ψ (σ₁ s₁) - chartHeight ψ (σ₂ s₂) with ha
  set a' := chartHeight ψ' (σ₁ s₁) - chartHeight ψ' (σ₂ s₂) with ha'
  have h1 : 0 < (X * a) * (d * (a * a')) := mul_pos hpos hheight
  have h2 : (X * a) * (d * (a * a')) = (d * X * a') * (a * a) := by ring
  have ha0 : a ≠ 0 := by
    rintro h0
    rw [h0, mul_zero] at hpos
    exact lt_irrefl _ hpos
  rw [h2] at h1
  exact (mul_pos_iff_of_pos_right (mul_self_pos.2 ha0)).1 h1

/-- **The sign of a vertex is well defined.**  Let `c` be a core system of period `2π` whose
shadows have no triple points.  If at a vertex, for two branches through it and a fibre chart,
the determinant of the velocities of the two shadows times the difference of the heights of the
two branches is positive, then so it is for any two branches through the vertex, named by any
parameters and in any order, and any fibre chart. -/
theorem IsFibreChart.planeDet_mul_chartHeight_sub_pos_of_vertex (h : IsFibreChart o p e ψ)
    (h' : IsFibreChart o p e' ψ') (hc : IsCoreSystem I fun i s => c i (2 * Real.pi * s))
    (hno : ∀ i j k s t u, p (c i s) = p (c j t) → p (c j t) = p (c k u) →
      SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u)
    {i j i' j' : Fin n} {s t s' t' : ℝ} (hst : p (c i s) = p (c j t))
    (hne : ¬ SameParam i j s t) (hst' : p (c i' s') = p (c j' t'))
    (hne' : ¬ SameParam i' j' s' t') (hx : p (c i s) = p (c i' s')) (hs : p (c i s) ∈ e.source)
    (hs' : p (c i s) ∈ e'.source)
    (hpos : 0 < planeDet (deriv (fun u => e' (p (c i' u))) s')
        (deriv (fun u => e' (p (c j' u))) t') *
      (chartHeight ψ' (c i' s') - chartHeight ψ' (c j' t'))) :
    0 < planeDet (deriv (fun u => e (p (c i u))) s) (deriv (fun u => e (p (c j u))) t) *
      (chartHeight ψ (c i s) - chartHeight ψ (c j t)) := by
  -- change of fibre chart
  have h1 := h'.planeDet_mul_chartHeight_sub_pos_of_chart h
    (hc.contMDiff_of_two_pi i').contMDiffAt (hc.contMDiff_of_two_pi j').contMDiffAt
    (hc.isInteriorPoint_of_two_pi i' s') (hc.isInteriorPoint_of_two_pi j' t') hst'
    (fun heq => hne' (hc.sameParam_of_eq heq)) (hx ▸ hs') (hx ▸ hs) hpos
  -- change of the names of the branches
  have hf : ∀ k, Periodic (fun u => e (p (c k u))) (2 * Real.pi) := fun k u => by
    show e (p (c k (u + 2 * Real.pi))) = e (p (c k u))
    rw [hc.periodic_of_two_pi k u]
  rcases hno i j i' s t s' hst (hst.symm.trans hx) with h2 | h2 | h2
  · exact absurd h2 hne
  · -- the first branch of the second pair is the second branch of the first
    have h3 : SameParam i j' s t' := by
      rcases hno i j j' s t t' hst (hst.symm.trans (hx.trans hst')) with h4 | h4 | h4
      · exact absurd h4 hne
      · exact absurd (h2.symm.trans h4) hne'
      · exact h4
    rw [deriv_eq_of_sameParam hf h2.symm, deriv_eq_of_sameParam hf h3.symm,
      hc.eq_of_sameParam h2.symm, hc.eq_of_sameParam h3.symm, planeDet_swap] at h1
    linarith
  · have h3 : SameParam j j' t t' := by
      rcases hno i j j' s t t' hst (hst.symm.trans (hx.trans hst')) with h4 | h4 | h4
      · exact absurd h4 hne
      · exact h4
      · exact absurd (h2.symm.trans h4) hne'
    rw [deriv_eq_of_sameParam hf h2.symm, deriv_eq_of_sameParam hf h3.symm,
      hc.eq_of_sameParam h2.symm, hc.eq_of_sameParam h3.symm] at h1
    exact h1

end Skein.Fibred

namespace Diagram.MarkedDiagram

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}
  {D : MarkedDiagram J F n} {o : Manifold.Orientation I M} {p : M → F} {sec : F → M}
  {c : Fin n → ℝ → M}

/-- **A diagram with the right signs is a marked shadow.**  A marked diagram whose curves are the
shadows of the curves `c` and whose marked corner at every vertex is bounded by two half-branches
ahead or two half-branches behind exactly if, in every fibre chart, the determinant of the
velocities of the two shadows times the difference of the heights of the two branches is
positive, is a marked shadow of `c`. -/
theorem isMarkedShadow_of_isAhead_iff (hps : IsSectioned I J p sec)
    (hcurve : ∀ i s, p (c i s) = D i s)
    (hsign : ∀ e ψ, IsFibreChart o p e ψ → ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      D i s ∈ e.source → ((D.IsAhead i s ↔ D.IsAhead j t) ↔
        0 < planeDet (deriv (fun u => e (D i u)) s) (deriv (fun u => e (D j u)) t) *
          (chartHeight ψ (c i s) - chartHeight ψ (c j t)))) :
    IsMarkedShadow o p c D := by
  classical
  refine ⟨hcurve, fun e ψ hψ i j s t hst hne hsrc hlt => ?_⟩
  have hd := hψ.isDiscChart hps
  have hX := planeDet_ne_zero_of_linearIndependent
    (D.linearIndependent_deriv_chart hd.1 hd.2.1 hst hne hsrc)
  have h1 := hsign e ψ hψ i j s t hst hne hsrc
  rw [overIn_iff_aheadSign, aheadSign_mul_aheadSign]
  by_cases hA : (D.IsAhead i s ↔ D.IsAhead j t)
  · simp only [hA, if_true, one_mul]
    exact (pos_iff_pos_of_mul_pos (h1.1 hA)).2 (sub_pos.2 hlt)
  · simp only [hA, if_false]
    have h2 : ¬ 0 < planeDet (deriv (fun u => e (D i u)) s) (deriv (fun u => e (D j u)) t) *
        (chartHeight ψ (c i s) - chartHeight ψ (c j t)) := fun h => hA (h1.2 h)
    have h3 : planeDet (deriv (fun u => e (D i u)) s) (deriv (fun u => e (D j u)) t) < 0 := by
      by_contra h4
      exact h2 (mul_pos (lt_of_le_of_ne (not_lt.1 h4) (Ne.symm hX)) (sub_pos.2 hlt))
    linarith

end Diagram.MarkedDiagram

namespace Skein.Fibred.IsRegularOver

open Diagram Diagram.MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}
  {o : Manifold.Orientation I M} {p : M → F} {sec : F → M} {c : Fin n → ℝ → M}

/-- **Regular shadows are the curves of a marked diagram.**  The shadows of a core system of
period `2π` with regular shadows are the curves of a marked diagram, here without marks. -/
theorem exists_markedDiagram [IsManifold J ∞ F] [T2Space F] (hE' : Module.finrank ℝ E' = 2)
    (hp : IsFibred o p)
    (hps : IsSectioned I J p sec) (hc : IsCoreSystem I fun i s => c i (2 * Real.pi * s))
    (hreg : IsRegularOver o p (fun i s => c i (2 * Real.pi * s)) univ) :
    ∃ D : MarkedDiagram J F n, ∀ i s, D i s = p (c i s) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) J ∞ fun s => p (c i s) := fun i =>
    hps.contMDiff_proj.comp (hc.contMDiff_of_two_pi i)
  have hderiv : ∀ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (i : Fin n) (s : ℝ),
      deriv (fun s => e (p (c i (2 * Real.pi * s)))) (s / (2 * Real.pi)) =
        (2 * Real.pi) • deriv (fun u => e (p (c i u))) s := fun e i s => by
    have h1 := deriv_comp_mul_left (2 * Real.pi) (fun u => e (p (c i u))) (s / (2 * Real.pi))
    rwa [mul_div_cancel₀ s hpi] at h1
  refine ⟨{ toFun := fun i s => p (c i s)
            finrank_eq_two' := hE'
            contMDiff' := hsm
            periodic' := fun i s => congrArg p (hc.periodic_of_two_pi i s)
            interior' := fun i t => hps.isInteriorPoint_proj (hc.isInteriorPoint_of_two_pi i t)
            mfderiv_ne_zero' := fun i t h0 => ?_
            transversal' := fun i j s t hst hne => ?_
            no_triple' := fun i j k s t u h1 h2 => ?_
            IsAhead := fun _ _ => False
            isAhead_periodic' := fun _ _ => Iff.rfl
            isAhead_crossing' := fun _ _ h => h.elim }, fun _ _ => rfl⟩
  · obtain ⟨e, ψ, hψ, hsrc⟩ := hp (c i t) (hc.isInteriorPoint_of_two_pi i t)
    have hd := hψ.isDiscChart hps
    have h1 := hreg.1 e ψ hψ i (t / (2 * Real.pi)) (mem_univ _)
      (by simpa only [mul_div_cancel₀ t hpi] using hsrc)
    rw [hderiv] at h1
    have h2 : deriv (fun u => e (p (c i u))) t = 0 := by
      rw [deriv_chart_comp_eq hd.1 ((hsm i).mdifferentiableAt (by simp)) hsrc, h0]
      exact map_zero _
    exact h1 (by rw [h2, smul_zero])
  · obtain ⟨e, ψ, hψ, hsrc⟩ := hp (c i s) (hc.isInteriorPoint_of_two_pi i s)
    have hd := hψ.isDiscChart hps
    have h1 := hreg.2.1 e ψ hψ i j (s / (2 * Real.pi)) (t / (2 * Real.pi)) (mem_univ _)
      (by simpa only [mul_div_cancel₀ s hpi] using hsrc)
      (by simpa only [mul_div_cancel₀ _ hpi] using hst)
      (fun h' => hne (by
        have h2 := sameParam_two_pi_mul_iff.2 h'
        simpa only [mul_div_cancel₀ _ hpi] using h2))
    rw [hderiv, hderiv, deriv_chart_comp_eq hd.1 ((hsm i).mdifferentiableAt (by simp)) hsrc,
      deriv_chart_comp_eq hd.1 ((hsm j).mdifferentiableAt (by simp)) (hst ▸ hsrc)] at h1
    have key : ∀ (y y' : F) (v w : E'), y = y' →
        LinearIndependent ℝ
          ![(2 * Real.pi) • (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e y :
              E' →L[ℝ] EuclideanSpace ℝ (Fin 2)) v,
            (2 * Real.pi) • (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e y' :
              E' →L[ℝ] EuclideanSpace ℝ (Fin 2)) w] →
        LinearIndependent ℝ ![v, w] := by
      rintro y _ v w rfl hli
      refine LinearIndependent.of_comp ((2 * Real.pi) •
        (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e y :
          E' →L[ℝ] EuclideanSpace ℝ (Fin 2)).toLinearMap) ?_
      convert hli using 1
      ext k : 1
      fin_cases k <;> rfl
    exact key _ _ _ _ hst h1
  · have h3 := hreg.2.2 i j k (s / (2 * Real.pi)) (t / (2 * Real.pi)) (u / (2 * Real.pi))
      (mem_univ _) (by simpa only [mul_div_cancel₀ _ hpi] using h1)
      (by simpa only [mul_div_cancel₀ _ hpi] using h2)
    have hconv : ∀ (i j : Fin n) (s t : ℝ),
        (i = j ∧ ∃ m : ℤ, t / (2 * Real.pi) = s / (2 * Real.pi) + m) → SameParam i j s t :=
      fun i j s t h' => by
        have h4 := sameParam_two_pi_mul_iff.2 h'
        simpa only [mul_div_cancel₀ _ hpi] using h4
    rcases h3 with h3 | h3 | h3
    · exact Or.inl (hconv _ _ _ _ h3)
    · exact Or.inr (Or.inl (hconv _ _ _ _ h3))
    · exact Or.inr (Or.inr (hconv _ _ _ _ h3))

/-- **Existence of a marked shadow.**  A core system of period `2π` whose shadows are regular has
a marked shadow: the shadows are the curves of a marked diagram whose marks make the higher
branch pass over the other at every vertex, in every fibre chart. -/
theorem exists_isMarkedShadow [IsManifold J ∞ F] [T2Space F] (hE' : Module.finrank ℝ E' = 2)
    (hp : IsFibred o p)
    (hps : IsSectioned I J p sec) (hc : IsCoreSystem I fun i s => c i (2 * Real.pi * s))
    (hreg : IsRegularOver o p (fun i s => c i (2 * Real.pi * s)) univ) :
    ∃ D : MarkedDiagram J F n, IsMarkedShadow o p c D := by
  obtain ⟨D₀, hD₀⟩ := hreg.exists_markedDiagram hE' hp hps hc
  set P : F → Prop := fun x => ∃ (i j : Fin n) (s t : ℝ)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (ψ : EuclideanSpace ℝ (Fin 3) → M),
    IsFibreChart o p e ψ ∧ p (c i s) = x ∧ p (c j t) = x ∧ ¬ SameParam i j s t ∧ x ∈ e.source ∧
      0 < planeDet (deriv (fun u => e (p (c i u))) s) (deriv (fun u => e (p (c j u))) t) *
        (chartHeight ψ (c i s) - chartHeight ψ (c j t)) with hP
  obtain ⟨D, hD, hsign⟩ := D₀.exists_isAhead_iff P
  have hcurve : ∀ i s, p (c i s) = D i s := fun i s => by rw [hD, hD₀]
  have hno : ∀ i j k s t u, p (c i s) = p (c j t) → p (c j t) = p (c k u) →
      SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u := fun i j k s t u h1 h2 =>
    D₀.no_triple (by rw [hD₀, hD₀]; exact h1) (by rw [hD₀, hD₀]; exact h2)
  refine ⟨D, isMarkedShadow_of_isAhead_iff hps hcurve fun e ψ hψ i j s t hst hne hsrc => ?_⟩
  have hst₀ : D₀ i s = D₀ j t := by rw [← hD, ← hD, hst]
  have hpst : p (c i s) = p (c j t) := by rw [hcurve, hcurve, hst]
  rw [hsign i j s t hst₀ hne]
  have e1 : ∀ k, (fun u => e (D k u)) = fun u => e (p (c k u)) := fun k =>
    funext fun u => by rw [hcurve]
  rw [e1, e1, hD₀]
  constructor
  · rintro ⟨i', j', s', t', e', ψ', hψ', hi', hj', hne', hx', hX'⟩
    exact hψ.planeDet_mul_chartHeight_sub_pos_of_vertex hψ' hc hno hpst hne (hi'.trans hj'.symm)
      hne' hi'.symm (by rw [hcurve]; exact hsrc) hx' hX'
  · intro hX
    exact ⟨i, j, s, t, e, ψ, hψ, rfl, hpst.symm, hne, by rw [hcurve]; exact hsrc, hX⟩

end Skein.Fibred.IsRegularOver
