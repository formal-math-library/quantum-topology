/-
One-loop curve diagrams in the plane with marked points.
-/
import Canon.Skein.Diagram.Curve
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Homotopy.Lifting

/-!
# One-loop curve diagrams in the plane

The plane `ℂ` with a finite set `P` of marked points is a marked surface. This file gives a way
to build curve diagrams with a single loop on it and to compare them.

* `CurveDiagram.PlaneLoop P` collects what a closed curve in the plane must satisfy to be a
  diagram: a smooth map of period `1` with nowhere vanishing velocity that avoids `P` and has
  finitely many self-intersections, each a transverse double point.
  `CurveDiagram.PlaneLoop.toCurveDiagram` is the diagram, and
  `CurveDiagram.PlaneLoop.cross_toCurveDiagram` computes its set of crossings.
* `CurveDiagram.PlaneLoop.homotopic` : a continuous family of closed curves avoiding `P` between
  two such curves is a homotopy of the diagrams.
* `CurveDiagram.isTrivialComponent_of_segment` : a loop that can be contracted along straight
  segments to a point without meeting `P` is a trivial component.
* `CurveDiagram.false_of_family_around_point` : a continuous family of closed curves avoiding a
  point `p` cannot lead from a curve that winds once round `p` to a curve in an open half-plane
  bounded by a line through `p`. It gives `CurveDiagram.not_isTrivialComponent_of_path_eq` and
  `CurveDiagram.not_homotopic_of_path_eq`.
-/

open Set Topology
open scoped Manifold ContDiff

namespace CurveDiagram

/-- The plane has real dimension two. -/
instance fact_finrank_real_complex_eq_two : Fact (Module.finrank ℝ ℂ = 2) :=
  ⟨Complex.finrank_real_complex⟩

/-- Two points with the same parameter of the parameter space of a diagram with one loop and no
arc are equal. -/
theorem eq_of_snd_eq_of_loop (a b : (Fin 0 ⊕ Fin 1) × ℝ) (h : a.2 = b.2) : a = b := by
  obtain ⟨i | i, s⟩ := a
  · exact i.elim0
  obtain ⟨j | j, t⟩ := b
  · exact j.elim0
  obtain rfl := Subsingleton.elim i j
  change s = t at h
  rw [h]

/-- The interior parameters of a diagram with one loop and no arc lie in `[0, 1)`. -/
theorem mem_Ico_of_mem_openDom_of_loop (a : (Fin 0 ⊕ Fin 1) × ℝ) (h : a.2 ∈ openDom a.1) :
    a.2 ∈ Ico (0 : ℝ) 1 := by
  obtain ⟨i | i, s⟩ := a
  · exact i.elim0
  · exact h

/-- A smooth closed curve in the plane which is fit to be the one component of a curve diagram
on the plane with marked points `P`: a smooth map of period `1` with nowhere vanishing velocity,
which avoids `P`, passes at most twice through each point in one period, transversally when
twice, and has finitely many such double points. -/
structure PlaneLoop (P : Finset ℂ) where
  /-- The curve. -/
  curve : ℝ → ℂ
  /-- The velocity of the curve. -/
  velocity : ℝ → ℂ
  contDiff : ContDiff ℝ ∞ curve
  hasDerivAt : ∀ t, HasDerivAt curve (velocity t) t
  velocity_ne_zero : ∀ t, velocity t ≠ 0
  periodic : Function.Periodic curve 1
  notMem : ∀ t, curve t ∉ P
  simple : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, ∀ u ∈ Ico (0 : ℝ) 1,
    curve s = curve t → curve s = curve u → s = t ∨ s = u ∨ t = u
  transverse : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, s ≠ t → curve s = curve t →
    LinearIndependent ℝ ![velocity s, velocity t]
  finite : {x | ∃ s ∈ Ico (0 : ℝ) 1, ∃ t ∈ Ico (0 : ℝ) 1,
    s ≠ t ∧ curve s = x ∧ curve t = x}.Finite

namespace PlaneLoop

variable {P : Finset ℂ} (L : PlaneLoop P)

/-- The derivative of the curve, as a map of manifolds, sends the unit vector to the velocity. -/
theorem mfderiv_curve (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) L.curve t (1 : ℝ) = L.velocity t := by
  rw [mfderiv_eq_fderiv, (L.hasDerivAt t).hasFDerivAt.fderiv]
  change (1 : ℝ) • L.velocity t = L.velocity t
  exact one_smul ℝ _

/-- The curve diagram with one loop, and no arc, carried by the closed curve `L`. -/
noncomputable def toCurveDiagram : CurveDiagram 𝓘(ℝ, ℂ) ℂ P where
  nA := 0
  nL := 1
  path _ := L.curve
  contMDiffOn _ := L.contDiff.contMDiff.contMDiffOn
  mfderivWithin_ne_zero c s _ := by
    rcases c with i | j
    · exact i.elim0
    change mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) L.curve univ s ≠ 0
    rw [mfderivWithin_univ]
    intro h
    have := congrArg (fun A ↦ A (1 : ℝ)) h
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) L.curve s (1 : ℝ) = 0 at this
    rw [mfderiv_curve] at this
    exact L.velocity_ne_zero s this
  periodic _ := L.periodic
  end_mem i := i.elim0
  notMem _ s _ := by
    simp [ModelWithCorners.Boundaryless.boundary_eq_empty, L.notMem s]
  simple a b d ha hb hd hab had := by
    rcases L.simple a.2 (mem_Ico_of_mem_openDom_of_loop a ha) b.2
      (mem_Ico_of_mem_openDom_of_loop b hb) d.2 (mem_Ico_of_mem_openDom_of_loop d hd) hab had
      with h | h | h
    · exact Or.inl (eq_of_snd_eq_of_loop a b h)
    · exact Or.inr (Or.inl (eq_of_snd_eq_of_loop a d h))
    · exact Or.inr (Or.inr (eq_of_snd_eq_of_loop b d h))
  transverse a b ha hb hne hab := by
    rw [mfderiv_curve, mfderiv_curve]
    exact L.transverse a.2 (mem_Ico_of_mem_openDom_of_loop a ha) b.2
      (mem_Ico_of_mem_openDom_of_loop b hb) (fun h ↦ hne (eq_of_snd_eq_of_loop a b h)) hab
  doublePoints_finite := L.finite.subset fun x ⟨a, b, hne, ha, hb, hxa, hxb⟩ ↦
    ⟨a.2, mem_Ico_of_mem_openDom_of_loop a ha, b.2, mem_Ico_of_mem_openDom_of_loop b hb,
      fun h ↦ hne (eq_of_snd_eq_of_loop a b h), hxa, hxb⟩

/-- The diagram of a closed curve has no arc. -/
theorem nA_toCurveDiagram : L.toCurveDiagram.nA = 0 := rfl

/-- The diagram of a closed curve has one loop. -/
theorem nL_toCurveDiagram : L.toCurveDiagram.nL = 1 := rfl

/-- The loop of the diagram of a closed curve is the curve. -/
theorem path_toCurveDiagram (c : Fin L.toCurveDiagram.nA ⊕ Fin L.toCurveDiagram.nL) :
    L.toCurveDiagram.path c = L.curve := rfl

/-- The crossings of the diagram of a closed curve are the points through which the curve passes
at two parameters of one period. -/
theorem cross_toCurveDiagram :
    L.toCurveDiagram.cross = {x | ∃ s ∈ Ico (0 : ℝ) 1, ∃ t ∈ Ico (0 : ℝ) 1,
      s ≠ t ∧ L.curve s = x ∧ L.curve t = x} := by
  ext x
  constructor
  · rintro ⟨a, b, hne, ha, hb, hxa, hxb⟩
    exact ⟨a.2, mem_Ico_of_mem_openDom_of_loop a ha, b.2, mem_Ico_of_mem_openDom_of_loop b hb,
      fun h ↦ hne (eq_of_snd_eq_of_loop a b h), hxa, hxb⟩
  · rintro ⟨s, hs, t, ht, hne, hxs, hxt⟩
    exact ⟨(.inr (0 : Fin 1), s), (.inr (0 : Fin 1), t),
      fun h ↦ hne (congrArg Prod.snd h), hs, ht, hxs, hxt⟩

/-- An injective closed curve gives a diagram without crossings. -/
theorem cross_toCurveDiagram_eq_empty
    (h : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, L.curve s = L.curve t → s = t) :
    L.toCurveDiagram.cross = ∅ := by
  rw [cross_toCurveDiagram]
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro x ⟨s, hs, t, ht, hne, hxs, hxt⟩
  exact hne (h s hs t ht (hxs.trans hxt.symm))

/-- A continuous family of closed curves which avoid the marked points, from the curve `L` to the
curve `L'`, is a homotopy from the diagram of `L` to the diagram of `L'`. -/
theorem homotopic (L L' : PlaneLoop P) (F : ℝ × ℝ → ℂ) (hF : Continuous F)
    (h0 : ∀ s, F (0, s) = L.curve s) (h1 : ∀ s, F (1, s) = L'.curve s)
    (hper : ∀ t, Function.Periodic (fun s ↦ F (t, s)) 1)
    (hP : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, F (t, s) ∉ P) :
    L.toCurveDiagram.Homotopic L'.toCurveDiagram :=
  ⟨{ F := fun _ ↦ F
     continuousOn := fun _ ↦ hF.continuousOn
     zero := fun _ s _ ↦ h0 s
     one := ⟨Equiv.refl _, Equiv.refl _, fun c ↦ ⟨Homeomorph.refl ℝ, by
       rcases c with i | j
       · exact i.elim0
       · exact ⟨image_id _, fun _ ↦ Or.inl fun _ ↦ rfl, fun s _ ↦ h1 s⟩⟩⟩
     periodic := fun _ t ↦ hper t
     end_mem := fun i ↦ i.elim0
     notMem := fun _ t ht s _ ↦ hP t ht s }⟩

end PlaneLoop

/-- A loop of a diagram in the plane which can be contracted to a point `x₀` along straight
segments without meeting a marked point is a trivial component. -/
theorem isTrivialComponent_of_segment {P : Finset ℂ} (D : CurveDiagram 𝓘(ℝ, ℂ) ℂ P)
    (j : Fin D.nL) (x₀ : ℂ)
    (h : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) * D.path (.inr j) s + (t : ℂ) * x₀ ∉ P) :
    D.IsTrivialComponent (.inr j) := by
  have hc : Continuous (D.path (.inr j)) :=
    continuousOn_univ.1 (D.contMDiffOn (.inr j)).continuousOn
  refine ⟨fun q ↦ ((1 - q.1 : ℝ) : ℂ) * D.path (.inr j) q.2 + (q.1 : ℂ) * x₀, x₀,
    Continuous.continuousOn (by fun_prop), fun s _ ↦ ⟨by simp, by simp⟩,
    ⟨fun t ht s _ ↦ h s t ⟨ht.1, ht.2.le⟩, fun _ ↦ ?_⟩, ?_⟩
  · simpa using h 0 1 ⟨zero_le_one, le_rfl⟩
  · intro t s
    simp only [D.periodic j s]

/-- A continuous family `F t`, `t ∈ [0, 1]`, of closed curves in the plane which avoid the point
`p` cannot lead from a curve `s ↦ p + exp (2πis) g(s)` with `g` of positive real part, which
winds once round `p`, to a curve in the open half-plane of the `z` with `(z - p) / w` of
positive real part. -/
theorem false_of_family_around_point {p w : ℂ} {F : ℝ × ℝ → ℂ} {g : ℝ → ℂ}
    (hF : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ univ))
    (hper : ∀ t ∈ Icc (0 : ℝ) 1, F (t, 1) = F (t, 0))
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, F (t, s) ≠ p)
    (hg : Continuous g) (hre : ∀ s, 0 < (g s).re)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1,
      F (0, s) = p + Complex.exp (2 * Real.pi * Complex.I * s) * g s)
    (hw : ∀ s ∈ Icc (0 : ℝ) 1, 0 < ((F (1, s) - p) / w).re) : False := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    simpa using hw 0 ⟨le_rfl, zero_le_one⟩
  have hg0 : ∀ s, g s ≠ 0 := fun s h ↦ by simpa [h] using hre s
  let H : C(unitInterval × unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun q ↦ ⟨F (q.1, q.2) - p, sub_ne_zero.2 (hp q.1 q.1.2 q.2 q.2.2)⟩,
      ((hF.comp_continuous (by fun_prop) fun q ↦ ⟨q.1.2, trivial⟩).sub
        continuous_const).subtype_mk _⟩
  let f : C(unitInterval, ℂ) :=
    ⟨fun s ↦ 2 * Real.pi * Complex.I * (s : ℝ) + Complex.log (g s),
      (by fun_prop : Continuous fun s : unitInterval ↦ 2 * Real.pi * Complex.I * ((s : ℝ) : ℂ)).add
        ((hg.comp continuous_subtype_val).clog fun s ↦ Or.inl (hre s))⟩
  have H_0 : ∀ s, H (0, s) = ⟨_, (f s).exp_ne_zero⟩ := fun s ↦ Subtype.ext (by
    change F (0, (s : ℝ)) - p = Complex.exp (2 * Real.pi * Complex.I * (s : ℝ) + Complex.log (g s))
    rw [h0 s s.2, Complex.exp_add, Complex.exp_log (hg0 s), add_sub_cancel_left])
  set cov := Complex.isCoveringMap_exp
  set G := cov.liftHomotopy H f H_0
  have hG : ∀ q, Complex.exp (G q) = F (q.1, q.2) - p := fun q ↦
    congrArg Subtype.val (congr_fun (cov.liftHomotopy_lifts H f H_0) q)
  have hg1 : g 1 = g 0 := by
    have e1 := h0 1 ⟨zero_le_one, le_rfl⟩
    have e0 := h0 0 ⟨le_rfl, zero_le_one⟩
    rw [hper 0 ⟨le_rfl, zero_le_one⟩, e0] at e1
    simpa [Complex.exp_two_pi_mul_I] using e1.symm
  have h1 : (fun t ↦ G (t, 1)) = fun t ↦ G (t, 0) + 2 * Real.pi * Complex.I := by
    refine cov.eq_of_comp_eq (by fun_prop) (by fun_prop) (funext fun t ↦ Subtype.ext ?_) 0 ?_
    · simp only [Function.comp_apply, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hG]
      simpa using congrArg (· - p) (hper t t.2)
    · simp only [cov.liftHomotopy_zero, G, f, ContinuousMap.coe_mk, Set.Icc.coe_one,
        Set.Icc.coe_zero, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, zero_add,
        hg1, add_comm]
  let ℓ : unitInterval → ℂ := fun s ↦
    Complex.log ((F (1, (s : ℝ)) - p) / w) + Complex.log w + (G (1, 0) - (Complex.log
      ((F (1, 0) - p) / w) + Complex.log w))
  have hℓc : Continuous ℓ := by
    have hc : Continuous fun s : unitInterval ↦ (F (1, (s : ℝ)) - p) / w :=
      ((hF.comp_continuous (by fun_prop) fun s ↦ ⟨⟨zero_le_one, le_rfl⟩, trivial⟩).sub
        continuous_const).div_const _
    exact ((hc.clog fun s ↦ Or.inl (hw s s.2)).add continuous_const).add continuous_const
  have hexp : ∀ s : unitInterval, Complex.exp
      (Complex.log ((F (1, (s : ℝ)) - p) / w) + Complex.log w) = F (1, (s : ℝ)) - p := fun s ↦ by
    have hne : (F (1, (s : ℝ)) - p) / w ≠ 0 := fun h ↦ by simpa [h] using hw s s.2
    rw [Complex.exp_add, Complex.exp_log hne, Complex.exp_log hw0, div_mul_cancel₀ _ hw0]
  have h2 : (fun s ↦ G (1, s)) = ℓ := by
    refine cov.eq_of_comp_eq (by fun_prop) hℓc (funext fun s ↦ Subtype.ext ?_) 0 ?_
    · have e0 := hexp 0
      simp only [Set.Icc.coe_zero] at e0
      simp only [Function.comp_apply, ℓ, hG, Complex.exp_add, Complex.exp_sub]
      rw [← Complex.exp_add, hexp s, ← Complex.exp_add, e0]
      simp only [Set.Icc.coe_one, Set.Icc.coe_zero]
      rw [div_self (sub_ne_zero.2 (hp 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩)), mul_one]
    · simp only [ℓ, Set.Icc.coe_zero]
      ring
  have h3 : G (1, 1) = G (1, 0) := by
    have e1 := congr_fun h2 1
    have e0 := congr_fun h2 0
    simp only [ℓ, Set.Icc.coe_one, Set.Icc.coe_zero] at e1 e0
    rw [e1, hper 1 ⟨zero_le_one, le_rfl⟩]
    ring
  have h4 := (congr_fun h1 1).symm.trans h3
  simp [Real.pi_ne_zero] at h4

/-- In the plane marked at the one point `p`, a loop `s ↦ p + exp (2πis) g(s)` of a diagram, with
`g` of positive real part, is not a trivial component: it winds once round `p`. -/
theorem not_isTrivialComponent_of_path_eq {p : ℂ} (D : CurveDiagram 𝓘(ℝ, ℂ) ℂ {p})
    (j : Fin D.nL) {g : ℝ → ℂ} (hg : Continuous g) (hre : ∀ s, 0 < (g s).re)
    (hD : ∀ s, D.path (.inr j) s = p + Complex.exp (2 * Real.pi * Complex.I * s) * g s) :
    ¬ D.IsTrivialComponent (.inr j) := by
  rintro ⟨F, x, hF, h01, hP, hper⟩
  have hx : x ≠ p := fun h ↦ hP.2 rfl (by simp [h])
  have hper' : ∀ t, F (t, 1) = F (t, 0) := fun t ↦ by simpa using hper t 0
  refine false_of_family_around_point (p := p) (w := x - p) (F := F) (g := g) hF
    (fun t _ ↦ hper' t) ?_ hg hre (fun s _ ↦ ((h01 s trivial).1).trans (hD s)) ?_
  · intro t ht s hs
    rcases ht.2.lt_or_eq with ht1 | rfl
    · rcases hs.2.lt_or_eq with hs1 | rfl
      · simpa using hP.1 t ⟨ht.1, ht1⟩ s ⟨hs.1, hs1⟩
      · rw [hper' t]
        simpa using hP.1 t ⟨ht.1, ht1⟩ 0 ⟨le_rfl, zero_lt_one⟩
    · rw [(h01 s trivial).2]
      exact hx
  · intro s _
    rw [(h01 s trivial).2, div_self (sub_ne_zero.2 hx)]
    simp

/-- In the plane marked at the one point `p`, a diagram with a loop `s ↦ p + exp (2πis) g(s)`,
with `g` of positive real part, is not homotopic to a diagram all of whose components lie in an
open half-plane bounded by a line through `p`. -/
theorem not_homotopic_of_path_eq {p w : ℂ} {D D' : CurveDiagram 𝓘(ℝ, ℂ) ℂ {p}}
    (j : Fin D.nL) {g : ℝ → ℂ} (hg : Continuous g) (hre : ∀ s, 0 < (g s).re)
    (hD : ∀ s, D.path (.inr j) s = p + Complex.exp (2 * Real.pi * Complex.I * s) * g s)
    (hD' : ∀ c s, 0 < ((D'.path c s - p) / w).re) : ¬ D.Homotopic D' := by
  rintro ⟨d⟩
  obtain ⟨σA, σL, hρ⟩ := d.one
  obtain ⟨ρ, -, -, hρ1⟩ := hρ (.inr j)
  have hper' : ∀ t, d.F (.inr j) (t, 1) = d.F (.inr j) (t, 0) := fun t ↦ by
    simpa using d.periodic j t 0
  refine false_of_family_around_point (p := p) (w := w) (F := d.F (.inr j)) (g := g)
    (d.continuousOn (.inr j)) (fun t _ ↦ hper' t) ?_ hg hre
    (fun s _ ↦ (d.zero (.inr j) s trivial).trans (hD s)) (fun s _ ↦ ?_)
  · intro t ht s hs
    rcases hs.2.lt_or_eq with hs1 | rfl
    · simpa using d.notMem (.inr j) t ht s ⟨hs.1, hs1⟩
    · rw [hper' t]
      simpa using d.notMem (.inr j) t ht 0 ⟨le_rfl, zero_lt_one⟩
  · have e : d.F (.inr j) (1, s) = D'.path (Equiv.sumCongr σA σL (.inr j)) (ρ s) := hρ1 s trivial
    rw [e]
    exact hD' _ _

end CurveDiagram
