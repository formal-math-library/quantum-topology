/-
Links on which the contact form vanishes nowhere, and the orientation that it gives them.
-/
import Canon.Knot.Transverse
import Canon.Lemmas.Knot.StandardCurves

/-!
# Transversality by a form that vanishes nowhere

Orevkov and Shevchishin call a link transversal when the form `α = dz + x dy - y dx` vanishes
nowhere on it; the form then orients the link. `Knot.Link.IsTransverse` speaks of a link with this
orientation. An isotopy of links is transversal when every link of it is, so it never turns a
component round. The substitution `(x, y, z) ↦ (x, 2y, z + xy)` carries all this to the form
`dz - y dx` of the appendix of the paper.

## Main results

* `Checks.Transverse.forall_ne_zero_iff`: the form vanishes nowhere on a link exactly when one
  choice of directions of the components, and no other, makes the link transverse.
* `Checks.Transverse.transverselyIsotopic_iff_ne_zero`: transverse isotopy by links on which the
  form vanishes nowhere.
* `Checks.Transverse.transverselyIsotopic_iff_jet`: the same with the form `dz - y dx`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Checks.Transverse

open Knot Knot.Link

variable {n : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The value of the contact form on a vector. -/
theorem standardContactForm_apply (p v : EuclideanSpace ℝ (Fin 3)) :
    standardContactForm p v = v 2 + p 0 * v 1 - p 1 * v 0 := by
  simp [standardContactForm]

/-- The velocity of a component run backwards. -/
theorem deriv_reorient (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (ε : Fin n → Bool)
    (i : Fin n) (t : ℝ) :
    deriv (L.reorient ε i) t = if ε i then -deriv (L i) (-t) else deriv (L i) t := by
  cases hε : ε i
  · have h : (L.reorient ε i : ℝ → EuclideanSpace ℝ (Fin 3)) = L i := by
      ext1 s
      change L i (flip (ε i) s) = L i s
      rw [hε, flip_false]
    simp [h]
  · have h : (L.reorient ε i : ℝ → EuclideanSpace ℝ (Fin 3)) = fun s => L i (-s) := by
      ext1 s
      change L i (flip (ε i) s) = L i (-s)
      rw [hε, flip_true]
    simp [h, deriv_comp_neg]

/-- The form on the velocity of a component changes sign with the direction. -/
theorem standardContactForm_reorient (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (ε : Fin n → Bool) (i : Fin n) (t : ℝ) :
    standardContactForm (L.reorient ε i t) (deriv (L.reorient ε i) t) =
      if ε i then -standardContactForm (L i (-t)) (deriv (L i) (-t))
      else standardContactForm (L i t) (deriv (L i) t) := by
  rw [deriv_reorient]
  change standardContactForm (L i (flip (ε i) t)) _ = _
  cases hε : ε i <;> simp [flip_true, flip_false]

/-- The form on the velocities of a smooth family of links is a continuous function. -/
theorem continuous_standardContactForm {F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hF : IsSmoothFamily F) (i : Fin n) :
    Continuous fun p : ℝ × ℝ => standardContactForm (F p.1 i p.2) (deriv (F p.1 i) p.2) := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2 := contMDiff_prod_iff_contDiff.1 (hF i)
  have hd : ∀ p : ℝ × ℝ, deriv (F p.1 i) p.2 =
      fderiv ℝ (fun q : ℝ × ℝ => F q.1 i q.2) p (0, 1) := fun p => by
    have h1 : HasDerivAt (fun s : ℝ => (p.1, s)) ((0 : ℝ), (1 : ℝ)) p.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact ((h.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2 h1).deriv
  have hc : Continuous fun p : ℝ × ℝ => deriv (F p.1 i) p.2 := by
    simp only [hd]
    exact (h.continuous_fderiv (by simp)).clm_apply continuous_const
  have hk : ∀ k : Fin 3, Continuous fun v : EuclideanSpace ℝ (Fin 3) => v k := fun k =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  simp only [standardContactForm_apply]
  exact (((hk 2).comp hc).add (((hk 0).comp h.continuous).mul ((hk 1).comp hc))).sub
    (((hk 1).comp h.continuous).mul ((hk 0).comp hc))

/-- A continuous function without zeros on a connected set that is positive somewhere is
positive. -/
theorem pos_of_ne_zero {X : Type*} [TopologicalSpace X] {f : X → ℝ} {s : Set X}
    (hs : IsPreconnected s) (hf : ContinuousOn f s) (h0 : ∀ x ∈ s, f x ≠ 0) {a b : X} (ha : a ∈ s)
    (hb : b ∈ s) (hpos : 0 < f a) : 0 < f b := by
  by_contra h
  obtain ⟨c, hc, hc0⟩ := hs.intermediate_value hb ha hf
    (⟨not_lt.1 h, hpos.le⟩ : (0 : ℝ) ∈ Icc (f b) (f a))
  exact h0 c hc hc0

/-- **The canonical orientation of a transversal link.** The form `dz + x dy - y dx` vanishes
nowhere on a link exactly when the link is transverse after some of its components have been
reversed; which components these are is then determined. -/
theorem forall_ne_zero_iff :
    (∀ i t, standardContactForm (L i t) (deriv (L i) t) ≠ 0) ↔
      ∃! ε : Fin n → Bool, (L.reorient ε).IsTransverse := by
  constructor
  · intro h
    have hc : ∀ i, Continuous fun t => standardContactForm (L i t) (deriv (L i) t) := fun i =>
      (continuous_standardContactForm (isSmoothFamily_const L) i).comp
        (continuous_const.prodMk continuous_id (f := fun _ : ℝ => (0 : ℝ)))
    have hpos : ∀ i s t, 0 < standardContactForm (L i s) (deriv (L i) s) →
        0 < standardContactForm (L i t) (deriv (L i) t) := fun i s t hs =>
      pos_of_ne_zero isPreconnected_univ (hc i).continuousOn (fun x _ => h i x) (mem_univ s)
        (mem_univ t) hs
    refine ⟨fun i => decide (standardContactForm (L i 0) (deriv (L i) 0) < 0), fun i t => ?_,
      fun ε hε => funext fun i => ?_⟩
    · rw [standardContactForm_reorient]
      by_cases h0 : standardContactForm (L i 0) (deriv (L i) 0) < 0
      · simp only [h0, decide_true, if_true, neg_pos]
        exact (h i _).lt_or_gt.resolve_right fun h1 => (hpos i _ 0 h1).not_gt h0
      · simp only [h0, decide_false, Bool.false_eq_true, if_false]
        exact hpos i 0 t (lt_of_le_of_ne (not_lt.1 h0) (h i 0).symm)
    · have h1 := hε i 0
      rw [standardContactForm_reorient, neg_zero] at h1
      cases hi : ε i
      · simp only [hi, Bool.false_eq_true, if_false] at h1
        simp [h1.le]
      · simp only [hi, if_true, neg_pos] at h1
        simp [h1]
  · rintro ⟨ε, hε, -⟩ i t h0
    cases hi : ε i
    · have h1 := hε i t
      rw [standardContactForm_reorient] at h1
      simp [hi, h0] at h1
    · have h1 := hε i (-t)
      rw [standardContactForm_reorient] at h1
      simp [hi, h0] at h1

/-- **Transversal isotopy.** Let `L` be transverse. An isotopy of oriented links from `L`, with its
components numbered anew, to `L'` on whose links at the times of the unit interval the contact form
vanishes nowhere exists exactly when `L` is transversely isotopic to `L'`: no such isotopy turns a
component against the form. -/
theorem transverselyIsotopic_iff_ne_zero (hL : L.IsTransverse) :
    L.TransverselyIsotopic L' ↔
      ∃ (σ : Equiv.Perm (Fin n)) (F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
        IsSmoothFamily F ∧ F 0 = L.reindex σ ∧ F 1 = L' ∧
          ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, standardContactForm (F u i t) (deriv (F u i) t) ≠ 0 := by
  constructor
  · rintro ⟨σ, F, hF, h0, h1, hT⟩
    exact ⟨σ, F, hF, h0, h1, fun u _ i t => (hT u i t).ne'⟩
  · rintro ⟨σ, F, hF, h0, h1, hT⟩
    have hpos : ∀ u ∈ Icc (0 : ℝ) 1, (F u).IsTransverse := fun u hu i t => by
      refine pos_of_ne_zero (s := Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (a := (0, t)) (b := (u, t))
        (isPreconnected_Icc.prod isPreconnected_univ)
        (continuous_standardContactForm hF i).continuousOn (fun p hp => hT p.1 hp.1 i p.2)
        ⟨left_mem_Icc.2 zero_le_one, mem_univ t⟩ ⟨hu, mem_univ t⟩ ?_
      change 0 < standardContactForm (F 0 i t) (deriv (F 0 i) t)
      rw [h0]
      exact hL (σ i) t
    refine ⟨σ, fun u => F (Real.smoothTransition u),
      IsSmoothFamily.comp hF Real.smoothTransition.contDiff, ?_, ?_, fun u =>
        hpos _ ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩⟩
    · exact (congrArg F Real.smoothTransition.zero).trans h0
    · exact (congrArg F Real.smoothTransition.one).trans h1

/-! ### The form of the space of jets -/

/-- The substitution `(x, y, z) ↦ (x, 2y, z + xy)`. -/
def toJet : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[p 0, 2 * p 1, p 2 + p 0 * p 1]
  invFun q := !₂[q 0, q 1 / 2, q 2 - q 0 * (q 1 / 2)]
  left_inv p := by
    ext k
    fin_cases k <;> simp
  right_inv q := by
    ext k
    fin_cases k
    · rfl
    · exact mul_div_cancel₀ (q 1) two_ne_zero
    · exact sub_add_cancel (q 2) _
  contMDiff_toFun := by
    refine ContDiff.contMDiff ?_
    rw [contDiff_euclidean]
    intro k
    fin_cases k <;> simp <;> fun_prop
  contMDiff_invFun := by
    refine ContDiff.contMDiff ?_
    rw [contDiff_euclidean]
    intro k
    fin_cases k <;> simp <;> fun_prop

/-- The form `dz - y dx` on the velocity of the image of a component under the substitution is the
form `dz + x dy - y dx` on the velocity of the component. -/
theorem jetForm_toJet (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (t : ℝ) :
    deriv (L.mapDiffeo toJet i) t 2 - L.mapDiffeo toJet i t 1 * deriv (L.mapDiffeo toJet i) t 0 =
      standardContactForm (L i t) (deriv (L i) t) := by
  have hd : ∀ k, HasDerivAt (fun s => L i s k) (deriv (L i) t k) t := fun k =>
    hasDerivAt_euclidean_iff.1 ((L.contDiff i).differentiable (by simp) t).hasDerivAt k
  have h : HasDerivAt (L.mapDiffeo toJet i : ℝ → EuclideanSpace ℝ (Fin 3))
      !₂[deriv (L i) t 0, 2 * deriv (L i) t 1,
        deriv (L i) t 2 + (deriv (L i) t 0 * L i t 1 + L i t 0 * deriv (L i) t 1)] t := by
    rw [hasDerivAt_euclidean_iff]
    intro k
    fin_cases k
    · exact hd 0
    · exact (hd 1).const_mul 2
    · exact (hd 2).add ((hd 0).mul (hd 1))
  rw [h.deriv, standardContactForm_apply]
  change deriv (L i) t 2 + (deriv (L i) t 0 * L i t 1 + L i t 0 * deriv (L i) t 1) -
    2 * L i t 1 * deriv (L i) t 0 = _
  ring

/-- **The form of the appendix.** The substitution `(x, y, z) ↦ (x, 2y, z + xy)` carries transverse
isotopies to the isotopies through links on which the form `dz - y dx` is positive. -/
theorem transverselyIsotopic_iff_jet :
    L.TransverselyIsotopic L' ↔
      ∃ (σ : Equiv.Perm (Fin n)) (F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
        IsSmoothFamily F ∧ F 0 = (L.mapDiffeo toJet).reindex σ ∧ F 1 = L'.mapDiffeo toJet ∧
          ∀ u i t, 0 < deriv (F u i) t 2 - F u i t 1 * deriv (F u i) t 0 := by
  constructor
  · rintro ⟨σ, F, hF, h0, h1, hT⟩
    refine ⟨σ, fun u => (F u).mapDiffeo toJet, IsSmoothFamily.map hF _ _ _ _, ?_, ?_,
      fun u i t => ?_⟩
    · exact congrArg (fun K => mapDiffeo K toJet) h0
    · exact congrArg (fun K => mapDiffeo K toJet) h1
    · rw [jetForm_toJet]
      exact hT u i t
  · rintro ⟨σ, F, hF, h0, h1, hT⟩
    have hback : ∀ u, ((F u).mapDiffeo toJet.symm).mapDiffeo toJet = F u := fun u => by
      ext i t
      simp
    refine ⟨σ, fun u => (F u).mapDiffeo toJet.symm, IsSmoothFamily.map hF _ _ _ _, ?_, ?_,
      fun u i t => ?_⟩
    · exact (congrArg (fun K => mapDiffeo K toJet.symm) h0).trans
        (congrArg (fun K => reindex K σ) (mapDiffeo_mapDiffeo_symm L toJet))
    · exact (congrArg (fun K => mapDiffeo K toJet.symm) h1).trans
        (mapDiffeo_mapDiffeo_symm L' toJet)
    · have h := hT u i t
      rw [← hback u, jetForm_toJet] at h
      exact h

end Checks.Transverse

end
