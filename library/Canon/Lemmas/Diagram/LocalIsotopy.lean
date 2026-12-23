/-
Isotopies of links in Euclidean 3-space that change the link only over a convex region of the plane.
-/
import Canon.Diagram.Projection
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Analysis.EuclideanDeriv

/-!
# Local isotopies over a convex region

Two parametrized links in `ℝ³` that differ only at parameters whose points lie over a convex region
`B` of the plane are isotopic, provided that the remaining points of the links stay away from the
cylinder over `B`, that the two links have the same height function, and that this height function
separates the parameters where the links may differ and has nowhere vanishing derivative there.
The isotopy is the straight-line homotopy: it moves points horizontally inside the convex cylinder,
where the common height keeps them apart.

This is the mechanism behind the invariance of the link of a diagram under a local move of the
diagram inside a round disc.

## Main results

* `Diagram.exists_family_of_eq_off_convex_of_height`: the general form, in which the remaining
  points of the links may lie over `B`, at heights that are not taken where the links differ.
* `Diagram.isotopic_of_eq_off_convex_of_height`: the two links are isotopic.
* `Diagram.isotopic_of_eq_off_convex`: the form in which the remaining points do not lie over
  `B`.
* `Diagram.isotopic_of_vertProj_eq`: two links with the same immersed vertical projection are
  isotopic if the heights of the points on each vertical line come in the same order.
-/

open scoped Manifold ContDiff

namespace Diagram

variable {n : ℕ}

/-- The vertical projection commutes with convex combinations. -/
theorem vertProj_combo (a : ℝ) (p q : EuclideanSpace ℝ (Fin 3)) :
    vertProj ((1 - a) • p + a • q) = (1 - a) • vertProj p + a • vertProj q := by
  ext k
  fin_cases k <;> simp [vertProj]

/-- **Local isotopy over a convex region, in a slab of heights.**  Let `L` and `L'` be parametrized
links in `ℝ³`, `B` a convex subset of the plane and `P i` a closed set of parameters of the `i`-th
circle.  Suppose that `L` and `L'` agree at all parameters outside the sets `P i`, that such a
common point does not lie over `B` if its height (third coordinate) is the height of a point with
parameter in some `P j`, that the points of both links at the parameters in `P i` lie over `B`,
that `L` and `L'` have the same height at every parameter, and that on the sets `P i` the height
has nowhere vanishing derivative and takes the same value at two parameters only if they are the
same point of the same circle.  Then a smooth family of links leads from `L` to `L'` along straight
lines. -/
theorem exists_family_of_eq_off_convex_of_height
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (B : Set (EuclideanSpace ℝ (Fin 2))) (hB : Convex ℝ B) (P : Fin n → Set ℝ)
    (hP : ∀ i, IsClosed (P i))
    (hoff : ∀ i t, t ∉ P i → L' i t = L i t)
    (hout : ∀ i j s t, s ∈ P i → t ∉ P j → L i s 2 = L j t 2 → vertProj (L j t) ∉ B)
    (hin : ∀ i t, t ∈ P i → vertProj (L i t) ∈ B ∧ vertProj (L' i t) ∈ B)
    (hz : ∀ i t, L' i t 2 = L i t 2)
    (hsep : ∀ i j s t, s ∈ P i → t ∈ P j → L i s 2 = L j t 2 →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hdz : ∀ i t, t ∈ P i → deriv (fun x => L i x 2) t ≠ 0) :
    ∃ G : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) ∧ G 0 = L ∧ G 1 = L' ∧
        ∀ u i t, G u i t ∈ segment ℝ (L i t) (L' i t) := by
  have hLd : ∀ i t, DifferentiableAt ℝ (L i) t := fun i t =>
    (L.contDiff i).differentiable (by simp) t
  have hLd' : ∀ i t, DifferentiableAt ℝ (L' i) t := fun i t =>
    (L'.contDiff i).differentiable (by simp) t
  have hcombo : ∀ (a : ℝ) (i : Fin n) (t : ℝ),
      deriv (fun s => (1 - a) • L i s + a • L' i s) t =
        (1 - a) • deriv (L i) t + a • deriv (L' i) t := fun a i t =>
    (((hLd i t).hasDerivAt.const_smul (1 - a)).add ((hLd' i t).hasDerivAt.const_smul a)).deriv
  have hproj : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ i, ∀ s ∈ P i,
      vertProj ((1 - a) • L i s + a • L' i s) ∈ B := by
    intro a ha i s hs
    rw [vertProj_combo]
    exact hB (hin i s hs).1 (hin i s hs).2 (sub_nonneg.2 ha.2) ha.1 (by ring)
  have hsame : ∀ (a : ℝ) (i : Fin n), ∀ s ∉ P i, (1 - a) • L i s + a • L' i s = L i s := by
    intro a i s hs
    rw [hoff i s hs, ← add_smul]
    simp
  have hderiv : ∀ (a : ℝ) (i : Fin n) (t : ℝ),
      deriv (fun s => (1 - a) • L i s + a • L' i s) t ≠ 0 := by
    intro a i t h0
    rw [hcombo] at h0
    by_cases ht : t ∈ P i
    · apply hdz i t ht
      have hfun : (fun x => L' i x 2) = fun x => L i x 2 := funext fun x => hz i x
      have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at e2
      rw [deriv_euclidean_apply (hLd i t), deriv_euclidean_apply (hLd' i t), hfun] at e2
      linarith
    · have hev : L' i =ᶠ[nhds t] L i := by
        filter_upwards [(hP i).isOpen_compl.mem_nhds ht] with x hx
        exact hoff i x hx
      rw [hev.deriv_eq] at h0
      apply L.deriv_ne_zero i t
      rw [← h0, ← add_smul]
      simp
  have hinj : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ i j s t,
      (1 - a) • L i s + a • L' i s = (1 - a) • L j t + a • L' j t →
        i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro a ha i j s t heq
    have hheight : ∀ (i : Fin n) (s : ℝ), ((1 - a) • L i s + a • L' i s) 2 = L i s 2 := by
      intro i s
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz i s]
      ring
    by_cases hs : s ∈ P i
    · by_cases ht : t ∈ P j
      · refine hsep i j s t hs ht ?_
        rw [← hheight i s, ← hheight j t, heq]
      · exfalso
        refine hout i j s t hs ht ?_ ?_
        · rw [← hheight i s, heq, hsame a j t ht]
        · rw [← hsame a j t ht, ← heq]
          exact hproj a ha i s hs
    · by_cases ht : t ∈ P j
      · exfalso
        refine hout j i t s ht hs ?_ ?_
        · rw [← hheight j t, ← heq, hsame a i s hs]
        · rw [← hsame a i s hs, heq]
          exact hproj a ha j t ht
      · rw [hsame a i s hs, hsame a j t ht] at heq
        exact L.injective heq
  have ha : ∀ u : ℝ, Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine ⟨fun u => Knot.Link.ofContDiff
    (fun i s => (1 - Real.smoothTransition u) • L i s + Real.smoothTransition u • L' i s)
    (fun i => ((L.contDiff i).const_smul _).add ((L'.contDiff i).const_smul _))
    (fun i s => by simp only [L.periodic i s, L'.periodic i s]) (hderiv _) (hinj _ (ha u)),
    fun i => ?_, ?_, ?_, fun u i t => ?_⟩
  · have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact ((contDiff_const.sub h).smul ((L.contDiff i).comp contDiff_snd)).add
      (h.smul ((L'.contDiff i).comp contDiff_snd))
  · ext i t
    simp [Real.smoothTransition.zero]
  · ext i t
    simp [Real.smoothTransition.one]
  · exact ⟨_, _, sub_nonneg.2 (ha u).2, (ha u).1, by ring, rfl⟩

/-- Under the hypotheses of `exists_family_of_eq_off_convex_of_height` the two links are
isotopic. -/
theorem isotopic_of_eq_off_convex_of_height
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (B : Set (EuclideanSpace ℝ (Fin 2))) (hB : Convex ℝ B) (P : Fin n → Set ℝ)
    (hP : ∀ i, IsClosed (P i))
    (hoff : ∀ i t, t ∉ P i → L' i t = L i t)
    (hout : ∀ i j s t, s ∈ P i → t ∉ P j → L i s 2 = L j t 2 → vertProj (L j t) ∉ B)
    (hin : ∀ i t, t ∈ P i → vertProj (L i t) ∈ B ∧ vertProj (L' i t) ∈ B)
    (hz : ∀ i t, L' i t 2 = L i t 2)
    (hsep : ∀ i j s t, s ∈ P i → t ∈ P j → L i s 2 = L j t 2 →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hdz : ∀ i t, t ∈ P i → deriv (fun x => L i x 2) t ≠ 0) :
    L.IsotopicB L' := by
  obtain ⟨G, hG, h0, h1, -⟩ := exists_family_of_eq_off_convex_of_height L L' B hB P hP hoff hout
    hin hz hsep hdz
  exact ⟨G, fun i => Knot.Link.contMDiff_prod_iff_contDiff.2 (hG i), h0, h1⟩

/-- **Local isotopy over a convex region.**  Let `L` and `L'` be parametrized links in `ℝ³`, `B` a
convex subset of the plane and `P i` a closed set of parameters of the `i`-th circle.  Suppose that
`L` and `L'` agree at all parameters outside the sets `P i`, that these common points do not lie
over `B`, that the points of both links at the parameters in `P i` lie over `B`, that `L` and `L'`
have the same height (third coordinate) at every parameter, and that on the sets `P i` the height
has nowhere vanishing derivative and takes the same value at two parameters only if they are the
same point of the same circle.  Then `L` and `L'` are isotopic. -/
theorem isotopic_of_eq_off_convex
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (B : Set (EuclideanSpace ℝ (Fin 2))) (hB : Convex ℝ B) (P : Fin n → Set ℝ)
    (hP : ∀ i, IsClosed (P i))
    (hoff : ∀ i t, t ∉ P i → L' i t = L i t)
    (hout : ∀ i t, t ∉ P i → vertProj (L i t) ∉ B)
    (hin : ∀ i t, t ∈ P i → vertProj (L i t) ∈ B ∧ vertProj (L' i t) ∈ B)
    (hz : ∀ i t, L' i t 2 = L i t 2)
    (hsep : ∀ i j s t, s ∈ P i → t ∈ P j → L i s 2 = L j t 2 →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hdz : ∀ i t, t ∈ P i → deriv (fun x => L i x 2) t ≠ 0) :
    L.IsotopicB L' :=
  isotopic_of_eq_off_convex_of_height L L' B hB P hP hoff (fun _ j _ t _ ht _ => hout j t ht) hin hz
    hsep hdz

/-- **Changing the heights over a fixed projection.**  Let `L` and `L'` be parametrized links in
`ℝ³` with the same vertical projection at every parameter, and suppose that this projection has
nowhere vanishing velocity.  If, whenever two points of `L` lie on one vertical line, the lower
one in `L` is also the lower one in `L'`, then `L` and `L'` are isotopic: the straight-line
homotopy moves every point along its vertical line and keeps the order of the heights. -/
theorem isotopic_of_vertProj_eq
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hproj : ∀ i t, vertProj (L' i t) = vertProj (L i t))
    (himm : ∀ i t, vertProj (deriv (L i) t) ≠ 0)
    (hord : ∀ i j s t, vertProj (L i s) = vertProj (L j t) → L i s 2 < L j t 2 →
      L' i s 2 < L' j t 2) :
    L.IsotopicB L' := by
  have hLd : ∀ i t, DifferentiableAt ℝ (L i) t := fun i t =>
    (L.contDiff i).differentiable (by simp) t
  have hLd' : ∀ i t, DifferentiableAt ℝ (L' i) t := fun i t =>
    (L'.contDiff i).differentiable (by simp) t
  have hcoord : ∀ (i : Fin n) (t : ℝ), L' i t 0 = L i t 0 ∧ L' i t 1 = L i t 1 := by
    intro i t
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) (hproj i t)
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) (hproj i t)
    simp only [vertProj] at h0 h1
    exact ⟨by simpa using h0, by simpa using h1⟩
  have hcombo : ∀ (a : ℝ) (i : Fin n) (t : ℝ),
      deriv (fun s => (1 - a) • L i s + a • L' i s) t =
        (1 - a) • deriv (L i) t + a • deriv (L' i) t := fun a i t =>
    (((hLd i t).hasDerivAt.const_smul (1 - a)).add ((hLd' i t).hasDerivAt.const_smul a)).deriv
  refine Knot.Link.isotopic_of_curveFamily L L' (fun u i s => (1 - u) • L i s + u • L' i s)
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    have hL : ContDiff ℝ ∞ fun p : ℝ × ℝ => L i p.2 := (L.contDiff i).comp contDiff_snd
    have hL' : ContDiff ℝ ∞ fun p : ℝ × ℝ => L' i p.2 := (L'.contDiff i).comp contDiff_snd
    exact ((contDiff_const.sub contDiff_fst).smul hL).add (contDiff_fst.smul hL')
  · intro u _ i s
    simp only [L.periodic i s, L'.periodic i s]
  · intro a _ i t h0
    rw [hcombo] at h0
    apply himm i t
    have hf0 : (fun x => L' i x 0) = fun x => L i x 0 := funext fun x => (hcoord i x).1
    have hf1 : (fun x => L' i x 1) = fun x => L i x 1 := funext fun x => (hcoord i x).2
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at e0 e1
    rw [deriv_euclidean_apply (hLd i t), deriv_euclidean_apply (hLd' i t), hf0] at e0
    rw [deriv_euclidean_apply (hLd i t), deriv_euclidean_apply (hLd' i t), hf1] at e1
    have d0 : deriv (L i) t 0 = 0 := by
      rw [deriv_euclidean_apply (hLd i t)]
      linarith
    have d1 : deriv (L i) t 1 = 0 := by
      rw [deriv_euclidean_apply (hLd i t)]
      linarith
    ext k
    fin_cases k <;> simp [vertProj, d0, d1]
  · intro a ha i j s t heq
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) heq
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) heq
    have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) heq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e0 e1 e2
    rw [(hcoord i s).1, (hcoord j t).1] at e0
    rw [(hcoord i s).2, (hcoord j t).2] at e1
    have p0 : L i s 0 = L j t 0 := by linarith
    have p1 : L i s 1 = L j t 1 := by linarith
    have hp : vertProj (L i s) = vertProj (L j t) := by
      ext k
      fin_cases k <;> simp [vertProj, p0, p1]
    have ha0 : 0 ≤ a := ha.1
    have ha1 : 0 ≤ 1 - a := sub_nonneg.2 ha.2
    have hz : L i s 2 = L j t 2 := by
      rcases lt_trichotomy (L i s 2) (L j t 2) with hlt | heq' | hgt
      · have h' := hord i j s t hp hlt
        nlinarith [mul_nonneg ha1 (sub_nonneg.2 hlt.le), mul_nonneg ha0 (sub_nonneg.2 h'.le)]
      · exact heq'
      · have h' := hord j i t s hp.symm hgt
        nlinarith [mul_nonneg ha1 (sub_nonneg.2 hgt.le), mul_nonneg ha0 (sub_nonneg.2 h'.le)]
    refine L.injective ?_
    ext k
    fin_cases k
    · exact p0
    · exact p1
    · exact hz
  · intro i t
    simp
  · intro i t
    simp

end Diagram
