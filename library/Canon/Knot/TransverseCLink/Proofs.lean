/-
Quasipositive braids and transverse ℂ-links: proofs.
-/
import Canon.Knot.TransverseCLink.Statements
import Canon.Lemmas.Braid.CrossingLoop
import Canon.Lemmas.Knot.Filling.Braided
import Canon.Lemmas.Knot.Filling.Curve.Start
import Canon.Lemmas.Knot.Filling.Phases.Axis
import Canon.Lemmas.Knot.Filling.Phases.Stairs
import Canon.Lemmas.Knot.Filling.Phases.Verticals
import Canon.Lemmas.Knot.RootLink
import Canon.Lemmas.Knot.TransverseZeroSetLink

/-!
# Quasipositive braids and transverse ℂ-links: proofs

Rudolph's theorem: a product of `k` conjugates of generators is, up to conjugation, the holonomy
of the roots of a monic polynomial over the circle `|z| = 1`, and the roots over the circle close
up to a transverse ℂ-link.

The polynomial is found without the line arrangements of the source: a real path of monic
polynomials follows gap words and passes `k` simple double roots, a thin polynomial loop runs
around its interval, and going above a double root keeps the slots while going below it makes a
generator.

The theorem of Boileau and Orevkov: in Cayley coordinates the link is transverse in `ℝ³` and
bounds, over a fine inscribed polygon, a branched sheet that lies on the left of the edges, a
*filling*.  Bennequin's moves braid the polygon keeping a filling, and the branched sheet over the
plane of a braided polygon shows the braid quasipositive.
-/

open scoped Manifold ContDiff
open Metric

-- the vector spaces are charted over themselves as in the statements
attribute [local instance 2000] chartedSpaceSelf

noncomputable section

namespace Knot

/-- The two sides of a sequence of gap words `(w (j - 1))⁻¹ * w j` with the factors `s j` inserted
on the second side differ by the product of the conjugates `w j * s j * (w j)⁻¹`. -/
theorem prod_gaps_eq {G : Type*} [Group G] (v s : ℕ → G) (k : ℕ) (h0 : v 0 = 1) :
    ((List.range k).map fun j => (v j)⁻¹ * v (j + 1)).prod = v k ∧
      ((List.range k).map fun j => (v j)⁻¹ * v (j + 1) * s j).prod =
        ((List.range k).map fun j => v (j + 1) * s j * (v (j + 1))⁻¹).prod * v k := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    simp only [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ih.1, ih.2]
    exact ⟨mul_inv_cancel_left _ _, by group⟩

/-- Closures of quasipositive braids are transverse ℂ-links.

Route: Rudolph takes a line of polynomials that meets every braid (his Example 3.3) and, by the
Riemann mapping theorem, an analytic disc in it with the given boundary (his Lemma 2).  Departure:
neither is used.  A real path of polynomials follows the gap words
(`Braid.CrossingPath.coeffPath`), it is approximated by a polynomial one
(`Complex.exists_polynomial_near_linearised`), and a thin polynomial loop runs around its interval
(`Complex.exists_polynomial_thin_curve`): this is a loop of roots with the holonomy of the braid
(`Braid.CrossingPath.exists_rootLoop`).  Then a closure from the holonomy
(`Braid.IsClosure.exists_equivalent_of_holonomy`) and the link of the roots in the sphere
(`Knot.exists_isTransverseCLinkOf_of_rootLoop`). -/
theorem exists_isTransverseCLinkOf_of_isQuasipositive_proved {n : ℕ} (hn : 1 ≤ n)
    (β : Braid.BraidGroup n) (hβ : Braid.IsQuasipositive β) {m : ℕ}
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (hK : Braid.IsClosure β K) :
    ∃ (f : MvPolynomial (Fin 2) ℂ)
      (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
      IsTransverseCLinkOf f L ∧ K.toSphere.Equivalent L := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  obtain ⟨l, hl⟩ := hβ
  -- the gap words and the factors
  let F : ℕ → Braid.BraidGroup (N + 1) := fun j => (l[j]?.map Prod.fst).getD 1
  let S : ℕ → Braid.BraidGroup (N + 1) := fun j =>
    (l[j]?.map fun p => Braid.BraidGroup.σ p.2).getD 1
  let v : ℕ → Braid.BraidGroup (N + 1) := fun j => if j = 0 then 1 else F (j - 1)
  have hword : ∀ j, ∃ u, Braid.BraidGroup.mk (N + 1) (FreeGroup.mk u) =
      (v j)⁻¹ * v (j + 1) := fun j => by
    obtain ⟨x, hx⟩ := Braid.BraidGroup.mk_surjective (N + 1) ((v j)⁻¹ * v (j + 1))
    obtain ⟨u, rfl⟩ : ∃ u, FreeGroup.mk u = x := Quot.exists_rep x
    exact ⟨u, hx⟩
  choose T hT using hword
  obtain ⟨A, π, U, hU, hinj, hroots, hπ, hhol⟩ :=
    Braid.CrossingPath.exists_rootLoop (N := N) (fun j : Fin l.length => l[(j : ℕ)].2) T S
      fun j => by simp [S]
  simp only [hT] at hhol
  obtain ⟨hu, hd⟩ := prod_gaps_eq v S l.length (if_pos rfl)
  rw [hu, hd] at hhol
  have hprod : ((List.range l.length).map fun j => v (j + 1) * S j * (v (j + 1))⁻¹).prod = β := by
    rw [hl]
    congr 1
    refine List.ext_getElem (by simp) fun j h1 h2 => ?_
    have hj : j < l.length := by simpa using h1
    simp [v, F, S, List.getElem?_eq_getElem hj]
  rw [hprod] at hhol
  -- a shift that keeps the radii positive
  obtain ⟨B, hB⟩ := ((isCompact_sphere (0 : ℂ) 1).image
    (f := fun z => 1 + ∑ i, ‖(A i).eval z‖) (continuous_const.add (continuous_finsetSum _
      fun i _ => (A i).continuous.norm))).bddAbove
  have hR : ∀ b θ, 0 < B + 1 + (U b θ).im := fun b θ => by
    have hle := (MonicRoots.norm_le_of_eval_eq_zero ((hroots θ).eval_apply b)).trans
      (hB ⟨_, mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I θ), rfl⟩)
    linarith [neg_le_of_abs_le (Complex.abs_im_le_norm (U b θ))]
  have hloop : Braid.IsConfLoop π (fun b θ => B + 1 + (U b θ).im) (fun b θ => (U b θ).re) :=
    { contDiff_r := fun b => contDiff_const.add (Complex.imCLM.contDiff.comp (hU b))
      contDiff_z := fun b => Complex.reCLM.contDiff.comp (hU b)
      pos := hR
      inj := fun θ a b h1 h2 => hinj θ (Complex.ext h2 (add_left_cancel h1))
      shift_r := fun a θ => by simp only [hπ]
      shift_z := fun a θ => by simp only [hπ] }
  obtain ⟨f, K', hf, hK', hequiv⟩ :=
    Braid.IsClosure.exists_equivalent_of_holonomy hloop (hhol (B + 1))
      (isConj_iff.2 ⟨v l.length * ((v l.length)⁻¹ * v (l.length + 1)), by group⟩) hK
  obtain ⟨g, L, hL, hKL⟩ := exists_isTransverseCLinkOf_of_rootLoop (Nat.succ_pos N) A π U hU hinj
    hroots hπ (B + 1) hR f hf K' hK'
  exact ⟨g, L, hL, (hequiv.symm.map stereoInv contMDiff_stereoInv stereoInv_injective
    mfderiv_stereoInv_injective).trans hKL⟩

/-- The theorem of Boileau and Orevkov.

Route: Boileau and Orevkov use Gromov's pseudo-holomorphic curves.  Departure: Bennequin's moves on
filled polygons take their place.  The link in Cayley coordinates
(`Knot.IsTransverseCLinkOf.exists_isHalfspaceCLink`) has near it a transverse polygon filled by a
shift of a generic perturbation of the curve (`Knot.IsHalfspaceCLink.exists_isFilledPath`);
flattening, clearing and turning about the axis, Bennequin's moves, keep a filling and make the
polygon braided (`Knot.Filling.IsFilledPath.exists_counterclockwise`); the points of the filling
over a big circle are the braid, and each branch point gives a conjugate of a generator
(`Knot.Filling.IsFilling.exists_isClosure`). -/
theorem exists_isQuasipositive_of_isTransverseToSphere_proved (f : MvPolynomial (Fin 2) ℂ)
    (hf : ∀ c : ℂ, f ≠ MvPolynomial.C c) (htrans : IsTransverseToSphere f)
    (hmeet : ∃ z w : ℂ, ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1 ∧ MvPolynomial.eval ![z, w] f = 0) :
    (∃ (m : ℕ) (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
        0 < m ∧ IsTransverseCLinkOf f L) ∧
      ∀ (m : ℕ) (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
        IsTransverseCLinkOf f L →
          ∃ (n : ℕ) (β : Braid.BraidGroup n) (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
            1 ≤ n ∧ Braid.IsQuasipositive β ∧ Braid.IsClosure β K ∧
              K.toSphere.Equivalent L := by
  obtain ⟨m₀, L₀, hm₀, hL₀⟩ := exists_isTransverseCLinkOf f hf htrans hmeet
  refine ⟨⟨m₀, L₀, hm₀, hL₀⟩, fun m L hL => ?_⟩
  have hm : 0 < m := by
    have h1 : L₀ ⟨0, hm₀⟩ 0 ∈ L.carrier := by
      rw [hL.carrier_eq, ← hL₀.carrier_eq]
      exact L₀.apply_mem_carrier ⟨0, hm₀⟩ 0
    obtain ⟨i, -⟩ := Link.mem_carrier.1 h1
    exact i.pos
  obtain ⟨F, K, hK, hKL⟩ := hL.exists_isHalfspaceCLink
  obtain ⟨B, γ, μ, C, q, hfill, hiso⟩ := hK.exists_isFilledPath
  obtain ⟨B₁, γ₁, μ₁, C₁, q₁, hfill₁, hflat, hiso₁⟩ := hfill.exists_flat hiso
  obtain ⟨B₂, γ₂, μ₂, C₂, q₂, hfill₂, hclear, hiso₂⟩ := hfill₁.exists_clear hflat hiso₁
  obtain ⟨B₃, γ₃, μ₃, C₃, q₃, S, h₃, hinj, hpos, hS, hiso₃⟩ :=
    hfill₂.exists_counterclockwise hclear hiso₂
  obtain ⟨N, β, hN, hβ, hclos⟩ := hS.exists_isClosure h₃ hinj hpos hm hiso₃
  exact ⟨N, β, K, hN, hβ, hclos, hKL⟩

/-- Transverse ℂ-links are the closures of quasipositive braids.

Route: one direction is Rudolph's construction
(`Knot.exists_isTransverseCLinkOf_of_isQuasipositive_proved`), the other the theorem of Boileau and
Orevkov that the page cites (`Knot.exists_isQuasipositive_of_isTransverseToSphere_proved`).
Departure: in the latter Bennequin's moves on filled polygons take the place of pseudo-holomorphic
curves. -/
theorem equivalent_isTransverseCLink_iff_equivalent_closure_proved {m : ℕ} (hm : 0 < m)
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    (∃ L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m,
        IsTransverseCLink L' ∧ L.Equivalent L') ↔
      ∃ (n : ℕ) (β : Braid.BraidGroup n) (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
        1 ≤ n ∧ Braid.IsQuasipositive β ∧ Braid.IsClosure β K ∧
          L.Equivalent K.toSphere := by
  constructor
  · rintro ⟨L', ⟨f, hf⟩, hLL'⟩
    have h0 : L' ⟨0, hm⟩ 0 ∈ L'.carrier := L'.apply_mem_carrier ⟨0, hm⟩ 0
    rw [hf.carrier_eq] at h0
    obtain ⟨n, β, K, hn, hβ, hclos, hKL⟩ :=
      (exists_isQuasipositive_of_isTransverseToSphere_proved f hf.nonconstant hf.transverse
        ⟨_, _, TransverseCLink.mem_sphere_iff.1 (L' ⟨0, hm⟩ 0).2, by
          rw [show ![TransverseCLink.toC2 (L' ⟨0, hm⟩ 0 : EuclideanSpace ℝ (Fin 4)) 0,
            TransverseCLink.toC2 (L' ⟨0, hm⟩ 0 : EuclideanSpace ℝ (Fin 4)) 1] =
              TransverseCLink.toC2 (L' ⟨0, hm⟩ 0) by funext j; fin_cases j <;> rfl]
          exact h0⟩).2 m L' hf
    exact ⟨n, β, K, hn, hβ, hclos, hLL'.trans hKL.symm⟩
  · rintro ⟨n, β, K, hn, hβ, hclos, hLK⟩
    obtain ⟨f, L', hL', hKL⟩ := exists_isTransverseCLinkOf_of_isQuasipositive_proved hn β hβ K hclos
    exact ⟨L', ⟨f, hL'⟩, hLK.trans hKL⟩

end Knot
