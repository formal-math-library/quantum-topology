/-
Formal Gaussian integrals of normalised Kontsevich integrals begin with the empty graph.
-/
import Canon.Jacobi.GaussianIntegral
import Canon.Jacobi.Symmetrization
import Canon.Kontsevich.CheckedStringLink
import Canon.Lemmas.Jacobi.Forest.PBWFiltration
import Canon.Lemmas.Jacobi.WheelsPairing.Product
import Canon.Lemmas.Kontsevich.StringLinkTerms
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# Gaussian integrals that are units

The normalised Kontsevich integral of a string link begins with the empty diagram, which the
symmetrisation keeps and which pairs to the empty graph. So a formal Gaussian integral of the
symmetrised series begins with `1` and is a unit.

## Main results

* `Aarhus.UnitIntegral.component_zero_gaussianIntegral`, `Aarhus.UnitIntegral.isUnit_gaussianIntegral`.
-/

noncomputable section

namespace Aarhus

namespace UnitIntegral

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram GradedCompletion
  Kontsevich Kontsevich.stringLinkIntegral

variable {m : ℕ}

/-- The symmetrisation as an isomorphism of coloured diagrams and diagrams on strands. -/
def pbw (m : ℕ) :
    TangleSpace ℂ (colourKinds m) ≃ₗ[ℂ] TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) :=
  symmetrizationEquiv ℂ (List.finRange m) (colourKinds m) (fun _ => SiteKind.interval)
    (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (List.mem_finRange t) ht) (fun _ h => nomatch h)

/-- The empty diagram goes to the empty diagram. -/
theorem pbw_one (m : ℕ) : pbw m 1 = 1 := by
  have hr : ∀ l : List (Fin m), (empty (Fin m)).reorderings l = [empty (Fin m)] := by
    intro l
    induction l with
    | nil => rfl
    | cons s l ih =>
      change ((empty (Fin m)).reorderings l).flatMap _ = _
      rw [ih]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine (congrArg (List.map _) (List.permutations_nil (α := Empty))).trans ?_
      show [(empty (Fin m)).setLegs s []] = _
      refine congrArg (fun E => [E]) (mk_legs_congr _ (funext fun t => ?_) ..)
      exact List.eq_nil_iff_forall_not_mem.2 fun x => (x : Empty).elim
  have e : pbw m 1 = symmetrization ℂ (List.finRange m) (colourKinds m)
      (fun _ => SiteKind.interval) (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
      (fun t ht => absurd (List.mem_finRange t) ht) (of ℂ (colourKinds m) (empty (Colour m))) := rfl
  refine e.trans ((lift_of _ _ _ _ _ _ _).trans ?_)
  have hn : ∀ s : Fin m, (empty (Colour m)).numLegs s = 0 := fun _ => rfl
  simp only [hn, Nat.factorial_zero, Nat.cast_one, inv_one, List.map_const', List.prod_replicate,
    one_pow, one_smul]
  rw [hr]
  simp
  rfl

/-- The parallels of `ν` begin with the empty diagram. -/
theorem component_zero_parallelNu (m : ℕ) : component _ 0 (parallelNu m) = 1 := by
  rw [parallelNu, component_mk]
  change parallelStrands ℂ m (checkedStringLinkIntegral.lineNu 0) = 1
  rw [checkedStringLinkIntegral.lineNu, humpPower_apply_zero]
  refine (congrArg _ (connSum_empty_left ℂ _ () _ _)).trans ?_
  have h : Subsingleton ((empty Unit).L → Fin m) :=
    ⟨fun f g => funext fun l => (l : Empty).elim⟩
  refine (lift_of _ _ _ _ _ _ _).trans
    ((Fintype.sum_subsingleton _ fun l => (l : Empty).elim).trans ?_)
  exact congrArg _ (mk_legs_congr _ (funext fun _ => rfl) ..)

/-- The normalised integral begins with the empty diagram. -/
theorem component_zero_checked (T : TangleB m 0) (w : Fin m → ℤ) :
    component _ 0 (checkedStringLinkIntegral T w) = 1 := by
  have h0 : component _ 0 (parallelNu m * stringLinkIntegral T w) = 1 := by
    rw [component_zero_mul, component_zero_parallelNu, component_apply, one_mul]
    exact (PowerSeries.coeff_mk _ _).trans (term_zero T w)
  have hl : ∀ (l : List (Fin m)) (f : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)),
      l.foldr (fun i y => normalize i 1 y) f 0 = f 0 := fun l f => by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.foldr_cons, normalize_apply_zero, ih]
  rw [checkedStringLinkIntegral, component_mk]
  exact (hl _ _).trans h0

/-- The integral of a symmetrised normalised integral begins with the empty graph. -/
theorem component_zero_gaussianIntegral (Λ : Matrix (Colour m) (Colour m) ℂ) (T : TangleB m 0)
    (w : Fin m → ℤ) {G : GradedCompletion (degreePart ℂ (colourKinds m))}
    (hG : pbw m (component _ 0 G) = component _ 0 (checkedStringLinkIntegral T w)) :
    component (Space.degreePart ℂ) 0 (gaussianIntegral Λ G) = 1 := by
  have hG0 : component _ 0 G = 1 := (pbw m).injective (by
    rw [hG, component_zero_checked, pbw_one])
  have hP : component _ 0 (gaussianPerturbation Λ G) = 1 := by
    rw [gaussianPerturbation, component_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      hG0, mul_one]
    exact component_zero_exp _
  rw [component_apply]
  unfold gaussianIntegral
  rw [PowerSeries.coeff_mk]
  simp only [mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, hP, strutPairing_one_eq]
  exact Space.vertexProj_of_mem ℂ 0 (Space.one_mem_trivalentPart ℂ)

/-- The integral of a symmetrised normalised integral is a unit. -/
theorem isUnit_gaussianIntegral (Λ : Matrix (Colour m) (Colour m) ℂ) (T : TangleB m 0)
    (w : Fin m → ℤ) {G : GradedCompletion (degreePart ℂ (colourKinds m))}
    (hG : pbw m (component _ 0 G) = component _ 0 (checkedStringLinkIntegral T w)) :
    IsUnit (gaussianIntegral Λ G) :=
  isUnit_of_component_zero_eq_one _ (component_zero_gaussianIntegral Λ T w hG)

end UnitIntegral

end Aarhus

end
