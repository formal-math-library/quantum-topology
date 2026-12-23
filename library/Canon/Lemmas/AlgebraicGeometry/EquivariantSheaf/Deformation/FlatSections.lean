/-
Flat objects and kernels on sums of sections.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Deformation.FlatCover
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TotalisationNatural

/-!
# Flatness and special fibres on sums of sections

Over a principal thickening, on the sums of the weights over an open, a flat module has only the
multiples of `η` killed by `η`, and a map that has the action of `η` as kernel kills only the
multiples of `η`.

## Main results

* `IsPrincipalThickening.exists_smul_eq_of_isFlat`
* `IsPrincipalThickening.exists_smul_eq_of_exact`
-/

open CategoryTheory CategoryTheory.Linear CategoryTheory.Limits DirectSum

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram.IsPrincipalThickening

variable {P : Type} [Preorder P] {W A : GradedRingDiagram P}
  {app : ∀ U, W.ring U →ₐ[ℂ] A.ring U} {η : ∀ U, W.ring U} {m : ℤ}
  (hη : IsPrincipalThickening app η m)

include hη

/-- The action of `η` on one weight is a multiplication. -/
theorem eta_smul_totOf (M : W.Modules) (B : W.Site)
    (y : M.obj.obj ((Site.shiftWeight m).obj B)) :
    η B.pos • totOf M B.pos (B.wt - m) y = totOf M B.pos B.wt (M.obj.map (hη.actHom B) y) :=
  smul_totOf (show B.wt - m + m = B.wt by omega) (hη.mem_piece B.pos) y

/-- A multiple of `η` in one weight is one in the sum. -/
theorem exists_smul_eq_totOf {M : W.Modules} {B : W.Site} {x : M.obj.obj B}
    (hx : x ∈ hη.actRange M B) : ∃ z, η B.pos • z = totOf M B.pos B.wt x := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨_, hη.eta_smul_totOf M B y⟩

open scoped Classical in
/-- **In a flat module `η` kills only its multiples.** -/
theorem exists_smul_eq_of_isFlat {M : W.Modules} (h : hη.moduleThickening.IsFlat M) (U : P)
    (z : Tot M U) (hz : η U • z = 0) : ∃ z', η U • z' = z := by
  have hmem : ∀ d, ∃ z', η U • z' =
      totOf M U d (DirectSum.component ℂ ℤ (fun d => M.obj.obj (⟨U, d⟩ : W.Site)) d z) :=
      fun d => by
    obtain ⟨e, rfl⟩ : ∃ e, d = e - m := ⟨d + m, by omega⟩
    let B : W.Site := ⟨U, e⟩
    have hx : M.obj.map (hη.actHom B)
        (DirectSum.component ℂ ℤ (fun d => M.obj.obj (⟨U, d⟩ : W.Site)) (e - m) z) = 0 :=
      (hη.component_eta_smul M B z).symm.trans ((congrArg _ hz).trans (map_zero _))
    let f : hη.moduleThickening.T'.obj M ⟶ M := hη.moduleThickening.ε.app M
    obtain ⟨y, hy⟩ := exists_of_exact
      (ShortComplex.exact_of_f_is_kernel (ShortComplex.mk (kernel.ι f) f (kernel.condition f))
        (kernelIsKernel f)) B _ hx
    have h0 := ConcreteCategory.congr_hom
      (congrArg (fun φ => φ.hom.app B) (h (kernel.ι f) (kernel.condition f))) y
    refine hη.exists_smul_eq_totOf (B := (Site.shiftWeight m).obj B)
      ((Submodule.Quotient.mk_eq_zero _).1 ?_)
    rw [← hy]
    exact h0
  choose g hg using hmem
  refine ⟨∑ d ∈ DFinsupp.support z, g d, ?_⟩
  rw [Finset.smul_sum, Finset.sum_congr rfl fun d _ => hg d]
  exact DirectSum.sum_support_of z

/-- **A map with the action of `η` as kernel kills only the multiples of `η`.** -/
theorem exists_smul_eq_of_exact {M N : W.Modules} (π : M ⟶ N)
    (w : hη.moduleThickening.ε.app M ≫ π = 0) (hex : (ShortComplex.mk _ π w).Exact) (U : P)
    (z : Tot M U) (hz : totMap U π z = 0) : ∃ z', η U • z' = z := by
  obtain ⟨t, rfl⟩ := ((ShortComplex.moduleCat_exact_iff _).1 (hex.map (totFunctor U))) z hz
  clear hz
  show ∃ z', η U • z' = totMap U (hη.moduleThickening.ε.app M) t
  induction t using DirectSum.induction_on with
  | zero => exact ⟨0, (smul_zero _).trans (map_zero _).symm⟩
  | add a b ha hb =>
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    exact ⟨a' + b', by rw [smul_add, ha', hb', map_add]⟩
  | of d x =>
    refine ⟨totOf M U (d - m) x, (hη.eta_smul_totOf M ⟨U, d⟩ x).trans ?_⟩
    exact (totMapLin_totOf (hη.moduleThickening.ε.app M) d x).symm

end AlgebraicGeometry.GradedRingDiagram.IsPrincipalThickening

end
