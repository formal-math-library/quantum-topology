import Canon.CobordismSingularities.Test.Proofs.Defs

/-!
# Exact collars of included framed bordisms

Framed bordisms are included among the bordisms with free boundary by moving them off the
hyperplane to first coordinate one; there they have empty boundary and so an exact collar of width
one.

## Main results

* `CobordismSingularities.Collar.isCollared_shift`: a shifted graph has an exact collar.
* `CobordismSingularities.Collar.mem_collaredSub_inclusion`: so have the included bordisms.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow
  CobordismLow.Local
open CobordismProgram.Fold (FrGraph frameCoord)
open CobordismSingularities.Test (collaredSub IsCollared)

noncomputable section

namespace CobordismSingularities.Collar

variable {n d l : ℕ} {k : Fin d → ℕ}

/-- A shifted graph has an exact collar of width one. -/
theorem isCollared_shift (I : ∀ i : Fin d, IntSimplex (k i) l) (G : Set (FrGraph n d l)) :
    IsCollared I (GraphInf.shift 1 '' G) := by
  refine ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pos, fun z _ hlt => iff_of_false ?_ ?_⟩
  · rintro ⟨y, -, rfl⟩
    exact lt_irrefl (1 : ℝ) hlt
  · rintro ⟨-, -, y, -, hy⟩
    have h0 : (1 : ℝ) = Function.update z.1.1.1 0 0 0 :=
      congrArg (fun u : FrGraph n d l => u.1.1.1 0) hy
    rw [Function.update_self] at h0
    exact one_ne_zero h0

variable (n d) in
/-- The included framed bordisms have exact collars. -/
theorem mem_collaredSub_inclusion {U : Index d} {L : SimplexCategoryᵒᵖ}
    (p : ((Functor.uncurry.obj (PBordFrGamma (n + 1) d)).obj U).obj L) :
    (collaredSub n d).Mem
      (((Functor.uncurry.map (PBordFrBdryGamma.inclusion n d)).app U).app L p) :=
  fun _ => isCollared_shift _ _

end CobordismSingularities.Collar
