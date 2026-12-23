/-
The homology classes of the curves on a boundary torus.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Manifold3.BoundarySlope

/-!
# The classes of the curves on a boundary torus

The meridian and the longitude of a boundary torus are a basis `m`, `l` of its fundamental group,
a free abelian group, and the curve of the pair `(p, q)` has the class `p m + q l`.  So a Dehn
filling with this pair sends the meridian of the solid torus to that class.

* `Checks.BoundaryCurves.exists_mulEquiv`
-/

open Manifold3 unitInterval

namespace Checks.BoundaryCurves

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {k : ℕ}

/-- The pairs of integers are the fundamental group of a boundary torus, and there `(p, q)` is the
class of the curve `p m + q l`, run once. -/
theorem exists_mulEquiv (T : BoundaryTori M k) (i : Fin k) {x : Set.range (T.torus i)}
    (hx : (x : M) = T.torus i (1, 1)) :
    ∃ e : Multiplicative ℤ × Multiplicative ℤ ≃* FundamentalGroup (Set.range (T.torus i)) x,
      ∀ (p q : ℤ) (γ : Path x x), (∀ t, (γ t : M) = T.curve i p q (Circle.exp (2 * Real.pi * t))) →
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
          e (Multiplicative.ofAdd p, Multiplicative.ofAdd q) := by
  let h : Circle × Circle ≃ₜ Set.range (T.torus i) := (T.isEmbedding i).toHomeomorph
  obtain rfl : x = h (1, 1) := Subtype.ext hx
  refine ⟨(FundamentalGroup.torusEquiv 1 1).symm.trans
    (MulEquiv.ofBijective (FundamentalGroup.map (h : C(Circle × Circle, Set.range (T.torus i)))
      (1, 1)) (FundamentalGroup.map_homeomorph_bijective h (1, 1))), fun p q γ hγ => ?_⟩
  have hexp (n : ℤ) (s : ℝ) :
      Circle.exp (2 * Real.pi * s) ^ n = Circle.exp (n * (2 * Real.pi * s)) := by
    rw [← zsmul_eq_mul, Circle.exp_zsmul]
  let δ : Path ((1, 1) : Circle × Circle) (1, 1) :=
    { toFun t := (Circle.exp (2 * Real.pi * t) ^ p, Circle.exp (2 * Real.pi * t) ^ q)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hδ : FundamentalGroup.torusEquiv 1 1
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) =
        (Multiplicative.ofAdd p, Multiplicative.ofAdd q) :=
    (FundamentalGroup.torusEquiv_apply_eq_iff δ ⟨fun t => p * (2 * Real.pi * t), by fun_prop⟩
      ⟨fun t => q * (2 * Real.pi * t), by fun_prop⟩ (fun t => (hexp p t).symm)
      (fun t => (hexp q t).symm) p q).2 (by simp)
  have hmap : γ = δ.map h.continuous := Path.ext (funext fun t => Subtype.ext (hγ t))
  rw [← hδ, hmap, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rfl

end Checks.BoundaryCurves
