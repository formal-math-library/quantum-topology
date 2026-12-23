/-
The planar algebra BMW is no planar algebra when the value of a closed string is zero.
-/
import Canon.Lemmas.BMWPlanar.ClosedString
import Canon.PlanarAlgebra.Basic

/-!
# The parameters for which a closed string of BMW vanishes

In a presentation on the labels `R` and `Q` in which the relations (i) to (v) hold, a closed
string is `(a + a⁻¹) / x - 1` times the empty tangle.  For `a + a⁻¹ = x` it vanishes, whereas the
closed strings of a planar algebra are non-zero.  So for these parameters the relations of BMW
hold in no planar algebra (`PlanarAlgebraB.BMW.not_isPlanar_of_add_inv_eq`).
-/

namespace PlanarAlgebraB

namespace BMW

variable {K : Type*} [Field K] {P : ℕ → Type*} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- If `a + a⁻¹ = x`, then no presentation in which the relations (i) to (v) of BMW hold is a
planar algebra: a closed string is zero in it. -/
theorem not_isPlanar_of_add_inv_eq {a x : Kˣ} (hax : (a : K) + ((a⁻¹ : Kˣ) : K) = x)
    (Φ : Presentation K Label P incl) (hΦ : ∀ r ∈ relations a (x : K), Φ.toFun r.1 r.2 = 0) :
    ¬ Φ.IsPlanar := by
  intro h
  let S : Set (Σ j : ℕ, MonoidAlgebra K (TangleB Label false j j)) := {r | Φ.toFun r.1 r.2 = 0}
  have hker : relationSpan K S 1 ≤ LinearMap.ker (Φ.toFun 1).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro y ⟨j, r, A, hr, rfl⟩
    exact Φ.annular j 1 A r hr
  have h1 : Presented.mk K S 1 (MonoidAlgebra.of K _
      (TangleB.closeRight (1 : TangleB Label false 1 1)).addStrand) = 0 := by
    have h0 := incl_mk_closeRight_one (S := S) hΦ
    rw [hax, Units.mul_inv, sub_self, map_zero] at h0
    exact (congrArg (Presented.mk K S 1) MonoidAlgebra.mapDomain_single.symm).trans h0
  have h2 : Φ.toFun 1 (MonoidAlgebra.of K _
      (TangleB.closeRight (1 : TangleB Label false 1 1)).addStrand) = 0 :=
    hker ((Presented.mk_eq_zero_iff K S 1 _).1 h1)
  rw [Φ.map_addStrand] at h2
  exact h.2.2.1 (Φ.incl_injective 0 (h2.trans (map_zero _).symm))

end BMW

end PlanarAlgebraB
