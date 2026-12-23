import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Filtration
import Canon.RingTheory.HopfAlgebra.PointDerivation

/-!
# Values of homogeneous functions

On a graded unipotent group a homogeneous function that some tangent vector at the unit does not
kill takes every value at the points with values in any algebra: up to products of homogeneous
functions of smaller degree it is a combination of generators.

## Main results

* `PositiveGradedBialgebra.exists_pointHom_eq`: the values.
-/

noncomputable section

universe v w u'

namespace PositiveGradedBialgebra

open HopfAlgebra

variable {k : Type*} [Field k] [CharZero k] {H : Type v} [CommRing H] [HopfAlgebra k H]
  {X : Type w} [AddCommGroup X] [DecidableEq X] {deg : X →+ ℤ} {𝒜 : X → Submodule k H}
  [GradedAlgebra 𝒜] {R : Type u'} [CommRing R] [Algebra k R]

/-- **A homogeneous function takes all values** if a tangent vector at the unit does not kill it. -/
theorem exists_pointHom_eq (hA : IsPositiveGrading deg 𝒜) {x : X} {h : H} (hh : h ∈ 𝒜 x)
    {δ : PointDerivation k H} (hδ : PointDerivation.toForm k H δ h = 1) (v : R) :
    ∃ g : Points k H R, pointHom g h = v := by
  obtain ⟨I, ⟨G⟩⟩ := exists_generators (k := k) 𝒜
  have hx : x ≠ 0 := by
    rintro rfl
    obtain ⟨c, rfl⟩ := Submodule.mem_one.mp (hA.zero_le hh)
    rw [Algebra.algebraMap_eq_smul_one, map_smul, PointDerivation.toForm_one, smul_zero] at hδ
    exact zero_ne_one hδ
  let g : Points k H R := (G.pointsEquiv hA).symm fun i =>
    if G.degree i = x then PointDerivation.toForm k H δ (G.elem i) • v else 0
  have hg (i) : pointHom g (G.elem i) = _ := congrFun (G.coord_pointsEquiv_symm hA _) i
  have hg1 : G.Agree (deg := deg) (deg x) g 1 := fun i hi => by
    rw [G.coord_one hA]
    exact (hg i).trans (if_neg fun h => hi.ne (congrArg deg h))
  obtain ⟨d, hd, s, hs, rfl⟩ := Submodule.mem_sup.1 (G.le_sup x hx hh)
  have hd' : d ∈ LinearMap.ker (pointHom g).toLinearMap ⊓
      LinearMap.ker (PointDerivation.toForm k H δ) := by
    refine Submodule.span_le.2 ?_ hd
    rintro _ ⟨y, z, hyz, hy, hz, a, ha, b, hb, rfl⟩
    refine ⟨?_, by simp [PointDerivation.toForm_mul, hA.counit_eq_zero hy ha,
      hA.counit_eq_zero hz hb]⟩
    by_cases hb0 : b = 0
    · simp [hb0]
    have := hA.deg_pos hz hb hb0
    change pointHom g (a * b) = 0
    rw [map_mul, hg1.eq_of_mem G hA (x := y) (by rw [← hyz, map_add]; omega) ha, pointHom_one,
      hA.counit_eq_zero hy ha, map_zero, zero_mul]
  have hs' : s ∈ LinearMap.eqLocus (pointHom g).toLinearMap
      (LinearMap.toSpanSingleton k R v ∘ₗ PointDerivation.toForm k H δ) := by
    refine Submodule.span_le.2 ?_ hs
    rintro _ ⟨i, hi, rfl⟩
    exact (hg i).trans (if_pos hi)
  rw [map_add, hd'.2, zero_add] at hδ
  exact ⟨g, (map_add _ _ _).trans ((congrArg₂ (· + ·) hd'.1 (hs'.trans
    (congrArg (· • v) hδ))).trans (by rw [zero_add, one_smul]))⟩

end PositiveGradedBialgebra
