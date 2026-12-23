import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.NonzeroDModule
import Canon.Lemmas.DerivedGeometry.TwoPointSheaves
import Canon.Lemmas.FurtherNotions.PerfectStacks.ModulesStable

/-!
# D-modules on two points

A D-module on two points is a pair of D-modules on the point, its pullbacks to the two points.  So
there is one which is zero at one point and not at the other.

## Main results

* `DerivedGeometry.Prestack.exists_underlyingPullback_deRham_sect_eq`: the D-modules on two points.
* `DerivedGeometry.Prestack.exists_isZeroVertex_pullback_sect`: one that is zero at one point alone.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- Every simplex of points of the de Rham prestack of two points is one of that of the point, named
by exactly one of them. -/
theorem bijective_points_deRham_sect (n : SimplexCategoryᵒᵖ) :
    Function.Bijective fun p : Σ _ : ULift.{u + 1} Bool, (deRham (point k)).points.obj n =>
      (Hom.points (deRhamMap (twoPointPrestack.sect k p.1.down))).app n p.2 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨b, ⟨⟨x, A⟩, hx⟩⟩ ⟨c, ⟨⟨y, B⟩, hy⟩⟩ h
    obtain rfl : A = B := congrArg (fun z => z.1.2) h
    have h₁ : (⟨b, x⟩ : Σ _ : ULift.{u + 1} Bool, (point k).points.obj n) = ⟨c, y⟩ :=
      (LanglandsTheory.RankOne.bijective_points_sect n).1 (congrArg (fun z => z.1.1) h)
    cases h₁
    rfl
  · rintro ⟨⟨x, A⟩, hx⟩
    obtain ⟨⟨b, x'⟩, rfl⟩ := (LanglandsTheory.RankOne.bijective_points_sect n).2 x
    exact ⟨⟨b, ⟨(x', A), hx⟩⟩, rfl⟩

variable [Algebra ℚ k]

/-- **D-modules on two points are pairs of D-modules on the point.** -/
theorem exists_underlyingPullback_deRham_sect_eq
    (M : Bool → (DMod (point k) : SSet.{u + 1}) _⦋0⦌) :
    ∃ N : (DMod (twoPointPrestack k) : SSet.{u + 1}) _⦋0⦌, ∀ b,
      (underlyingPullback (deRhamMap (twoPointPrestack.sect k b))).app _ N = M b := by
  have hp : ∀ b, (qcohProj (deRham (point k))).app _ (M b).1 = InfinityCat.NFin.pt.{u + 1} 1 :=
    fun b => (InfinityCat.vertex_mem_fibre_iff _ _ _).1 (M b).2
  obtain ⟨y, hy, hy'⟩ := exists_pullback_eq
    (fun i : ULift.{u + 1} Bool => deRhamMap (twoPointPrestack.sect k i.down))
    bijective_points_deRham_sect _ (InfinityCat.NFin.pt.{u + 1} 1) (fun i => (M i.down).1)
    fun i => hp i.down
  exact ⟨⟨y, (InfinityCat.vertex_mem_fibre_iff _ _ _).2 hy⟩, fun b => Subtype.ext (hy' ⟨b⟩)⟩

/-- There is a zero D-module on the point. -/
theorem exists_isZeroVertex_dmod_point :
    ∃ M : (DMod (point k) : SSet.{u + 1}) _⦋0⦌, IsZeroVertex (DMod (point k) : SSet.{u + 1}) M := by
  obtain ⟨-, -, e, ⟨hA, hB, G, h₁, h₂⟩, -⟩ :=
    exists_isEquivalence_dmod_point (isCoCartesianFibration_moduleFamilyProj k)
  have hG : InfinityCat.IsEquivalence G := ⟨hB, hA, _, h₂.symm, h₁.symm⟩
  obtain ⟨z, hz⟩ :=
    (FurtherNotions.PerfectModules.isStableCategory_moduleCategory (groundSemifree k)).exists_zero
  exact ⟨_, hG.isZeroVertex_app hz⟩

/-- **On two points there is a D-module with zero pullback to one point** and non-zero pullback to
the other. -/
theorem exists_isZeroVertex_pullback_sect [Nontrivial k] (b : Bool) :
    ∃ N : (DMod (twoPointPrestack k) : SSet.{u + 1}) _⦋0⦌,
      IsZeroVertex (DMod (point k) : SSet.{u + 1})
          ((underlyingPullback (deRhamMap (twoPointPrestack.sect k b))).app _ N) ∧
        ¬ IsZeroVertex (DMod (point k) : SSet.{u + 1})
          ((underlyingPullback (deRhamMap (twoPointPrestack.sect k !b))).app _ N) := by
  obtain ⟨M₀, h₀⟩ := exists_isZeroVertex_dmod_point (k := k)
  obtain ⟨M₁, h₁⟩ := exists_not_isZeroVertex_dmod_point k
  obtain ⟨N, hN⟩ := exists_underlyingPullback_deRham_sect_eq fun c => if c = b then M₀ else M₁
  refine ⟨N, ?_, ?_⟩
  · rw [hN, if_pos rfl]
    exact h₀
  · rw [hN, if_neg (by simp)]
    exact h₁

end DerivedGeometry.Prestack

end
