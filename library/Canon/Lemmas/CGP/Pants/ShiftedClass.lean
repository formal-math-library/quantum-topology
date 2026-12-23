/-
A pants whose class does not vanish below the first axis.
-/
import Canon.Lemmas.AlgebraicTopology.CoboundaryClass
import Canon.Lemmas.CGP.Pants.Cobordism
import Canon.Lemmas.SingularCohomology.KroneckerOne

/-!
# The region of the pants with another compatible class

To the class of the longitude is added the coboundary class of the function which is `a` on the
left inner sphere and `0` elsewhere.  The restrictions to the three spheres and the values on
all loops stay the same, so the colours stay compatible; the value on every path from the base
point of the left inner sphere to that of the right one is a multiple of the degree of `V_0`
minus `a`.

## Main results

* `CGP.Pants.Model.shiftedCobordism`: the decorated cobordism with the shifted class.
* `CGP.Pants.Model.evalPath_shiftedCobordism`: its values on paths between the two inner base
  points.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB Set

noncomputable section

namespace CGP.Pants

variable {r : ℕ} [NeZero r]

namespace Model

variable (B : Model)

/-- The function which is `a` on the sphere of radius `1` around `(-2, 0, 0)` and `0`
elsewhere. -/
def leftValue (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (w : B.W.carrier) :
    ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
  if ((B.ι w).1 + 2) ^ 2 + (B.ι w).2.1 ^ 2 + (B.ι w).2.2 ^ 2 = 1 then a else 0

/-- The values of the function on the three spheres. -/
theorem leftValue_ends (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (x : (ClosedOrientedManifold.sphere 2).carrier) :
    B.leftValue a (B.W.inEnd (Sum.inl x)) = a ∧ B.leftValue a (B.W.inEnd (Sum.inr x)) = 0 ∧
      B.leftValue a (B.W.outEnd x) = 0 := by
  have h := sphere_sq x
  have h1 : x.1 0 ^ 2 ≤ 1 ^ 2 := by nlinarith
  have h2 := abs_le_of_sq_le_sq' h1 zero_le_one
  refine ⟨if_pos ?_, if_neg fun he => ?_, if_neg fun he => ?_⟩
  · rw [B.ι_inEnd_inl]
    simp only
    linear_combination h
  · rw [B.ι_inEnd_inr] at he
    simp only at he
    nlinarith [h2.1]
  · rw [B.ι_outEnd] at he
    simp only at he
    nlinarith [h2.1]

/-- Two points of a totally disconnected set which are joined within it are equal. -/
theorem eq_of_joined_of_isTotallyDisconnected {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsTotallyDisconnected S) (x y : S) (h : Joined x y) : x = y := by
  obtain ⟨γ⟩ := h
  have hp : IsPreconnected (Subtype.val '' range γ) :=
    ((isPreconnected_range γ.continuous).image _ continuous_subtype_val.continuousOn)
  refine Subtype.ext (hS _ (Subtype.coe_image_subset S _) hp ?_ ?_)
  · exact ⟨x, ⟨0, γ.source⟩, rfl⟩
  · exact ⟨y, ⟨1, γ.target⟩, rfl⟩

variable (r) in
/-- The class of the longitude shifted by the coboundary class of the function `leftValue`. -/
def shiftedClass (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    relativeCohomology ℤ ↥((B.graph r).support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (B.graph r).basePoints 1 :=
  B.cohomologyClass r + relativeCohomology.coboundaryClass ℤ
    (eq_of_joined_of_isTotallyDisconnected B.isTotallyDisconnected_basePoints)
    fun y => B.leftValue a y.1

/-- The shifted class has the values of the class of the longitude on the loops. -/
theorem evalLoop_shiftedClass (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    {y : ↥((B.graph r).support)ᶜ} (γ : Path y y) :
    relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ (B.shiftedClass r a) =
      relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
        (B.cohomologyClass r) := by
  rw [shiftedClass, map_add, relativeCohomology.evalLoop_coboundaryClass, add_zero]

/-- The shifted class restricts to the outgoing sphere as the class of the longitude does. -/
theorem map_outEndCompl_shiftedClass (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    {S : Set ↥(MarkedPoint.pt '' sphereMarks r 0)ᶜ} (hS : ∀ x y : S, Joined x y → x = y)
    (hf : MapsTo (B.outEndCompl r) S (B.graph r).basePoints) :
    relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (B.outEndCompl r) hf
        (B.shiftedClass r a) =
      relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (B.outEndCompl r) hf
        (B.cohomologyClass r) := by
  rw [shiftedClass, map_add, relativeCohomology.map_coboundaryClass ℤ hS,
    relativeCohomology.coboundaryClass_eq_zero ℤ hS, add_zero]
  intro x y _
  exact (B.leftValue_ends a x.1).2.2.trans (B.leftValue_ends a y.1).2.2.symm

/-- The shifted class restricts to the incoming spheres as the class of the longitude does. -/
theorem map_inEndCompl_shiftedClass (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    {S : Set ↥(MarkedPoint.pt '' (sphere r 0).sumMarks (sphere r 0))ᶜ}
    (hS : ∀ x y : S, Joined x y → x = y)
    (hf : MapsTo (B.inEndCompl r) S (B.graph r).basePoints) :
    relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (B.inEndCompl r) hf
        (B.shiftedClass r a) =
      relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (B.inEndCompl r) hf
        (B.cohomologyClass r) := by
  rw [shiftedClass, map_add, relativeCohomology.map_coboundaryClass ℤ hS,
    relativeCohomology.coboundaryClass_eq_zero ℤ hS, add_zero]
  intro x y hxy
  obtain ⟨γ⟩ := hxy
  -- a path stays in one of the two spheres
  have hp : IsPreconnected (range fun t => (γ t).1) :=
    isPreconnected_range (continuous_subtype_val.comp γ.continuous)
  show B.leftValue a (B.W.inEnd x.1) = B.leftValue a (B.W.inEnd y.1)
  have key : ∀ z z' : ((ClosedOrientedManifold.sphere 2).sum
      (ClosedOrientedManifold.sphere 2)).carrier, z ∈ (range fun t => (γ t).1) →
      z' ∈ (range fun t => (γ t).1) →
      B.leftValue a (B.W.inEnd z) = B.leftValue a (B.W.inEnd z') := by
    intro z z' hz hz'
    rcases Sum.isPreconnected_iff.1 hp with ⟨t, -, ht⟩ | ⟨t, -, ht⟩
    all_goals
      rw [ht] at hz hz'
      obtain ⟨w, -, rfl⟩ := hz
      obtain ⟨w', -, rfl⟩ := hz'
    · exact (B.leftValue_ends a w).1.trans (B.leftValue_ends a w').1.symm
    · exact (B.leftValue_ends a w).2.1.trans (B.leftValue_ends a w').2.1.symm
  exact key _ _ ⟨0, congrArg Subtype.val γ.source⟩ ⟨1, congrArg Subtype.val γ.target⟩

variable (r) in
/-- The region of the pants with the graph, the shifted class and the weight `0`. -/
def shiftedCobordism (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    DecoratedCobordism ((sphere r 0).sum (sphere r 0)) (sphere r 0) where
  toBordismB := B.W
  graph := B.graph r
  cohomologyClass := B.shiftedClass r a
  restrict_in := by
    obtain ⟨f, hf, hfx, h⟩ := B.restrict_in (r := r)
    obtain rfl : f = B.inEndCompl r := ContinuousMap.ext fun x => Subtype.ext (hfx x)
    exact ⟨_, hf, hfx, (B.map_inEndCompl_shiftedClass a
      (eq_of_joined_of_isTotallyDisconnected isTotallyDisconnected_sumBase) hf).trans h⟩
  restrict_out := by
    obtain ⟨f, hf, hfx, h⟩ := B.restrict_out (r := r)
    obtain rfl : f = B.outEndCompl r := ContinuousMap.ext fun x => Subtype.ext (hfx x)
    exact ⟨_, hf, hfx, (B.map_outEndCompl_shiftedClass a
      (eq_of_joined_of_isTotallyDisconnected fun t ht _ =>
        (subsingleton_preimage_range_const bottomPole).anti ht) hf).trans h⟩
  compatible ρ := by
    obtain ⟨p, u, v, y, γ, h1, h2, h3, h4⟩ := B.compatible (r := r) ρ
    have hp : p ∈ nhd := by simpa using h2 0 0 (by norm_num)
    rw [← B.evalLoop_shiftedClass a γ] at h4
    exact ⟨⟨p, hp⟩, p, u, v, y, γ, h1, h2, h3, h4⟩
  weight := 0
  admissible x hx := by
    have := B.connectedSpace
    rw [PreconnectedSpace.connectedComponent_eq_univ] at hx
    exact absurd (mem_range_self (f := B.W.inEnd) (Sum.inl bottomPole))
      (disjoint_left.1 hx (mem_univ _))

/-- The value of the shifted class on a path from the base point of the left inner sphere to the
base point of the right one is an integral multiple of the degree of `V_0`, minus `a`. -/
theorem evalPath_shiftedCobordism (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    {y₀ y₁ : ↥((B.graph r).support)ᶜ} (h₀ : y₀ ∈ (B.graph r).basePoints)
    (h₁ : y₁ ∈ (B.graph r).basePoints) (e₀ : y₀.1 = B.W.inEnd (Sum.inl bottomPole))
    (e₁ : y₁.1 = B.W.inEnd (Sum.inr bottomPole)) (γ : Path y₀ y₁) :
    ∃ n : ℤ, relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (B.graph r).basePoints h₀ h₁ γ (B.shiftedClass r a) =
      n • (sphereRightMark r).degree - a := by
  have hℓ : B.longitude r y₀ = B.longitude r y₁ :=
    (B.longitude_eq_of_neg (B.ι_basePoint h₀).1 (B.ι_basePoint h₀).2).trans
      (B.longitude_eq_of_neg (B.ι_basePoint h₁).1 (B.ι_basePoint h₁).2).symm
  refine ⟨Multiplicative.toAdd (Circle.fundamentalGroupEquiv (B.longitude r y₀)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((γ.map (B.longitude r).continuous).cast rfl hℓ)))), ?_⟩
  rw [shiftedClass, map_add, relativeCohomology.evalPath_coboundaryClass, e₀, e₁,
    (B.leftValue_ends a bottomPole).1, (B.leftValue_ends a bottomPole).2.1, zero_sub,
    ← sub_eq_add_neg, cohomologyClass, windingClassOn, relativeCohomology.evalPath_mk]
  refine congrArg (· - a) ?_
  change singularCochainMap ℤ _ 1 (B.longitude r) (circleCochain _ _)
    (SingularSimplex.ofPath γ) = _
  rw [singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath, ← circleCochain_ofPath,
    SingularSimplex.ofPath_cast]

end Model

end CGP.Pants
