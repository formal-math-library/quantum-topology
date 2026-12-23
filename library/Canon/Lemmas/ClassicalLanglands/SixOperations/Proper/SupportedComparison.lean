import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.PointComparison
import Canon.Lemmas.ClassicalLanglands.SixOperations.SectionCriterion
import Mathlib.CategoryTheory.Adjunction.Restrict

/-!
# The point criterion on supported objects

On the objects vanishing on an open `U` of `X`, a natural transformation between functors
isomorphic to `g_*` is invertible as soon as it is at the direct images from the points outside
`U`: these points detect the supported objects, and the inclusion of these has a left adjoint.

## Main results

* `ClassicalLanglands.ProperComparison.Operations.isIso_of_points`
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry

noncomputable section

namespace ClassicalLanglands.ProperComparison.Operations

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)
  {X Y : SmoothVariety k}

/-- The direct image from a point outside an open vanishes on it. -/
theorem vanishesOn_push_point {U : X.obj.left.Opens} (x : point ⟶ X)
    (hx : pointImage x ∉ U) (N : H point) : O.vanishesOn X U ((O.push x).obj N) :=
  O.vanishesOn_push x <| O.vanishesOn_mono (U := ⊥)
    (fun p hp => by rw [Subsingleton.elim p default] at hp; exact (hx hp).elim) (O.vanishesOn_bot N)

/-- **The point criterion.** -/
theorem isIso_of_points {U : X.obj.left.Opens} (g : X ⟶ Y)
    {F G : (O.vanishesOn X U).FullSubcategory ⥤ H Y}
    (eF : F ≅ (O.vanishesOn X U).ι ⋙ O.push g) (eG : G ≅ (O.vanishesOn X U).ι ⋙ O.push g)
    (τ : F ⟶ G)
    (h : ∀ (x : point ⟶ X) (hx : pointImage x ∉ U) (N : H point),
      IsIso (τ.app ⟨(O.push x).obj N, O.vanishesOn_push_point x hx N⟩)) :
    IsIso τ := by
  obtain ⟨L, ⟨aL⟩⟩ := O.exists_support_leftAdjoint U
  let P := O.vanishesOn X U
  let ι := {x : point ⟶ X // pointImage x ∉ U}
  let s : ι → H point ⥤ P.FullSubcategory := fun x =>
    P.lift (O.push x.1) (O.vanishesOn_push_point x.1 x.2)
  let adjS : ∀ x : ι, P.ι ⋙ O.star x.1 ⊣ s x := fun x =>
    (O.starAdj x.1).restrictFullyFaithful (iC := P.ι) (iD := 𝟭 _) P.fullyFaithfulι
      (Functor.FullyFaithful.id _) (Functor.rightUnitor _).symm (Iso.refl _)
  have : IsIso (τ ≫ eG.hom) := by
    refine ((O.starAdj g).comp aL).isIso_of_sections (τ ≫ eG.hom) ⟨eF⟩ adjS
      (fun x N => ?_) fun {A B} φ hφ => ?_
    · have := h x.1 x.2 N
      exact inferInstanceAs (IsIso (τ.app ⟨(O.push x.1).obj N, _⟩ ≫ eG.hom.app _))
    · obtain ⟨C, a, b, hT⟩ := distinguished_cocone_triangle φ.hom
      have hU : IsIso ((O.pull (openInclusion X U)).map φ.hom) :=
        ⟨0, ((L.obj _).property).eq_of_src _ _, ((L.obj _).property).eq_of_src _ _⟩
      have hC : IsZero C := O.isZero_of_point C fun x => by
        by_cases hx : pointImage x ∈ U
        · exact O.isZero_star_of_vanishesOn
            (Triangle.isZero₃_of_isIso₁ _ ((O.pull _).map_distinguished _ hT) hU) x
            fun p => by rw [Subsingleton.elim p default]; exact hx
        · exact Triangle.isZero₃_of_isIso₁ _ ((O.star x).map_distinguished _ hT) (hφ ⟨x, hx⟩)
      have : IsIso (P.ι.map φ) := (Triangle.isZero₃_iff_isIso₁ _ hT).1 hC
      exact isIso_of_reflects_iso φ P.ι
  exact IsIso.of_isIso_comp_right τ eG.hom

end ClassicalLanglands.ProperComparison.Operations
