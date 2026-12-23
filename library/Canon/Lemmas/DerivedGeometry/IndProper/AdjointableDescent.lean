import Canon.Lemmas.CategoryTheory.Triangulated.LeftAdjointDescent
import Canon.Lemmas.CategoryTheory.Triangulated.UniversalArrowDescent
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableCalculus

/-!
# Descent of universal left adjointability

Let the maps `g a : W a ⟶ X` be left adjointable over each affine point of the target of
`f : X ⟶ V`, with pullbacks that jointly detect zero sheaves, and let every `g a ≫ f` be
universally left adjointable.  Then so is `f`: on each fibre product the images of the left
adjoints of the pullbacks along the `g a` generate under triangles and coproducts, and on them
`f` has universal arrows kept by changes of the point.  The homotopy categories of sheaves
enter as triangulated categories with coproducts, on which pullbacks are exact and preserve
coproducts; neither compact generators nor small sets of maps are needed.

## Main results

* `DerivedGeometry.Prestack.IsUniversallyLeftAdjointable.of_forall_comp`: descent.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite Triangulated

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)] {X V : Prestack k}
  [∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
  [∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
  [∀ T : Prestack k, HasZeroObject (qcohHo.obj (op T))]
  [∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive]
  [∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T))]
  [∀ T : Prestack k, CategoryTheory.IsTriangulated (qcohHo.obj (op T))]
  [∀ T : Prestack k, HasCoproducts.{u} (qcohHo.obj (op T))]
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).CommShift ℤ]
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).IsTriangulated]
  [∀ {S T : Prestack k} (φ : S ⟶ T) (J : Type u),
    PreservesColimitsOfShape (Discrete J) (sheafPullback φ)]

/-- **Universal left adjointability descends**: `f` has it as soon as every `g a ≫ f` has it,
when the `g a` are left adjointable over the affine points of the target of `f` and pullbacks
along them jointly detect zero sheaves there. -/
theorem IsUniversallyLeftAdjointable.of_forall_comp {ι₀ : Type u} {W : ι₀ → Prestack k}
    {g : ∀ a, W a ⟶ X} {f : X ⟶ V}
    (hg : ∀ a (A : (animatedAlgebras k) _⦋0⦌) (t : Spec A ⟶ V),
      IsLeftAdjointableAt (g a) (fibreProduct.fst f t))
    (hcons : ∀ (A : (animatedAlgebras k) _⦋0⦌) (t : Spec A ⟶ V)
      (M : qcohHo.obj (op (fibreProduct f t))),
      (∀ a, IsZero ((sheafPullback (fibreProduct.mapLeft (f := g a ≫ f) (g a) rfl)).obj M)) →
        IsZero M)
    (hgf : ∀ a, IsUniversallyLeftAdjointable (g a ≫ f)) : IsUniversallyLeftAdjointable f := by
  simp only [isUniversallyLeftAdjointable_iff] at hgf ⊢
  have h₀ : ∀ {T : Prestack k} (t : T ⟶ V) a,
      sheafPullback (fibreProduct.toPathReplacement (g a ≫ f) t) =
        sheafPullback (fibreProduct.toPathReplacement f t) ⋙
          sheafPullback (fibreProduct.mapLeft (g a) rfl) := fun t a => by
    rw [← sheafPullback_comp, fibreProduct.mapLeft_toPathReplacement]
  have hR : ∀ (A : (animatedAlgebras k) _⦋0⦌) (t : Spec A ⟶ V) a,
      (sheafPullback (fibreProduct.mapLeft (g := t) (f := g a ≫ f) (g a) rfl)).IsRightAdjoint :=
    fun A t a => Functor.IsUniversalArrowTo.isRightAdjoint fun M => by
      obtain ⟨P, σ, hσ, -⟩ := (hg a A t).exists_universalArrow_mapLeft M
      exact ⟨P, σ, hσ⟩
  have hG : ∀ (A : (animatedAlgebras k) _⦋0⦌) (t : Spec A ⟶ V),
      (sheafPullback (fibreProduct.toPathReplacement f t)).IsRightAdjoint := fun A t => by
    have := hR A t
    refine Functor.isRightAdjoint_of_forall_comp.{u} _
      (fun a => Adjunction.ofIsRightAdjoint
        (sheafPullback (fibreProduct.mapLeft (g := t) (f := g a ≫ f) (g a) rfl)))
      (hcons A t) fun a M => ?_
    obtain ⟨N, η, hη, -⟩ := hgf a A t M
    rw [Functor.leftAdjointObjIsDefined_iff_exists_universal, ← h₀]
    exact ⟨N, η, hη⟩
  intro A t M
  have := hG A t
  have := hR A t
  let adjG := Adjunction.ofIsRightAdjoint (sheafPullback (fibreProduct.toPathReplacement f t))
  refine ⟨_, adjG.unit.app M, adjG.isUniversalArrowTo_unit M, fun A' r t' h => ?_⟩
  have := hG A' t'
  let adjG' := Adjunction.ofIsRightAdjoint (sheafPullback (fibreProduct.toPathReplacement f t'))
  exact adjG.isUniversalArrowTo_map_of_factors.{u} adjG'
    (sheafPullback_square (toPathReplacement_mapRight f r h).symm) (h₀ t) (h₀ t')
    (fun a => sheafPullback_square (fibreProduct.mapLeft_mapRight (g a) f r h).symm)
    (fun a => sheafPullback_square (toPathReplacement_mapRight (g a ≫ f) r h).symm) (hcons A t)
    (fun a X => by
      obtain ⟨P, σ, hσ, hk⟩ := (hg a A t).exists_universalArrow_mapLeft X
      exact ⟨P, σ, hσ, hk _ r t' h⟩)
    (fun a X => by
      obtain ⟨N, η, hη, hk⟩ := hgf a A t X
      exact ⟨N, η, hη, hk A' r t' h⟩)
    (adjG.isUniversalArrowTo_unit M)

end DerivedGeometry.Prestack
