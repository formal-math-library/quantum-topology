import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.Unique

/-!
# Functors with equivalent elements

The elements of a functor to sets form a simplicial set over the nerve of its source.  Functors are
isomorphic if their elements are equivalent over the source to the same simplicial set.

## Main results

* `InfinityCat.nonempty_iso_of_isEquivalenceOver_elements`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace InfinityCat

variable {C : Type (u + 1)} [Category.{u} C] {F G : C ⥤ Type u}

/-- Naturally equivalent maps over the base become equal in the elements of a functor. -/
theorem comp_eq_of_areNaturallyEquivalentOver_elements {Z N : SSet.{u + 1}} {p : N ⟶ nerve C}
    {f g : Z ⟶ N} (h : AreNaturallyEquivalentOver p f g) {e : N ⟶ nerve F.Elements}
    (he : e ≫ nerveMap (CategoryOfElements.π F) = p) : f ≫ e = g ≫ e := by
  obtain ⟨Φ, rfl, rfl, hΦ, -⟩ := h.exists_invertibleTransformation
  have := (ReducedPoints.isDiscreteLeftFibration_elements_small F).cylinder_eq (Φ ≫ e)
    ((Category.assoc _ _ _).trans ((congrArg (Φ ≫ ·) he).trans hΦ))
  rw [Category.assoc, Category.assoc, this, ι₀_fst_assoc, ι₁_fst_assoc]

/-- A transformation is determined by its effect on the nerves of elements. -/
theorem eq_id_of_nerveMap_elements {τ : F ⟶ F}
    (h : nerveMap (CategoryOfElements.map τ) = 𝟙 (nerve F.Elements : SSet.{u + 1})) : τ = 𝟙 F := by
  ext c x
  have := congrArg (fun v : ComposableArrows F.Elements 0 => v.obj 0)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌))
      (ComposableArrows.mk₀ (F.elementsMk c x)))
  exact eq_of_heq (Sigma.mk.inj this).2

/-- Functors whose elements are identified with the same simplicial set are isomorphic. -/
theorem nonempty_iso_of_isEquivalenceOver_elements {N : SSet.{u + 1}} {p : N ⟶ nerve C}
    {e : N ⟶ nerve F.Elements} {e' : N ⟶ nerve G.Elements}
    (he : IsEquivalenceOver p (nerveMap (CategoryOfElements.π F)) e)
    (he' : IsEquivalenceOver p (nerveMap (CategoryOfElements.π G)) e') : Nonempty (F ≅ G) := by
  obtain ⟨h, g, hg, h₁, h₂⟩ := he
  obtain ⟨h', g', hg', h₁', h₂'⟩ := he'
  obtain ⟨τ, hτ⟩ := exists_natTrans_nerveMap_elements (g ≫ e') (by rw [Category.assoc, h', hg])
  obtain ⟨τ', hτ'⟩ := exists_natTrans_nerveMap_elements (g' ≫ e) (by rw [Category.assoc, h, hg'])
  refine ⟨⟨τ, τ', eq_id_of_nerveMap_elements ?_, eq_id_of_nerveMap_elements ?_⟩⟩
  · change nerveMap (CategoryOfElements.map τ) ≫ nerveMap (CategoryOfElements.map τ') = _
    rw [← hτ, ← hτ', Category.assoc, ← Category.assoc e',
      ← comp_eq_of_areNaturallyEquivalentOver_elements h₁' h, Category.id_comp]
    exact comp_eq_of_areNaturallyEquivalentOver_elements h₂ (Category.id_comp _)
  · change nerveMap (CategoryOfElements.map τ') ≫ nerveMap (CategoryOfElements.map τ) = _
    rw [← hτ, ← hτ', Category.assoc, ← Category.assoc e,
      ← comp_eq_of_areNaturallyEquivalentOver_elements h₁ h', Category.id_comp]
    exact comp_eq_of_areNaturallyEquivalentOver_elements h₂' (Category.id_comp _)

end InfinityCat
