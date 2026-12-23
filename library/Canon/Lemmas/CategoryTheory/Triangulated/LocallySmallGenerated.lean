import Canon.Lemmas.CategoryTheory.Triangulated.CompactLocalizing

/-!
# Compact generators with small sets of maps give small sets of maps

In a triangulated category with coproducts the objects from all whose shifts the maps to a given
object form small sets make up a triangulated subcategory closed under coproducts.  So if the
shifts of a small detecting family of compact objects have small sets of maps to every object,
all sets of maps are small (compare Neeman, *Triangulated categories*, Theorem 8.3.3).

## Main results

* `CategoryTheory.Triangulated.CompactLocalizing.locallySmall_of_compact_generators`: the
  statement.
-/

universe w v u

open CategoryTheory Limits Pretriangulated
open scoped ZeroObject

namespace CategoryTheory.Triangulated.CompactLocalizing

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [HasZeroObject C] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The maps out of the middle object of a distinguished triangle form a small set if those out
of the outer two do. -/
theorem small_hom_of_distinguished (T : Triangle C) (hT : T ∈ distTriang C) (b : C)
    [Small.{w} (T.obj₁ ⟶ b)] [Small.{w} (T.obj₃ ⟶ b)] : Small.{w} (T.obj₂ ⟶ b) := by
  let R := {r : T.obj₁ ⟶ b // ∃ f : T.obj₂ ⟶ b, T.mor₁ ≫ f = r}
  have : Small.{w} R := small_of_injective Subtype.val_injective
  refine small_of_surjective (f := fun p : R × (T.obj₃ ⟶ b) => p.1.2.choose + T.mor₂ ≫ p.2)
    fun f => ?_
  let r : R := ⟨T.mor₁ ≫ f, f, rfl⟩
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ T hT (f - r.2.choose)
    (by rw [Preadditive.comp_sub, r.2.choose_spec, sub_self])
  exact ⟨(r, g), by dsimp only; rw [← hg, add_sub_cancel]⟩

variable [IsTriangulated C] [HasCoproducts.{w} C]

/-- **Small sets of maps from compact generators give small sets of maps.** -/
theorem locallySmall_of_compact_generators {ι : Type w} (G : ι → C)
    [∀ (i : ι) (n : ℤ) (Y : C), Small.{w} ((G i)⟦n⟧ ⟶ Y)]
    (hc : ∀ (i : ι) (n : ℤ), finitelySupported.{w} C ((G i)⟦n⟧))
    (hgen : ∀ X : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ X), f = 0) → IsZero X) :
    LocallySmall.{w} C := by
  refine ⟨fun a b => ?_⟩
  let Q : ObjectProperty C := fun X => ∀ n : ℤ, Small.{w} (X⟦n⟧ ⟶ b)
  have hmap : ∀ {X Y : C} (_ : X ≅ Y), Small.{w} (X ⟶ b) → Small.{w} (Y ⟶ b) := fun e _ =>
    small_map (e.homCongr (Iso.refl b)).symm
  have : Q.IsClosedUnderIsomorphisms :=
    ⟨fun e hX n => hmap ((shiftFunctor C n).mapIso e) (hX n)⟩
  have : Q.IsTriangulated :=
    { exists_zero := ⟨0, isZero_zero C, fun n =>
        have hz : IsZero ((0 : C)⟦n⟧) := Functor.map_isZero _ (isZero_zero C)
        have : Subsingleton ((0 : C)⟦n⟧ ⟶ b) := ⟨fun f g => hz.eq_of_src f g⟩
        small_subsingleton _⟩
      isStableUnderShiftBy := fun m => ⟨fun X hX n =>
        hmap ((shiftFunctorAdd C m n).app X) (hX (m + n))⟩
      toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ n => by
        let T' := (Triangle.shiftFunctor C n).obj T
        have : Small.{w} (T'.obj₁ ⟶ b) := h₁ n
        have : Small.{w} (T'.obj₃ ⟶ b) := h₃ n
        exact small_hom_of_distinguished T' (Triangle.shift_distinguished T hT n) b }
  have : ∀ J : Type w, Q.IsClosedUnderColimitsOfShape (Discrete J) := fun J =>
    ⟨fun X ⟨p⟩ n => by
      let hl := isColimitOfPreserves (shiftFunctor C n) p.isColimit
      have := fun j => p.prop_diag_obj j n
      exact small_of_injective
        (f := fun (g : X⟦n⟧ ⟶ b) (j : Discrete J) => (p.ι.app j)⟦n⟧' ≫ g)
        fun g g' h => hl.hom_ext fun j => congrFun h j⟩
  exact hmap ((shiftFunctorZero C ℤ).app a) (prop_of_compact_generators_of_small Q G hc
    (fun i n => inferInstance) hgen a 0)

end CategoryTheory.Triangulated.CompactLocalizing
