/-
Tests for the braided category of states on the bounding circle.
-/
import Canon.HigherFusion.GappedBoundary.CircleValue.Discs
import Canon.Lemmas.CircleCore.Uniqueness.Braided
import Canon.Lemmas.CircleCore.Uniqueness.DiscStates
import Canon.Lemmas.FurtherNotions.CircleModels.LineComparisons

/-!
# Tests for the braided category of states on the bounding circle
-/

noncomputable section

namespace AdditionalLemmas.Discs

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion FurtherNotions.CircleModels CircleCore DiscFamily
open Published3 (IsInjectivelyFibrant)

universe v w v' w'

/-! ### The value of a field theory -/

section Values

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))
  (hR : IsInjectivelyFibrant (Functor.uncurry.obj R)) (hR' : IsSymmetricMonoidal R)
  {B : Type w} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

include h₀ hR hR'

/-- **The value is unique**: if `B` is the value of a theory at the bounding circle, the others are
the braided categories equivalent to `B`. -/
theorem nonempty_comparisons_iff {B' : Type w'} [Category.{v'} B'] [MonoidalCategory B']
    [BraidedCategory B'] (C : Comparisons f B) :
    Nonempty (Comparisons f B') ↔ ∃ (H : B ⥤ B') (_ : H.Braided), H.IsEquivalence :=
  ⟨fun ⟨C'⟩ => have ⟨H, h, h', _⟩ := exists_braided h₀ hR hR' C C'; ⟨H, h, h'⟩,
    fun ⟨H, _, _⟩ => ⟨C.comp H⟩⟩

/-- **States are the 2-morphisms from the identity of the unit to the value of the circle**, and
there is only one way to read them so. -/
theorem state_eq (C : Comparisons f B) (h : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))
    (e : (R.obj (0 : ℕ)).Obj) :
    let p := bordLoop boundingCircle hasEmptyEnds_boundingCircle
    C.unit = gammaBase R e (1 : ℕ) ∧
      C.source ≍ objMap (loopCellsToHom h e) (unitLoop (m := (1 : ℕ)) e) ∧
      C.target ≍ objMap (loopCellsToHom h e) (objMap (loopCellsMap f) p) ∧
      C.state ≍ (Fill.toTwoHom h e p : Fill f circle ⟶ _) := by
  obtain ⟨T⟩ := nonempty_states (f := f) h₀ hR hR'
  intro p
  let s : Fill f circle ⟶ _ := Fill.toTwoHom h e p
  have hs (k) : ∃ a, IsStrict (s.app k) a ∧ IsStrict a (SSet.Subcomplex.ι _) :=
    exists_isStrict_fillToTwoHom h e p k
  exact strict_eq T (fun k => SSet.Subcomplex.ι _) C.state_app hs

/-- **The objects of the value are the states** on the bounding circle, and its morphisms are the
classes of 3-morphisms between them. -/
theorem isEquivalence_states (C : Comparisons f B) :
    (hoCat.map C.state).IsEquivalence ∧ C.value.IsEquivalence := by
  obtain ⟨T⟩ := nonempty_states (f := f) h₀ hR hR'
  have := C.isEquivalence
  have := C.isEquivalence_value h₀ hR hR' T
  exact ⟨Functor.isEquivalence_of_comp_right _ C.functor, this⟩

/-- **Pairs of pants**: the tensor product of any two objects is the value of a state that comes
from two discs, one above the other. -/
theorem exists_pants (C : Comparisons f B) (X Y : B) :
    ∃ (v : Filled f 2 0 0) (r₁ r₂ r : Chain (Fill f circle) 0) (c₁ : Continuation f r₁)
      (c₂ : Continuation f r₂) (c : Continuation f r), IsPair v c₁ c₂ c ∧
        (∃ d, c₁.surface.discs = {d}) ∧ (∃ d, c₂.surface.discs = {d}) ∧
          Nonempty (C.value.obj (hoCat.mk r₁) ≅ X) ∧ Nonempty (C.value.obj (hoCat.mk r₂) ≅ Y) ∧
            Nonempty (C.value.obj (hoCat.mk r) ≅ X ⊗ Y) := by
  obtain ⟨T⟩ := nonempty_states (f := f) h₀ hR hR'
  have := C.isEquivalence_value h₀ hR hR' T
  obtain ⟨A, hA⟩ := exists_surfaces above fun j => by fin_cases j <;> exact ⟨_, rfl⟩
  obtain ⟨Z, hZ, hZA⟩ := hA A le_rfl
  obtain ⟨s, hs⟩ := ColouredSurfaces.exists_state (f := f) h₀ hR hR' hZA
    ![C.value.objPreimage X, C.value.objPreimage Y]
  obtain ⟨i₁⟩ := hs 0
  obtain ⟨i₂⟩ := hs 1
  let e₁ := C.value.mapIso i₁ ≪≫ C.value.objObjPreimageIso X
  let e₂ := C.value.mapIso i₂ ≪≫ C.value.objObjPreimageIso Y
  have h := isPair (hZ := hZ) (.inl isAbove_above) s
  exact ⟨_, _, _, _, _, _, _, h, ⟨_, (hZ _).discs_single.trans (Finset.coe_singleton _)⟩,
    ⟨_, (hZ _).discs_single.trans (Finset.coe_singleton _)⟩, ⟨e₁⟩, ⟨e₂⟩,
    ⟨(C.products.product h).symm ≪≫ (e₁ ⊗ᵢ e₂)⟩⟩

/-- **The braiding moves two discs round each other**: the braiding of any two objects compares the
orders of a disc to the right above another one. -/
theorem exists_braiding (C : Comparisons f B) (X Y : B) :
    ∃ (v : Filled f 2 0 0) (r₁ r₂ r : Chain (Fill f circle) 0) (c₁ : Continuation f r₁)
      (c₂ : Continuation f r₂) (c : Continuation f r) (h : IsPair v c₁ c₂ c)
      (h' : IsPair (v.fold ![2, 1]) c₂ c₁ c) (e₁ : X ≅ C.value.obj (hoCat.mk r₁))
      (e₂ : Y ≅ C.value.obj (hoCat.mk r₂)),
        (∃ d, c₁.surface.discs = {d}) ∧ (∃ d, c₂.surface.discs = {d}) ∧
          (β_ X Y).hom ≫ (e₂.hom ⊗ₘ e₁.hom) ≫ (C.products.product h').hom =
            (e₁.hom ⊗ₘ e₂.hom) ≫ (C.products.product h).hom := by
  obtain ⟨T⟩ := nonempty_states (f := f) h₀ hR hR'
  have := C.isEquivalence_value h₀ hR hR' T
  let F : DiscFamily 2 := ofEllipses ![(10, 200, 1, 1), (-10, -200, 1, 1)]
  obtain ⟨A, hA⟩ := exists_surfaces F fun j => by fin_cases j <;> exact ⟨_, rfl⟩
  obtain ⟨Z, hZ, hZA⟩ := hA A le_rfl
  obtain ⟨s, hs⟩ := ColouredSurfaces.exists_state (f := f) h₀ hR hR' hZA
    ![C.value.objPreimage X, C.value.objPreimage Y]
  obtain ⟨i₁⟩ := hs 0
  obtain ⟨i₂⟩ := hs 1
  have ha : IsAbove (F.discs 0 : Set ((ℝ × ℝ) × ℝ × ℝ)) (F.discs 1) :=
    isAbove_ofEllipses (by norm_num)
  have hl : IsLeftOf (F.discs 1 : Set ((ℝ × ℝ) × ℝ × ℝ)) (F.discs 0) :=
    isLeftOf_ofEllipses (by norm_num)
  have h₁ := (hZ (Pi.single 0 1)).discs_single
  have h₂ := (hZ (Pi.single 1 1)).discs_single
  rw [← h₁, ← h₂] at ha hl
  have h := isPair_fold s (σ := ![1, 2]) rfl (γ₁ := Pi.single 0 1) (γ₂ := Pi.single 1 1) (γ := 1)
    (by decide) (by decide) (by decide) (.inl ha)
  have h' := isPair_fold s (filled_fold_fold _ ![1, 2] ![2, 1])
    (γ₁ := Pi.single 1 1) (γ₂ := Pi.single 0 1) (γ := 1) (by decide) (by decide) (by decide)
    (.inr hl)
  refine ⟨_, _, _, _, _, _, _, h, h', (C.value.objObjPreimageIso X).symm ≪≫ C.value.mapIso i₁.symm,
    (C.value.objObjPreimageIso Y).symm ≪≫ C.value.mapIso i₂.symm,
    ⟨_, h₁.trans (Finset.coe_singleton _)⟩, ⟨_, h₂.trans (Finset.coe_singleton _)⟩, ?_⟩
  rw [← BraidedCategory.braiding_naturality_assoc, C.products.braiding h h' ha hl]

/-- **The unit is the state of a disc** without holes. -/
theorem exists_unit (C : Comparisons f B) :
    ∃ (r : Chain (Fill f circle) 0) (c : Continuation f r), c.surface.discs = ∅ ∧
      (c.chain.face 1).cell.1 ∈ (unitCells R _ _).obj _ ∧
        Nonempty (C.value.obj (hoCat.mk r) ≅ 𝟙_ B) :=
  have ⟨r, c, h, h'⟩ := exists_disc h₀ hR hR'
  ⟨r, c, h, h', (C.products.disc h h').map Iso.symm⟩

end Values

/-! ### The two lines -/

/-- **The braiding matters**: the two lines with another braiding, such as that of odd vector
spaces, have the same tensor product, but they are not the value at the circle. -/
theorem nonempty_lines_iff (b : ZMod 2 →+ ZMod 2 →+ ZMod 2) :
    Nonempty (Comparisons lineTheory (Labelled b)) ↔ b = 0 := by
  refine ⟨fun h => ?_, fun h => ⟨h ▸ lineComparisons⟩⟩
  obtain ⟨H, _, _⟩ := (nonempty_comparisons_iff nonempty_unique_gradedLines
    isInjectivelyFibrant_gradedLines isSymmetricMonoidal_gradedLines lineComparisons).1 h
  exact (eq_of_braided H).symm

/-- **All states count**: a single line is not the value at the circle. -/
theorem isEmpty_comparisons_point : IsEmpty (Comparisons lineTheory (Discrete PUnit.{1})) := by
  refine ⟨fun C => ?_⟩
  obtain ⟨H, _, _⟩ := (nonempty_comparisons_iff nonempty_unique_gradedLines
    isInjectivelyFibrant_gradedLines isSymmetricMonoidal_gradedLines lineComparisons).1 ⟨C⟩
  obtain ⟨f⟩ : Nonempty ((⟨0⟩ : Labelled (0 : ZMod 2 →+ ZMod 2 →+ ZMod 2)) ⟶ ⟨1⟩) :=
    ⟨H.preimage (eqToHom (Subsingleton.elim _ _))⟩
  exact absurd f.2 (by decide)

end AdditionalLemmas.Discs

end
