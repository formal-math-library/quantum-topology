import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.TStructure.Basic

/-!
# Triangulated functors that are fully faithful in low degrees

Let `t` be a t-structure on a triangulated category and `L` a triangulated functor. Many functors
are fully faithful only for maps from objects in low degrees, for example the inverse image along a
map with highly connected fibres. This file defines the condition for maps to a given object and
proves that it passes to shifts and extensions.

## Main definition

* `CategoryTheory.Triangulated.TStructure.IsFullUpTo t L m K`: the functor is bijective on the maps
  to `K` from objects in degrees at most `m`, and injective for degrees at most `m + 1`.

## Main results

* `CategoryTheory.Triangulated.TStructure.isFullUpTo_of_adjunction`: functors with a right adjoint.
* `CategoryTheory.Triangulated.TStructure.IsFullUpTo.shift`
* `CategoryTheory.Triangulated.TStructure.IsFullUpTo.ext₂`
* `CategoryTheory.Functor.exists_triangle_iso`: extensions of objects in the image of a triangulated
  functor.
-/

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Triangulated.TStructure

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C) (L : C ⥤ D)

/-- The functor `L` is fully faithful for maps to `K` up to degree `m`, if it is bijective on the
maps from the objects in degrees at most `m` and injective on the maps from the objects in degrees
at most `m + 1`. -/
structure IsFullUpTo (m : ℤ) (K : C) : Prop where
  surjective (X : C) (hX : t.IsLE X m) : Function.Surjective (L.map : (X ⟶ K) → _)
  injective (X : C) (hX : t.IsLE X (m + 1)) : Function.Injective (L.map : (X ⟶ K) → _)

variable {t L} {m : ℤ}

/-- The condition for a degree implies those for the smaller degrees. -/
theorem IsFullUpTo.of_le {m' : ℤ} {K : C} (h : t.IsFullUpTo L m K) (hm : m' ≤ m) :
    t.IsFullUpTo L m' K where
  surjective X hX := h.surjective X (t.isLE_of_le X m' m)
  injective X hX := h.injective X (t.isLE_of_le X (m' + 1) (m + 1))

/-- The condition passes to isomorphic objects. -/
theorem IsFullUpTo.of_iso {K K' : C} (h : t.IsFullUpTo L m K) (e : K ≅ K') :
    t.IsFullUpTo L m K' where
  surjective X hX f := by
    obtain ⟨g, hg⟩ := h.surjective X hX (f ≫ L.map e.inv)
    exact ⟨g ≫ e.hom, by simp [hg, ← L.map_comp]⟩
  injective X hX f g hfg := by
    have := h.injective X hX (a₁ := f ≫ e.inv) (a₂ := g ≫ e.inv) (by simp [hfg])
    simpa using this

/-- A functor with a right adjoint is fully faithful for maps to `K` up to degree `m`, if the cone
of the unit at `K` lies in higher degrees. -/
theorem isFullUpTo_of_adjunction [Preadditive D] [L.Additive] {R : D ⥤ C} (adj : L ⊣ R) {K Z : C}
    {p : R.obj (L.obj K) ⟶ Z} {δ : Z ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (adj.unit.app K) p δ ∈ distTriang C) (hZ : t.IsGE Z (m + 1)) :
    t.IsFullUpTo L m K where
  surjective X hX g := by
    obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₂ _ hT (adj.homEquiv _ _ g)
      (t.zero (Y := Z) _ m (m + 1))
    refine ⟨f, (adj.homEquiv _ _).injective (Eq.trans ?_ hf.symm)⟩
    exact (adj.homEquiv_unit _ _ _).trans (adj.unit.naturality f).symm
  injective X hX := by
    refine (injective_iff_map_eq_zero (L.mapAddHom (X := X) (Y := K))).2
      fun f (hf : L.map f = 0) ↦ ?_
    have := adj.right_adjoint_additive
    have h : f ≫ adj.unit.app K = 0 := (adj.unit.naturality f).trans (by simp [hf])
    obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) f h
    have : t.IsGE (Triangle.mk (adj.unit.app K) p δ).invRotate.obj₁ (m + 2) :=
      t.isGE_shift Z (m + 1) (-1) (m + 2)
    exact (congrArg (· ≫ _) (t.zero g (m + 1) (m + 2))).trans zero_comp

variable [HasShift D ℤ] [L.CommShift ℤ]

/-- The condition for a shift of an object. -/
theorem IsFullUpTo.shift {K : C} (h : t.IsFullUpTo L m K) (a m' : ℤ) (hm : a + m' = m) :
    t.IsFullUpTo L m' (K⟦a⟧) where
  surjective X hX f := by
    let e : (X⟦-a⟧)⟦a⟧ ≅ X := (shiftEquiv C a).counitIso.app X
    have := t.isLE_shift X m' (-a) m
    obtain ⟨g, hg⟩ := (shiftFunctor D a).map_surjective ((L.commShiftIso a).inv.app _ ≫
      L.map e.hom ≫ f ≫ (L.commShiftIso a).hom.app K)
    obtain ⟨g, rfl⟩ := h.surjective _ this g
    have h₁ : L.map ((shiftFunctor C a).map g) = L.map e.hom ≫ f := by
      rw [← cancel_mono ((L.commShiftIso a).hom.app K), Category.assoc]
      exact ((L.commShiftIso a).hom.naturality g).trans
        ((congrArg ((L.commShiftIso a).hom.app _ ≫ ·) hg).trans (Iso.hom_inv_id_app_assoc _ _ _))
    exact ⟨e.inv ≫ (shiftFunctor C a).map g, by
      rw [L.map_comp, h₁, ← L.map_comp_assoc, Iso.inv_hom_id]
      simp⟩
  injective X hX f g hfg := by
    let e : (X⟦-a⟧)⟦a⟧ ≅ X := (shiftEquiv C a).counitIso.app X
    have := t.isLE_shift X (m' + 1) (-a) (m + 1)
    obtain ⟨f', hf'⟩ := (shiftFunctor C a).map_surjective (e.hom ≫ f)
    obtain ⟨g', hg'⟩ := (shiftFunctor C a).map_surjective (e.hom ≫ g)
    have h₁ := (L.commShiftIso a).hom.naturality f'
    have h₂ := (L.commShiftIso a).hom.naturality g'
    dsimp at h₁ h₂
    rw [hf', L.map_comp, hfg, ← L.map_comp, ← hg', h₂, cancel_epi] at h₁
    have h₃ := h.injective _ this ((shiftFunctor D a).map_injective h₁)
    rw [← cancel_epi e.hom, ← hf', ← hg', h₃]

variable [Preadditive D] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [L.IsTriangulated]

/-- A zero object satisfies the condition in all degrees. -/
theorem isFullUpTo_of_isZero {K : C} (hK : IsZero K) : t.IsFullUpTo L m K where
  surjective _ _ _ := ⟨0, (L.map_isZero hK).eq_of_tgt _ _⟩
  injective _ _ _ _ _ := hK.eq_of_tgt _ _

/-- The second object of a distinguished triangle satisfies the condition if the others do. -/
theorem IsFullUpTo.ext₂ {T : Triangle C} (hT : T ∈ distTriang C) (h₁ : t.IsFullUpTo L m T.obj₁)
    (h₃ : t.IsFullUpTo L m T.obj₃) : t.IsFullUpTo L m T.obj₂ where
  surjective X hX f := by
    obtain ⟨c, hc⟩ := h₃.surjective X hX (f ≫ L.map T.mor₂)
    have h₁' : t.IsFullUpTo L (m - 1) (T.obj₁⟦(1 : ℤ)⟧) := h₁.shift 1 (m - 1) (by lia)
    have hc' : c ≫ T.mor₃ = 0 := h₁'.injective X (by simpa using hX) (by
      rw [L.map_comp, hc, Category.assoc, ← L.map_comp, comp_distTriang_mor_zero₂₃ _ hT, L.map_zero,
        comp_zero, L.map_zero])
    obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₃ _ hT c hc'
    obtain ⟨f', hf'⟩ := Triangle.coyoneda_exact₂ _ (L.map_distinguished _ hT) (f - L.map g)
      (by
        refine (Preadditive.sub_comp _ _ _).trans (sub_eq_zero.2 ?_)
        exact hc.symm.trans (L.map_comp _ _))
    obtain ⟨g', rfl⟩ := h₁.surjective X hX f'
    refine ⟨g + g' ≫ T.mor₁, ?_⟩
    rw [L.map_add, L.map_comp]
    exact (congrArg (L.map g + ·) hf'.symm).trans (add_sub_cancel _ _)
  injective X hX := by
    refine (injective_iff_map_eq_zero (L.mapAddHom (X := X) (Y := T.obj₂))).2
      fun g (hg : L.map g = 0) ↦ ?_
    obtain ⟨h, rfl⟩ := Triangle.coyoneda_exact₂ _ hT g
      (h₃.injective X hX (by rw [L.map_comp, hg, zero_comp, L.map_zero]))
    have hT' := inv_rot_of_distTriang _ hT
    have h₃' : t.IsFullUpTo L (m + 1) (T.invRotate.obj₁) := h₃.shift (-1) (m + 1) (by lia)
    obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₂ _ (L.map_distinguished _ hT') (L.map h)
      ((L.map_comp _ _).symm.trans hg)
    obtain ⟨f, rfl⟩ := h₃'.surjective X hX f
    obtain rfl : h = f ≫ T.invRotate.mor₁ := h₁.injective X hX (hf.trans (L.map_comp _ _).symm)
    exact (Category.assoc _ _ _).trans
      ((congrArg (f ≫ ·) (comp_distTriang_mor_zero₁₂ _ hT')).trans comp_zero)

end CategoryTheory.Triangulated.TStructure

/-- The second object of a distinguished triangle lies in the image of a triangulated functor, if
the other objects do and the functor is surjective on the maps between them. -/
theorem CategoryTheory.Functor.exists_triangle_iso {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D] (L : C ⥤ D) [L.CommShift ℤ] [L.IsTriangulated]
    {T : Triangle D} (hT : T ∈ distTriang D) {X Z : C} (e₁ : L.obj X ≅ T.obj₁)
    (e₃ : L.obj Z ≅ T.obj₃) (h : Function.Surjective (L.map : (Z ⟶ X⟦(1 : ℤ)⟧) → _)) :
    ∃ (Y : C) (f : X ⟶ Y) (g : Y ⟶ Z) (δ : Z ⟶ X⟦(1 : ℤ)⟧), Triangle.mk f g δ ∈ distTriang C ∧
      Nonempty (L.obj Y ≅ T.obj₂) := by
  obtain ⟨δ, hδ⟩ := h (e₃.hom ≫ T.mor₃ ≫ e₁.inv⟦(1 : ℤ)⟧' ≫ (L.commShiftIso (1 : ℤ)).inv.app X)
  obtain ⟨Y, f, g, hT'⟩ := distinguished_cocone_triangle₂ δ
  refine ⟨Y, f, g, δ, hT', ⟨Triangle.π₂.mapIso (isoTriangleOfIso₁₃ _ _ (L.map_distinguished _ hT')
    hT e₁ e₃ ?_)⟩⟩
  change (L.map δ ≫ (L.commShiftIso (1 : ℤ)).hom.app X) ≫ e₁.hom⟦(1 : ℤ)⟧' = e₃.hom ≫ T.mor₃
  simp [hδ, ← Functor.map_comp]
