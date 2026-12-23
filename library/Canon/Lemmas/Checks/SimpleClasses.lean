/-
The classes of the simple objects as the indecomposable classes of objects.
-/
import Canon.Lemmas.Grothendieck.Fusion

/-!
# The classes of the simple objects in the Grothendieck ring

The Grothendieck group of a category is free on the classes of the simple objects.  These classes
are determined by which elements are classes of objects: they are the nonzero ones that are not the
sum of two nonzero ones.

* `Checks.SimpleClasses.mem_simpleClasses_iff`: this description of
  `TensorCat.GrothendieckRing.simpleClasses`.
* `Checks.SimpleClasses.image_simpleClasses`: an additive isomorphism of Grothendieck rings that
  preserves classes of objects preserves classes of simple objects.
-/

universe w v u v' u'

namespace Checks.SimpleClasses

open CategoryTheory TensorCat TensorCat.GrothendieckRing

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultitensor k C] [IsSemisimple C]

include k

/-- There is an additive function on the Grothendieck ring that is `1` on the classes of simple
objects and positive on the other nonzero classes of objects: the length. -/
theorem exists_length : ∃ L : GrothendieckRing C →+ ℤ, (∀ x ∈ simpleClasses C, L x = 1) ∧
    ∀ X : C, 0 ≤ L (mk X) ∧ (L (mk X) = 0 → (mk X : GrothendieckRing C) = 0) := by
  obtain ⟨b, hb⟩ := exists_basis_range_eq_simpleClasses k (C := C)
  let L : GrothendieckRing C →+ ℤ := (b.constr ℤ fun _ ↦ (1 : ℤ)).toAddMonoidHom
  have hL : ∀ x ∈ simpleClasses C, L x = 1 := by
    intro x hx
    obtain ⟨i, rfl⟩ := hb.symm ▸ hx
    exact b.constr_basis ℤ _ i
  refine ⟨L, hL, fun X ↦ ?_⟩
  have hX : (mk X : GrothendieckRing C) ∈ AddSubmonoid.closure (simpleClasses C) := by
    have h := IsLocallyFinite.hasFiniteLength (k := k) X
    obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    subst hab
    exact mk_mem_closure_simpleClasses h
  refine AddSubmonoid.closure_induction (motive := fun x _ ↦ 0 ≤ L x ∧ (L x = 0 → x = 0))
    (fun x hx ↦ ?_) (by simp) (fun x y _ _ hx hy ↦ ?_) hX
  · simp [hL x hx]
  · refine ⟨by rw [map_add]; exact add_nonneg hx.1 hy.1, fun h ↦ ?_⟩
    rw [map_add] at h
    obtain ⟨hx0, hy0⟩ := (add_eq_zero_iff_of_nonneg hx.1 hy.1).1 h
    rw [hx.2 hx0, hy.2 hy0, add_zero]

/-- The classes of the simple objects are the nonzero classes of objects that are not the sum of
two nonzero classes of objects. -/
theorem mem_simpleClasses_iff {x : GrothendieckRing C} :
    x ∈ simpleClasses C ↔ x ∈ Set.range (mk : C → GrothendieckRing C) ∧ x ≠ 0 ∧
      ∀ y ∈ Set.range (mk : C → GrothendieckRing C),
        ∀ z ∈ Set.range (mk : C → GrothendieckRing C), y + z = x → y = 0 ∨ z = 0 := by
  obtain ⟨L, hL, hpos⟩ := exists_length k (C := C)
  constructor
  · intro hx
    have h1 := hL x hx
    obtain ⟨X, hX, rfl⟩ := hx
    refine ⟨⟨X, rfl⟩, fun h0 ↦ by simp [h0] at h1, ?_⟩
    rintro _ ⟨Y, rfl⟩ _ ⟨Z, rfl⟩ h
    rw [← h, map_add] at h1
    have hY := hpos Y
    have hZ := hpos Z
    by_contra! hne
    have hY' : L (mk Y) ≠ 0 := fun h ↦ hne.1 (hY.2 h)
    have hZ' : L (mk Z) ≠ 0 := fun h ↦ hne.2 (hZ.2 h)
    omega
  · rintro ⟨⟨X, rfl⟩, h0, h⟩
    obtain ⟨Y, Z, hZ, hYZ⟩ : ∃ Y Z : C, Simple Z ∧ mk Y + mk Z = (mk X : GrothendieckRing C) := by
      have hX := IsLocallyFinite.hasFiniteLength (k := k) X
      obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := C)
      subst hab
      cases hX with
      | zero _ hX => exact (h0 (mk_eq_zero_of_isZero hX)).elim
      | step i p w _ hp _ hZ =>
        exact ⟨_, _, hZ, (mk_eq_add_of_mono_of_isColimit i p w hp.some).symm⟩
    obtain hY | hZ0 := h _ ⟨Y, rfl⟩ _ ⟨Z, rfl⟩ hYZ
    · exact ⟨Z, hZ, by rw [← hYZ, hY, zero_add]⟩
    · simpa [hZ0] using hL _ ⟨Z, hZ, rfl⟩

/-- An additive isomorphism of Grothendieck rings that preserves the classes of objects preserves
the classes of simple objects. -/
theorem image_simpleClasses {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [IsMultitensor k D] [IsSemisimple D]
    (e : GrothendieckRing C ≃+ GrothendieckRing D)
    (he : e '' Set.range (mk : C → GrothendieckRing C) = Set.range (mk : D → GrothendieckRing D)) :
    e '' simpleClasses C = simpleClasses D := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [e.injective.mem_set_image, mem_simpleClasses_iff k, mem_simpleClasses_iff k, ← he,
    e.injective.mem_set_image]
  simp [← map_add]

end Checks.SimpleClasses
