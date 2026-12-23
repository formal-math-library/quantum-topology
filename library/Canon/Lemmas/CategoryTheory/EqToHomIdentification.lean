import Mathlib.CategoryTheory.EqToHom

/-!
# Morphisms that are identifications of equal objects

Composites and images of identifications are identifications, and any two with the same ends
agree; so are two composites with one common middle morphism between identifications.

## Main results

* `CategoryTheory.eq_of_exists_eqToHom`, `CategoryTheory.exists_eqToHom_comp`,
  `CategoryTheory.exists_eqToHom_map`, `CategoryTheory.exists_eqToHom_inv`: identifications.
* `CategoryTheory.comp_eq_comp_of_eqToHom_sandwich`, `CategoryTheory.eqToHom_conj_trans`: the
  common middle morphism.
-/

namespace CategoryTheory

variable {C : Type*} [Category C] {D : Type*} [Category D]

/-- Two identifications with the same ends agree. -/
theorem eq_of_exists_eqToHom {x y : C} {f g : x ⟶ y} (hf : ∃ e, f = eqToHom e)
    (hg : ∃ e, g = eqToHom e) : f = g := by
  obtain ⟨_, rfl⟩ := hf
  obtain ⟨_, rfl⟩ := hg
  rfl

/-- A composite of identifications is one. -/
theorem exists_eqToHom_comp {x y z : C} {f : x ⟶ y} {g : y ⟶ z} (hf : ∃ e, f = eqToHom e)
    (hg : ∃ e, g = eqToHom e) : ∃ e, f ≫ g = eqToHom e := by
  obtain ⟨e, rfl⟩ := hf
  obtain ⟨e', rfl⟩ := hg
  exact ⟨e.trans e', eqToHom_trans _ _⟩

/-- The image of an identification is one. -/
theorem exists_eqToHom_map (F : C ⥤ D) {x y : C} {f : x ⟶ y} (hf : ∃ e, f = eqToHom e) :
    ∃ e, F.map f = eqToHom e := by
  obtain ⟨e, rfl⟩ := hf
  exact ⟨congrArg F.obj e, eqToHom_map _ _⟩

/-- The inverse of an identification is one. -/
theorem exists_eqToHom_inv {x y : C} {i : x ≅ y} (hi : ∃ e, i.hom = eqToHom e) :
    ∃ e, i.inv = eqToHom e := by
  obtain ⟨e, he⟩ := hi
  refine ⟨e.symm, ?_⟩
  rw [← cancel_epi i.hom, i.hom_inv_id, he, eqToHom_trans, eqToHom_refl]

/-- Composites with the same middle morphism between identifications agree. -/
theorem comp_eq_comp_of_eqToHom_sandwich {x y z w y' z' p q : C} {f : x ⟶ y} {g : y ⟶ z}
    {k : z ⟶ w} {f' : x ⟶ y'} {g' : y' ⟶ z'} {r : z' ⟶ w} (d : p ⟶ q)
    (hf : ∃ a b, f = eqToHom a ≫ d ≫ eqToHom b) (hg : ∃ e, g = eqToHom e)
    (hk : ∃ e, k = eqToHom e) (hf' : ∃ e, f' = eqToHom e) (hg' : ∃ e, g' = eqToHom e)
    (hr : ∃ a b, r = eqToHom a ≫ d ≫ eqToHom b) :
    f ≫ g ≫ k = f' ≫ g' ≫ r := by
  obtain ⟨_, _, rfl⟩ := hf
  obtain ⟨_, rfl⟩ := hg
  obtain ⟨_, rfl⟩ := hk
  obtain ⟨_, rfl⟩ := hf'
  obtain ⟨_, rfl⟩ := hg'
  obtain ⟨_, _, rfl⟩ := hr
  simp

/-- Two morphisms that agree with one middle morphism between identifications agree between
identifications. -/
theorem eqToHom_conj_trans {x y z p q p' q' : C} {f : x ⟶ y} {g : y ⟶ z} {r : p' ⟶ q'}
    {d : p ⟶ q} {a : x = p} {b : q = y} {a' : p' = p} {b' : q = q'} {c : y = z}
    (hf : f = eqToHom a ≫ d ≫ eqToHom b) (hr : r = eqToHom a' ≫ d ≫ eqToHom b')
    (hg : g = eqToHom c) : ∃ e e', f ≫ g = eqToHom e ≫ r ≫ eqToHom e' :=
  ⟨a.trans a'.symm, b'.symm.trans (b.trans c), by subst_vars; simp⟩

/-- A composite of transformations is an identification where both are. -/
theorem exists_eqToHom_comp_app {F G H : C ⥤ D} (α : F ⟶ G) (β : G ⟶ H) (x : C)
    (hα : ∃ e, α.app x = eqToHom e) (hβ : ∃ e, β.app x = eqToHom e) :
    ∃ e, (α ≫ β).app x = eqToHom e :=
  exists_eqToHom_comp hα hβ

/-- A composite of transformations, the second an identification, agrees with the first between
identifications. -/
theorem eqToHom_conj_trans_app {F G H : C ⥤ D} (α : F ⟶ G) (β : G ⟶ H) (x : C) {p q p' q' : D}
    {d : p ⟶ q} {r : p' ⟶ q'} (hα : ∃ a b, α.app x = eqToHom a ≫ d ≫ eqToHom b)
    (hr : ∃ a b, r = eqToHom a ≫ d ≫ eqToHom b) (hβ : ∃ e, β.app x = eqToHom e) :
    ∃ e e', (α ≫ β).app x = eqToHom e ≫ r ≫ eqToHom e' := by
  obtain ⟨_, _, hα⟩ := hα
  obtain ⟨_, _, hr⟩ := hr
  obtain ⟨_, hβ⟩ := hβ
  exact eqToHom_conj_trans hα hr hβ

end CategoryTheory
