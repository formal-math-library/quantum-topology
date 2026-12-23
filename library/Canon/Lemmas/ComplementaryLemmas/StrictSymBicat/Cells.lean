/-
Cells of a bicategory together with their boundary.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymBicat.Monad.StrictMap

/-!
# Cells with their boundary

Two cells of a bicategory whose boundaries are equal only by a proof are compared as cells together
with their boundary.  The operations of the bicategory carry equal cells to equal cells, composition
with the identity between equal 1-cells does not change a 2-cell, and a strict pseudofunctor keeps
the operations.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace ComplementaryLemmas

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b c d a' b' c' d' : B}

theorem cell₁_inj {f g : a ⟶ b} (h : cell₁ f = cell₁ g) : f = g := by
  simpa using h

theorem cell₂_inj {f g : a ⟶ b} {η θ : f ⟶ g} (h : cell₂ η = cell₂ θ) : η = θ := by
  simpa using h

theorem cell₁_src {f : a ⟶ b} {f' : a' ⟶ b'} (h : cell₁ f = cell₁ f') : a = a' :=
  congrArg (fun c => c.1) h

theorem cell₁_tgt {f : a ⟶ b} {f' : a' ⟶ b'} (h : cell₁ f = cell₁ f') : b = b' :=
  congrArg (fun c => c.2.1) h

theorem cell₂_src {f g : a ⟶ b} {f' g' : a' ⟶ b'} {η : f ⟶ g} {η' : f' ⟶ g'}
    (h : cell₂ η = cell₂ η') : cell₁ f = cell₁ f' :=
  congrArg (fun c => cell₁ c.2.2.1) h

theorem cell₂_tgt {f g : a ⟶ b} {f' g' : a' ⟶ b'} {η : f ⟶ g} {η' : f' ⟶ g'}
    (h : cell₂ η = cell₂ η') : cell₁ g = cell₁ g' :=
  congrArg (fun c => cell₁ c.2.2.2.1) h

theorem cell₁_comp {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'}
    (hf : cell₁ f = cell₁ f') (hg : cell₁ g = cell₁ g') : cell₁ (f ≫ g) = cell₁ (f' ≫ g') := by
  obtain rfl := cell₁_src hf
  obtain rfl := cell₁_tgt hf
  obtain rfl := cell₁_tgt hg
  rw [cell₁_inj hf, cell₁_inj hg]

theorem cell₂_comp {f g h : a ⟶ b} {f' g' h' : a' ⟶ b'} {η : f ⟶ g} {θ : g ⟶ h} {η' : f' ⟶ g'}
    {θ' : g' ⟶ h'} (hη : cell₂ η = cell₂ η') (hθ : cell₂ θ = cell₂ θ') :
    cell₂ (η ≫ θ) = cell₂ (η' ≫ θ') := by
  obtain rfl := cell₁_src (cell₂_src hη)
  obtain rfl := cell₁_tgt (cell₂_src hη)
  obtain rfl := cell₁_inj (cell₂_src hη)
  obtain rfl := cell₁_inj (cell₂_tgt hη)
  obtain rfl := cell₁_inj (cell₂_tgt hθ)
  rw [cell₂_inj hη, cell₂_inj hθ]

theorem cell₂_whiskerLeft {f : a ⟶ b} {g h : b ⟶ c} {f' : a' ⟶ b'} {g' h' : b' ⟶ c'} {η : g ⟶ h}
    {η' : g' ⟶ h'} (hf : cell₁ f = cell₁ f') (hη : cell₂ η = cell₂ η') :
    cell₂ (f ◁ η) = cell₂ (f' ◁ η') := by
  obtain rfl := cell₁_src hf
  obtain rfl := cell₁_tgt hf
  obtain rfl := cell₁_tgt (cell₂_src hη)
  obtain rfl := cell₁_inj (cell₂_src hη)
  obtain rfl := cell₁_inj (cell₂_tgt hη)
  rw [cell₁_inj hf, cell₂_inj hη]

theorem cell₂_whiskerRight {f g : a ⟶ b} {h : b ⟶ c} {f' g' : a' ⟶ b'} {h' : b' ⟶ c'} {η : f ⟶ g}
    {η' : f' ⟶ g'} (hη : cell₂ η = cell₂ η') (hh : cell₁ h = cell₁ h') :
    cell₂ (η ▷ h) = cell₂ (η' ▷ h') := by
  obtain rfl := cell₁_src (cell₂_src hη)
  obtain rfl := cell₁_src hh
  obtain rfl := cell₁_tgt hh
  obtain rfl := cell₁_inj (cell₂_src hη)
  obtain rfl := cell₁_inj (cell₂_tgt hη)
  rw [cell₁_inj hh, cell₂_inj hη]

theorem cell₂_associator {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {f' : a' ⟶ b'} {g' : b' ⟶ c'}
    {h' : c' ⟶ d'} (hf : cell₁ f = cell₁ f') (hg : cell₁ g = cell₁ g') (hh : cell₁ h = cell₁ h') :
    cell₂ (α_ f g h).hom = cell₂ (α_ f' g' h').hom := by
  obtain rfl := cell₁_src hf
  obtain rfl := cell₁_tgt hf
  obtain rfl := cell₁_tgt hg
  obtain rfl := cell₁_tgt hh
  rw [cell₁_inj hf, cell₁_inj hg, cell₁_inj hh]

theorem cell₂_id {f : a ⟶ b} {f' : a' ⟶ b'} (h : cell₁ f = cell₁ f') :
    cell₂ (𝟙 f) = cell₂ (𝟙 f') :=
  congrArg (fun c => cell₂ (𝟙 c.2.2)) h

theorem cell₂_leftUnitor {f : a ⟶ b} {f' : a' ⟶ b'} (h : cell₁ f = cell₁ f') :
    cell₂ (λ_ f).hom = cell₂ (λ_ f').hom :=
  congrArg (fun c => cell₂ (λ_ c.2.2).hom) h

theorem cell₂_rightUnitor {f : a ⟶ b} {f' : a' ⟶ b'} (h : cell₁ f = cell₁ f') :
    cell₂ (ρ_ f).hom = cell₂ (ρ_ f').hom :=
  congrArg (fun c => cell₂ (ρ_ c.2.2).hom) h

@[simp]
theorem cell₂_eqToHom_comp {f g h : a ⟶ b} (e : f = g) (η : g ⟶ h) :
    cell₂ (eqToHom e ≫ η) = cell₂ η := by
  subst e
  rw [eqToHom_refl, Category.id_comp]

@[simp]
theorem cell₂_comp_eqToHom {f g h : a ⟶ b} (η : f ⟶ g) (e : g = h) :
    cell₂ (η ≫ eqToHom e) = cell₂ η := by
  subst e
  rw [eqToHom_refl, Category.comp_id]

theorem cell₁_prod {J J' : Type*} [Bicategory J] [Bicategory J'] {x y x' y' : J × J'} {f : x ⟶ y}
    {f' : x' ⟶ y'} (h₁ : cell₁ f.1 = cell₁ f'.1) (h₂ : cell₁ f.2 = cell₁ f'.2) :
    cell₁ f = cell₁ f' := by
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  obtain rfl : x₁ = x'.1 := cell₁_src h₁
  obtain rfl : x₂ = x'.2 := cell₁_src h₂
  obtain rfl : y₁ = y'.1 := cell₁_tgt h₁
  obtain rfl : y₂ = y'.2 := cell₁_tgt h₂
  exact congrArg cell₁ (Prod.ext (cell₁_inj h₁) (cell₁_inj h₂))

theorem cell₂_tensorator (T : B × B ⥤ᵖ B) {a a' a'' b b' b'' c c' c'' d d' d'' : B} {f : a ⟶ a'}
    {f' : a' ⟶ a''} {g : b ⟶ b'} {g' : b' ⟶ b''} {k : c ⟶ c'} {k' : c' ⟶ c''} {l : d ⟶ d'}
    {l' : d' ⟶ d''} (hf : cell₁ f = cell₁ k) (hf' : cell₁ f' = cell₁ k') (hg : cell₁ g = cell₁ l)
    (hg' : cell₁ g' = cell₁ l') :
    cell₂ (tensorator T f f' g g').hom = cell₂ (tensorator T k k' l l').hom := by
  obtain rfl := cell₁_src hf
  obtain rfl := cell₁_tgt hf
  obtain rfl := cell₁_tgt hf'
  obtain rfl := cell₁_src hg
  obtain rfl := cell₁_tgt hg
  obtain rfl := cell₁_tgt hg'
  rw [cell₁_inj hf, cell₁_inj hf', cell₁_inj hg, cell₁_inj hg']

section Strict

variable {B' : Type u₂} [Bicategory.{w₂, v₂} B'] (F : StrictPseudofunctor B B')

theorem cell₁_map_comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    cell₁ (F.map (f ≫ g)) = cell₁ (F.map f ≫ F.map g) :=
  congrArg cell₁ (F.map_comp f g)

theorem cell₁_map_id (a : B) : cell₁ (F.map (𝟙 a)) = cell₁ (𝟙 (F.obj a)) :=
  congrArg cell₁ (F.map_id a)

theorem cell₂_map₂_whiskerLeft {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    cell₂ (F.map₂ (f ◁ η)) = cell₂ (F.map f ◁ F.map₂ η) := by
  rw [F.map₂_whisker_left, F.mapComp_eq_eqToIso, F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv,
    cell₂_eqToHom_comp, cell₂_comp_eqToHom]

theorem cell₂_map₂_whiskerRight {a b c : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    cell₂ (F.map₂ (η ▷ h)) = cell₂ (F.map₂ η ▷ F.map h) := by
  rw [F.map₂_whisker_right, F.mapComp_eq_eqToIso, F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv,
    cell₂_eqToHom_comp, cell₂_comp_eqToHom]

theorem cell₂_map₂_associator {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    cell₂ (F.map₂ (α_ f g h).hom) = cell₂ (α_ (F.map f) (F.map g) (F.map h)).hom := by
  rw [F.map₂_associator]
  simp only [F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_whiskerRight,
    whiskerLeft_eqToHom, cell₂_eqToHom_comp]
  rw [eqToHom_trans, cell₂_comp_eqToHom]

theorem cell₂_map₂_leftUnitor {a b : B} (f : a ⟶ b) :
    cell₂ (F.map₂ (λ_ f).hom) = cell₂ (λ_ (F.map f)).hom := by
  rw [F.map₂_left_unitor]
  simp only [F.mapComp_eq_eqToIso, F.mapId_eq_eqToIso, eqToIso.hom, eqToHom_whiskerRight,
    cell₂_eqToHom_comp]

theorem cell₂_map₂_rightUnitor {a b : B} (f : a ⟶ b) :
    cell₂ (F.map₂ (ρ_ f).hom) = cell₂ (ρ_ (F.map f)).hom := by
  rw [F.map₂_right_unitor]
  simp only [F.mapComp_eq_eqToIso, F.mapId_eq_eqToIso, eqToIso.hom, whiskerLeft_eqToHom,
    cell₂_eqToHom_comp]

end Strict

end ComplementaryLemmas
