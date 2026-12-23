import Canon.AlgebraicTopology.Quasicategory.Cosmos.Yoneda
import Mathlib.CategoryTheory.Bicategory.Free

universe w v u

open CategoryTheory Bicategory

namespace LaxSliceWidening

/-- The object `0` of the free bicategory on the poset `Fin 2`. -/
def o₀ : FreeBicategory (Fin 2) := (0 : Fin 2)

/-- The object `1` of the free bicategory on the poset `Fin 2`. -/
def o₁ : FreeBicategory (Fin 2) := (1 : Fin 2)

/-- The generating 1-cell `0 ⟶ 1` of the free bicategory, from the arrow `0 ≤ 1` of `Fin 2`. -/
def gen : o₀ ⟶ o₁ := FreeBicategory.Hom.of (homOfLE (Fin.zero_le 1))

/-- The object `gen : 0 ⟶ 1` of the lax slice over `1` of the free bicategory on `Fin 2`. -/
def genObj : LaxSlice o₁ := ⟨o₀, gen⟩

/-- In the free bicategory on `Fin 2`, the formal composite of the identity 1-cell at `0` with
itself is not the identity 1-cell. -/
theorem comp_id_id_ne_id :
    FreeBicategory.Hom.comp (FreeBicategory.Hom.id (0 : Fin 2)) (FreeBicategory.Hom.id 0) ≠
      FreeBicategory.Hom.id (0 : Fin 2) := by
  intro h
  cases h

/-- The free bicategory on `Fin 2` is not a strict bicategory: the composite `𝟙 ≫ 𝟙` of the
identity 1-cell at `0` is a formal composite, distinct from `𝟙`. -/
theorem not_strict_freeBicategory : ¬ Bicategory.Strict (FreeBicategory (Fin 2)) := by
  intro h
  exact comp_id_id_ne_id (h.id_comp (𝟙 o₀))

/-- The lax slice at `genObj`: the 1-cell underlying the composite of the identity of `genObj`
with itself is the formal composite of the identity 1-cell at `0` with itself. -/
theorem map_id_comp_id_genObj :
    (show FreeBicategory.Hom (0 : Fin 2) (0 : Fin 2) from
      LaxSlice.Hom.map (𝟙 genObj ≫ 𝟙 genObj)) =
      FreeBicategory.Hom.comp (FreeBicategory.Hom.id (0 : Fin 2)) (FreeBicategory.Hom.id 0) :=
  rfl

/-- The lax slice over `1` of the free bicategory on `Fin 2` is not strict: composing the
identity of `genObj` with itself does not give the identity. -/
theorem not_strict_laxSlice : ¬ Bicategory.Strict (LaxSlice o₁) := by
  intro h
  have h₁ : (show FreeBicategory.Hom (0 : Fin 2) (0 : Fin 2) from
      LaxSlice.Hom.map (𝟙 genObj ≫ 𝟙 genObj)) = FreeBicategory.Hom.id (0 : Fin 2) :=
    congrArg LaxSlice.Hom.map (h.id_comp (𝟙 genObj))
  rw [map_id_comp_id_genObj] at h₁
  exact comp_id_id_ne_id h₁

section PrintedCase

variable {B : Type u} [Bicategory.{w, v} B] {a : B}

/-- Two 1-cells of the lax slice are equal when their underlying 1-cells are equal and their
comparison cells agree up to transport along that equality. -/
theorem hom_ext' {x y : LaxSlice a} {f g : LaxSlice.Hom x y} (h : f.map = g.map)
    (hc : f.cell ≫ eqToHom (congrArg (· ≫ y.hom) h) = g.cell) : f = g := by
  cases f
  cases g
  dsimp only at h hc
  subst h
  simp only [eqToHom_refl, Category.comp_id] at hc
  subst hc
  rfl

/-- The underlying 2-cell of an identity-by-equality 2-cell of the lax slice. -/
theorem eqToHom_cell {x y : LaxSlice a} {f g : x ⟶ y} (h : f = g) :
    LaxSlice.Hom₂.cell (eqToHom h) = eqToHom (congrArg LaxSlice.Hom.map h) := by
  subst h
  rfl

/-- The printed case back: over a strict bicategory `B`, the lax slice `B⫽a` is strict. -/
theorem strict_laxSlice [Bicategory.Strict B] (a : B) : Bicategory.Strict (LaxSlice a) :=
  { id_comp := fun f => hom_ext' (Strict.id_comp f.map) (by
      show ((λ_ _).inv ≫ 𝟙 _ ◁ f.cell ≫ (α_ _ _ _).inv) ≫ eqToHom _ = f.cell
      simp [Strict.leftUnitor_eqToIso, Strict.associator_eqToIso, Bicategory.id_whiskerLeft])
    comp_id := fun f => hom_ext' (Strict.comp_id f.map) (by
      show (f.cell ≫ f.map ◁ (λ_ _).inv ≫ (α_ _ _ _).inv) ≫ eqToHom _ = f.cell
      simp [Strict.leftUnitor_eqToIso, Strict.associator_eqToIso])
    assoc := fun f g h => hom_ext' (Strict.assoc f.map g.map h.map) (by
      show ((f.cell ≫ f.map ◁ g.cell ≫ (α_ _ _ _).inv) ≫ (f.map ≫ g.map) ◁ h.cell ≫
        (α_ _ _ _).inv) ≫ eqToHom _ =
          f.cell ≫ f.map ◁ (g.cell ≫ g.map ◁ h.cell ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv
      simp [Strict.associator_eqToIso, Bicategory.comp_whiskerLeft])
    leftUnitor_eqToIso := fun f => Iso.ext (LaxSlice.Hom₂.ext (by
      rw [eqToIso.hom, eqToHom_cell]
      show (λ_ f.map).hom = _
      rw [Strict.leftUnitor_eqToIso, eqToIso.hom]))
    rightUnitor_eqToIso := fun f => Iso.ext (LaxSlice.Hom₂.ext (by
      rw [eqToIso.hom, eqToHom_cell]
      show (ρ_ f.map).hom = _
      rw [Strict.rightUnitor_eqToIso, eqToIso.hom]))
    associator_eqToIso := fun f g h => Iso.ext (LaxSlice.Hom₂.ext (by
      rw [eqToIso.hom, eqToHom_cell]
      show (α_ f.map g.map h.map).hom = _
      rw [Strict.associator_eqToIso, eqToIso.hom])) }

end PrintedCase

end LaxSliceWidening
