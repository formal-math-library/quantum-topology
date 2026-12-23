/-
The laws of a transformation as cells lying over cells.
-/
import Canon.Lemmas.Bicategory.OverCell

/-!
# Transformations and cells over cells

Let `η` be a transformation from `P` to the composite of `Q` and `F`. Then the values of `P` lie
over those of `Q` along `F`, by the squares of `η`, and the laws of a transformation say that the
constraints of `P` lie over those of `Q`.

* `CategoryTheory.Pseudofunctor.overCell_idOver_iff`,
  `CategoryTheory.Pseudofunctor.overCell_compOver_iff`: cells over identities and over composites,
  written out.
* `CategoryTheory.Pseudofunctor.overCell_naturality_id`,
  `CategoryTheory.Pseudofunctor.overCell_naturality_comp`: the constraints.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {E : Type u₃} [Bicategory.{w₃, v₃} E] {F : D ⥤ᵖ E}

section Plain

variable {z w x : E} {X Y Z : D} {e : z ⟶ F.obj X} {e' : w ⟶ F.obj Y} {e'' : x ⟶ F.obj Z}

/-- A cell over one to an identity, written out. -/
theorem overCell_idOver_iff {u : z ⟶ z} {p : X ⟶ X} {n : u ≫ e ≅ e ≫ F.map p} {t : u ⟶ 𝟙 z}
    {s : p ⟶ 𝟙 X} : F.OverCell n (F.idOver e) t s ↔
      n.hom ≫ e ◁ (F.map₂ s ≫ (F.mapId X).hom) = t ▷ e ≫ (λ_ e).hom ≫ (ρ_ e).inv := by
  rw [OverCell, LegsComm, ← cancel_mono (e ◁ (F.mapId X).hom)]
  simp [idOver, eq_comm]

/-- A cell over one to a composite, written out. -/
theorem overCell_compOver_iff {r : z ⟶ x} {o : X ⟶ Z} {l : r ≫ e'' ≅ e ≫ F.map o} {u : z ⟶ w}
    {v : w ⟶ x} {p : X ⟶ Y} {q : Y ⟶ Z} {n : u ≫ e' ≅ e ≫ F.map p} {m : v ≫ e'' ≅ e' ≫ F.map q}
    {t : r ⟶ u ≫ v} {s : o ⟶ p ≫ q} : F.OverCell l (F.compOver n m) t s ↔
      l.hom ≫ e ◁ (F.map₂ s ≫ (F.mapComp p q).hom) = t ▷ e'' ≫ (α_ u v e'').hom ≫ u ◁ m.hom ≫
        (α_ u e' (F.map q)).inv ≫ n.hom ▷ F.map q ≫ (α_ e (F.map p) (F.map q)).hom := by
  rw [OverCell, LegsComm, ← cancel_mono (e ◁ (F.mapComp p q).hom)]
  simp [compOver, sqVPaste, eq_comm]

end Plain

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {P : B ⥤ᵖ E} {Q : B ⥤ᵖ D} {a b c : B}

/-- The unit constraints lie over one another. -/
theorem overCell_naturality_id (η : P ⟶ Q.comp F) (a : B) :
    F.OverCell (η.naturality (𝟙 a)) (F.idOver (η.app a)) (P.mapId a).hom (Q.mapId a).hom :=
  overCell_idOver_iff.2 (η.naturality_id a)

/-- The composition constraints lie over one another. -/
theorem overCell_naturality_comp (η : P ⟶ Q.comp F) (f : a ⟶ b) (g : b ⟶ c) :
    F.OverCell (η.naturality (f ≫ g)) (F.compOver (η.naturality f) (η.naturality g))
      (P.mapComp f g).hom (Q.mapComp f g).hom :=
  overCell_compOver_iff.2 (η.naturality_comp f g)

end CategoryTheory.Pseudofunctor
