/-
Morphisms which are identities up to an equality of objects.
-/
import Canon.Lemmas.DeligneMonoidal.Points

/-!
# Identities up to an equality of objects

`Deligne.IsEqToHom f`: the morphism `f` is `eqToHom` of an equality of its source and target.  Any
two such morphisms with the same ends are equal; the property passes to composites, to images
under functors, to inverses and to pure tensors of formal sums.
-/

universe w v u

open CategoryTheory Bicategory Limits TensorCat
open scoped CategoryTheory.Prod

namespace CategoryTheory.FinSemisimpleLinCat.Deligne

variable {k : Type w} [Field k] [IsAlgClosed k]

/-- A morphism which is the identity, up to an equality of its source and target. -/
def IsEqToHom {E : Type u} [Category.{v} E] {X Y : E} (f : X ⟶ Y) : Prop :=
  ∃ h : X = Y, f = eqToHom h

section IsEqToHom

variable {E : Type u} [Category.{v} E] {X Y Z : E}

/-- Two identities up to equality with the same ends are equal. -/
theorem IsEqToHom.unique {f g : X ⟶ Y} (hf : IsEqToHom f) (hg : IsEqToHom g) : f = g := by
  obtain ⟨_, rfl⟩ := hf
  obtain ⟨_, rfl⟩ := hg
  rfl

/-- An identity is an identity up to equality. -/
theorem isEqToHom_id (X : E) : IsEqToHom (𝟙 X) := ⟨rfl, rfl⟩

/-- Identities up to equality compose. -/
theorem IsEqToHom.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsEqToHom f) (hg : IsEqToHom g) :
    IsEqToHom (f ≫ g) := by
  obtain ⟨h, rfl⟩ := hf
  obtain ⟨h', rfl⟩ := hg
  exact ⟨h.trans h', eqToHom_trans h h'⟩

/-- A functor takes identities up to equality to such. -/
theorem IsEqToHom.map {E' : Type u} [Category.{v} E'] (F : E ⥤ E') {f : X ⟶ Y}
    (hf : IsEqToHom f) : IsEqToHom (F.map f) := by
  obtain ⟨h, rfl⟩ := hf
  exact ⟨congrArg F.obj h, eqToHom_map F h⟩

omit [IsAlgClosed k] in
/-- A pure tensor of identities up to equality is one. -/
theorem IsEqToHom.box {C D : FinSemisimpleLinCat.{w, v, u} k} {x x' : C} {y y' : D}
    {f : x ⟶ x'} {g : y ⟶ y'} (hf : IsEqToHom f) (hg : IsEqToHom g) :
    IsEqToHom ((DeligneSum.box k C.carrier D.carrier).map (Prod.mkHom f g)) := by
  obtain ⟨rfl, rfl⟩ := hf
  obtain ⟨rfl, rfl⟩ := hg
  exact ⟨rfl, (DeligneSum.box k C.carrier D.carrier).map_id (x, y)⟩

end IsEqToHom

/-- The inverse of an isomorphism which is an identity up to equality is one. -/
theorem IsEqToHom.symm_hom {E : Type u} [Category.{v} E] {X Y : E} {e : X ≅ Y}
    (he : IsEqToHom e.hom) : IsEqToHom e.symm.hom := by
  obtain ⟨h, h'⟩ := he
  refine ⟨h.symm, ?_⟩
  obtain rfl := h
  rw [Iso.symm_hom, ← cancel_epi e.hom, e.hom_inv_id, h']
  simp

end CategoryTheory.FinSemisimpleLinCat.Deligne
