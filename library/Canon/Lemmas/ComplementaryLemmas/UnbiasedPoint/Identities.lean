/-
Cells of a strict 2-category that are identities up to equalities of their boundaries.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Homomorphism
import Canon.Lemmas.Bicategory.GrayMonoidAxioms

/-!
# Cells that are identities

A 1-cell is an identity here if it identifies two equal objects, and a 2-cell is an identity if it
identifies two equal 1-cells. Such cells are closed under all operations of a strict 2-category, and
two parallel ones are equal. The classes `IsId₁` and `IsId₂` leave the bookkeeping to instances.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas.UnbiasedPoint

section Cells

variable {M : Type u} [Bicategory.{w, v} M] {a b c d : M}

/-- A 1-cell that identifies two equal objects. -/
class IsId₁ (f : a ⟶ b) : Prop where
  /-- The ends are equal, and the 1-cell is this equality. -/
  out : ∃ p : a = b, f = eqToHom p

/-- A 2-cell that identifies two equal 1-cells. -/
class IsId₂ {f g : a ⟶ b} (η : f ⟶ g) : Prop where
  /-- The boundaries are equal, and the 2-cell is this equality. -/
  out : ∃ p : f = g, η = eqToHom p

/-- Parallel identities are equal. -/
theorem IsId₁.eq (f g : a ⟶ b) [hf : IsId₁ f] [hg : IsId₁ g] : f = g := by
  obtain ⟨p, rfl⟩ := hf.out
  obtain ⟨q, rfl⟩ := hg.out
  rfl

/-- Parallel identities are equal. -/
theorem IsId₂.eq {f g : a ⟶ b} (η θ : f ⟶ g) [hη : IsId₂ η] [hθ : IsId₂ θ] : η = θ := by
  obtain ⟨p, rfl⟩ := hη.out
  obtain ⟨q, rfl⟩ := hθ.out
  rfl

/-- Identities of equal objects are equal. -/
theorem IsId₁.heq (h : a = c) (f : a ⟶ b) (g : c ⟶ d) [hf : IsId₁ f] [hg : IsId₁ g] : f ≍ g := by
  subst h
  obtain ⟨rfl, rfl⟩ := hf.out
  obtain ⟨rfl, rfl⟩ := hg.out
  rfl

/-- A 1-cell that agrees with an identity is one. -/
theorem IsId₁.of_heq (h : a = c) (h' : b = d) {f : a ⟶ b} {g : c ⟶ d} (e : f ≍ g) [IsId₁ g] :
    IsId₁ f := by
  subst h h'
  obtain rfl := eq_of_heq e
  infer_instance

/-- Identities of identities of equal objects are equal. -/
theorem IsId₂.heq (h : a = c) {f f' : a ⟶ b} {g g' : c ⟶ d} (η : f ⟶ f') (θ : g ⟶ g') [IsId₁ f]
    [IsId₁ g] [hη : IsId₂ η] [hθ : IsId₂ θ] : η ≍ θ := by
  have hf : IsId₁ f := inferInstance
  have hg : IsId₁ g := inferInstance
  obtain ⟨rfl, rfl⟩ := hη.out
  obtain ⟨rfl, rfl⟩ := hθ.out
  subst h
  obtain ⟨rfl, rfl⟩ := hf.out
  obtain ⟨rfl, rfl⟩ := hg.out
  rfl

instance (p : a = b) : IsId₁ (eqToHom p) := ⟨p, rfl⟩

instance : IsId₁ (𝟙 a) := ⟨rfl, rfl⟩

instance {f g : a ⟶ b} (p : f = g) : IsId₂ (eqToHom p) := ⟨p, rfl⟩

instance (f : a ⟶ b) : IsId₂ (𝟙 f) := ⟨rfl, rfl⟩

instance {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) [hη : IsId₂ η] [hθ : IsId₂ θ] :
    IsId₂ (η ≫ θ) := ⟨exists_comp_eqToHom hη.out hθ.out⟩

/-- A 2-cell is an identity if its composite with an identity is one. -/
theorem IsId₂.of_comp {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) [hθ : IsId₂ θ]
    (h : IsId₂ (η ≫ θ)) : IsId₂ η := by
  obtain ⟨rfl, rfl⟩ := hθ.out
  obtain ⟨p, hp⟩ := h.out
  exact ⟨p, by simpa using hp⟩

instance {g h : b ⟶ c} (f : a ⟶ b) (η : g ⟶ h) [hη : IsId₂ η] : IsId₂ (f ◁ η) :=
  ⟨exists_whiskerLeft_eqToHom f hη.out⟩

instance {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) [hη : IsId₂ η] : IsId₂ (η ▷ h) :=
  ⟨exists_whiskerRight_eqToHom h hη.out⟩

instance {f g : a ⟶ b} (e : f ≅ g) [he : IsId₂ e.hom] : IsId₂ e.inv :=
  ⟨exists_inv_eqToHom he.out⟩

instance {f g : a ⟶ b} (e : f ≅ g) [IsId₂ e.hom] : IsId₂ e.symm.hom :=
  inferInstanceAs (IsId₂ e.inv)

instance {f g h : a ⟶ b} (e : f ≅ g) (e' : g ≅ h) [IsId₂ e.hom] [IsId₂ e'.hom] :
    IsId₂ (e ≪≫ e').hom := inferInstanceAs (IsId₂ (e.hom ≫ e'.hom))

instance (f : a ⟶ b) : IsId₂ (Iso.refl f).hom := inferInstanceAs (IsId₂ (𝟙 f))

instance {f g : a ⟶ b} (p : f = g) : IsId₂ (eqToIso p).hom := inferInstanceAs (IsId₂ (eqToHom p))

instance {g h : b ⟶ c} (f : a ⟶ b) (e : g ≅ h) [IsId₂ e.hom] : IsId₂ (whiskerLeftIso f e).hom :=
  inferInstanceAs (IsId₂ (f ◁ e.hom))

instance {f g : a ⟶ b} (e : f ≅ g) (h : b ⟶ c) [IsId₂ e.hom] : IsId₂ (whiskerRightIso e h).hom :=
  inferInstanceAs (IsId₂ (e.hom ▷ h))

variable [Bicategory.Strict M]

instance (f : a ⟶ b) (g : b ⟶ c) [hf : IsId₁ f] [hg : IsId₁ g] : IsId₁ (f ≫ g) := by
  obtain ⟨rfl, rfl⟩ := hf.out
  obtain ⟨rfl, rfl⟩ := hg.out
  exact ⟨rfl, Bicategory.Strict.id_comp _⟩

instance (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) : IsId₂ (α_ f g h).hom :=
  ⟨SameCell.associator_hom f g h⟩

instance (f : a ⟶ b) : IsId₂ (λ_ f).hom :=
  ⟨Bicategory.Strict.id_comp f, congrArg Iso.hom (Bicategory.Strict.leftUnitor_eqToIso f)⟩

instance (f : a ⟶ b) : IsId₂ (ρ_ f).hom :=
  ⟨Bicategory.Strict.comp_id f, congrArg Iso.hom (Bicategory.Strict.rightUnitor_eqToIso f)⟩

instance (f : a ⟶ b) : IsId₂ (idNat f).hom :=
  inferInstanceAs (IsId₂ (ρ_ f ≪≫ (λ_ f).symm).hom)

instance {a b c a' b' c' : M} {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'} {x₁ : a ⟶ b}
    {x₁' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'} (n₁ : u ≫ x₁' ≅ x₁ ≫ v)
    (n₂ : v ≫ x₂' ≅ x₂ ≫ w) [IsId₂ n₁.hom] [IsId₂ n₂.hom] : IsId₂ (pasteNat n₁ n₂).hom := by
  unfold pasteNat; infer_instance

end Cells

section Pseudofunctors

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {M : Type u} [Bicategory.{w, v} M]

/-- A pseudofunctor whose values on 1-cells and 2-cells and whose constraints are identities. -/
class IsConst (F : B ⥤ᵖ M) : Prop where
  /-- The value of a 1-cell is an identity. -/
  map {a b : B} (f : a ⟶ b) : IsId₁ (F.map f)
  /-- The value of a 2-cell is an identity. -/
  map₂ {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : IsId₂ (F.map₂ η)
  /-- The unit constraints are identities. -/
  mapId (a : B) : IsId₂ (F.mapId a).hom
  /-- The composition constraints are identities. -/
  mapComp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) : IsId₂ (F.mapComp f g).hom

variable (F G : B ⥤ᵖ M) [IsConst F] [IsConst G] {a b c : B}

instance (f : a ⟶ b) : IsId₁ (F.map f) := IsConst.map f

instance {f g : a ⟶ b} (η : f ⟶ g) : IsId₂ (F.map₂ η) := IsConst.map₂ η

instance : IsId₂ (F.mapId a).hom := IsConst.mapId a

instance (f : a ⟶ b) (g : b ⟶ c) : IsId₂ (F.mapComp f g).hom := IsConst.mapComp f g

variable [Bicategory.Strict M]

instance {a b c d : B} {p : a ⟶ b} {x' : b ⟶ d} {x : a ⟶ c} {q : c ⟶ d}
    (n : p ≫ x' ≅ x ≫ q) : IsId₂ (F.mapSquare n).hom :=
  inferInstanceAs (IsId₂ ((F.mapComp p x').inv ≫ F.map₂ n.hom ≫ (F.mapComp x q).hom))

variable {F G} (h : ∀ a, F.obj a = G.obj a)

/-- The transformation between pseudofunctors with values in identities that agree on objects. -/
def transOfEq : F ⟶ G where
  app a := eqToHom (h a)
  naturality _ := eqToIso (IsId₁.eq _ _)
  naturality_naturality _ := IsId₂.eq _ _
  naturality_id _ := IsId₂.eq _ _
  naturality_comp _ _ := IsId₂.eq _ _

/-- A transformation whose components and naturality cells are identities. -/
class IsIdTrans {F G : B ⥤ᵖ M} (η : F ⟶ G) : Prop where
  /-- The components are identities. -/
  app (a : B) : IsId₁ (η.app a)
  /-- The naturality cells are identities. -/
  naturality {a b : B} (f : a ⟶ b) : IsId₂ (η.naturality f).hom

instance {F G : B ⥤ᵖ M} (η : F ⟶ G) [IsIdTrans η] (a : B) : IsId₁ (η.app a) := IsIdTrans.app a

instance {F G : B ⥤ᵖ M} (η : F ⟶ G) [IsIdTrans η] (f : a ⟶ b) : IsId₂ (η.naturality f).hom :=
  IsIdTrans.naturality f

instance : IsIdTrans (transOfEq h) where
  app a := ⟨h a, rfl⟩
  naturality f := ⟨IsId₁.eq (F.map f ≫ eqToHom (h _)) (eqToHom (h _) ≫ G.map f), rfl⟩

instance (F : B ⥤ᵖ M) : IsIdTrans (𝟙 F) where
  app a := inferInstanceAs (IsId₁ (𝟙 (F.obj a)))
  naturality f := inferInstanceAs (IsId₂ (ρ_ (F.map f) ≪≫ (λ_ (F.map f)).symm).hom)

instance {F G H : B ⥤ᵖ M} (η : F ⟶ G) (θ : G ⟶ H) [IsIdTrans η] [IsIdTrans θ] :
    IsIdTrans (η ≫ θ) where
  app a := inferInstanceAs (IsId₁ (η.app a ≫ θ.app a))
  naturality f := inferInstanceAs (IsId₂ (pasteNat (η.naturality f) (θ.naturality f)).hom)

/-- Parallel transformations whose components and naturality cells are identities are
isomorphic. -/
def isoOfIsId {F G : B ⥤ᵖ M} (η θ : F ⟶ G) [IsIdTrans η] [IsIdTrans θ] : η ≅ θ :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => eqToIso (IsId₁.eq _ _)) fun _ => IsId₂.eq _ _

/-- Pseudofunctors with values in identities that agree on objects are equivalent. -/
def equivOfEq : Bicategory.Equivalence F G :=
  Equivalence.mkOfAdjointifyCounit (f := transOfEq h) (g := transOfEq fun a => (h a).symm)
    (isoOfIsId _ _) (isoOfIsId _ _)

instance : IsIdTrans (equivOfEq h).hom := inferInstanceAs (IsIdTrans (transOfEq h))

end Pseudofunctors

end ComplementaryLemmas.UnbiasedPoint
