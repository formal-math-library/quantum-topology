import Canon.CategoryTheory.Internal.Category
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Category.Preorder

universe u

namespace CategoryTheory

open Limits

namespace InternalCategory.Sanity

section Types

variable (X : InternalCategory (Type u))

/-- The composable pair `(f, g)`, `tgt f = src g`, as an element of `mor ×_obj mor`. -/
noncomputable def pairT (f g : X.mor) (h : X.tgt f = X.src g) : pullback X.tgt X.src :=
  (Types.pullbackIsoPullback X.tgt X.src).inv ⟨(f, g), h⟩

/-- The composite `f ≫ g` of a composable pair of elements of an internal category in
`Type u`. -/
noncomputable def compT (f g : X.mor) (h : X.tgt f = X.src g) : X.mor :=
  X.comp (pairT X f g h)

/-- In an internal category in `Type u`, identities are left and right units for the composition
read on elements: `𝟙 (src f) ≫ f = f` and `f ≫ 𝟙 (tgt f) = f`. -/
theorem type_id_comp_comp_id (f : X.mor) :
    (∀ h, compT X (X.ident (X.src f)) f h = f) ∧ (∀ h, compT X f (X.ident (X.tgt f)) h = f) := by
  have key : ∀ (p : pullback X.tgt X.src) (a b : X.mor) (h : X.tgt a = X.src b),
      pullback.fst X.tgt X.src p = a → pullback.snd X.tgt X.src p = b → pairT X a b h = p := by
    intro p a b h ha hb
    apply Types.ext_of_isPullback (IsPullback.of_hasPullback X.tgt X.src)
    · simp [pairT, ha]
    · simp [pairT, hb]
  have liftEq : ∀ {W : Type u} (a b : W ⟶ X.mor) (w : a ≫ X.tgt = b ≫ X.src) (x : W),
      pullback.lift a b w x =
        pairT X (a x) (b x) (by simpa using ConcreteCategory.congr_hom w x) := by
    intro W a b w x
    refine (key _ _ _ _ ?_ ?_).symm
    · simpa using ConcreteCategory.congr_hom (pullback.lift_fst a b w) x
    · simpa using ConcreteCategory.congr_hom (pullback.lift_snd a b w) x
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e := ConcreteCategory.congr_hom X.id_comp f
    simp only [types_comp_apply, types_id_apply, liftEq] at e
    exact e
  · have e := ConcreteCategory.congr_hom X.comp_id f
    simp only [types_comp_apply, types_id_apply, liftEq] at e
    exact e

/-- In an internal category in `Type u`, composition read on elements is associative:
`(f ≫ g) ≫ k = f ≫ (g ≫ k)` for composable `f, g, k`. -/
theorem type_assoc (f g k fg gk : X.mor) (h₁ : X.tgt f = X.src g) (h₂ : X.tgt g = X.src k)
    (hfg : fg = compT X f g h₁) (hgk : gk = compT X g k h₂)
    (h₃ : X.tgt fg = X.src k) (h₄ : X.tgt f = X.src gk) :
    compT X fg k h₃ = compT X f gk h₄ := by
  subst hfg hgk
  have key : ∀ (p : pullback X.tgt X.src) (a b : X.mor) (h : X.tgt a = X.src b),
      pullback.fst X.tgt X.src p = a → pullback.snd X.tgt X.src p = b → pairT X a b h = p := by
    intro p a b h ha hb
    apply Types.ext_of_isPullback (IsPullback.of_hasPullback X.tgt X.src)
    · simp [pairT, ha]
    · simp [pairT, hb]
  have liftEq : ∀ {W : Type u} (a b : W ⟶ X.mor) (w : a ≫ X.tgt = b ≫ X.src) (x : W),
      pullback.lift a b w x =
        pairT X (a x) (b x) (by simpa using ConcreteCategory.congr_hom w x) := by
    intro W a b w x
    refine (key _ _ _ _ ?_ ?_).symm
    · simpa using ConcreteCategory.congr_hom (pullback.lift_fst a b w) x
    · simpa using ConcreteCategory.congr_hom (pullback.lift_snd a b w) x
  obtain ⟨q, qf, qs⟩ :=
    Types.exists_of_isPullback (IsPullback.of_hasPullback X.tgt X.src) f g h₁
  obtain ⟨t, tf, ts⟩ :=
    Types.exists_of_isPullback (IsPullback.of_hasPullback (pullback.snd X.tgt X.src ≫ X.tgt) X.src)
      q k (by simpa [qs] using h₂)
  have hq : pairT X f g h₁ = q := key q f g h₁ qf qs
  have e := ConcreteCategory.congr_hom X.assoc t
  simp only [types_comp_apply, liftEq, tf, ts, qf, qs] at e
  simp only [compT, hq]
  exact e

end Types

section SmallCategory

variable (D : Type u) [SmallCategory D]

/-- The type of all arrows `⟨a, b, f : a ⟶ b⟩` of a small category `D`. -/
abbrev Arrows : Type u := Σ a b : D, a ⟶ b

variable {D} in
/-- The composite `f ≫ g` of two arrows of `D` with `tgt f = src g`. -/
abbrev arrowsComp (f g : Arrows D) (h : f.2.1 = g.1) : Arrows D :=
  ⟨f.1, g.2.1, f.2.2 ≫ eqToHom h ≫ g.2.2⟩

/-- The source map of the arrows of `D`. -/
def srcMap : Arrows D ⟶ D := TypeCat.ofHom fun f => f.1

/-- The target map of the arrows of `D`. -/
def tgtMap : Arrows D ⟶ D := TypeCat.ofHom fun f => f.2.1

/-- The identity map of `D`, `a ↦ 𝟙 a`. -/
def identMap : D ⟶ Arrows D := TypeCat.ofHom fun a => ⟨a, a, 𝟙 a⟩

/-- The composition of `D` on the pullback of composable pairs, `(f, g) ↦ f ≫ g`. -/
noncomputable def compMap : pullback (tgtMap D) (srcMap D) ⟶ Arrows D :=
  TypeCat.ofHom fun p =>
    arrowsComp (pullback.fst (tgtMap D) (srcMap D) p) (pullback.snd (tgtMap D) (srcMap D) p)
    (by exact ConcreteCategory.congr_hom (pullback.condition (f := tgtMap D) (g := srcMap D)) p)

/-- A small category `D` is an internal category in `Type u`, with object of objects `D`,
object of morphisms the type of all arrows of `D`, source, target and identity maps those of `D`,
and composition `(f, g) ↦ f ≫ g` (diagrammatic order). -/
theorem exists_type_of_smallCategory :
    ∃ X : InternalCategory (Type u), ∃ (_ : X.obj = D) (_ : X.mor = Arrows D),
      HEq X.src (srcMap D) ∧ HEq X.tgt (tgtMap D) ∧ HEq X.ident (identMap D) ∧
        HEq X.comp (compMap D) := by
  have lf : ∀ {W : Type u} (a b : W ⟶ Arrows D) (w : a ≫ tgtMap D = b ≫ srcMap D) (x : W),
      pullback.fst (tgtMap D) (srcMap D) (pullback.lift a b w x) = a x := fun a b w x => by
    simpa using ConcreteCategory.congr_hom (pullback.lift_fst a b w) x
  have ls : ∀ {W : Type u} (a b : W ⟶ Arrows D) (w : a ≫ tgtMap D = b ≫ srcMap D) (x : W),
      pullback.snd (tgtMap D) (srcMap D) (pullback.lift a b w x) = b x := fun a b w x => by
    simpa using ConcreteCategory.congr_hom (pullback.lift_snd a b w) x
  have assocD : ∀ (f g k : Arrows D) (h₁ : f.2.1 = g.1) (h₂ : g.2.1 = k.1)
      (h₃ : (arrowsComp f g h₁).2.1 = k.1) (h₄ : f.2.1 = (arrowsComp g k h₂).1),
      arrowsComp (arrowsComp f g h₁) k h₃ = arrowsComp f (arrowsComp g k h₂) h₄ := by
    rintro ⟨a, b, f⟩ ⟨b', c, g⟩ ⟨c', d, k⟩ h₁ h₂ h₃ h₄
    obtain rfl : b = b' := h₁
    obtain rfl : c = c' := h₂
    simp [arrowsComp]
  have idl : ∀ (a b : D) (f : a ⟶ b) (h : (⟨a, a, 𝟙 a⟩ : Arrows D).2.1 = (⟨a, b, f⟩ : Arrows D).1),
      arrowsComp ⟨a, a, 𝟙 a⟩ ⟨a, b, f⟩ h = ⟨a, b, f⟩ := by
    intro a b f h
    simp [arrowsComp]
  have idr : ∀ (a b : D) (f : a ⟶ b) (h : (⟨a, b, f⟩ : Arrows D).2.1 = (⟨b, b, 𝟙 b⟩ : Arrows D).1),
      arrowsComp ⟨a, b, f⟩ ⟨b, b, 𝟙 b⟩ h = ⟨a, b, f⟩ := by
    intro a b f h
    simp [arrowsComp]
  refine ⟨
    { obj := D, mor := Arrows D, src := srcMap D, tgt := tgtMap D, ident := identMap D
      comp := compMap D, ident_src := ?_, ident_tgt := ?_, comp_src := ?_, comp_tgt := ?_
      id_comp := ?_, comp_id := ?_, assoc := ?_ }, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  · exact ConcreteCategory.hom_ext _ _ fun _ => rfl
  · exact ConcreteCategory.hom_ext _ _ fun _ => rfl
  · exact ConcreteCategory.hom_ext _ _ fun _ => rfl
  · exact ConcreteCategory.hom_ext _ _ fun _ => rfl
  · refine ConcreteCategory.hom_ext _ _ fun f => ?_
    simp only [types_comp_apply, types_id_apply, compMap, TypeCat.ofHom_apply, lf, ls]
    rcases f with ⟨a, b, f⟩
    exact idl a b f _
  · refine ConcreteCategory.hom_ext _ _ fun f => ?_
    simp only [types_comp_apply, types_id_apply, compMap, TypeCat.ofHom_apply, lf, ls]
    rcases f with ⟨a, b, f⟩
    exact idr a b f _
  · refine ConcreteCategory.hom_ext _ _ fun x => ?_
    simp only [types_comp_apply, compMap, TypeCat.ofHom_apply, lf, ls]
    exact assocD _ _ _ _ _ _ _

end SmallCategory

section Witness

/-- A small category `D` as an internal category in `Type u`: object of objects `D`, object of
morphisms the type `Σ a b, a ⟶ b` of all arrows, source, target and identity maps those of `D`,
and composition `(f, g) ↦ f ≫ g` on the pullback of composable pairs.

Catalogue: ht-def-internal-category. -/
noncomputable def ofSmallCategory_prepWitness (D : Type u) [SmallCategory D] :
    InternalCategory (Type u) := by
  have lf : ∀ {W : Type u} (a b : W ⟶ Arrows D) (w : a ≫ tgtMap D = b ≫ srcMap D) (x : W),
      pullback.fst (tgtMap D) (srcMap D) (pullback.lift a b w x) = a x := fun a b w x => by
    simpa using ConcreteCategory.congr_hom (pullback.lift_fst a b w) x
  have ls : ∀ {W : Type u} (a b : W ⟶ Arrows D) (w : a ≫ tgtMap D = b ≫ srcMap D) (x : W),
      pullback.snd (tgtMap D) (srcMap D) (pullback.lift a b w x) = b x := fun a b w x => by
    simpa using ConcreteCategory.congr_hom (pullback.lift_snd a b w) x
  have assocD : ∀ (f g k : Arrows D) (h₁ : f.2.1 = g.1) (h₂ : g.2.1 = k.1)
      (h₃ : (arrowsComp f g h₁).2.1 = k.1) (h₄ : f.2.1 = (arrowsComp g k h₂).1),
      arrowsComp (arrowsComp f g h₁) k h₃ = arrowsComp f (arrowsComp g k h₂) h₄ := by
    rintro ⟨a, b, f⟩ ⟨b', c, g⟩ ⟨c', d, k⟩ h₁ h₂ h₃ h₄
    obtain rfl : b = b' := h₁
    obtain rfl : c = c' := h₂
    simp [arrowsComp]
  have idr : ∀ (a b : D) (f : a ⟶ b)
      (h : (⟨a, b, f⟩ : Arrows D).2.1 = (⟨b, b, 𝟙 b⟩ : Arrows D).1),
      arrowsComp ⟨a, b, f⟩ ⟨b, b, 𝟙 b⟩ h = ⟨a, b, f⟩ := by
    intro a b f h
    simp [arrowsComp]
  exact
    { obj := D, mor := Arrows D, src := srcMap D, tgt := tgtMap D, ident := identMap D
      comp := compMap D
      ident_src := ConcreteCategory.hom_ext _ _ fun _ => rfl
      ident_tgt := ConcreteCategory.hom_ext _ _ fun _ => rfl
      comp_src := ConcreteCategory.hom_ext _ _ fun _ => rfl
      comp_tgt := ConcreteCategory.hom_ext _ _ fun _ => rfl
      id_comp := by
        refine ConcreteCategory.hom_ext _ _ fun f => ?_
        simp only [types_comp_apply, types_id_apply, compMap, TypeCat.ofHom_apply, lf, ls]
        rcases f with ⟨a, b, f⟩
        simp [arrowsComp, identMap, srcMap]
      comp_id := by
        refine ConcreteCategory.hom_ext _ _ fun f => ?_
        simp only [types_comp_apply, types_id_apply, compMap, TypeCat.ofHom_apply, lf, ls]
        rcases f with ⟨a, b, f⟩
        exact idr a b f _
      assoc := by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        simp only [types_comp_apply, compMap, TypeCat.ofHom_apply, lf, ls]
        exact assocD _ _ _ _ _ _ _ }

end Witness

end InternalCategory.Sanity

namespace InternalCategory

/-- Inhabitant: the walking arrow `0 ⟶ 1` (the poset `Fin 2` as a category) as an internal
category in `Type`: two objects, three arrows (two identities and `0 ⟶ 1`), so neither the empty
nor a discrete internal category.

Catalogue: ht-def-internal-category. -/
noncomputable def fin2Cat_prepWitness : InternalCategory (Type) :=
  Sanity.ofSmallCategory_prepWitness (Fin 2)

/-- `fin2Cat_prepWitness` is not discrete: it has an arrow `0 ⟶ 1` whose source and target
differ.

Catalogue: ht-def-internal-category. -/
theorem fin2Cat_prepWitness_nondiscrete :
    ∃ f : fin2Cat_prepWitness.mor, fin2Cat_prepWitness.src f ≠ fin2Cat_prepWitness.tgt f :=
  ⟨⟨0, 1, homOfLE (Fin.zero_le _)⟩, show (0 : Fin 2) ≠ 1 by simp⟩

end InternalCategory

end CategoryTheory

