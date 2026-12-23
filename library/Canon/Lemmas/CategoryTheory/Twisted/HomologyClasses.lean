/-
Classes of morphisms of a differential graded category that depend on homology only.
-/
import Canon.Lemmas.CategoryTheory.Twisted.InclusionNatural
import Canon.Lemmas.CategoryTheory.Twisted.Powers
import Canon.Lemmas.CategoryTheory.Twisted.Squares
import Canon.Lemmas.StatementNotions.OpenModuli.HomologyInverse

/-!
# Classes of morphisms up to homology

A class of morphisms of a differential graded category is homological if it is stable under adding
boundaries and under composition with closed isomorphisms.

## Main definitions

* `CategoryTheory.ChainDGCategory.IsHomological`
* `CategoryTheory.ChainDGCategory.extension`: the extension of a class along a functor.
* `CategoryTheory.TwistedComplexes.classOf`: the extension to twisted complexes.
-/

universe t w v v' u u'

noncomputable section

namespace CategoryTheory

namespace ChainDGCategory

open StatementNotions.OpenModuli

variable (R : Type w) [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C] {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear R D]
  [ChainDGCategory R D]

/-- A class of morphisms that is stable under adding boundaries and under composition with closed
isomorphisms of degree `0`. -/
structure IsHomological (W : MorphismProperty C) : Prop where
  add_d {X Y : C} {f : X ⟶ Y} (h : X ⟶ Y) : W f → W (f + d (R := R) X Y h)
  homCongr {X X' Y Y' : C} {f : X ⟶ Y} {a : X ≅ X'} {b : Y ≅ Y'} (ha : closedDegZero C a.hom)
    (hb : closedDegZero C b.hom) : W f → W (a.homCongr b f)

variable {R} {W : MorphismProperty C} {X X' Y Y' : C} {f g : X ⟶ Y}

namespace IsHomological

theorem iff_of_areHomologous (hW : IsHomological R W) (h : AreHomologous (R := R) f g) :
    W f ↔ W g := by
  have key {f g : X ⟶ Y} (h : AreHomologous (R := R) f g) (hg : W g) : W f := by
    obtain ⟨k, hk⟩ := h
    have := hW.add_d k hg
    rwa [hk, add_sub_cancel] at this
  exact ⟨key h.symm, key h⟩

theorem homCongr_iff (hW : IsHomological R W) {a : X ≅ X'} {b : Y ≅ Y'}
    (ha : closedDegZero C a.hom) (hb : closedDegZero C b.hom) : W (a.homCongr b f) ↔ W f := by
  refine ⟨fun h => ?_, hW.homCongr ha hb⟩
  have := hW.homCongr (a := a.symm) (b := b.symm) (closedDegZero_iso_inv a ha)
    (closedDegZero_iso_inv b hb) h
  simpa [Iso.homCongr_apply] using this

theorem inverseImage {W : MorphismProperty D} (hW : IsHomological R W) (F : C ⥤ D) [IsDGFunctor F] :
    IsHomological R (W.inverseImage F) where
  add_d {X Y f} h hf := by
    show W _
    rw [F.map_add, IsDGFunctor.map_d]
    exact hW.add_d _ hf
  homCongr {X X' Y Y' f a b} ha hb hf := by
    have h {X Y : C} {f : X ⟶ Y} (hf : closedDegZero C f) : closedDegZero D (F.map f) :=
      ⟨IsDGFunctor.map_mem hf.1, by rw [← IsDGFunctor.map_d, hf.2, F.map_zero]⟩
    have := hW.homCongr (a := F.mapIso a) (b := F.mapIso b) (h ha) (h hb) hf
    simpa [Iso.homCongr_apply] using this

/-- The sides of a square between isomorphisms belong to the same classes. -/
theorem right_iff_left (hW : IsHomological R W) {i j : ClosedArrow R C} [IsIso i.hom] [IsIso j.hom]
    (f : i ⟶ j) : W (ClosedArrow.right i j f) ↔ W (ClosedArrow.left i j f) := by
  rw [← hW.homCongr_iff (a := asIso i.hom) (b := asIso j.hom) i.hom_mem j.hom_mem,
    Iso.homCongr_apply, asIso_hom, ClosedArrow.w, asIso_inv, IsIso.inv_hom_id_assoc]

end IsHomological

section Extension

variable (F : C ⥤ D)

/-- The extension of a class of morphisms along a functor, up to closed isomorphisms. -/
def extension (W : MorphismProperty C) : MorphismProperty D := fun X Y f =>
  ∃ (A B : C) (g : A ⟶ B) (a : F.obj A ≅ X) (b : F.obj B ≅ Y), closedDegZero D a.hom ∧
    closedDegZero D b.hom ∧ W g ∧ a.homCongr b (F.map g) = f

variable {F} [IsDGFunctor F]

theorem closedDegZero_of_map (hF : ∀ A B, Function.Injective (F.map : (A ⟶ B) → _))
    (hf : closedDegZero D (F.map f)) : closedDegZero C f := by
  constructor
  · have h := decompose_map (ℳ := homDeg X Y) (𝒩 := homDeg (F.obj X) (F.obj Y))
      (F.mapLinearMap R) (fun h => IsDGFunctor.map_mem h) f 0
    have h' : F.map (DirectSum.decompose (homDeg X Y) f 0 : X ⟶ Y) = F.map f :=
      h.trans (DirectSum.decompose_of_mem_same _ hf.1)
    exact hF _ _ h' ▸ SetLike.coe_mem _
  · exact hF _ _ (by rw [IsDGFunctor.map_d, hf.2, F.map_zero])

theorem IsHomological.extension (hW : IsHomological R W)
    (hF : ∀ A B, Function.Surjective (F.map : (A ⟶ B) → _)) :
    IsHomological R (ChainDGCategory.extension F W) where
  add_d {X Y f} h hf := by
    obtain ⟨A, B, g, a, b, ha, hb, hg, rfl⟩ := hf
    obtain ⟨k, hk⟩ := hF A B (a.symm.homCongr b.symm h)
    refine ⟨A, B, g + d A B k, a, b, ha, hb, hW.add_d k hg, ?_⟩
    rw [F.map_add, IsDGFunctor.map_d, hk, Iso.homCongr_apply, Preadditive.add_comp,
      Preadditive.comp_add, ← d_comp_of_right _ hb, ← d_comp_of_left (closedDegZero_iso_inv _ ha)]
    simp [Iso.homCongr_apply]
  homCongr {X X' Y Y' f a b} ha hb hf := by
    obtain ⟨A, B, g, a', b', ha', hb', hg, rfl⟩ := hf
    exact ⟨A, B, g, a' ≪≫ a, b' ≪≫ b, (closedDegZero D).comp_mem _ _ ha' ha,
      (closedDegZero D).comp_mem _ _ hb' hb, hg, by simp [Iso.homCongr_apply]⟩

theorem IsHomological.extension_map_iff (hW : IsHomological R W)
    (hF : ∀ A B, Function.Bijective (F.map : (A ⟶ B) → _)) :
    ChainDGCategory.extension F W (F.map f) ↔ W f := by
  refine ⟨?_, fun h => ⟨X, Y, f, Iso.refl _, Iso.refl _, (closedDegZero D).id_mem _,
    (closedDegZero D).id_mem _, h, by simp⟩⟩
  rintro ⟨A, B, g, a, b, ha, hb, hg, e⟩
  have : F.Faithful := ⟨fun h => (hF _ _).1 h⟩
  have : F.Full := ⟨fun h => (hF _ _).2 h⟩
  have h {X Y : C} (e : F.obj X ≅ F.obj Y) (he : closedDegZero D e.hom) :
      closedDegZero C (F.preimageIso e).hom :=
    closedDegZero_of_map (F := F) (fun A B => (hF A B).1) (by simpa using he)
  have := hW.homCongr (h a ha) (h b hb) hg
  convert this using 1
  exact F.map_injective (e.symm.trans (by simp [Iso.homCongr_apply]))

end Extension

end ChainDGCategory

namespace TwistedComplexes

open ChainDGCategory DGSymmetricMonoidalCategory

variable {R : Type w} [CommRing R] {A : Type u} [Category.{v} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u'} [Category.{v'} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]

/-- A class of morphisms of a dg category, as a class of morphisms of its twisted complexes. -/
abbrev classOf (W : MorphismProperty B) : MorphismProperty (TwistedComplexes.{t} R B) :=
  extension (inclusion R B).toFunctor W

variable {W : MorphismProperty B} (hW : IsHomological R W)

include hW

theorem isHomological_classOf : IsHomological R (classOf.{t} (R := R) W) :=
  hW.extension fun X Y => (inclusion_bijective X Y).2

theorem classOf_inclusion_iff {X Y : B} (f : X ⟶ Y) :
    classOf.{t} (R := R) W ((inclusion R B).map f) ↔ W f :=
  hW.extension_map_iff inclusion_bijective

theorem classOf_map_iff (F : DGSymmetricMonoidalFunctor R A B) {X Y : A} (f : X ⟶ Y) :
    classOf.{t} (R := R) W ((map F).map ((inclusion R A).map f)) ↔ W (F.map f) := by
  rw [← classOf_inclusion_iff hW, ← (isHomological_classOf hW).homCongr_iff (inclusionIso_mem F X)
    (inclusionIso_mem F Y), Iso.homCongr_apply, map_comp_inclusionIso, Iso.inv_hom_id_assoc]

/-- Classes that agree on the morphisms between two objects agree on those between twisted complexes
isomorphic to them. -/
theorem classOf_map_iff_of_closedIso {B' : Type*} [Category* B'] [Preadditive B'] [Linear R B']
    [ChainDGCategory R B'] [DGSymmetricMonoidalCategory R B'] {W' : MorphismProperty B'}
    (hW' : IsHomological R W') {F : DGSymmetricMonoidalFunctor R A B}
    {G : DGSymmetricMonoidalFunctor R A B'} {a b : A}
    (h : ∀ e : a ⟶ b, d a b e = 0 → (W (F.map e) ↔ W' (G.map e))) {X Y : TwistedComplexes.{t} R A}
    (hX : ClosedIso ((inclusion R A).obj a) X) (hY : ClosedIso ((inclusion R A).obj b) Y)
    {f : X ⟶ Y} (hf : d X Y f = 0) : classOf.{t} (R := R) W ((map F).map f) ↔
      classOf.{t} (R := R) W' ((map G).map f) := by
  obtain ⟨α, hα⟩ := hX
  obtain ⟨β, hβ⟩ := hY
  obtain ⟨e, he⟩ := (inclusion_bijective a b).2 (α.hom ≫ f ≫ β.inv)
  have he' : d a b e = 0 := (inclusion_bijective.{t} (R := R) a b).1 (by
    rw [(inclusion R A).map_d, he, d_comp_of_left hα,
      d_comp_of_right _ (closedDegZero_iso_inv _ hβ), hf, Limits.zero_comp, Limits.comp_zero]
    exact ((inclusion.{t} R A).toFunctor.map_zero a b).symm)
  have hf' : f = α.homCongr β ((inclusion R A).map e) := by simp [he, Iso.homCongr_apply]
  have h₁ := ((isHomological_classOf hW).inverseImage (map F).toFunctor).homCongr_iff hα hβ
    (f := (inclusion R A).map e)
  have h₂ := ((isHomological_classOf hW').inverseImage (map G).toFunctor).homCongr_iff hα hβ
    (f := (inclusion R A).map e)
  rw [hf']
  exact h₁.trans ((classOf_map_iff hW F e).trans ((h e he').trans
    ((classOf_map_iff hW' G e).symm.trans h₂.symm)))

end TwistedComplexes

end CategoryTheory
