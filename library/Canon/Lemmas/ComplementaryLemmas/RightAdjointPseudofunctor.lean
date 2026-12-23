import Mathlib.CategoryTheory.Bicategory.Adjunction.Adj
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor

/-!
# The pseudofunctor of right adjoints

Let `F` be a pseudofunctor on a category `C`, read as direct image, such that `F(f)` has a right
adjoint for every map `f` of `C`. The right adjoints form a pseudofunctor on the opposite category,
with the comparisons conjugate to those of `F`. Its Beck-Chevalley maps are conjugate to those of
`F` for left adjoints of `F(f)`, if there are such.

## Main definitions

* `ComplementaryLemmas.rightAdjoints`: the pseudofunctor of right adjoints.

## Main results

* `ComplementaryLemmas.mateEquiv_symm_isoMapOfCommSq`: its Beck-Chevalley maps.
* `ComplementaryLemmas.isIso_mateEquiv_symm_rightAdjoints_iff`: they are invertible if and only if those
  for left adjoints are.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory Bicategory Opposite

namespace ComplementaryLemmas

variable {C : Type u₁} [Category.{v₁} C] {B : Type u₂} [Bicategory.{w, v₂} B]
  (F : LocallyDiscrete C ⥤ᵖ B) {r : ∀ {X Y : C}, (X ⟶ Y) → (F.obj ⟨Y⟩ ⟶ F.obj ⟨X⟩)}
  (adj : ∀ {X Y : C} (f : X ⟶ Y), F.map f.toLoc ⊣ r f)

/-- The value of `F` at a map, as a map in the bicategory of adjunctions. -/
abbrev adjointMap {X Y : C} (f : X ⟶ Y) : Adj.mk (F.obj ⟨X⟩) ⟶ Adj.mk (F.obj ⟨Y⟩) :=
  Adj.Hom.mk (adj f)

/-- The comparison for an identity in the bicategory of adjunctions. -/
def adjointMapId (X : C) : adjointMap F adj (𝟙 X) ≅ 𝟙 _ :=
  Adj.iso₂Mk (F.mapId ⟨X⟩)
    (conjugateIsoEquiv (Adjunction.id _) (adj (𝟙 X)) (F.mapId ⟨X⟩)) rfl

/-- The comparison for a composite in the bicategory of adjunctions. -/
def adjointMapComp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    adjointMap F adj (f ≫ g) ≅ adjointMap F adj f ≫ adjointMap F adj g :=
  Adj.iso₂Mk (F.mapComp f.toLoc g.toLoc)
    (conjugateIsoEquiv ((adj f).comp (adj g)) (adj (f ≫ g)) (F.mapComp f.toLoc g.toLoc)) rfl

/-- The right adjoint part of an equality of adjunctions. -/
theorem eqToHom_τr {a b : Adj B} {α β : a ⟶ b} (h : α = β) :
    (eqToHom h).τr = eqToHom (congrArg Adj.Hom.r h.symm) := by
  subst h
  rfl

/-- The left adjoint part of an equality of adjunctions. -/
theorem eqToHom_τl {a b : Adj B} {α β : a ⟶ b} (h : α = β) :
    (eqToHom h).τl = eqToHom (congrArg Adj.Hom.l h) := by
  subst h
  rfl

theorem adjointMapComp_assoc {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    (adjointMapComp F adj (f ≫ g) h).hom ≫ (adjointMapComp F adj f g).hom ▷ _ ≫
      (α_ _ _ _).hom ≫ _ ◁ (adjointMapComp F adj g h).inv ≫
        (adjointMapComp F adj f (g ≫ h)).inv =
      eqToHom (congrArg (fun k => adjointMap F adj k) (Category.assoc f g h)) := by
  refine Adj.hom₂_ext ?_
  rw [eqToHom_τl]
  refine (F.map₂_associator f.toLoc g.toLoc h.toLoc).symm.trans ?_
  rw [Strict.associator_eqToIso, eqToIso.hom, PrelaxFunctor.map₂_eqToHom]
  rfl

theorem adjointMapComp_id_left {X Y : C} (f : X ⟶ Y) :
    adjointMapComp F adj (𝟙 X) f ≪≫ whiskerRightIso (adjointMapId F adj X) _ ≪≫ λ_ _ =
      eqToIso (congrArg (fun k => adjointMap F adj k) (Category.id_comp f)) := by
  refine Iso.ext (Adj.hom₂_ext ?_)
  rw [eqToIso.hom, eqToHom_τl]
  refine (F.map₂_left_unitor f.toLoc).symm.trans ?_
  rw [Strict.leftUnitor_eqToIso, eqToIso.hom, PrelaxFunctor.map₂_eqToHom]
  rfl

theorem adjointMapComp_id_right {X Y : C} (f : X ⟶ Y) :
    adjointMapComp F adj f (𝟙 Y) ≪≫ whiskerLeftIso _ (adjointMapId F adj Y) ≪≫ ρ_ _ =
      eqToIso (congrArg (fun k => adjointMap F adj k) (Category.comp_id f)) := by
  refine Iso.ext (Adj.hom₂_ext ?_)
  rw [eqToIso.hom, eqToHom_τl]
  refine (F.map₂_right_unitor f.toLoc).symm.trans ?_
  rw [Strict.rightUnitor_eqToIso, eqToIso.hom, PrelaxFunctor.map₂_eqToHom]
  rfl

/-- The pseudofunctor of right adjoints of the values of `F`. -/
def rightAdjoints : LocallyDiscrete Cᵒᵖ ⥤ᵖ B :=
  LocallyDiscrete.mkPseudofunctor (fun X => F.obj ⟨X.unop⟩) (fun f => r f.unop)
    (fun X => Adj.rIso (adjointMapId F adj X.unop))
    (fun f g => Adj.rIso (adjointMapComp F adj g.unop f.unop))
    (fun f g h => by
      have key := congrArg Adj.Hom₂.τr (adjointMapComp_assoc F adj h.unop g.unop f.unop)
      rw [eqToHom_τr] at key
      refine Eq.trans ?_ key
      simp only [Adj.comp_τr, Category.assoc]
      rfl)
    (fun f => by
      have key := congrArg (fun e => e.inv.τr) (adjointMapComp_id_right F adj f.unop)
      simp only [eqToIso.inv, eqToHom_τr] at key
      refine Eq.trans ?_ key
      simp only [Iso.trans_inv, Adj.comp_τr, Category.assoc]
      rfl)
    (fun f => by
      have key := congrArg (fun e => e.inv.τr) (adjointMapComp_id_left F adj f.unop)
      simp only [eqToIso.inv, eqToHom_τr] at key
      refine Eq.trans ?_ key
      simp only [Iso.trans_inv, Adj.comp_τr, Category.assoc]
      rfl)

theorem rightAdjoints_mapComp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (rightAdjoints F adj).mapComp g.op.toLoc f.op.toLoc =
      conjugateIsoEquiv (adj (f ≫ g)) ((adj f).comp (adj g))
        (F.mapComp f.toLoc g.toLoc).symm :=
  rfl

theorem rightAdjoints_mapComp' {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    (e : f ≫ g = h) :
    (rightAdjoints F adj).mapComp' g.op.toLoc f.op.toLoc h.op.toLoc
      (congrArg (fun k => k.op.toLoc) e) =
      conjugateIsoEquiv (adj h) ((adj f).comp (adj g))
        (F.mapComp' f.toLoc g.toLoc h.toLoc (congrArg Quiver.Hom.toLoc e)).symm := by
  subst e
  have h₁ := (rightAdjoints F adj).mapComp'_eq_mapComp g.op.toLoc f.op.toLoc
  have h₂ := F.mapComp'_eq_mapComp f.toLoc g.toLoc
  refine (h₁.trans (rightAdjoints_mapComp F adj f g)).trans ?_
  rw [← h₂]
  rfl

/-- The identification of the right adjoints along the two sides of a square is conjugate to that of
the values of `F`. -/
theorem rightAdjoints_isoMapOfCommSq_hom {X₁ X₂ Y₁ Y₂ : C} {t : X₁ ⟶ Y₁} {l : X₁ ⟶ X₂}
    {s : Y₁ ⟶ Y₂} {b : X₂ ⟶ Y₂} (sq : CommSq t l s b) :
    ((rightAdjoints F adj).isoMapOfCommSq sq.flip.op.toLoc).hom =
      conjugateEquiv ((adj t).comp (adj s)) ((adj l).comp (adj b))
        (F.isoMapOfCommSq sq.flip.toLoc).hom := by
  have h₁ := (rightAdjoints F adj).isoMapOfCommSq_eq sq.flip.op.toLoc (t ≫ s).op.toLoc rfl
  have h₂ := F.isoMapOfCommSq_eq sq.flip.toLoc (t ≫ s).toLoc (congrArg Quiver.Hom.toLoc sq.w.symm)
  rw [h₂]
  refine (congrArg Iso.hom h₁).trans ?_
  have h₃ := rightAdjoints_mapComp' F adj t s (t ≫ s) rfl
  have h₄ := rightAdjoints_mapComp' F adj l b (t ≫ s) sq.w.symm
  refine (congrArg₂ (fun i j => i.inv ≫ j.hom) h₃ h₄).trans ?_
  exact conjugateEquiv_comp _ _ _ _ _

/-- The Beck-Chevalley map of the right adjoints, for the direct images `F(f)`, is a mate of the
identification of the direct images along the two sides of the square. -/
theorem mateEquiv_symm_isoMapOfCommSq {X₁ X₂ Y₁ Y₂ : C} {t : X₁ ⟶ Y₁} {l : X₁ ⟶ X₂}
    {s : Y₁ ⟶ Y₂} {b : X₂ ⟶ Y₂} (sq : CommSq t l s b) :
    (mateEquiv (adj s) (adj l)).symm ((rightAdjoints F adj).isoMapOfCommSq sq.flip.op.toLoc).hom =
      mateEquiv (adj t) (adj b) (F.isoMapOfCommSq sq.flip.toLoc).hom := by
  refine (Equiv.symm_apply_eq _).2 ((rightAdjoints_isoMapOfCommSq_hom F adj sq).trans ?_)
  exact (iterated_mateEquiv_conjugateEquiv (adj t) (adj b) (adj l) (adj s) _).symm

/-- The Beck-Chevalley map of the right adjoints `F(f)^!` of the direct images `F(f)` is conjugate
to that of their left adjoints, so one is invertible if and only if the other is. -/
theorem isIso_mateEquiv_symm_rightAdjoints_iff {X₁ X₂ Y₁ Y₂ : C} {t : X₁ ⟶ Y₁} {l : X₁ ⟶ X₂}
    {s : Y₁ ⟶ Y₂} {b : X₂ ⟶ Y₂} (sq : CommSq t l s b) {p : F.obj ⟨Y₂⟩ ⟶ F.obj ⟨Y₁⟩}
    (hp : p ⊣ F.map s.toLoc) {p' : F.obj ⟨X₂⟩ ⟶ F.obj ⟨X₁⟩} (hp' : p' ⊣ F.map l.toLoc) :
    IsIso ((mateEquiv (adj s) (adj l)).symm
      ((rightAdjoints F adj).isoMapOfCommSq sq.flip.op.toLoc).hom) ↔
      IsIso ((mateEquiv hp' hp).symm (F.isoMapOfCommSq sq.flip.toLoc).hom) := by
  rw [mateEquiv_symm_isoMapOfCommSq F adj sq]
  have h := iterated_mateEquiv_conjugateEquiv hp' hp (adj b) (adj t)
    ((mateEquiv hp' hp).symm (F.isoMapOfCommSq sq.flip.toLoc).hom)
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  exact ⟨fun h' => @conjugateEquiv_of_iso _ _ _ _ _ _ _ _ (hp'.comp (adj t)) ((adj b).comp hp) _ h',
    fun _ => conjugateEquiv_iso (hp'.comp (adj t)) ((adj b).comp hp) _⟩

end ComplementaryLemmas
