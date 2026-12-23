import Canon.Lemmas.ComplementaryLemmas.RightAdjointPseudofunctor

/-!
# The pseudofunctor of left adjoints

Let `F` be a pseudofunctor on a category `C`, read as direct image, such that `F(f)` has a left
adjoint for every map `f` of `C`, the inverse image. The left adjoints form a pseudofunctor on the
opposite category, with the comparisons conjugate to those of `F`. If the inverse images along two
opposite sides of a square have left adjoints again, the Beck-Chevalley map for these is conjugate
to that of `F`.

## Main definitions

* `ComplementaryLemmas.leftAdjoints`: the pseudofunctor of left adjoints.

## Main results

* `ComplementaryLemmas.isIso_mateEquiv_symm_leftAdjoints_iff`: its Beck-Chevalley maps are invertible if
  and only if those of `F` are.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory Bicategory Opposite

namespace ComplementaryLemmas

variable {C : Type u₁} [Category.{v₁} C] {B : Type u₂} [Bicategory.{w, v₂} B]
  (F : LocallyDiscrete C ⥤ᵖ B) {l : ∀ {X Y : C}, (X ⟶ Y) → (F.obj ⟨Y⟩ ⟶ F.obj ⟨X⟩)}
  (adj : ∀ {X Y : C} (f : X ⟶ Y), l f ⊣ F.map f.toLoc)

/-- The value of `F` at a map with its left adjoint, as a map in the bicategory of adjunctions. -/
abbrev inverseMap {X Y : C} (f : X ⟶ Y) : Adj.mk (F.obj ⟨Y⟩) ⟶ Adj.mk (F.obj ⟨X⟩) :=
  Adj.Hom.mk (adj f)

/-- An isomorphism of right adjoints, with the conjugate isomorphism of left adjoints. -/
def isoOfRight {a b : Adj B} {α β : a ⟶ b} (e : β.r ≅ α.r) : α ≅ β :=
  Adj.iso₂Mk ((conjugateIsoEquiv β.adj α.adj).symm e) e (Equiv.apply_symm_apply _ _)

/-- Transformations of adjunctions are determined by the right adjoints. -/
theorem hom₂_ext_right {a b : Adj B} {α β : a ⟶ b} {x y : α ⟶ β} (h : x.τr = y.τr) : x = y :=
  Adj.hom₂_ext (x.conjugateEquiv_symm_τr.symm.trans
    ((congrArg _ h).trans y.conjugateEquiv_symm_τr))

/-- The comparison for an identity in the bicategory of adjunctions. -/
abbrev inverseMapId (X : C) : inverseMap F adj (𝟙 X) ≅ 𝟙 _ :=
  isoOfRight (F.mapId ⟨X⟩).symm

/-- The comparison for a composite in the bicategory of adjunctions. -/
abbrev inverseMapComp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    inverseMap F adj (f ≫ g) ≅ inverseMap F adj g ≫ inverseMap F adj f :=
  isoOfRight (F.mapComp f.toLoc g.toLoc).symm

theorem inverseMapComp_assoc {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    (inverseMapComp F adj f (g ≫ h)).hom ≫ (inverseMapComp F adj g h).hom ▷ _ ≫
      (α_ _ _ _).hom ≫ _ ◁ (inverseMapComp F adj f g).inv ≫
        (inverseMapComp F adj (f ≫ g) h).inv =
      eqToHom (congrArg (fun k => inverseMap F adj k) (Category.assoc f g h).symm) := by
  refine hom₂_ext_right ?_
  rw [eqToHom_τr]
  have key := F.map₂_associator f.toLoc g.toLoc h.toLoc
  rw [Strict.associator_eqToIso, eqToIso.hom, PrelaxFunctor.map₂_eqToHom] at key
  refine Eq.trans ?_ key.symm
  simp only [Adj.comp_τr, Category.assoc]
  rfl

theorem inverseMapComp_id_right {X Y : C} (f : X ⟶ Y) :
    (inverseMapComp F adj f (𝟙 Y)).hom ≫ (inverseMapId F adj Y).hom ▷ _ ≫ (λ_ _).hom =
      eqToHom (congrArg (fun k => inverseMap F adj k) (Category.comp_id f)) := by
  refine hom₂_ext_right ?_
  have key : F.mapComp f.toLoc (𝟙 _) ≪≫ whiskerLeftIso _ (F.mapId _) ≪≫ ρ_ _ =
      eqToIso (congrArg (fun k => F.map k.toLoc) (Category.comp_id f)) := Iso.ext (by
    refine (F.map₂_right_unitor f.toLoc).symm.trans ?_
    rw [Strict.rightUnitor_eqToIso, eqToIso.hom, PrelaxFunctor.map₂_eqToHom]
    rfl)
  rw [eqToHom_τr]
  refine Eq.trans ?_ (congrArg Iso.inv key)
  simp only [Iso.trans_inv, Adj.comp_τr, Category.assoc]
  rfl

theorem inverseMapComp_id_left {X Y : C} (f : X ⟶ Y) :
    (inverseMapComp F adj (𝟙 X) f).hom ≫ _ ◁ (inverseMapId F adj X).hom ≫ (ρ_ _).hom =
      eqToHom (congrArg (fun k => inverseMap F adj k) (Category.id_comp f)) := by
  refine hom₂_ext_right ?_
  have key : F.mapComp (𝟙 _) f.toLoc ≪≫ whiskerRightIso (F.mapId _) _ ≪≫ λ_ _ =
      eqToIso (congrArg (fun k => F.map k.toLoc) (Category.id_comp f)) := Iso.ext (by
    refine (F.map₂_left_unitor f.toLoc).symm.trans ?_
    rw [Strict.leftUnitor_eqToIso, eqToIso.hom, PrelaxFunctor.map₂_eqToHom]
    rfl)
  rw [eqToHom_τr]
  refine Eq.trans ?_ (congrArg Iso.inv key)
  simp only [Iso.trans_inv, Adj.comp_τr, Category.assoc]
  rfl

/-- The pseudofunctor of left adjoints of the values of `F`. -/
def leftAdjoints : LocallyDiscrete Cᵒᵖ ⥤ᵖ B :=
  LocallyDiscrete.mkPseudofunctor (fun X => F.obj ⟨X.unop⟩) (fun f => l f.unop)
    (fun X => Adj.lIso (inverseMapId F adj X.unop))
    (fun f g => Adj.lIso (inverseMapComp F adj g.unop f.unop))
    (fun f g h => by
      have key := congrArg Adj.Hom₂.τl (inverseMapComp_assoc F adj h.unop g.unop f.unop)
      rw [eqToHom_τl] at key
      exact key)
    (fun f => by
      have key := congrArg Adj.Hom₂.τl (inverseMapComp_id_right F adj f.unop)
      rw [eqToHom_τl] at key
      exact key)
    (fun f => by
      have key := congrArg Adj.Hom₂.τl (inverseMapComp_id_left F adj f.unop)
      rw [eqToHom_τl] at key
      exact key)

theorem leftAdjoints_mapComp' {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (e : f ≫ g = h) :
    conjugateIsoEquiv ((adj g).comp (adj f)) (adj h) ((leftAdjoints F adj).mapComp' g.op.toLoc
      f.op.toLoc h.op.toLoc (congrArg (fun k => k.op.toLoc) e)) =
      (F.mapComp' f.toLoc g.toLoc h.toLoc (congrArg Quiver.Hom.toLoc e)).symm := by
  subst e
  have h₁ := (leftAdjoints F adj).mapComp'_eq_mapComp g.op.toLoc f.op.toLoc
  have h₂ := F.mapComp'_eq_mapComp f.toLoc g.toLoc
  exact (congrArg (conjugateIsoEquiv ((adj g).comp (adj f)) (adj (f ≫ g))) h₁).trans
    ((Equiv.apply_symm_apply _ _).trans (congrArg Iso.symm h₂.symm))

/-- The identification of the left adjoints along the two sides of a square is conjugate to that of
the values of `F`. -/
theorem leftAdjoints_isoMapOfCommSq_hom {X₁ X₂ Y₁ Y₂ : C} {t : X₁ ⟶ Y₁} {k : X₁ ⟶ X₂}
    {s : Y₁ ⟶ Y₂} {b : X₂ ⟶ Y₂} (sq : CommSq t k s b) :
    conjugateEquiv ((adj b).comp (adj k)) ((adj s).comp (adj t))
      ((leftAdjoints F adj).isoMapOfCommSq sq.flip.op.toLoc).hom =
      (F.isoMapOfCommSq sq.flip.toLoc).hom := by
  have h₁ := (leftAdjoints F adj).isoMapOfCommSq_eq sq.flip.op.toLoc (t ≫ s).op.toLoc rfl
  have h₂ := F.isoMapOfCommSq_eq sq.flip.toLoc (t ≫ s).toLoc (congrArg Quiver.Hom.toLoc sq.w.symm)
  have h₃ := leftAdjoints_mapComp' F adj t s (t ≫ s) rfl
  have h₄ := leftAdjoints_mapComp' F adj k b (t ≫ s) sq.w.symm
  rw [h₂]
  refine (congrArg _ (congrArg Iso.hom h₁)).trans
    ((conjugateEquiv_comp _ (adj (t ≫ s)) _ _ _).symm.trans ?_)
  exact congrArg₂ (fun i j => i.hom ≫ j.inv) h₄ h₃

/-- The Beck-Chevalley map of the inverse images, for left adjoints `p` and `p'` of the inverse
images along `s` and `k`, is conjugate to that of `F`, so one is invertible if and only if the other
is. -/
theorem isIso_mateEquiv_symm_leftAdjoints_iff {X₁ X₂ Y₁ Y₂ : C} {t : X₁ ⟶ Y₁} {k : X₁ ⟶ X₂}
    {s : Y₁ ⟶ Y₂} {b : X₂ ⟶ Y₂} (sq : CommSq t k s b) {p : F.obj ⟨Y₁⟩ ⟶ F.obj ⟨Y₂⟩}
    (hp : p ⊣ l s) {p' : F.obj ⟨X₁⟩ ⟶ F.obj ⟨X₂⟩} (hp' : p' ⊣ l k) :
    IsIso ((mateEquiv hp hp').symm
      ((leftAdjoints F adj).isoMapOfCommSq sq.flip.op.toLoc).hom) ↔
      IsIso ((mateEquiv (adj k) (adj s)).symm (F.isoMapOfCommSq sq.flip.toLoc).hom) := by
  let α : l s ≫ l t ⟶ l b ≫ l k := ((leftAdjoints F adj).isoMapOfCommSq sq.flip.op.toLoc).hom
  have h₁ := iterated_mateEquiv_conjugateEquiv hp hp' (adj t) (adj b) ((mateEquiv hp hp').symm α)
  have h₂ : mateEquiv (adj b) (adj t) α =
      (mateEquiv (adj k) (adj s)).symm (F.isoMapOfCommSq sq.flip.toLoc).hom :=
    (Equiv.eq_symm_apply _).2 ((iterated_mateEquiv_conjugateEquiv (adj b) (adj t) (adj s) (adj k)
      α).trans (leftAdjoints_isoMapOfCommSq_hom F adj sq))
  rw [Equiv.apply_symm_apply] at h₁
  rw [← h₂, h₁]
  exact ⟨fun h => @conjugateEquiv_iso _ _ _ _ _ _ _ _ (hp.comp (adj b)) ((adj t).comp hp') _ h,
    fun h => @conjugateEquiv_of_iso _ _ _ _ _ _ _ _ (hp.comp (adj b)) ((adj t).comp hp') _ h⟩

end ComplementaryLemmas
