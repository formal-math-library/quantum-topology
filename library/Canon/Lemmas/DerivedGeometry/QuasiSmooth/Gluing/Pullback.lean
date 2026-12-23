/-
The sheafified square of a family of spectra glued along steps.
-/
import Canon.DerivedGeometry.QuasiSmooth.Sing
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Gluing.Representable
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Glued spectra over glued spectra

Two families of spectra are glued along steps and a family of maps respects the steps.  When the
points over a step lift across it and two points of one index over the same point which are joined
by steps agree locally, the glued family restricts over each index to the spectrum of that index.

## Main results

* `DerivedGeometry.exists_lift_of_eqvGen`: points lift across zigzags of steps.
* `DerivedGeometry.isPullback_sheafify_gluedPointsMap`: the square of an index is a pullback.
* `DerivedGeometry.isIso_sheafifyMap_gluedPointsMap_iff`: the sheafified map is an isomorphism
  exactly when all the maps of algebras are.
-/

universe u

open CategoryTheory Opposite Limits

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {ι : Type (u + 1)}
  {T : ι → CommAlgCat.{u} k}
  {rT : ∀ ⦃i j : ι⦄ ⦃S : CommAlgCat.{u} k⦄, (T i ⟶ S) → (T j ⟶ S) → Prop}
  {hT : ∀ ⦃i j : ι⦄ ⦃S S' : CommAlgCat.{u} k⦄ (g : S ⟶ S') (a : T i ⟶ S) (b : T j ⟶ S),
    rT a b → rT (a ≫ g) (b ≫ g)}
  {B : ι → CommAlgCat.{u} k}
  {rB : ∀ ⦃i j : ι⦄ ⦃S : CommAlgCat.{u} k⦄, (B i ⟶ S) → (B j ⟶ S) → Prop}
  {hB : ∀ ⦃i j : ι⦄ ⦃S S' : CommAlgCat.{u} k⦄ (g : S ⟶ S') (a : B i ⟶ S) (b : B j ⟶ S),
    rB a b → rB (a ≫ g) (b ≫ g)}
  {η : ∀ i, B i ⟶ T i}
  {hη : ∀ ⦃i j : ι⦄ ⦃S : CommAlgCat.{u} k⦄ (a : T i ⟶ S) (b : T j ⟶ S),
    rT a b → rB (η i ≫ a) (η j ≫ b)}
  (hfwd : ∀ ⦃i j : ι⦄ ⦃S : CommAlgCat.{u} k⦄ (a : B i ⟶ S) (b : B j ⟶ S) (t : T i ⟶ S),
    rB a b → η i ≫ t = a → ∃ t', η j ≫ t' = b ∧ rT t t')
  (hbwd : ∀ ⦃i j : ι⦄ ⦃S : CommAlgCat.{u} k⦄ (a : B i ⟶ S) (b : B j ⟶ S) (t' : T j ⟶ S),
    rB a b → η j ≫ t' = b → ∃ t, η i ≫ t = a ∧ rT t t')

include hfwd hbwd in
/-- Points lift across zigzags of steps, in both directions. -/
theorem exists_lift_of_eqvGen {S : CommAlgCat.{u} k} {p q : Σ i, (B i ⟶ S)}
    (h : Relation.EqvGen (fun p q : Σ i, (B i ⟶ S) => rB p.2 q.2) p q) :
    (∀ t : T p.1 ⟶ S, η p.1 ≫ t = p.2 → ∃ t', η q.1 ≫ t' = q.2 ∧
      Relation.EqvGen (fun p q : Σ i, (T i ⟶ S) => rT p.2 q.2) ⟨p.1, t⟩ ⟨q.1, t'⟩) ∧
    (∀ t' : T q.1 ⟶ S, η q.1 ≫ t' = q.2 → ∃ t, η p.1 ≫ t = p.2 ∧
      Relation.EqvGen (fun p q : Σ i, (T i ⟶ S) => rT p.2 q.2) ⟨p.1, t⟩ ⟨q.1, t'⟩) := by
  induction h with
  | rel p q h =>
    refine ⟨fun t ht => ?_, fun t' ht' => ?_⟩
    · obtain ⟨t', ht', h'⟩ := hfwd p.2 q.2 t h ht
      exact ⟨t', ht', .rel _ _ h'⟩
    · obtain ⟨t, ht, h'⟩ := hbwd p.2 q.2 t' h ht'
      exact ⟨t, ht, .rel _ _ h'⟩
  | refl p => exact ⟨fun t ht => ⟨t, ht, .refl _⟩, fun t ht => ⟨t, ht, .refl _⟩⟩
  | symm p q _ ih =>
    refine ⟨fun t ht => ?_, fun t' ht' => ?_⟩
    · obtain ⟨t', ht', h'⟩ := ih.2 t ht
      exact ⟨t', ht', .symm _ _ h'⟩
    · obtain ⟨t, ht, h'⟩ := ih.1 t' ht'
      exact ⟨t, ht, .symm _ _ h'⟩
  | trans p q r _ _ ih₁ ih₂ =>
    refine ⟨fun t ht => ?_, fun t'' ht'' => ?_⟩
    · obtain ⟨t', ht', h'⟩ := ih₁.1 t ht
      obtain ⟨t'', ht'', h''⟩ := ih₂.1 t' ht'
      exact ⟨t'', ht'', .trans _ _ _ h' h''⟩
    · obtain ⟨t', ht', h'⟩ := ih₂.2 t'' ht''
      obtain ⟨t, ht, h''⟩ := ih₁.2 t' ht'
      exact ⟨t, ht, .trans _ _ _ h'' h'⟩

variable (hloop : ∀ ⦃i : ι⦄ ⦃S : CommAlgCat.{u} k⦄ (t t' : T i ⟶ S), η i ≫ t = η i ≫ t' →
    Relation.EqvGen (fun p q : Σ i, (T i ⟶ S) => rT p.2 q.2) ⟨i, t⟩ ⟨i, t'⟩ →
      Ideal.span {x : S | ∀ (S' : CommAlgCat.{u} k) (g : S ⟶ S'),
        IsUnit (g.hom x) → t ≫ g = t' ≫ g} = ⊤)

include hfwd hbwd hloop in
/-- The square of an index before sheafification is a pullback. -/
theorem isPullback_gluedPointsMap (i : ι) :
    IsPullback
      ((uliftYonedaEquiv.{u + 1} (X := op (T i))
        (F := unopUnop _ ⋙ gluedPoints T rT hT)).symm (Quot.mk _ ⟨i, 𝟙 (T i)⟩))
      (uliftYoneda.{u + 1}.map (η i).op)
      (Functor.whiskerLeft (unopUnop _) (gluedPointsMap T rT hT B rB hB η hη))
      ((uliftYonedaEquiv.{u + 1} (X := op (B i))
        (F := unopUnop _ ⋙ gluedPoints B rB hB)).symm (Quot.mk _ ⟨i, 𝟙 (B i)⟩)) := by
  refine IsPullback.of_forall_isPullback_app fun S => ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨t⟩
    exact congrArg (Quot.mk _) (congrArg (Sigma.mk i)
      (((congrArg (η i ≫ ·) (Category.id_comp t.unop)).trans
        (Category.id_comp (η i ≫ t.unop)).symm)))
  · rintro ⟨t⟩ ⟨t'⟩ ⟨h₁, h₂⟩
    have hb : η i ≫ t.unop = η i ≫ t'.unop := congrArg (fun z => z.down.unop) h₂
    have ht : (Quot.mk (fun p q : Σ i, (T i ⟶ S.unop.unop) => rT p.2 q.2) ⟨i, t.unop⟩) =
        Quot.mk _ ⟨i, t'.unop⟩ :=
      (congrArg (fun m => Quot.mk _ (Sigma.mk i m)) (Category.id_comp t.unop).symm).trans
        (h₁.trans (congrArg (fun m => Quot.mk _ (Sigma.mk i m)) (Category.id_comp t'.unop)))
    exact ULift.ext _ _ (Quiver.Hom.unop_inj
      (hom_ext_of_span_eq_top (hloop t.unop t'.unop hb (Quot.eqvGen_exact ht))))
  · rintro x ⟨b⟩ h
    induction x using Quot.ind with
    | mk p =>
      have h' : Quot.mk (fun p q : Σ i, (B i ⟶ S.unop.unop) => rB p.2 q.2) ⟨p.1, η p.1 ≫ p.2⟩ =
          Quot.mk _ ⟨i, b.unop⟩ :=
        h.trans (congrArg (fun m => Quot.mk _ (Sigma.mk i m)) (Category.id_comp b.unop))
      obtain ⟨t, ht, ht'⟩ := (exists_lift_of_eqvGen hfwd hbwd (Quot.eqvGen_exact h')).1 p.2 rfl
      refine ⟨ULift.up t.op, ?_, ULift.ext _ _ (Quiver.Hom.unop_inj ht)⟩
      exact (congrArg (fun m => Quot.mk _ (Sigma.mk i m)) (Category.id_comp t)).trans
        (Quot.eqvGen_sound ht').symm

include hfwd hbwd hloop in
/-- **The square of an index is a pullback of sheaves.** -/
theorem isPullback_sheafify_gluedPointsMap (i : ι) :
    IsPullback
      ((uliftYonedaEquiv.{u + 1} (X := op (T i))
        (F := sheafify (zariskiTopology k) (unopUnop _ ⋙ gluedPoints T rT hT))).symm
          ((toSheafify (zariskiTopology k) (unopUnop _ ⋙ gluedPoints T rT hT)).app _
            (Quot.mk _ ⟨i, 𝟙 (T i)⟩)))
      (uliftYoneda.{u + 1}.map (η i).op)
      (sheafifyMap (zariskiTopology k)
        (Functor.whiskerLeft (unopUnop _) (gluedPointsMap T rT hT B rB hB η hη)))
      ((uliftYonedaEquiv.{u + 1} (X := op (B i))
        (F := sheafify (zariskiTopology k) (unopUnop _ ⋙ gluedPoints B rB hB))).symm
          ((toSheafify (zariskiTopology k) (unopUnop _ ⋙ gluedPoints B rB hB)).app _
            (Quot.mk _ ⟨i, 𝟙 (B i)⟩))) := by
  have := isIso_toSheafify (zariskiTopology k) (isSheaf_uliftYoneda.{u + 1} (T i))
  have := isIso_toSheafify (zariskiTopology k) (isSheaf_uliftYoneda.{u + 1} (B i))
  refine IsPullback.of_iso ((isPullback_gluedPointsMap (hη := hη) hfwd hbwd hloop i).map
    (presheafToSheaf (zariskiTopology k) (Type (u + 1)) ⋙ sheafToPresheaf _ _))
    (asIso (toSheafify _ _)).symm (Iso.refl _) (asIso (toSheafify _ _)).symm (Iso.refl _)
    ?_ ?_ ?_ ?_
  · rw [Iso.symm_hom, asIso_inv, IsIso.eq_inv_comp, Iso.refl_hom, Category.comp_id]
    exact (toSheafify_naturality (zariskiTopology k) _).symm.trans
      (uliftYonedaEquiv_symm_comp (X := op (op _)) _ _)
  · rw [Iso.symm_hom, Iso.symm_hom, asIso_inv, asIso_inv, IsIso.comp_inv_eq, Category.assoc,
      IsIso.eq_inv_comp]
    exact (toSheafify_naturality (zariskiTopology k) _).symm
  · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl
  · rw [Iso.symm_hom, asIso_inv, IsIso.eq_inv_comp, Iso.refl_hom, Category.comp_id]
    exact (toSheafify_naturality (zariskiTopology k) _).symm.trans
      (uliftYonedaEquiv_symm_comp (X := op (op _)) _ _)

include hfwd hbwd hloop in
/-- **The sheafified map of glued points is an isomorphism exactly when all the maps of algebras
are.** -/
theorem isIso_sheafifyMap_gluedPointsMap_iff :
    IsIso (sheafifyMap (zariskiTopology k)
        (Functor.whiskerLeft (unopUnop _) (gluedPointsMap T rT hT B rB hB η hη))) ↔
      ∀ i, IsIso (η i) := by
  refine ⟨fun h i => ?_, fun h => ?_⟩
  · have h' := (isPullback_sheafify_gluedPointsMap (hη := hη) hfwd hbwd hloop i).isIso_snd_of_isIso
    have : IsIso (η i).op := isIso_of_reflects_iso (η i).op uliftYoneda.{u + 1}
    exact (isIso_op_iff (η i)).1 this
  · have : IsIso (gluedPointsMap T rT hT B rB hB η hη) := by
      refine (NatTrans.isIso_iff_isIso_app _).2 fun S => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
      · intro x y hxy
        induction x using Quot.ind with
        | mk p => induction y using Quot.ind with
          | mk q =>
            obtain ⟨t, ht, ht'⟩ :=
              (exists_lift_of_eqvGen hfwd hbwd (Quot.eqvGen_exact hxy)).1 p.2 rfl
            have := h q.1
            rw [cancel_epi] at ht
            exact (Quot.eqvGen_sound ht').trans (congrArg (fun m => Quot.mk _ (Sigma.mk q.1 m)) ht)
      · intro x
        induction x using Quot.ind with
        | mk p =>
          have := h p.1
          exact ⟨Quot.mk _ ⟨p.1, inv (η p.1) ≫ p.2⟩,
            congrArg (fun m => Quot.mk _ (Sigma.mk p.1 m)) (IsIso.hom_inv_id_assoc (η p.1) p.2)⟩
    infer_instance

end DerivedGeometry
