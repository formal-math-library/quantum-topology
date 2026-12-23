/-
Marks of the oriented bordism bicategory follow the segments.
-/
import Canon.Lemmas.Bordism.BordismBicatCells
import Canon.Lemmas.Bordism.Oriented.MarkCells
import Canon.Lemmas.Bordism.ProductLines

/-!
# Marks follow the segments

The coherence 2-morphisms of the oriented bordism bicategory compare composites and disjoint
unions of cylinders through the cylinder of a diffeomorphism.  Each such comparison is the class
of a mapping cylinder which carries segments to segments.

## Main definitions

* `Oriented.CobBicat.IsLineMark L i`: the mark `i` is a mapping cylinder which carries exactly the
  lines `L` to the segments.

## Main statements

* `Oriented.CobBicat.isLineMark_markComp`, `isLineMark_markSum_refl`, `isLineMark_refl`: the marks.
* `Oriented.CobBicat.isLineClass_compareMarks`: their comparisons follow the lines.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory BordismB BordismB.TwoBordism

noncomputable section

namespace Oriented.CobBicat

variable {m : ℕ} {X Y Z X' Y' : CobBicat m}

/-- The point of the source over which a point of the cylinder of a diffeomorphism lies. -/
def foot (φ : Tight X Y) (w : BordismB.carrier (companion φ)) : X.as.carrier :=
  (cylinderDiffeomorph X.as w).2

/-- The lines of the cylinder of `φ` through `w` end at the foot of `w` and at its image. -/
theorem productLines_companion (φ : Tight X Y) (w : BordismB.carrier (companion φ))
    (e : X.as.carrier ⊕ Y.as.carrier) :
    productLines (S := companion φ) w e ↔ e = Sum.inl (foot φ w) ∨ e = Sum.inr (φ.1 (foot φ w)) := by
  have h := (isProduct_ofDiffeoChart φ.1 φ.2).productLines_iff (cylinderDiffeomorph X.as w).1
    (cylinderDiffeomorph X.as w).2 e
  exact (iff_of_eq (congrArg (fun z => productLines (S := companion φ) z e)
    ((cylinderDiffeomorph X.as).symm_apply_apply w).symm)).trans h

/-- Every point of the source is the foot of a point. -/
theorem exists_foot (φ : Tight X Y) (x : X.as.carrier) : ∃ w, foot φ w = x :=
  ⟨(cylinderDiffeomorph X.as).symm (⟨0, le_rfl, zero_le_one⟩, x),
    congrArg Prod.snd ((cylinderDiffeomorph X.as).apply_symm_apply _)⟩

/-- The foot of a point of the outgoing collar is the preimage of its boundary point. -/
theorem foot_outCollar (φ : Tight X Y) (t : EuclideanHalfSpace 1) (y : Y.as.carrier) :
    foot φ ((companion φ).outCollar (t, y)) = φ.symm.1 y := by
  have h := (isProduct_ofDiffeoChart φ.1 φ.2).collars_eq.2 t (φ.1.symm y)
  rw [φ.1.apply_symm_apply] at h
  change ((cylinderDiffeomorph X.as) ((BordismB.ofDiffeo φ.1 φ.2).outCollar (t, y))).2 = _
  rw [h]
  exact congrArg Prod.snd ((cylinderDiffeomorph X.as).apply_symm_apply _)

/-- The mark `i` of `f` is the class of the mapping cylinder of an isomorphism which carries
exactly the lines `L` of `f` to the segments of the cylinder. -/
def IsLineMark {f : X ⟶ Y} {φ : Tight X Y}
    (L : BordismB.carrier f → X.as.carrier ⊕ Y.as.carrier → Prop) (i : f ≅ companion φ) : Prop :=
  ∃ p : CollarDiffeo f (companion φ), i.hom = Class.ofDiffeo p ∧
    ∀ r e, L r e ↔ productLines (S := companion φ) (p r) e

/-- The cylinder of a diffeomorphism marks itself along its segments. -/
theorem isLineMark_refl (φ : Tight X Y) :
    IsLineMark (productLines (S := companion φ)) (Iso.refl (companion φ)) :=
  ⟨CollarDiffeo.refl _, (Class.ofDiffeo_refl _).symm, fun _ _ => Iff.rfl⟩

/-- The identity is marked along its segments. -/
theorem isLineMark_markId (X : CobBicat m) : IsLineMark (productLines (S := 𝟙 X)) (markId X) :=
  ⟨CollarDiffeo.refl _, (Class.ofDiffeo_refl _).symm, fun _ _ => Iff.rfl⟩

/-- A disjoint union of two cylinders is a product, and its mark follows the segments. -/
theorem isLineMark_markSum_refl (φ : Tight X Y) (ψ : Tight X' Y') :
    IsLineMark (productLines (S := homSum (companion φ) (companion ψ)))
      (markSum (Iso.refl (companion φ)) (Iso.refl (companion ψ))) := by
  have hprod : IsProduct (homSum (companion φ) (companion ψ)) (φ.sum ψ).1
      ((cylinderDiffeomorph (X.sum X').as).symm.trans
        (companionSumDiffeo φ ψ).toDiffeomorph.symm) :=
    (isProduct_ofDiffeoChart (φ.sum ψ).1 (φ.sum ψ).2).of_collars
      (companionSumDiffeo φ ψ).toDiffeomorph (companionSumDiffeo φ ψ).preserves
      (fun ⟨_, x⟩ => by rcases x with x | x <;> rfl)
      (fun ⟨_, x⟩ => by rcases x with x | x <;> rfl)
  refine ⟨((CollarDiffeo.refl (companion φ)).sum (CollarDiffeo.refl (companion ψ))).trans
    (companionSumDiffeo φ ψ), (congrArg (Class.vcomp _) (companionSum_hom φ ψ)).trans
      (sum_comp_ofDiffeo _ _ (Class.ofDiffeo_refl _).symm (Class.ofDiffeo_refl _).symm _),
    fun r e => ?_⟩
  obtain ⟨w, rfl⟩ := (companionSumDiffeo φ ψ).toDiffeomorph.symm.surjective r
  have h1 : ((((CollarDiffeo.refl (companion φ)).sum (CollarDiffeo.refl (companion ψ))).trans
      (companionSumDiffeo φ ψ)) ((companionSumDiffeo φ ψ).toDiffeomorph.symm w)) = w := by
    rcases hw : (companionSumDiffeo φ ψ).toDiffeomorph.symm w with a | a <;>
      exact (congrArg (companionSumDiffeo φ ψ).toDiffeomorph hw.symm).trans
        ((companionSumDiffeo φ ψ).toDiffeomorph.apply_symm_apply w)
  have h := hprod.productLines_iff (cylinderDiffeomorph (X.sum X').as w).1
    (cylinderDiffeomorph (X.sum X').as w).2 e
  refine Iff.trans ((iff_of_eq (congrArg
    (fun z => productLines (S := homSum (companion φ) (companion ψ)) z e) ?_)).trans h) ?_
  · exact (congrArg (companionSumDiffeo φ ψ).toDiffeomorph.symm
      ((cylinderDiffeomorph (X.sum X').as).symm_apply_apply w)).symm
  · exact ((productLines_companion (φ.sum ψ) w e).symm).trans
      (iff_of_eq (congrArg (fun z => productLines (S := companion (φ.sum ψ)) z e) h1.symm))

section Comp

variable {f : X ⟶ Y} {g : Y ⟶ Z} {φ : Tight X Y} {ψ : Tight Y Z}

/-- Bijections of the pieces carry the lines of one composite to those of another. -/
theorem compLines_congr {f' : X ⟶ Y} {g' : Y ⟶ Z}
    {L : BordismB.carrier f → X.as.carrier ⊕ Y.as.carrier → Prop}
    {L' : BordismB.carrier g → Y.as.carrier ⊕ Z.as.carrier → Prop}
    {M : BordismB.carrier f' → X.as.carrier ⊕ Y.as.carrier → Prop}
    {M' : BordismB.carrier g' → Y.as.carrier ⊕ Z.as.carrier → Prop}
    (p : CollarDiffeo f f') (q : CollarDiffeo g g') (hp : ∀ r e, L r e ↔ M (p r) e)
    (hq : ∀ r e, L' r e ↔ M' (q r) e) (r : BordismB.carrier (f ≫ g))
    (e : X.as.carrier ⊕ Z.as.carrier) :
    (bicategoryCells m).compLines (f := f) (g := g) L L' r e ↔
      (bicategoryCells m).compLines (f := f') (g := g') M M' (glueDiffeo p q r) e := by
  have hG : Function.Injective (glueDiffeo p q) := (glueDiffeo p q).toDiffeomorph.injective
  have hl : ∀ a, glueDiffeo p q r = glueL f' g' (p a) ↔ r = glueL f g a := fun a =>
    ⟨fun h => hG (h.trans (glueDiffeo_glueL p q a).symm), fun h => h ▸ glueDiffeo_glueL p q a⟩
  have hr : ∀ a, glueDiffeo p q r = glueR f' g' (q a) ↔ r = glueR f g a := fun a =>
    ⟨fun h => hG (h.trans (glueDiffeo_glueR p q a).symm), fun h => h ▸ glueDiffeo_glueR p q a⟩
  rcases e with x | z
  · refine or_congr ⟨fun ⟨a, h1, h2⟩ => ⟨p a, (hl a).2 h1, (hp _ _).1 h2⟩, ?_⟩
      ⟨fun ⟨a, y, h1, h2, b, h3, h4⟩ => ⟨q a, y, (hr a).2 h1, (hq _ _).1 h2, p b, (hp _ _).1 h3,
        (hp _ _).1 h4⟩, ?_⟩
    · rintro ⟨a', h1, h2⟩
      obtain ⟨a, rfl⟩ := p.toDiffeomorph.surjective a'
      exact ⟨a, (hl a).1 h1, (hp _ _).2 h2⟩
    · rintro ⟨a', y, h1, h2, b', h3, h4⟩
      obtain ⟨a, rfl⟩ := q.toDiffeomorph.surjective a'
      obtain ⟨b, rfl⟩ := p.toDiffeomorph.surjective b'
      exact ⟨a, y, (hr a).1 h1, (hq _ _).2 h2, b, (hp _ _).2 h3, (hp _ _).2 h4⟩
  · refine or_congr ⟨fun ⟨a, h1, h2⟩ => ⟨q a, (hr a).2 h1, (hq _ _).1 h2⟩, ?_⟩
      ⟨fun ⟨a, y, h1, h2, b, h3, h4⟩ => ⟨p a, y, (hl a).2 h1, (hp _ _).1 h2, q b, (hq _ _).1 h3,
        (hq _ _).1 h4⟩, ?_⟩
    · rintro ⟨a', h1, h2⟩
      obtain ⟨a, rfl⟩ := q.toDiffeomorph.surjective a'
      exact ⟨a, (hr a).1 h1, (hq _ _).2 h2⟩
    · rintro ⟨a', y, h1, h2, b', h3, h4⟩
      obtain ⟨a, rfl⟩ := p.toDiffeomorph.surjective a'
      obtain ⟨b, rfl⟩ := q.toDiffeomorph.surjective b'
      exact ⟨a, y, (hl a).1 h1, (hp _ _).2 h2, b, (hq _ _).2 h3, (hq _ _).2 h4⟩

/-- The isomorphism which absorbs the cylinder of `ψ` into that of `φ` keeps the feet. -/
theorem foot_companionComp (φ : Tight X Y) (ψ : Tight Y Z) :
    (∀ w, foot (φ.trans ψ) ((rightUnitDiffeo (companion φ) 1 one_pos).relabelOut ψ
        (glueL (companion φ) (companion ψ) w)) = foot φ w) ∧
      ∀ w, foot (φ.trans ψ) ((rightUnitDiffeo (companion φ) 1 one_pos).relabelOut ψ
        (glueR (companion φ) (companion ψ) w)) = φ.symm.1 (foot ψ w) := by
  obtain ⟨σ, β, h₁, h₂, h₃⟩ :=
    exists_rightUnitDiffeo_form (M := X.as) (N := Y.as) (companion φ) one_pos
  refine ⟨fun w => ?_, fun w => ?_⟩
  · change foot φ (rightUnitDiffeo (companion φ) 1 one_pos
      (glueL (companion φ) (BordismB.cylinder Y.as) w)) = foot φ w
    by_cases hw : w ∈ (companion φ).outCollar '' {q | q.1.1 0 < 1}
    · obtain ⟨⟨t, y⟩, -, rfl⟩ := hw
      exact (congrArg (foot φ) (h₂ t y)).trans ((foot_outCollar φ _ _).trans
        (foot_outCollar φ _ _).symm)
    · exact congrArg (foot φ) (h₃ w hw)
  · change foot φ (rightUnitDiffeo (companion φ) 1 one_pos
      (glueR (companion φ) (BordismB.cylinder Y.as) w)) = _
    exact (congrArg (foot φ) (h₁ w)).trans (foot_outCollar φ _ _)

/-- Absorbing the cylinder of `ψ` into that of `φ` carries exactly the lines of the composite to
the segments. -/
theorem compLines_companion (φ : Tight X Y) (ψ : Tight Y Z)
    (r : BordismB.carrier (companion φ ≫ companion ψ)) (e : X.as.carrier ⊕ Z.as.carrier) :
    (bicategoryCells m).productLines₂ (f := companion φ) (g := companion ψ) r e ↔
      productLines (S := companion (φ.trans ψ))
        ((rightUnitDiffeo (companion φ) 1 one_pos).relabelOut ψ r) e := by
  obtain ⟨hL, hR⟩ := foot_companionComp φ ψ
  refine Iff.trans ?_ (productLines_companion (φ.trans ψ) _ e).symm
  constructor
  · rcases e with x | z
    · rintro (⟨p, rfl, hp⟩ | ⟨q, y, rfl, hq, p, hp, hp'⟩)
      · replace hp := (productLines_companion _ _ _).1 hp
        exact Or.inl (congrArg Sum.inl ((Sum.inl.inj (hp.resolve_right Sum.inl_ne_inr)).trans
          (hL p).symm))
      · replace hp := (productLines_companion _ _ _).1 hp
        replace hp' := (productLines_companion _ _ _).1 hp'
        replace hq := (productLines_companion _ _ _).1 hq
        have h1 := Sum.inl.inj (hp.resolve_right Sum.inl_ne_inr)
        have h2 := Sum.inr.inj (hp'.resolve_left Sum.inr_ne_inl)
        have h3 := Sum.inl.inj (hq.resolve_right Sum.inl_ne_inr)
        refine Or.inl (congrArg Sum.inl (Eq.trans ?_ (hR q).symm))
        exact ((φ.1.symm_apply_apply x).symm.trans (congrArg φ.1.symm
          ((congrArg φ.1 h1).trans (h2.symm.trans h3))))
    · rintro (⟨q, rfl, hq⟩ | ⟨p, y, rfl, hp, q, hq, hq'⟩)
      · replace hq := (productLines_companion _ _ _).1 hq
        refine Or.inr (congrArg Sum.inr ((Sum.inr.inj (hq.resolve_left Sum.inr_ne_inl)).trans ?_))
        exact (congrArg ψ.1 (φ.1.apply_symm_apply _)).symm.trans
          (congrArg (φ.trans ψ).1 (hR q)).symm
      · replace hp := (productLines_companion _ _ _).1 hp
        replace hq := (productLines_companion _ _ _).1 hq
        replace hq' := (productLines_companion _ _ _).1 hq'
        have h1 := Sum.inr.inj (hp.resolve_left Sum.inr_ne_inl)
        have h2 := Sum.inl.inj (hq.resolve_right Sum.inl_ne_inr)
        have h3 := Sum.inr.inj (hq'.resolve_left Sum.inr_ne_inl)
        refine Or.inr (congrArg Sum.inr ?_)
        refine Eq.trans ?_ (congrArg (φ.trans ψ).1 (hL p)).symm
        exact h3.trans ((congrArg ψ.1 h2.symm).trans (congrArg ψ.1 h1))
  · intro he
    rcases glue_cases (companion φ) (companion ψ) r with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · replace he : e = Sum.inl (foot φ p) ∨ e = Sum.inr ((φ.trans ψ).1 (foot φ p)) :=
        he.imp (fun h => h.trans (congrArg Sum.inl (hL p)))
          (fun h => h.trans (congrArg (fun x => Sum.inr ((φ.trans ψ).1 x)) (hL p)))
      rcases he with rfl | rfl
      · exact Or.inl ⟨p, rfl, (productLines_companion _ _ _).2 (Or.inl rfl)⟩
      · obtain ⟨q, hq⟩ := exists_foot ψ (φ.1 (foot φ p))
        refine Or.inr ⟨p, φ.1 (foot φ p), rfl, (productLines_companion _ _ _).2 (Or.inr rfl), q,
          (productLines_companion _ _ _).2 (Or.inl (congrArg Sum.inl hq.symm)),
          (productLines_companion _ _ _).2 (Or.inr (congrArg Sum.inr ?_))⟩
        rw [hq]
        rfl
    · replace he : e = Sum.inl (φ.symm.1 (foot ψ q)) ∨
          e = Sum.inr ((φ.trans ψ).1 (φ.symm.1 (foot ψ q))) :=
        he.imp (fun h => h.trans (congrArg Sum.inl (hR q)))
          (fun h => h.trans (congrArg (fun x => Sum.inr ((φ.trans ψ).1 x)) (hR q)))
      rcases he with rfl | rfl
      · obtain ⟨p, hp⟩ := exists_foot φ (φ.symm.1 (foot ψ q))
        refine Or.inr ⟨q, foot ψ q, rfl, (productLines_companion _ _ _).2 (Or.inl rfl), p,
          (productLines_companion _ _ _).2 (Or.inl (congrArg Sum.inl hp.symm)),
          (productLines_companion _ _ _).2 (Or.inr (congrArg Sum.inr ?_))⟩
        rw [hp]
        exact (φ.1.apply_symm_apply _).symm
      · exact Or.inl ⟨q, rfl, (productLines_companion _ _ _).2 (Or.inr (congrArg Sum.inr
          (congrArg ψ.1 (φ.1.apply_symm_apply _))))⟩

/-- A composite of two marks along lines is a mark along the lines of the composite. -/
theorem isLineMark_markComp
    {L : BordismB.carrier f → X.as.carrier ⊕ Y.as.carrier → Prop}
    {L' : BordismB.carrier g → Y.as.carrier ⊕ Z.as.carrier → Prop}
    {i : f ≅ companion φ} {j : g ≅ companion ψ} (hi : IsLineMark L i) (hj : IsLineMark L' j) :
    IsLineMark ((bicategoryCells m).compLines (f := f) (g := g) L L') (markComp i j) := by
  obtain ⟨p, hp, hpL⟩ := hi
  obtain ⟨q, hq, hqL⟩ := hj
  refine ⟨((glueDiffeo p (CollarDiffeo.refl g)).trans
    (glueDiffeo (CollarDiffeo.refl (companion φ)) q)).trans
      ((rightUnitDiffeo (companion φ) 1 one_pos).relabelOut ψ), ?_, fun r e => ?_⟩
  · have h₁ : i.hom ▷ g = Class.ofDiffeo (glueDiffeo p (CollarDiffeo.refl g)) := by
      rw [← Class.hglue_ofDiffeo, Class.ofDiffeo_refl]
      exact congrArg (· ▷ g) hp
    have h₂ : companion φ ◁ j.hom =
        Class.ofDiffeo (glueDiffeo (CollarDiffeo.refl (companion φ)) q) := by
      rw [← Class.hglue_ofDiffeo, Class.ofDiffeo_refl]
      exact congrArg (companion φ ◁ ·) hq
    simp only [markComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    rw [h₁, h₂, show (companionComp φ ψ).hom = Class.ofDiffeo
      ((rightUnitDiffeo (companion φ) 1 one_pos).relabelOut ψ) from companionComp_hom φ ψ]
    exact (Class.vcomp_assoc _ _ _).symm.trans <|
      (congrArg (Class.vcomp · _) (Class.vcomp_ofDiffeo _ _)).trans (Class.vcomp_ofDiffeo _ _)
  · exact (compLines_congr p (CollarDiffeo.refl g) hpL (fun _ _ => Iff.rfl) r e).trans
      ((compLines_congr (CollarDiffeo.refl (companion φ)) q (fun _ _ => Iff.rfl) hqL _ e).trans
        (compLines_companion φ ψ _ e))

end Comp

/-- The inverse of an isomorphism given by a mapping cylinder is the class of the mapping cylinder
of the inverse. -/
theorem inv_eq_ofDiffeo {f g : X ⟶ Y} (k : f ≅ g) (r : CollarDiffeo f g)
    (hr : k.hom = Class.ofDiffeo r) : k.inv = Class.ofDiffeo r.symm := by
  rw [← cancel_epi k.hom, Iso.hom_inv_id, hr]
  exact (Class.vcomp_ofDiffeo_symm r).symm

/-- A comparison of two marks along lines follows the lines. -/
theorem isLineClass_compareMarks {f g : X ⟶ Y} {φ ψ : Tight X Y}
    {L : BordismB.carrier f → X.as.carrier ⊕ Y.as.carrier → Prop}
    {L' : BordismB.carrier g → X.as.carrier ⊕ Y.as.carrier → Prop} {i : f ≅ companion φ}
    {j : g ≅ companion ψ} {h : φ = ψ} (hi : IsLineMark L i) (hj : IsLineMark L' j) :
    Class.IsLineClass L L' (compareMarks i j h).hom ∧
      Class.IsLineClass L' L (compareMarks i j h).inv := by
  obtain ⟨p, hp, hpL⟩ := hi
  obtain ⟨q, hq, hqL⟩ := hj
  subst h
  have e1 : (compareMarks i j rfl).hom = Class.ofDiffeo (p.trans q.symm) := by
    change i.hom ≫ 𝟙 _ ≫ j.inv = _
    rw [Category.id_comp, hp, inv_eq_ofDiffeo j q hq]
    exact Class.vcomp_ofDiffeo p q.symm
  have e2 : (compareMarks i j rfl).inv = Class.ofDiffeo (q.trans p.symm) := by
    change (j.hom ≫ 𝟙 _) ≫ i.inv = _
    rw [Category.comp_id, hq, inv_eq_ofDiffeo i p hp]
    exact Class.vcomp_ofDiffeo q p.symm
  refine ⟨⟨p.trans q.symm, e1 ▸ isMappingCylinder_ofDiffeo _, fun r e hr => ?_⟩,
    ⟨q.trans p.symm, e2 ▸ isMappingCylinder_ofDiffeo _, fun r e hr => ?_⟩⟩
  · refine (hqL _ e).2 ?_
    rw [show q ((p.trans q.symm) r) = p r from q.apply_symm_apply (p r)]
    exact (hpL r e).1 hr
  · refine (hpL _ e).2 ?_
    rw [show p ((q.trans p.symm) r) = q r from p.apply_symm_apply (q r)]
    exact (hqL r e).1 hr

end Oriented.CobBicat
