import Canon.Lemmas.CategoryTheory.LocalizesAt
import Canon.Lemmas.CategoryTheory.Triangulated.GluedPair
import Canon.Lemmas.CategoryTheory.UniversalArrowSquare

/-!
# Twisted objects of a glued pair

In a glued pair let functors read values on the two parts and on the intersection, compatibly, and
let objects of the parts represent the morphisms out of given objects into the values.  An
isomorphism of the two images on the intersection glues them to an object out of which the
morphisms are the pairs of classes on the parts with vanishing twisted Čech difference, as soon as
that difference is surjective.  If the differences of a twist are bijective only zero receives
classes.  On a projective line these objects are the twists of the structure sheaf and the values
are those at the two charts.

## Main definitions and results

* `CategoryTheory.Triangulated.GluedPair.chartDifference`: the twisted difference.
* `CategoryTheory.Triangulated.GluedPair.exists_isTwist`: the glued objects.
* `CategoryTheory.Triangulated.GluedPair.IsTwist.bijective_chartDifference`: no morphisms out of
  the glued object give bijective differences.
-/

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated

universe v₀ v₁ v₂ v₃ w₀ w₁ w₂ u₀ u₁ u₂ u₃ z₀ z₁ z₂

variable {C : Type u₀} [Category.{v₀} C]
  {C₀ : Type u₁} [Category.{v₁} C₀] [Preadditive C₀]
  {C₁ : Type u₂} [Category.{v₂} C₁] [Preadditive C₁]
  {C₀₁ : Type u₃} [Category.{v₃} C₀₁] [Preadditive C₀₁]
  {R₀ : C ⥤ C₀} {R₁ : C ⥤ C₁} {S₀ : C₀ ⥤ C₀₁} {S₁ : C₁ ⥤ C₀₁}
  {E₀ : Type z₀} [Category.{w₀} E₀] [Preadditive E₀] {E₁ : Type z₁} [Category.{w₁} E₁]
  [Preadditive E₁] {E₀₁ : Type z₂} [Category.{w₂} E₀₁] [Preadditive E₀₁]
  {Q₀ : C₀ ⥤ E₀} {Q₁ : C₁ ⥤ E₁} {Q₀₁ : C₀₁ ⥤ E₀₁} {B₀ : E₀ ⥤ E₀₁} {B₁ : E₁ ⥤ E₀₁}

namespace GluedPair

variable (P : GluedPair R₀ R₁ S₀ S₁) (ν₀ : S₀ ⋙ Q₀₁ ≅ Q₀ ⋙ B₀) (ν₁ : S₁ ⋙ Q₀₁ ≅ Q₁ ⋙ B₁)

/-- The values of an object on the two parts agree on the intersection. -/
def chartIso (X : C) : B₀.obj (Q₀.obj (R₀.obj X)) ≅ B₁.obj (Q₁.obj (R₁.obj X)) :=
  (ν₀.app (R₀.obj X)).symm ≪≫ Q₀₁.mapIso (P.iso X) ≪≫ ν₁.app (R₁.obj X)

omit [Preadditive C₀] [Preadditive C₁] [Preadditive C₀₁] [Preadditive E₀] [Preadditive E₁]
  [Preadditive E₀₁] in
/-- The agreement of the values is natural. -/
theorem chartIso_natural {X Y : C} (f : X ⟶ Y) :
    B₀.map (Q₀.map (R₀.map f)) ≫ (P.chartIso ν₀ ν₁ Y).hom =
      (P.chartIso ν₀ ν₁ X).hom ≫ B₁.map (Q₁.map (R₁.map f)) := by
  have h₀ := ν₀.inv.naturality (R₀.map f)
  have h₁ := ν₁.hom.naturality (R₁.map f)
  have hP := congrArg Q₀₁.map (P.natural f)
  simp only [Functor.comp_map, Functor.map_comp] at h₀ h₁ hP
  simp only [chartIso, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom, Functor.mapIso_hom,
    assoc]
  rw [reassoc_of% h₀, reassoc_of% hP, h₁]

variable [B₀.Additive] [B₁.Additive] {O₀ : E₀} {O₁ : E₁}

/-- The twisted difference of classes on the two parts. -/
def chartDifference (τ : B₀.obj O₀ ⟶ B₁.obj O₁) (X : C) :
    (O₀ ⟶ Q₀.obj (R₀.obj X)) × (O₁ ⟶ Q₁.obj (R₁.obj X)) →+
      (B₀.obj O₀ ⟶ B₁.obj (Q₁.obj (R₁.obj X))) :=
  AddMonoidHom.mk' (fun x => B₀.map x.1 ≫ (P.chartIso ν₀ ν₁ X).hom - τ ≫ B₁.map x.2)
    fun x y => by
      simp only [Prod.fst_add, Prod.snd_add, Functor.map_add, Preadditive.add_comp,
        Preadditive.comp_add]
      abel

omit [Preadditive C₀] [Preadditive C₁] [Preadditive C₀₁] in
theorem chartDifference_apply (τ : B₀.obj O₀ ⟶ B₁.obj O₁) {X : C}
    (x₀ : O₀ ⟶ Q₀.obj (R₀.obj X)) (x₁ : O₁ ⟶ Q₁.obj (R₁.obj X)) :
    P.chartDifference ν₀ ν₁ τ X (x₀, x₁) =
      B₀.map x₀ ≫ (P.chartIso ν₀ ν₁ X).hom - τ ≫ B₁.map x₁ :=
  rfl

omit [Preadditive C₀] [Preadditive C₁] [Preadditive C₀₁] in
/-- The twisted difference is natural. -/
theorem chartDifference_comp (τ : B₀.obj O₀ ⟶ B₁.obj O₁) {X Y : C}
    (x₀ : O₀ ⟶ Q₀.obj (R₀.obj X)) (x₁ : O₁ ⟶ Q₁.obj (R₁.obj X)) (f : X ⟶ Y) :
    P.chartDifference ν₀ ν₁ τ Y (x₀ ≫ Q₀.map (R₀.map f), x₁ ≫ Q₁.map (R₁.map f)) =
      P.chartDifference ν₀ ν₁ τ X (x₀, x₁) ≫ B₁.map (Q₁.map (R₁.map f)) := by
  simp only [chartDifference_apply, Functor.map_comp, assoc, Preadditive.sub_comp]
  rw [P.chartIso_natural ν₀ ν₁ f]

omit [Preadditive C₀] [Preadditive C₁] [Preadditive C₀₁] [Preadditive E₀] [Preadditive E₁]
  [Preadditive E₀₁] [B₀.Additive] [B₁.Additive] in
/-- A functor commuting with translations kills the translates of what it kills. -/
theorem map_shift_eq_zero {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B]
    [HasShift A ℤ] [HasShift B ℤ] [∀ n : ℤ, (shiftFunctor B n).Additive] (R : A ⥤ B)
    [R.CommShift ℤ] {X Y : A} {f : X ⟶ Y} (h : R.map f = 0) (n : ℤ) : R.map ((shiftFunctor A n).map f) = 0 := by
  have e := (R.commShiftIso n).hom.naturality f
  simp only [Functor.comp_map, h, Functor.map_zero, comp_zero] at e
  exact (cancel_mono ((R.commShiftIso n).hom.app Y)).1 (e.trans zero_comp.symm)

/-- The classes `g₀`, `g₁` make `G` the twist by `τ`: they are universal on the parts, the first
is so on the intersection, and they have no difference. -/
structure IsTwist (τ : B₀.obj O₀ ⟶ B₁.obj O₁) (G : C) (g₀ : O₀ ⟶ Q₀.obj (R₀.obj G))
    (g₁ : O₁ ⟶ Q₁.obj (R₁.obj G)) : Prop where
  /-- Universality on the first part. -/
  universal₀ : Q₀.IsUniversalArrowTo g₀
  /-- Universality on the second part. -/
  universal₁ : Q₁.IsUniversalArrowTo g₁
  /-- Universality on the intersection. -/
  universal₀₁ : Q₀₁.IsUniversalArrowTo (B₀.map g₀ ≫ ν₀.inv.app (R₀.obj G))
  /-- The classes agree up to the twist. -/
  agree : P.chartDifference ν₀ ν₁ τ G (g₀, g₁) = 0

omit [Preadditive C₀] [Preadditive C₁] [Preadditive C₀₁] [B₀.Additive] [B₁.Additive] in
/-- Two universal arrows out of isomorphic objects give an isomorphism of their targets. -/
theorem exists_iso_of_isUniversalArrowTo {D E : Type*} [Category* D] [Category* E] {Q : D ⥤ E}
    {M M' : E} {N N' : D} {η : M ⟶ Q.obj N} (hη : Q.IsUniversalArrowTo η) {η' : M' ⟶ Q.obj N'}
    (hη' : Q.IsUniversalArrowTo η') (τ : M ⟶ M') [IsIso τ] :
    ∃ θ : N ≅ N', η ≫ Q.map θ.hom = τ ≫ η' := by
  obtain ⟨θ, hθ⟩ := (hη N').2 (τ ≫ η')
  obtain ⟨θ', hθ'⟩ := (hη' N).2 (inv τ ≫ η)
  refine ⟨⟨θ, θ', (hη N).1 ?_, (hη' N').1 ?_⟩, hθ⟩
  · simp only at hθ hθ' ⊢
    rw [Q.map_comp, ← assoc, hθ, assoc, hθ', IsIso.hom_inv_id_assoc, Q.map_id, comp_id]
  · simp only at hθ hθ' ⊢
    rw [Q.map_comp, ← assoc, hθ', assoc, hθ, IsIso.inv_hom_id_assoc, Q.map_id, comp_id]

omit [Preadditive C₀] [Preadditive C₁] [Preadditive C₀₁] in
/-- **Twisted objects exist**: representing objects of the parts whose images represent on the
intersection glue along every isomorphism there. -/
theorem exists_isTwist {X₀ : C₀} {X₁ : C₁} {e₀ : O₀ ⟶ Q₀.obj X₀} {e₁ : O₁ ⟶ Q₁.obj X₁}
    (h₀ : Q₀.IsUniversalArrowTo e₀) (h₁ : Q₁.IsUniversalArrowTo e₁)
    (h₀' : Q₀₁.IsUniversalArrowTo (B₀.map e₀ ≫ ν₀.inv.app X₀))
    (h₁' : Q₀₁.IsUniversalArrowTo (B₁.map e₁ ≫ ν₁.inv.app X₁))
    (τ : B₀.obj O₀ ⟶ B₁.obj O₁) [IsIso τ] :
    ∃ (G : C) (g₀ : O₀ ⟶ Q₀.obj (R₀.obj G)) (g₁ : O₁ ⟶ Q₁.obj (R₁.obj G)),
      P.IsTwist ν₀ ν₁ τ G g₀ g₁ := by
  obtain ⟨θ, hθ⟩ := exists_iso_of_isUniversalArrowTo h₀' h₁' τ
  obtain ⟨G, α, β, hαβ⟩ := P.glue X₀ X₁ θ
  have hν₀ := ν₀.inv.naturality α.inv
  simp only [Functor.comp_map] at hν₀
  refine ⟨G, e₀ ≫ Q₀.map α.inv, e₁ ≫ Q₁.map β.inv,
    (Functor.IsUniversalArrowTo.postcomp_iff _ _).2 h₀,
    (Functor.IsUniversalArrowTo.postcomp_iff _ _).2 h₁, ?_, ?_⟩
  · rw [B₀.map_comp, assoc, hν₀, ← assoc]
    exact (Functor.IsUniversalArrowTo.postcomp_iff _ _).2 h₀'
  · have hθ' : S₀.map α.inv ≫ (P.iso G).hom = θ.hom ≫ S₁.map β.inv := by
      rw [← cancel_epi (S₀.map α.hom), ← S₀.map_comp_assoc, α.hom_inv_id, S₀.map_id, id_comp,
        reassoc_of% hαβ, ← S₁.map_comp, β.hom_inv_id, S₁.map_id, comp_id]
    have hν₁ := ν₁.hom.naturality β.inv
    simp only [Functor.comp_map] at hν₁
    rw [chartDifference_apply, sub_eq_zero]
    simp only [chartIso, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom,
      Functor.mapIso_hom, Functor.map_comp, assoc]
    rw [reassoc_of% hν₀, ← Q₀₁.map_comp_assoc, hθ', Q₀₁.map_comp, assoc, hν₁,
      reassoc_of% hθ, Iso.inv_hom_id_app_assoc]

variable {P ν₀ ν₁} {τ : B₀.obj O₀ ⟶ B₁.obj O₁} {G : C} {g₀ : O₀ ⟶ Q₀.obj (R₀.obj G)}
  {g₁ : O₁ ⟶ Q₁.obj (R₁.obj G)}

namespace IsTwist

variable [S₀.Additive] [S₁.Additive] (hG : P.IsTwist ν₀ ν₁ τ G g₀ g₁)

include hG

omit [S₀.Additive] [S₁.Additive] [Preadditive C₀] [Preadditive C₁] [Preadditive C₀₁] in
/-- The universal class on the intersection, against an arrow of the parts. -/
theorem agree' : B₀.map g₀ ≫ (P.chartIso ν₀ ν₁ G).hom = τ ≫ B₁.map g₁ :=
  sub_eq_zero.1 hG.agree

/-- The difference of morphisms out of the twist, read in classes. -/
theorem class_difference {X : C} (f₀ : R₀.obj G ⟶ R₀.obj X) (f₁ : R₁.obj G ⟶ R₁.obj X)
    [Q₀₁.Additive] :
    B₀.map g₀ ≫ ν₀.inv.app (R₀.obj G) ≫ Q₀₁.map (P.difference G X (f₀, f₁)) ≫
        ν₁.hom.app (R₁.obj X) =
      P.chartDifference ν₀ ν₁ τ X (g₀ ≫ Q₀.map f₀, g₁ ≫ Q₁.map f₁) := by
  have h₀ := ν₀.inv.naturality f₀
  have h₁ := ν₁.hom.naturality f₁
  simp only [Functor.comp_map] at h₀ h₁
  have hg := hG.agree'
  simp only [chartIso, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom, Functor.mapIso_hom]
    at hg
  rw [chartDifference_apply, difference_apply]
  simp only [Functor.map_sub, Functor.map_comp, Preadditive.sub_comp, Preadditive.comp_sub,
    chartIso, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom, Functor.mapIso_hom, assoc]
  rw [reassoc_of% h₀, h₁, reassoc_of% hg]

/-- Surjective differences on the intersection are surjective differences of classes. -/
theorem difference_surjective_iff [Q₀₁.Additive] (X : C) :
    Function.Surjective (P.difference G X) ↔
      Function.Surjective (P.chartDifference ν₀ ν₁ τ X) := by
  let Φ (h : S₀.obj (R₀.obj G) ⟶ S₁.obj (R₁.obj X)) :=
    B₀.map g₀ ≫ ν₀.inv.app (R₀.obj G) ≫ Q₀₁.map h ≫ ν₁.hom.app (R₁.obj X)
  have hΦ : Function.Bijective Φ := by
    have : Φ = (fun v => v ≫ ν₁.hom.app (R₁.obj X)) ∘
        (fun h => (B₀.map g₀ ≫ ν₀.inv.app (R₀.obj G)) ≫ Q₀₁.map h) := by
      funext h
      exact (congrArg (B₀.map g₀ ≫ ·) (assoc _ _ _).symm).trans
        (by simp only [Function.comp, assoc])
    rw [this]
    refine Function.Bijective.comp ⟨fun a b h => (cancel_mono (ν₁.hom.app (R₁.obj X))).1 h,
      fun a => ⟨a ≫ ν₁.inv.app (R₁.obj X), by simp⟩⟩ (hG.universal₀₁ _)
  constructor
  · intro h y
    obtain ⟨v, rfl⟩ := hΦ.2 y
    obtain ⟨⟨f₀, f₁⟩, rfl⟩ := h v
    exact ⟨_, (hG.class_difference f₀ f₁).symm⟩
  · intro h v
    obtain ⟨⟨x₀, x₁⟩, hx⟩ := h (Φ v)
    obtain ⟨f₀, rfl⟩ := (hG.universal₀ _).2 x₀
    obtain ⟨f₁, rfl⟩ := (hG.universal₁ _).2 x₁
    exact ⟨(f₀, f₁), hΦ.1 ((hG.class_difference f₀ f₁).trans hx)⟩

/-- **Classes without difference come from a morphism out of the twist.** -/
theorem exists_of_chartDifference_eq_zero [Q₀₁.Additive] {X : C}
    (x₀ : O₀ ⟶ Q₀.obj (R₀.obj X)) (x₁ : O₁ ⟶ Q₁.obj (R₁.obj X))
    (h : P.chartDifference ν₀ ν₁ τ X (x₀, x₁) = 0) :
    ∃ ψ : G ⟶ X, g₀ ≫ Q₀.map (R₀.map ψ) = x₀ ∧ g₁ ≫ Q₁.map (R₁.map ψ) = x₁ := by
  obtain ⟨f₀, rfl⟩ := (hG.universal₀ _).2 x₀
  obtain ⟨f₁, rfl⟩ := (hG.universal₁ _).2 x₁
  obtain ⟨ψ, rfl, rfl⟩ := P.exists_map_eq_of_difference_eq_zero (f₀ := f₀) (f₁ := f₁) (by
    refine (hG.universal₀₁ _).1 ?_
    simp only at h ⊢
    rw [← hG.class_difference] at h
    rw [Q₀₁.map_zero, comp_zero, assoc, ← cancel_mono (ν₁.hom.app (R₁.obj X)), zero_comp]
    simpa only [assoc] using h)
  exact ⟨ψ, rfl, rfl⟩

variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject C₀] [HasShift C₀ ℤ] [∀ n : ℤ, (shiftFunctor C₀ n).Additive] [Pretriangulated C₀]
  [HasZeroObject C₁] [HasShift C₁ ℤ] [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [Pretriangulated C₁]
  [HasZeroObject C₀₁] [HasShift C₀₁ ℤ] [∀ n : ℤ, (shiftFunctor C₀₁ n).Additive]
  [Pretriangulated C₀₁] [R₀.CommShift ℤ] [R₁.CommShift ℤ] [S₁.CommShift ℤ] [R₀.IsTriangulated]
  [R₁.IsTriangulated] [S₁.IsTriangulated] [Q₀₁.Additive]

/-- **A morphism out of the twist with zero classes is zero** when the difference at the previous
translate of its target is surjective. -/
theorem eq_zero_of_classes {X : C} (f : G ⟶ X) (h₀ : g₀ ≫ Q₀.map (R₀.map f) = 0)
    (h₁ : g₁ ≫ Q₁.map (R₁.map f) = 0) [Q₀.Additive] [Q₁.Additive]
    (hX : Function.Surjective (P.chartDifference ν₀ ν₁ τ (X⟦(-1 : ℤ)⟧))) : f = 0 := by
  have e₀ : R₀.map f = 0 := (hG.universal₀ _).1 (by simpa using h₀)
  have e₁ : R₁.map f = 0 := (hG.universal₁ _).1 (by simpa using h₁)
  apply (shiftFunctor C (-1 : ℤ)).map_injective
  rw [Functor.map_zero]
  refine P.eq_zero_of_map_eq_zero _ (map_shift_eq_zero R₀ e₀ _) (map_shift_eq_zero R₁ e₁ _) ?_
  -- the source of the difference is the object itself
  let ε : (G⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ ≅ G := (shiftFunctorCompIsoId C (-1 : ℤ) 1 (by omega)).app G
  intro w
  obtain ⟨⟨f₀, f₁⟩, hf⟩ := (hG.difference_surjective_iff _).2 hX (S₀.map (R₀.map ε.inv) ≫ w)
  refine ⟨(R₀.map ε.hom ≫ f₀, R₁.map ε.hom ≫ f₁), ?_⟩
  rw [difference_apply] at hf ⊢
  rw [S₀.map_comp, S₁.map_comp, assoc, ← reassoc_of% P.natural ε.hom, ← Preadditive.comp_sub, hf,
    ← S₀.map_comp_assoc, ← R₀.map_comp, ε.hom_inv_id, R₀.map_id, S₀.map_id, id_comp]

/-- **Differences are bijective at objects receiving no morphisms from the twist**, neither to
them nor to their translate. -/
theorem bijective_chartDifference [Q₀.Additive] [Q₁.Additive] {X : C}
    (h : ∀ f : G ⟶ X, f = 0) (h' : ∀ f : G ⟶ X⟦(1 : ℤ)⟧, f = 0) :
    Function.Bijective (P.chartDifference ν₀ ν₁ τ X) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_,
    (hG.difference_surjective_iff X).1 (P.difference_surjective h')⟩
  obtain ⟨ψ, h₀, h₁⟩ := hG.exists_of_chartDifference_eq_zero x.1 x.2 hx
  rw [h ψ, R₀.map_zero, Q₀.map_zero, comp_zero] at h₀
  rw [h ψ, R₁.map_zero, Q₁.map_zero, comp_zero] at h₁
  exact Prod.ext h₀.symm h₁.symm

end IsTwist

end GluedPair

end CategoryTheory.Triangulated
