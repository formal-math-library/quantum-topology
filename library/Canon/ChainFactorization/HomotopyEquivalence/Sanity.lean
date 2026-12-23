import Canon.ChainFactorization.HomotopyEquivalence
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.PUnit
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Data.Fintype.Powerset

namespace ChainFactorization.HomotopyEquivalenceSanity

open CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

lemma homotopical_id (W : MorphismProperty C) : (𝟭 C).IsHomotopical W W := fun _ _ _ h => h

lemma homotopical_comp {W₁ : MorphismProperty C} {W₂ : MorphismProperty D}
    {W₃ : MorphismProperty E} {F : C ⥤ D} {G : D ⥤ E} (hF : F.IsHomotopical W₁ W₂)
    (hG : G.IsHomotopical W₂ W₃) : (F ⋙ G).IsHomotopical W₁ W₃ :=
  fun _ _ f h => hG _ (hF f h)

/-- Chains of quasi-isomorphisms of functors may be whiskered by exact functors on both sides. -/
lemma quasiIsomorphic_whisker {C' : Type u₁} [Category.{v₁} C'] {W' : MorphismProperty C'}
    {W₁ : MorphismProperty C} {W₂ : MorphismProperty D} {W₃ : MorphismProperty E}
    {F : C' ⥤ C} {H : D ⥤ E} (hF : F.IsHomotopical W' W₁) (hH : H.IsHomotopical W₂ W₃)
    {P Q : C ⥤ D} (h : Functor.QuasiIsomorphic W₁ W₂ P Q) :
    Functor.QuasiIsomorphic W' W₃ ((F ⋙ P) ⋙ H) ((F ⋙ Q) ⋙ H) := by
  induction h with
  | rel P Q h =>
    obtain ⟨hP, hQ, α, hα⟩ := h
    refine Relation.EqvGen.rel _ _ ⟨homotopical_comp (homotopical_comp hF hP) hH,
      homotopical_comp (homotopical_comp hF hQ) hH,
      Functor.whiskerRight (Functor.whiskerLeft F α) H, fun X => ?_⟩
    exact hH _ (hα (F.obj X))
  | refl P => exact Relation.EqvGen.refl _
  | symm P Q _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans P Q S _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem isHomotopyEquivalent_refl (W : MorphismProperty C) : IsHomotopyEquivalent W W :=
  ⟨𝟭 C, 𝟭 C, homotopical_id W, homotopical_id W, Relation.EqvGen.refl _, Relation.EqvGen.refl _⟩

theorem isHomotopyEquivalent_iff_exists_areHomotopyInverse {W₁ : MorphismProperty C}
    {W₂ : MorphismProperty D} :
    IsHomotopyEquivalent W₁ W₂ ↔ ∃ F G, AreHomotopyInverse W₁ W₂ F G :=
  Iff.rfl

/-- The identity functors are inverse up to homotopy only when the quasi-isomorphisms agree: from
all morphisms to the isomorphisms they are not. -/
theorem not_areHomotopyInverse_id_top_isomorphisms :
    ¬ AreHomotopyInverse (⊤ : MorphismProperty (Fin 2)) (MorphismProperty.isomorphisms (Fin 2))
      (𝟭 _) (𝟭 _) := by
  rintro ⟨hF, -⟩
  have := (MorphismProperty.isomorphisms.iff _).mp
    (hF (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) trivial)
  exact absurd (inv ((𝟭 (Fin 2)).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))).le (by decide)

/-- The identity functors are inverse to each other up to homotopy. -/
theorem areHomotopyInverse_id (W : MorphismProperty C) : AreHomotopyInverse W W (𝟭 C) (𝟭 C) :=
  ⟨homotopical_id W, homotopical_id W, Relation.EqvGen.refl _, Relation.EqvGen.refl _⟩

/-- Both composites count: two points, collapsed to one and sent back to `true`, are not inverse to
each other up to homotopy, though one of the composites is the identity of the point. -/
theorem not_areHomotopyInverse_star_fromPUnit :
    ¬ AreHomotopyInverse (MorphismProperty.isomorphisms (Discrete Bool))
      (MorphismProperty.isomorphisms (Discrete PUnit.{1})) (Functor.star (Discrete Bool))
      (Functor.fromPUnit ⟨true⟩) := by
  rintro ⟨-, -, -, e⟩
  have key : ∀ {P Q : Discrete Bool ⥤ Discrete Bool},
      Functor.QuasiIsomorphic (MorphismProperty.isomorphisms _)
        (MorphismProperty.isomorphisms _) P Q → ∀ X, P.obj X = Q.obj X := by
    intro P Q h
    induction h with
    | rel P Q h =>
      obtain ⟨-, -, α, -⟩ := h
      exact fun X => Discrete.ext (Discrete.eq_of_hom (α.app X))
    | refl P => exact fun _ => rfl
    | symm P Q _ ih => exact fun X => (ih X).symm
    | trans P Q S _ _ ih₁ ih₂ => exact fun X => (ih₁ X).trans (ih₂ X)
  exact Bool.noConfusion (congrArg Discrete.as (key e ⟨false⟩) : true = false)

theorem isHomotopyEquivalent_symm {W₁ : MorphismProperty C} {W₂ : MorphismProperty D}
    (h : IsHomotopyEquivalent W₁ W₂) : IsHomotopyEquivalent W₂ W₁ := by
  obtain ⟨F, G, hF, hG, e₁, e₂⟩ := h
  exact ⟨G, F, hG, hF, e₂, e₁⟩

theorem isHomotopyEquivalent_trans {C' : Type u₁} [Category.{v₁} C'] {D' : Type u₁}
    [Category.{v₁} D'] {W₁ : MorphismProperty C} {W₂ : MorphismProperty C'}
    {W₃ : MorphismProperty D'}
    (h : IsHomotopyEquivalent W₁ W₂) (h' : IsHomotopyEquivalent W₂ W₃) :
    IsHomotopyEquivalent W₁ W₃ := by
  obtain ⟨F, G, hF, hG, e₁, e₂⟩ := h
  obtain ⟨F', G', hF', hG', e₁', e₂'⟩ := h'
  refine ⟨F ⋙ F', G' ⋙ G, homotopical_comp hF hF', homotopical_comp hG' hG, ?_, ?_⟩
  · exact Relation.EqvGen.trans _ _ _ (quasiIsomorphic_whisker hG' hF' e₁) e₁'
  · exact Relation.EqvGen.trans _ _ _ (quasiIsomorphic_whisker hF hG e₂') e₂

/-- An equivalence of categories that matches the quasi-isomorphisms is a homotopy equivalence. -/
theorem isHomotopyEquivalent_of_equivalence {W₁ : MorphismProperty C} {W₂ : MorphismProperty D}
    (e : C ≌ D) (h₁ : W₁ ≤ W₂.inverseImage e.functor) (h₂ : W₂ ≤ W₁.inverseImage e.inverse)
    [W₁.ContainsIdentities] [W₂.ContainsIdentities] [W₁.RespectsIso] [W₂.RespectsIso] :
    IsHomotopyEquivalent W₁ W₂ := by
  refine ⟨e.functor, e.inverse, h₁, h₂, ?_, ?_⟩
  · exact Relation.EqvGen.rel _ _ ⟨homotopical_comp h₂ h₁, homotopical_id _, e.counit,
      fun X => W₂.of_isIso (e.counit.app X)⟩
  · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨homotopical_id _,
      homotopical_comp h₁ h₂, e.unit, fun X => W₁.of_isIso (e.unit.app X)⟩)

/-- With every morphism a quasi-isomorphism, a category with an initial object is homotopy
equivalent to a point, though it need not be equivalent to it as a category. -/
theorem isHomotopyEquivalent_point_of_initial {c : C} (hc : Limits.IsInitial c) :
    IsHomotopyEquivalent (⊤ : MorphismProperty C)
      (⊤ : MorphismProperty (Discrete PUnit.{1})) := by
  refine ⟨Functor.star C, Functor.fromPUnit c, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial,
    ?_, Relation.EqvGen.rel _ _ ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial,
      { app := fun X => hc.to X, naturality := fun _ _ _ => hc.hom_ext _ _ }, fun _ => trivial⟩⟩
  exact Relation.EqvGen.rel _ _ ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial,
    (Functor.punitExt _ _).hom, fun _ => trivial⟩

/-- Four points in the order `a < b > c < d`. -/
abbrev Fence : Type := {s : Finset (Fin 3) // s = {0} ∨ s = {0, 1} ∨ s = {1} ∨ s = {1, 2}}

/-- The chain of natural quasi-isomorphisms may have to go back and forth: with every morphism a
quasi-isomorphism, the order `a < b > c < d` is homotopy equivalent to a point, though none of its
points lies below or above all others. -/
theorem isHomotopyEquivalent_fence :
    IsHomotopyEquivalent (⊤ : MorphismProperty Fence)
        (⊤ : MorphismProperty (Discrete PUnit.{1})) ∧
      ∀ x : Fence, (∃ y, ¬ x ≤ y) ∧ ∃ y, ¬ y ≤ x := by
  have all : ∀ {A B : Type} [Category.{0} A] [Category.{0} B] (P : A ⥤ B),
      P.IsHomotopical ⊤ ⊤ := fun _ _ _ _ _ => trivial
  let b : Fence := ⟨{0, 1}, by decide⟩
  let c : Fence := ⟨{1}, by decide⟩
  let r : Fence → Fence := fun x => if x.1 = {1, 2} then c else x
  let s : Fence → Fence := fun x => if 0 ∈ x.1 then b else c
  have hr : Monotone r := by unfold Monotone; decide
  have hs : Monotone s := by unfold Monotone; decide
  have hsb : ∀ x, s x ≤ b := by decide
  have hrs : ∀ x, r x ≤ s x := by decide
  have hr1 : ∀ x, r x ≤ x := by decide
  refine ⟨⟨Functor.star _, Functor.fromPUnit b, all _, all _,
    .rel _ _ ⟨all _, all _, (Functor.punitExt _ _).hom, fun _ => trivial⟩,
    .trans _ hs.functor _
      (.symm _ _ (.rel _ _ ⟨all _, all _, { app := fun x => homOfLE (hsb x) }, fun _ => trivial⟩))
      (.trans _ hr.functor _
        (.symm _ _ (.rel _ _ ⟨all _, all _, { app := fun x => homOfLE (hrs x) },
          fun _ => trivial⟩))
        (.rel _ _ ⟨all _, all _, { app := fun x => homOfLE (hr1 x) }, fun _ => trivial⟩))⟩, ?_⟩
  decide

/-- The quasi-isomorphisms of the chain are natural: with every morphism a quasi-isomorphism, a
group, as a category with one object, is homotopy equivalent to a point only if it is trivial. -/
theorem subsingleton_of_isHomotopyEquivalent_singleObj {G : Type} [Group G]
    (h : IsHomotopyEquivalent (⊤ : MorphismProperty (SingleObj G))
      (⊤ : MorphismProperty (Discrete PUnit.{1}))) : Subsingleton G := by
  obtain ⟨F, K, -, -, -, e⟩ := h
  let m (P : SingleObj G ⥤ SingleObj G) (g : G) : G :=
    P.map (X := SingleObj.star G) (Y := SingleObj.star G) g
  have key : ∀ {P Q : SingleObj G ⥤ SingleObj G}, Functor.QuasiIsomorphic ⊤ ⊤ P Q →
      ((∀ g, m P g = 1) ↔ ∀ g, m Q g = 1) := by
    intro P Q h
    induction h with
    | rel P Q h =>
      obtain ⟨-, -, α, -⟩ := h
      have hα : ∀ g, α.app (SingleObj.star G) * m P g = m Q g * α.app (SingleObj.star G) :=
        fun g => α.naturality (X := SingleObj.star G) (Y := SingleObj.star G) g
      exact forall_congr' fun g =>
        ⟨fun h => by simpa [h] using hα g, fun h => by simpa [h] using hα g⟩
    | refl P => exact Iff.rfl
    | symm P Q _ ih => exact ih.symm
    | trans P Q S _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have h1 := (key e).1 fun g => ?_
  · exact ⟨fun a b => (h1 a).trans (h1 b).symm⟩
  · exact (congrArg K.map (Subsingleton.elim _ (𝟙 _))).trans (K.map_id _)

/-- Functors joined by natural quasi-isomorphisms agree after passing to the homotopy category. -/
lemma nonempty_iso_comp_Q {W : MorphismProperty C} {P Q : C ⥤ C}
    (h : Functor.QuasiIsomorphic W W P Q) : Nonempty (P ⋙ W.Q ≅ Q ⋙ W.Q) := by
  induction h with
  | rel P Q h =>
    obtain ⟨-, -, α, hα⟩ := h
    have : ∀ X, IsIso ((Functor.whiskerRight α W.Q).app X) := fun X =>
      Localization.inverts W.Q W _ (hα X)
    have : IsIso (Functor.whiskerRight α W.Q) := NatIso.isIso_of_isIso_app _
    exact ⟨asIso (Functor.whiskerRight α W.Q)⟩
  | refl P => exact ⟨Iso.refl _⟩
  | symm P Q _ ih => exact ih.map Iso.symm
  | trans P Q S _ _ ih₁ ih₂ => exact ih₁.elim fun a => ih₂.map fun b => a ≪≫ b

/-- Homotopy equivalent categories have equivalent homotopy categories. -/
theorem nonempty_equivalence_localization {W₁ : MorphismProperty C} {W₂ : MorphismProperty D}
    (h : IsHomotopyEquivalent W₁ W₂) : Nonempty (W₁.Localization ≌ W₂.Localization) := by
  obtain ⟨F, G, hF, hG, e₁, e₂⟩ := h
  have hF' : W₁.IsInvertedBy (F ⋙ W₂.Q) := fun _ _ f hf =>
    Localization.inverts W₂.Q W₂ _ (hF f hf)
  have hG' : W₂.IsInvertedBy (G ⋙ W₁.Q) := fun _ _ f hf =>
    Localization.inverts W₁.Q W₁ _ (hG f hf)
  obtain ⟨a⟩ := nonempty_iso_comp_Q e₂
  obtain ⟨b⟩ := nonempty_iso_comp_Q e₁
  let F' := Localization.lift _ hF' W₁.Q
  let G' := Localization.lift _ hG' W₂.Q
  have f : W₁.Q ⋙ F' ≅ F ⋙ W₂.Q := Localization.fac _ hF' W₁.Q
  have g : W₂.Q ⋙ G' ≅ G ⋙ W₁.Q := Localization.fac _ hG' W₂.Q
  have u : W₁.Q ⋙ (F' ⋙ G') ≅ W₁.Q ⋙ 𝟭 _ :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight f G' ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F g ≪≫
      (Functor.associator _ _ _).symm ≪≫ a ≪≫ Functor.leftUnitor _ ≪≫
      (Functor.rightUnitor _).symm
  have v : W₂.Q ⋙ (G' ⋙ F') ≅ W₂.Q ⋙ 𝟭 _ :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight g F' ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft G f ≪≫
      (Functor.associator _ _ _).symm ≪≫ b ≪≫ Functor.leftUnitor _ ≪≫
      (Functor.rightUnitor _).symm
  exact ⟨CategoryTheory.Equivalence.mk F' G'
    (Localization.liftNatIso W₁.Q W₁ (W₁.Q ⋙ (F' ⋙ G')) (W₁.Q ⋙ 𝟭 _) _ _ u).symm
    (Localization.liftNatIso W₂.Q W₂ (W₂.Q ⋙ (G' ⋙ F')) (W₂.Q ⋙ 𝟭 _) _ _ v)⟩

/-- With identities as the only quasi-isomorphisms, two points are not homotopy equivalent to
one point. -/
theorem not_isHomotopyEquivalent_bool_punit :
    ¬ IsHomotopyEquivalent (MorphismProperty.isomorphisms (Discrete Bool))
      (MorphismProperty.isomorphisms (Discrete PUnit.{1})) := by
  rintro ⟨F, G, -, -, -, e₂⟩
  have key : ∀ {P Q : Discrete Bool ⥤ Discrete Bool},
      Functor.QuasiIsomorphic (MorphismProperty.isomorphisms _)
        (MorphismProperty.isomorphisms _) P Q → ∀ X, P.obj X = Q.obj X := by
    intro P Q h
    induction h with
    | rel P Q h =>
      obtain ⟨-, -, α, -⟩ := h
      exact fun X => Discrete.ext (Discrete.eq_of_hom (α.app X))
    | refl P => exact fun _ => rfl
    | symm P Q _ ih => exact fun X => (ih X).symm
    | trans P Q S _ _ ih₁ ih₂ => exact fun X => (ih₁ X).trans (ih₂ X)
  have ht := key e₂ ⟨true⟩
  have hf := key e₂ ⟨false⟩
  have hF : F.obj ⟨true⟩ = F.obj ⟨false⟩ := Subsingleton.elim _ _
  simp only [Functor.comp_obj, Functor.id_obj, hF] at ht hf
  exact Bool.noConfusion (congrArg Discrete.as (ht.symm.trans hf))

/-- Exactness of the two functors matters: the arrow category with all morphisms as
quasi-isomorphisms is not homotopy equivalent to itself with isomorphisms only. -/
theorem not_isHomotopyEquivalent_top_isomorphisms :
    ¬ IsHomotopyEquivalent (⊤ : MorphismProperty (Fin 2))
      (MorphismProperty.isomorphisms (Fin 2)) := by
  rintro ⟨F, G, hF, -, e₁, -⟩
  have key : ∀ {P Q : Fin 2 ⥤ Fin 2}, Functor.QuasiIsomorphic (MorphismProperty.isomorphisms _)
      (MorphismProperty.isomorphisms _) P Q → ∀ X, P.obj X = Q.obj X := by
    intro P Q h
    induction h with
    | rel P Q h =>
      obtain ⟨-, -, α, hα⟩ := h
      intro X
      have := (MorphismProperty.isomorphisms.iff _).mp (hα X)
      exact le_antisymm (α.app X).le (inv (α.app X)).le
    | refl P => exact fun _ => rfl
    | symm P Q _ ih => exact fun X => (ih X).symm
    | trans P Q S _ _ ih₁ ih₂ => exact fun X => (ih₁ X).trans (ih₂ X)
  have hc : ∀ x : Fin 2, F.obj x = F.obj 0 := fun x => by
    have := (MorphismProperty.isomorphisms.iff _).mp
      (hF (homOfLE (Fin.zero_le x)) trivial)
    exact le_antisymm (inv (F.map (homOfLE (Fin.zero_le x)))).le (F.map (homOfLE (Fin.zero_le x))).le
  have h0 := key e₁ 0
  have h1 := key e₁ 1
  simp only [Functor.comp_obj, Functor.id_obj, hc] at h0 h1
  exact absurd (h0.symm.trans h1) (by decide)

/-- Complexes, and quasi-isomorphisms between two complexes, form homotopy equivalent categories,
the quasi-isomorphisms of the second being the squares that are one at both ends. -/
theorem isHomotopyEquivalent_quasiIso_arrow :
    IsHomotopyEquivalent (HomologicalComplex.quasiIso (ModuleCat.{0} ℚ) (ComplexShape.down ℤ))
      ((((HomologicalComplex.quasiIso (ModuleCat.{0} ℚ) (ComplexShape.down ℤ)).inverseImage
          Arrow.leftFunc) ⊓
        ((HomologicalComplex.quasiIso (ModuleCat.{0} ℚ) (ComplexShape.down ℤ)).inverseImage
          Arrow.rightFunc)).inverseImage
        (ObjectProperty.ι fun f : Arrow (ChainComplex (ModuleCat.{0} ℚ) ℤ) =>
          HomologicalComplex.quasiIso (ModuleCat.{0} ℚ) (ComplexShape.down ℤ) f.hom)) := by
  set W := HomologicalComplex.quasiIso (ModuleCat.{0} ℚ) (ComplexShape.down ℤ)
  have : ∀ X, W (𝟙 X) := fun X => by
    show QuasiIso (𝟙 X)
    infer_instance
  let diag : ChainComplex (ModuleCat.{0} ℚ) ℤ ⥤
      ObjectProperty.FullSubcategory fun f : Arrow (ChainComplex (ModuleCat.{0} ℚ) ℤ) => W f.hom :=
    { obj := fun K => ⟨Arrow.mk (𝟙 K), this K⟩
      map := fun φ => ObjectProperty.homMk (Arrow.homMk φ φ (by simp)) }
  refine ⟨diag, ObjectProperty.ι _ ⋙ Arrow.leftFunc, fun _ _ φ h => ⟨h, h⟩, fun _ _ φ h => h.1,
    Relation.EqvGen.rel _ _ ⟨fun _ _ φ h => ⟨h.1, h.1⟩, fun _ _ φ h => h,
      { app := fun f => ObjectProperty.homMk (Arrow.homMk (𝟙 f.obj.left) f.obj.hom (by cat_disch))
        naturality := fun f g φ => by
          apply ObjectProperty.hom_ext
          apply Arrow.hom_ext
          · exact (Category.comp_id _).trans (Category.id_comp _).symm
          · exact φ.hom.w },
      fun f => ⟨this _, f.property⟩⟩, Relation.EqvGen.refl _⟩

end ChainFactorization.HomotopyEquivalenceSanity
