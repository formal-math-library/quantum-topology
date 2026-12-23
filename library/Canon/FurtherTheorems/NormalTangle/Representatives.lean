/-
The laws of a category of framed tangles, in terms of the tangles themselves.
-/
import Canon.FurtherTheorems.NormalTangle.Category

/-!
# Categories with duals that are the category of framed tangles

Let a category with duals be isomorphic to the category of framed tangles.  Then every tangle stands
for a morphism, and the operations of the category are those of tangles.  Conversely, an isomorphism
can be given by saying which morphism a tangle stands for.

## Main definitions

* `FurtherTheorems.TangleModel.homOf`: the morphism that a tangle stands for.
* `Supplements.TangleModel.ofHoms`: the isomorphism that such morphisms give.
-/

open Set CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open FurtherTheorems Supplements TangleClass TangleCategory

universe v u

noncomputable section

variable {k : ℕ} {C : CategoryWithDuals.{v, u} k} {X Y Z W : C}

namespace Supplements.TangleModel

/-- A vertical tangle is the identity of a row. -/
theorem classOf_eq_eqToHom {A B : TangleCategory k} (h : A = B)
    {M : FramedCurves k A.signs B.signs} (hM : M.framing.IsUpright univ) :
    classOf M = eqToHom h := by
  subst h
  exact classOf_of_isUpright hM

variable (T : TangleModel C)

/-- The functor that takes a morphism to the class of its tangles, between the rows of signs. -/
def classes : C ⥤ TangleCategory k :=
  T.tangles.copyObj (fun X => ofSigns k (T.signs X)) fun X => eqToIso (T.tangles_obj X)

instance : (classes T).Full :=
  have := T.full
  .of_iso (T.tangles.isoCopyObj _ _)

instance : (classes T).Faithful :=
  have := T.faithful
  .of_iso (T.tangles.isoCopyObj _ _)

theorem exists_μ_δ_eq (X Y : C) : let _ := T.monoidal
    ∃ h, μ T.tangles X Y = eqToHom h ∧ δ T.tangles X Y = eqToHom h.symm := by
  intro _
  obtain ⟨-, h, h'⟩ := T.isStrict X Y
  refine ⟨h, h', ?_⟩
  rw [← cancel_epi (μ T.tangles X Y), Functor.Monoidal.μ_δ, h', eqToHom_trans, eqToHom_refl]

theorem exists_ε_η_eq : let _ := T.monoidal
    ∃ h, ε T.tangles = eqToHom h ∧ η T.tangles = eqToHom h.symm := by
  intro _
  obtain ⟨⟨h, h'⟩, -⟩ := T.isStrict (𝟙_ C) (𝟙_ C)
  refine ⟨h, h', ?_⟩
  rw [← cancel_epi (ε T.tangles), Functor.Monoidal.ε_η, h', eqToHom_trans, eqToHom_refl]

end Supplements.TangleModel

open Supplements.TangleModel

/-- The morphism that a tangle stands for. -/
def FurtherTheorems.TangleModel.homOf (T : TangleModel C)
    (M : FramedCurves k (T.signs X) (T.signs Y)) : X ⟶ Y :=
  (classes T).preimage (classOf M)

namespace Supplements.TangleModel

variable {T : TangleModel C}

theorem classes_map_homOf (M : FramedCurves k (T.signs X) (T.signs Y)) :
    (classes T).map (T.homOf M) = classOf M :=
  (classes T).map_preimage _

theorem homOf_eq {M : FramedCurves k (T.signs X) (T.signs Y)} {f : X ⟶ Y}
    (h : (classes T).map f = classOf M) : T.homOf M = f :=
  (classes T).map_injective ((classes_map_homOf M).trans h.symm)

/-- A property of a tangle of a morphism does not depend on the names of its ends. -/
theorem exists_homOf_eq (P : ∀ {a b : List Bool}, FramedCurves k a b → Prop) {f : X ⟶ Y}
    (h : ∃ M, T.tangles.map f = classOf M ∧ P M) : ∃ M, T.homOf M = f ∧ P M := by
  have key : ∀ {A B A' B' : TangleCategory k} (hA : A = A') (hB : B = B') {g : A ⟶ B},
      (∃ M, g = classOf M ∧ P M) → ∃ M, eqToHom hA.symm ≫ g ≫ eqToHom hB = classOf M ∧ P M := by
    rintro A B _ _ rfl rfl g h
    simpa using h
  obtain ⟨M, hM, h⟩ := key (T.tangles_obj X) (T.tangles_obj Y) h
  exact ⟨M, homOf_eq hM, h⟩

/-- A morphism that is an identity of rows consists of vertical lines. -/
theorem exists_isUpright_of_map_eq {f : X ⟶ Y} (h : ∃ h, T.tangles.map f = eqToHom h) :
    ∃ M, T.homOf M = f ∧ M.framing.IsUpright univ := by
  have key : ∀ {A B : TangleCategory k} (h : A = B),
      ∃ M, eqToHom h = classOf M ∧ M.framing.IsUpright univ := by
    rintro A _ rfl
    obtain ⟨U, hU⟩ := FramedCurves.exists_isUpright k A.signs
    exact ⟨U, (classOf_of_isUpright hU).symm, hU⟩
  obtain ⟨h, hf⟩ := h
  exact exists_homOf_eq (fun M => M.framing.IsUpright univ) (hf ▸ key h)

end Supplements.TangleModel

namespace FurtherTheorems.TangleModel

variable (T : TangleModel C)

theorem homOf_eq_iff (M N : FramedCurves k (T.signs X) (T.signs Y)) :
    T.homOf M = T.homOf N ↔ M.IsIsotopic N := by
  rw [← classOf_eq_iff]
  exact ⟨fun h => by rw [← classes_map_homOf, h, classes_map_homOf],
    fun h => homOf_eq ((classes_map_homOf N).trans h.symm)⟩

theorem signs_tensorUnit : T.signs (𝟙_ C) = [] := by
  obtain ⟨⟨h, -⟩, -⟩ := T.isStrict (𝟙_ C) (𝟙_ C)
  exact (h.trans (T.tangles_obj _)).symm

theorem signs_tensorObj (X Y : C) : T.signs (X ⊗ Y) = T.signs X ++ T.signs Y := by
  obtain ⟨-, h, -⟩ := T.isStrict X Y
  rw [T.tangles_obj, T.tangles_obj, T.tangles_obj] at h
  exact h.symm

theorem exists_isStack (f : X ⟶ Y) (g : Y ⟶ Z) : ∃ L M N,
    T.homOf M = f ∧ T.homOf N = g ∧ T.homOf L = f ≫ g ∧ L.IsStack M N := by
  obtain ⟨-, L, M, N, -, hM, hN, h⟩ :=
    (existsUnique_stack ((classes T).map f) ((classes T).map g)).exists
  refine ⟨L, M, N, homOf_eq hM.symm, homOf_eq hN.symm, homOf_eq ?_, h⟩
  rw [(classes T).map_comp, ← hM, ← hN]
  exact stack_classOf h

theorem exists_isBeside (f : X ⟶ Y) (g : Z ⟶ W) : ∃ L M N,
    T.homOf M = f ∧ T.homOf N = g ∧ T.homOf L = f ⊗ₘ g ∧ L.IsBeside M N := by
  have key : ∀ {A₁ A₂ B₁ B₂ A₁' A₂' B₁' B₂' A B : TangleCategory k} (h₁ : A₁ = A₁')
      (h₂ : A₂ = A₂') (h₁' : B₁ = B₁') (h₂' : B₂ = B₂') (hA : A₁ ⊗ A₂ = A) (hB : B₁ ⊗ B₂ = B)
      (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) {M : FramedCurves k A₁'.signs B₁'.signs}
      {N : FramedCurves k A₂'.signs B₂'.signs} (L : FramedCurves k (A₁' ⊗ A₂').signs
        (B₁' ⊗ B₂').signs), L.IsBeside M N → eqToHom h₁.symm ≫ f ≫ eqToHom h₁' = classOf M →
      eqToHom h₂.symm ≫ g ≫ eqToHom h₂' = classOf N → ∃ L : FramedCurves k A.signs B.signs,
          eqToHom hA.symm ≫ (f ⊗ₘ g) ≫ eqToHom hB = classOf L ∧ L.IsBeside M N := by
    rintro _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl f g M N L hL hf hg
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf hg ⊢
    exact ⟨L, by rw [hf, hg, classOf_tensorHom hL], hL⟩
  let _ := T.monoidal
  obtain ⟨-, L, M, N, -, hM, hN, h⟩ :=
    (existsUnique_beside ((classes T).map f) ((classes T).map g)).exists
  obtain ⟨h1, -, h1'⟩ := exists_μ_δ_eq T X Z
  obtain ⟨h2, h2', -⟩ := exists_μ_δ_eq T Y W
  have h3 : ∃ L, T.tangles.map (f ⊗ₘ g) = classOf L ∧ L.IsBeside M N := by
    rw [Functor.Monoidal.map_tensor, h1', h2']
    exact key (T.tangles_obj X) (T.tangles_obj Z) (T.tangles_obj Y) (T.tangles_obj W) h1 h2 _ _ L h
      hM.symm hN.symm
  obtain ⟨L', hL', h'⟩ := exists_homOf_eq (fun L => L.IsBeside M N) h3
  exact ⟨L', M, N, homOf_eq hM.symm, homOf_eq hN.symm, hL', h'⟩

theorem exists_isMirror (f : X ⟶ Y) : ∃ M N, T.homOf N = f ∧ T.homOf M = f† ∧ M.IsMirror N := by
  have key : ∀ {A B A' B' : TangleCategory k} (hA : A = A') (hB : B = B') (g : A ⟶ B),
      eqToHom hB.symm ≫ g† ≫ eqToHom hA = (eqToHom hA.symm ≫ g ≫ eqToHom hB)† := by
    rintro A B _ _ rfl rfl g
    simp
  obtain ⟨-, M, N, -, hN, h⟩ := (existsUnique_mirror ((classes T).map f)).exists
  refine ⟨M, N, homOf_eq hN.symm, homOf_eq (.trans ?_ (mirror_classOf h)), h⟩
  rw [hN]
  change _ ≫ T.tangles.map f† ≫ _ = _
  rw [T.tangles_dagger]
  exact key (T.tangles_obj X) (T.tangles_obj Y) (T.tangles.map f)

theorem exists_associator (X Y Z : C) :
    ∃ M, T.homOf M = (α_ X Y Z).hom ∧ M.framing.IsUpright univ := by
  let _ := T.monoidal
  obtain ⟨h1, -, h1'⟩ := exists_μ_δ_eq T (X ⊗ Y) Z
  obtain ⟨h2, -, h2'⟩ := exists_μ_δ_eq T X Y
  obtain ⟨h3, h3', -⟩ := exists_μ_δ_eq T Y Z
  obtain ⟨h4, h4', -⟩ := exists_μ_δ_eq T X (Y ⊗ Z)
  refine exists_isUpright_of_map_eq ⟨h1.symm.trans ((congrArg (· ⊗ _) h2.symm).trans
    ((tensor_assoc _ _ _).trans ((congrArg (_ ⊗ ·) h3).trans h4))), ?_⟩
  rw [Functor.Monoidal.map_associator, h1', h2', h3', h4', associator_hom, eqToHom_whiskerRight,
    whiskerLeft_eqToHom]
  simp only [eqToHom_trans]

theorem exists_leftUnitor (X : C) : ∃ M, T.homOf M = (λ_ X).hom ∧ M.framing.IsUpright univ := by
  let _ := T.monoidal
  obtain ⟨h1, -, h1'⟩ := exists_μ_δ_eq T (𝟙_ C) X
  obtain ⟨h2, -, h2'⟩ := exists_ε_η_eq T
  refine exists_isUpright_of_map_eq
    ⟨h1.symm.trans ((congrArg (· ⊗ _) h2.symm).trans (unit_tensor _)), ?_⟩
  rw [Functor.Monoidal.map_leftUnitor, h1', h2', leftUnitor_hom, eqToHom_whiskerRight]
  simp only [eqToHom_trans]

theorem exists_rightUnitor (X : C) : ∃ M, T.homOf M = (ρ_ X).hom ∧ M.framing.IsUpright univ := by
  let _ := T.monoidal
  obtain ⟨h1, -, h1'⟩ := exists_μ_δ_eq T X (𝟙_ C)
  obtain ⟨h2, -, h2'⟩ := exists_ε_η_eq T
  refine exists_isUpright_of_map_eq
    ⟨h1.symm.trans ((congrArg (_ ⊗ ·) h2.symm).trans (tensor_unit _)), ?_⟩
  rw [Functor.Monoidal.map_rightUnitor, h1', h2', rightUnitor_hom, whiskerLeft_eqToHom]
  simp only [eqToHom_trans]

theorem exists_isCup (X : C) (hX : (T.signs X).length = 1) :
    ∃ M, T.homOf M = η_ (ᘁX) X ∧ M.IsCup :=
  exists_homOf_eq (fun M => M.IsCup) (T.tangles_coevaluation X hX)

theorem exists_isCrossing (hk : 0 < k) (X Y : C) (hX : (T.signs X).length = 1)
    (hY : (T.signs Y).length = 1) : let _ := C.braidedCategory hk
    ∃ M, T.homOf M = (β_ X Y).hom ∧ M.IsCrossing :=
  exists_homOf_eq (fun M => M.IsCrossing) (T.tangles_braiding hk X Y hX hY)

end FurtherTheorems.TangleModel

namespace Supplements.TangleModel

/-- Two tangles side by side, with another name for the ends. -/
theorem classOf_tensorHom_comp {X Y Z W A B : TangleCategory k} {L : FramedCurves k A.signs B.signs}
    {M : FramedCurves k X.signs Y.signs} {N : FramedCurves k Z.signs W.signs} (h : L.IsBeside M N)
    (hA : X ⊗ Z = A) (hB : Y ⊗ W = B) :
    (classOf M ⊗ₘ classOf N : X ⊗ Z ⟶ Y ⊗ W) ≫ eqToHom hB = eqToHom hA ≫ classOf L := by
  subst hA hB
  rw [classOf_tensorHom h, eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

section Strict

variable {F : C ⥤ TangleCategory k} (hε : 𝟙_ (TangleCategory k) = F.obj (𝟙_ C))
  (hμ : ∀ X Y, F.obj X ⊗ F.obj Y = F.obj (X ⊗ Y))
  (map_tensorHom : ∀ {X Y Z W : C} (f : X ⟶ Y) (g : Z ⟶ W),
    (F.map f ⊗ₘ F.map g) ≫ eqToHom (hμ Y W) = eqToHom (hμ X Z) ≫ F.map (f ⊗ₘ g))
  (map_associator : ∀ X Y Z, ∃ h, F.map (α_ X Y Z).hom = eqToHom h)
  (map_leftUnitor : ∀ X, ∃ h, F.map (λ_ X).hom = eqToHom h)
  (map_rightUnitor : ∀ X, ∃ h, F.map (ρ_ X).hom = eqToHom h)

/-- A functor that keeps tensor products. -/
def strict : F.CoreMonoidal where
  εIso := eqToIso hε
  μIso X Y := eqToIso (hμ X Y)
  μIso_hom_natural_left f Z := by
    have h := map_tensorHom f (𝟙 Z)
    rwa [F.map_id, tensorHom_id, tensorHom_id] at h
  μIso_hom_natural_right Z f := by
    have h := map_tensorHom (𝟙 Z) f
    rwa [F.map_id, id_tensorHom, id_tensorHom] at h
  associativity X Y Z := by
    obtain ⟨h, h'⟩ := map_associator X Y Z
    rw [h']
    simp only [eqToIso.hom, associator_hom, eqToHom_whiskerRight, whiskerLeft_eqToHom,
      eqToHom_trans]
  left_unitality X := by
    obtain ⟨h, h'⟩ := map_leftUnitor X
    rw [h']
    simp only [eqToIso.hom, leftUnitor_hom, eqToHom_whiskerRight, eqToHom_trans]
  right_unitality X := by
    obtain ⟨h, h'⟩ := map_rightUnitor X
    rw [h']
    simp only [eqToIso.hom, rightUnitor_hom, whiskerLeft_eqToHom, eqToHom_trans]

end Strict

section OfHoms

variable {signs : C ≃ List Bool} {homOf : ∀ {X Y : C}, FramedCurves k (signs X) (signs Y) → (X ⟶ Y)}
  (homOf_eq_iff : ∀ {X Y : C} (M N : FramedCurves k (signs X) (signs Y)),
    homOf M = homOf N ↔ M.IsIsotopic N)
  (exists_isStack : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), ∃ L M N,
    homOf M = f ∧ homOf N = g ∧ homOf L = f ≫ g ∧ L.IsStack M N)

include homOf_eq_iff exists_isStack in
theorem exists_class (f : X ⟶ Y) : ∃ x : ofSigns k (signs X) ⟶ ofSigns k (signs Y),
    ∀ M, homOf M = f → x = classOf M := by
  obtain ⟨-, M, -, rfl, -⟩ := exists_isStack f (𝟙 Y)
  exact ⟨classOf M, fun N h => classOf_eq_iff.2 ((homOf_eq_iff M N).1 h.symm)⟩

/-- The class of the tangles that stand for a morphism. -/
def toClass (f : X ⟶ Y) : ofSigns k (signs X) ⟶ ofSigns k (signs Y) :=
  (exists_class homOf_eq_iff exists_isStack f).choose

theorem toClass_homOf (M : FramedCurves k (signs X) (signs Y)) :
    toClass homOf_eq_iff exists_isStack (homOf M) = classOf M :=
  (exists_class homOf_eq_iff exists_isStack (homOf M)).choose_spec M rfl

theorem toClass_comp (f : X ⟶ Y) (g : Y ⟶ Z) : toClass homOf_eq_iff exists_isStack (f ≫ g) =
    toClass homOf_eq_iff exists_isStack f ≫ toClass homOf_eq_iff exists_isStack g := by
  obtain ⟨L, M, N, rfl, rfl, hL, h⟩ := exists_isStack f g
  rw [← hL, toClass_homOf, toClass_homOf, toClass_homOf]
  exact (stack_classOf h).symm

theorem toClass_surjective :
    Function.Surjective (toClass homOf_eq_iff exists_isStack (X := X) (Y := Y)) := fun x => by
  obtain ⟨M, rfl⟩ := exists_classOf x
  exact ⟨homOf M, toClass_homOf homOf_eq_iff exists_isStack M⟩

theorem toClass_id (X : C) : toClass homOf_eq_iff exists_isStack (𝟙 X) = 𝟙 _ := by
  obtain ⟨f, hf⟩ := toClass_surjective homOf_eq_iff exists_isStack (𝟙 (ofSigns k (signs X)))
  rw [← Category.id_comp (toClass homOf_eq_iff exists_isStack (𝟙 X)), ← hf, ← toClass_comp,
    Category.comp_id]

/-- The functor that takes a morphism to the class of the tangles that stand for it. -/
def toClasses : C ⥤ TangleCategory k where
  obj X := ofSigns k (signs X)
  map := toClass homOf_eq_iff exists_isStack
  map_id := toClass_id homOf_eq_iff exists_isStack
  map_comp := toClass_comp homOf_eq_iff exists_isStack

theorem exists_toClasses_map_eq {f : X ⟶ Y}
    (h : ∃ M, homOf M = f ∧ M.framing.IsUpright univ) (h' : signs X = signs Y) :
    ∃ h, (toClasses homOf_eq_iff exists_isStack).map f = eqToHom h := by
  obtain ⟨M, rfl, hM⟩ := h
  exact ⟨h', (toClass_homOf homOf_eq_iff exists_isStack M).trans (classOf_eq_eqToHom h' hM)⟩

variable (signs_tensorUnit : signs (𝟙_ C) = [])
  (signs_tensorObj : ∀ X Y : C, signs (X ⊗ Y) = signs X ++ signs Y)
  (signs_dual : ∀ X : C, signs (ᘁX) = ((signs X).map (!·)).reverse)
  (exists_isBeside : ∀ {X Y Z W : C} (f : X ⟶ Y) (g : Z ⟶ W), ∃ L M N,
    homOf M = f ∧ homOf N = g ∧ homOf L = f ⊗ₘ g ∧ L.IsBeside M N)
  (exists_isMirror : ∀ {X Y : C} (f : X ⟶ Y), ∃ M N, homOf N = f ∧ homOf M = f† ∧ M.IsMirror N)
  (exists_associator : ∀ X Y Z : C, ∃ M, homOf M = (α_ X Y Z).hom ∧ M.framing.IsUpright univ)
  (exists_leftUnitor : ∀ X : C, ∃ M, homOf M = (λ_ X).hom ∧ M.framing.IsUpright univ)
  (exists_rightUnitor : ∀ X : C, ∃ M, homOf M = (ρ_ X).hom ∧ M.framing.IsUpright univ)
  (exists_isCup : ∀ X : C, (signs X).length = 1 → ∃ M, homOf M = η_ (ᘁX) X ∧ M.IsCup)
  (exists_isCrossing : ∀ (hk : 0 < k) (X Y : C), (signs X).length = 1 → (signs Y).length = 1 →
    let _ := C.braidedCategory hk
    ∃ M, homOf M = (β_ X Y).hom ∧ M.IsCrossing)

variable (signs) (homOf) in
/-- An isomorphism with the category of framed tangles, from the morphisms that the tangles stand
for. -/
def ofHoms : TangleModel C :=
  have key {X Y : C} (M) : toClass homOf_eq_iff exists_isStack (X := X) (Y := Y) (homOf M) =
    classOf M := toClass_homOf homOf_eq_iff exists_isStack M
  { signs := signs
    tangles := toClasses homOf_eq_iff exists_isStack
    tangles_obj := fun _ => rfl
    full := ⟨fun x => toClass_surjective homOf_eq_iff exists_isStack x⟩
    faithful := ⟨fun {X Y f g} h => by
      obtain ⟨-, M, -, rfl, -⟩ := exists_isStack f (𝟙 Y)
      obtain ⟨-, N, -, rfl, -⟩ := exists_isStack g (𝟙 Y)
      exact (homOf_eq_iff M N).2 (classOf_eq_iff.1 ((key M).symm.trans (h.trans (key N))))⟩
    monoidal := (strict signs_tensorUnit.symm (fun X Y => (signs_tensorObj X Y).symm)
      (fun {X Y Z W} f g => by
        obtain ⟨L, M, N, rfl, rfl, hL, h⟩ := exists_isBeside f g
        rw [← hL]
        exact (congrArg (· ≫ _) (congrArg₂ (· ⊗ₘ ·) (key M) (key N))).trans
          ((classOf_tensorHom_comp h (signs_tensorObj X Z).symm (signs_tensorObj Y W).symm).trans
            (congrArg (_ ≫ ·) (key L).symm)))
      (fun X Y Z => exists_toClasses_map_eq homOf_eq_iff exists_isStack (exists_associator X Y Z)
        (by simp only [signs_tensorObj, List.append_assoc]))
      (fun X => exists_toClasses_map_eq homOf_eq_iff exists_isStack (exists_leftUnitor X)
        (by simp only [signs_tensorObj, signs_tensorUnit, List.nil_append]))
      (fun X => exists_toClasses_map_eq homOf_eq_iff exists_isStack (exists_rightUnitor X)
        (by simp only [signs_tensorObj, signs_tensorUnit, List.append_nil]))).toMonoidal
    isStrict := fun X Y => ⟨⟨signs_tensorUnit.symm, rfl⟩, (signs_tensorObj X Y).symm, rfl⟩
    tangles_dagger := fun f => by
      obtain ⟨M, N, rfl, hM, h⟩ := exists_isMirror f
      rw [← hM]
      exact (key M).trans ((mirror_classOf h).symm.trans (congrArg mirror (key N).symm))
    signs_dual := signs_dual
    tangles_coevaluation := fun X hX => by
      obtain ⟨M, hM, h⟩ := exists_isCup X hX
      exact ⟨M, hM ▸ key M, h⟩
    tangles_braiding := fun hk X Y hX hY => by
      obtain ⟨M, hM, h⟩ := exists_isCrossing hk X Y hX hY
      exact ⟨M, hM ▸ key M, h⟩ }

theorem homOf_ofHoms (M : FramedCurves k (signs X) (signs Y)) :
    (ofHoms signs homOf homOf_eq_iff exists_isStack signs_tensorUnit signs_tensorObj signs_dual
      exists_isBeside exists_isMirror exists_associator exists_leftUnitor exists_rightUnitor
      exists_isCup exists_isCrossing).homOf M = homOf M :=
  homOf_eq ((Category.id_comp _).trans ((Category.comp_id _).trans
    (toClass_homOf homOf_eq_iff exists_isStack M)))

end OfHoms

end Supplements.TangleModel
