/-
Monoidal functors extend along an ind-completion.
-/
import Canon.Lemmas.CategoryTheory.IndExtension
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Extension of monoidal functors along an ind-completion

Let `ι : C ⥤ D` be a full monoidal functor with finitely presentable values such that every object
of `D` is a small filtered colimit of them, and let the tensor products of `D` and `D'` be
cocontinuous in each variable.  A cocontinuous functor `E : D ⥤ D'` whose restriction to `C` is
monoidal is monoidal.

## Main results

* `IndExtension.exists_monoidal`: this extension.
-/

universe v u₁ u₂ u₃

namespace IndExtension

open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal Functor.OplaxMonoidal
  Functor.Monoidal

variable {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D] [MonoidalCategory D]
  {D' : Type u₃} [Category.{v} D'] [MonoidalCategory D'] {ι : C ⥤ D} {E : D ⥤ D'}
  {T : ∀ M N : D, E.obj M ⊗ E.obj N ⟶ E.obj (M ⊗ N)}
  (hT : ∀ {M M' N N' : D} (f : M ⟶ M') (g : N ⟶ N'),
    (E.map f ⊗ₘ E.map g) ≫ T M' N' = T M N ≫ E.map (f ⊗ₘ g))

section Extension

variable
  (hd : ∀ M : D, ∃ (J : Type v) (_ : SmallCategory J) (_ : IsFiltered J) (F : J ⥤ C)
    (c : Cocone (F ⋙ ι)), c.pt = M ∧ Nonempty (IsColimit c))
  [PreservesColimitsOfSize.{v, v} E]

include hT hd

/-- The tensorator is associative if it is associative on the objects of `C`. -/
theorem associativity_of_obj [∀ M : D', PreservesColimitsOfSize.{v, v} (tensorLeft M)]
    [∀ M : D', PreservesColimitsOfSize.{v, v} (tensorRight M)]
    (hX : ∀ X Y Z : C, T (ι.obj X) (ι.obj Y) ▷ E.obj (ι.obj Z) ≫
        T (ι.obj X ⊗ ι.obj Y) (ι.obj Z) ≫ E.map (α_ (ι.obj X) (ι.obj Y) (ι.obj Z)).hom =
      (α_ (E.obj (ι.obj X)) (E.obj (ι.obj Y)) (E.obj (ι.obj Z))).hom ≫
        E.obj (ι.obj X) ◁ T (ι.obj Y) (ι.obj Z) ≫ T (ι.obj X) (ι.obj Y ⊗ ι.obj Z)) (M N P : D) :
    T M N ▷ E.obj P ≫ T (M ⊗ N) P ≫ E.map (α_ M N P).hom =
      (α_ (E.obj M) (E.obj N) (E.obj P)).hom ≫ E.obj M ◁ T N P ≫ T M (N ⊗ P) := by
  have hL {M M' N N' P P' : D} (f : M ⟶ M') (g : N ⟶ N') (k : P ⟶ P') :
      ((E.map f ⊗ₘ E.map g) ⊗ₘ E.map k) ≫
        T M' N' ▷ E.obj P' ≫ T (M' ⊗ N') P' ≫ E.map (α_ M' N' P').hom =
      (T M N ▷ E.obj P ≫ T (M ⊗ N) P ≫ E.map (α_ M N P).hom) ≫ E.map (f ⊗ₘ (g ⊗ₘ k)) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, hT, Category.comp_id, ← tensorHom_id,
      ← Category.id_comp (E.map k), ← tensorHom_comp_tensorHom_assoc, reassoc_of% hT]
    simp only [Category.assoc, ← E.map_comp, associator_naturality]
  have hR {M M' N N' P P' : D} (f : M ⟶ M') (g : N ⟶ N') (k : P ⟶ P') :
      ((E.map f ⊗ₘ E.map g) ⊗ₘ E.map k) ≫
        (α_ (E.obj M') (E.obj N') (E.obj P')).hom ≫ E.obj M' ◁ T N' P' ≫ T M' (N' ⊗ P') =
      ((α_ (E.obj M) (E.obj N) (E.obj P)).hom ≫ E.obj M ◁ T N P ≫ T M (N ⊗ P)) ≫
        E.map (f ⊗ₘ (g ⊗ₘ k)) := by
    rw [associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, hT,
      Category.comp_id, ← id_tensorHom, ← Category.id_comp (E.map f),
      ← tensorHom_comp_tensorHom_assoc, hT]
    simp only [Category.assoc]
  have key {M M' N N' P P' : D} (f : M ⟶ M') (g : N ⟶ N') (k : P ⟶ P')
      (H : T M N ▷ E.obj P ≫ T (M ⊗ N) P ≫ E.map (α_ M N P).hom =
        (α_ (E.obj M) (E.obj N) (E.obj P)).hom ≫ E.obj M ◁ T N P ≫ T M (N ⊗ P)) :=
    (hL f g k).trans ((congrArg (· ≫ E.map (f ⊗ₘ (g ⊗ₘ k))) H).trans (hR f g k).symm)
  refine map_hom_ext hd (E ⋙ tensorRight (E.obj N) ⋙ tensorRight (E.obj P)) fun X p => ?_
  refine Eq.trans ?_ ((key p (𝟙 N) (𝟙 P) ?_).trans ?_)
  · simp
  · refine map_hom_ext hd (E ⋙ tensorLeft (E.obj (ι.obj X)) ⋙ tensorRight (E.obj P)) fun Y q => ?_
    refine Eq.trans ?_ ((key (𝟙 _) q (𝟙 P) ?_).trans ?_)
    · simp
    · refine map_hom_ext hd (E ⋙ tensorLeft (E.obj (ι.obj X) ⊗ E.obj (ι.obj Y))) fun Z r => ?_
      refine Eq.trans ?_ ((key (𝟙 _) (𝟙 _) r (hX X Y Z)).trans ?_)
      · simp
      · simp
    · simp
  · simp

variable {u : 𝟙_ D' ⟶ E.obj (𝟙_ D)}

/-- The tensorator is left unital if it is left unital on the objects of `C`. -/
theorem left_unitality_of_obj [∀ M : D', PreservesColimitsOfSize.{v, v} (tensorLeft M)]
    (hX : ∀ X : C, (λ_ (E.obj (ι.obj X))).hom =
      u ▷ E.obj (ι.obj X) ≫ T (𝟙_ D) (ι.obj X) ≫ E.map (λ_ (ι.obj X)).hom) (M : D) :
    (λ_ (E.obj M)).hom = u ▷ E.obj M ≫ T (𝟙_ D) M ≫ E.map (λ_ M).hom := by
  refine map_hom_ext hd (E ⋙ tensorLeft (𝟙_ D')) fun X p => ?_
  have h := hT (𝟙 (𝟙_ D)) p
  rw [E.map_id, id_tensorHom, id_tensorHom] at h
  dsimp
  rw [leftUnitor_naturality, hX, whisker_exchange_assoc, reassoc_of% h]
  simp only [Category.assoc, ← E.map_comp, leftUnitor_naturality]

/-- The tensorator is right unital if it is right unital on the objects of `C`. -/
theorem right_unitality_of_obj [∀ M : D', PreservesColimitsOfSize.{v, v} (tensorRight M)]
    (hX : ∀ X : C, (ρ_ (E.obj (ι.obj X))).hom =
      E.obj (ι.obj X) ◁ u ≫ T (ι.obj X) (𝟙_ D) ≫ E.map (ρ_ (ι.obj X)).hom) (M : D) :
    (ρ_ (E.obj M)).hom = E.obj M ◁ u ≫ T M (𝟙_ D) ≫ E.map (ρ_ M).hom := by
  refine map_hom_ext hd (E ⋙ tensorRight (𝟙_ D')) fun X p => ?_
  have h := hT p (𝟙 (𝟙_ D))
  rw [E.map_id, tensorHom_id, tensorHom_id] at h
  dsimp
  rw [rightUnitor_naturality, hX, ← whisker_exchange_assoc, reassoc_of% h]
  simp only [Category.assoc, ← E.map_comp, rightUnitor_naturality]

end Extension

variable [MonoidalCategory C] [ι.Monoidal] {ι' : C ⥤ D'} [ι'.Monoidal]

section Obj

variable {b : ∀ X : C, ι'.obj X ≅ E.obj (ι.obj X)}
  (hb : ∀ {X Y : C} (f : X ⟶ Y), ι'.map f ≫ (b Y).hom = (b X).hom ≫ E.map (ι.map f))
  (hC : ∀ X Y : C, ((b X).hom ⊗ₘ (b Y).hom) ≫ T (ι.obj X) (ι.obj Y) ≫ E.map (μ ι X Y) =
    μ ι' X Y ≫ (b (X ⊗ Y)).hom)

include hT hb hC

/-- The tensorator is associative on the objects of `C`. -/
theorem associativity_obj (X Y Z : C) :
    T (ι.obj X) (ι.obj Y) ▷ E.obj (ι.obj Z) ≫ T (ι.obj X ⊗ ι.obj Y) (ι.obj Z) ≫
        E.map (α_ (ι.obj X) (ι.obj Y) (ι.obj Z)).hom =
      (α_ (E.obj (ι.obj X)) (E.obj (ι.obj Y)) (E.obj (ι.obj Z))).hom ≫
        E.obj (ι.obj X) ◁ T (ι.obj Y) (ι.obj Z) ≫ T (ι.obj X) (ι.obj Y ⊗ ι.obj Z) := by
  have hl : T (ι.obj X ⊗ ι.obj Y) (ι.obj Z) ≫ E.map (μ ι X Y ▷ ι.obj Z) =
      E.map (μ ι X Y) ▷ E.obj (ι.obj Z) ≫ T (ι.obj (X ⊗ Y)) (ι.obj Z) := by
    simpa using (hT (μ ι X Y) (𝟙 (ι.obj Z))).symm
  have hr : T (ι.obj X) (ι.obj Y ⊗ ι.obj Z) ≫ E.map (ι.obj X ◁ μ ι Y Z) =
      E.obj (ι.obj X) ◁ E.map (μ ι Y Z) ≫ T (ι.obj X) (ι.obj (Y ⊗ Z)) := by
    simpa using (hT (𝟙 (ι.obj X)) (μ ι Y Z)).symm
  have h1 : (((b X).hom ⊗ₘ (b Y).hom) ⊗ₘ (b Z).hom) ≫
      T (ι.obj X) (ι.obj Y) ▷ E.obj (ι.obj Z) ≫ T (ι.obj X ⊗ ι.obj Y) (ι.obj Z) ≫
        E.map (μ ι X Y ▷ ι.obj Z) ≫ E.map (μ ι (X ⊗ Y) Z) =
      μ ι' X Y ▷ ι'.obj Z ≫ μ ι' (X ⊗ Y) Z ≫ (b ((X ⊗ Y) ⊗ Z)).hom := by
    rw [reassoc_of% hl, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.assoc, hC, ← tensorHom_id,
      ← hC (X ⊗ Y), tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]
  have h2 : ((b X).hom ⊗ₘ ((b Y).hom ⊗ₘ (b Z).hom)) ≫
      E.obj (ι.obj X) ◁ T (ι.obj Y) (ι.obj Z) ≫ T (ι.obj X) (ι.obj Y ⊗ ι.obj Z) ≫
        E.map (ι.obj X ◁ μ ι Y Z) ≫ E.map (μ ι X (Y ⊗ Z)) =
      ι'.obj X ◁ μ ι' Y Z ≫ μ ι' X (Y ⊗ Z) ≫ (b (X ⊗ (Y ⊗ Z))).hom := by
    rw [reassoc_of% hr, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.assoc, hC, ← id_tensorHom,
      ← hC X, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]
  have h3 := Functor.LaxMonoidal.associativity ι X Y Z
  rw [← cancel_epi (((b X).hom ⊗ₘ (b Y).hom) ⊗ₘ (b Z).hom),
    ← cancel_mono (E.map (ι.obj X ◁ μ ι Y Z ≫ μ ι X (Y ⊗ Z)))]
  simp only [Category.assoc]
  rw [← E.map_comp, ← h3, associator_naturality_assoc, E.map_comp, E.map_comp, reassoc_of% h1,
    ← hb, Functor.LaxMonoidal.associativity_assoc, ← h2, E.map_comp]

variable {u : 𝟙_ D' ⟶ E.obj (𝟙_ D)} (hu : u ≫ E.map (ε ι) = ε ι' ≫ (b (𝟙_ C)).hom)

include hu

/-- The tensorator is left unital on the objects of `C`. -/
theorem left_unitality_obj (X : C) : (λ_ (E.obj (ι.obj X))).hom =
    u ▷ E.obj (ι.obj X) ≫ T (𝟙_ D) (ι.obj X) ≫ E.map (λ_ (ι.obj X)).hom := by
  have h1 : T (𝟙_ D) (ι.obj X) ≫ E.map (ε ι ▷ ι.obj X) =
      E.map (ε ι) ▷ E.obj (ι.obj X) ≫ T (ι.obj (𝟙_ C)) (ι.obj X) := by
    simpa using (hT (ε ι) (𝟙 (ι.obj X))).symm
  rw [← cancel_epi (𝟙_ D' ◁ (b X).hom), leftUnitor_naturality,
    Functor.LaxMonoidal.left_unitality ι, Functor.LaxMonoidal.left_unitality ι',
    E.map_comp, E.map_comp, reassoc_of% h1, ← comp_whiskerRight_assoc, hu]
  simp only [Category.assoc]
  rw [hb, ← reassoc_of% hC, ← id_tensorHom, ← tensorHom_id, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  simp

/-- The tensorator is right unital on the objects of `C`. -/
theorem right_unitality_obj (X : C) : (ρ_ (E.obj (ι.obj X))).hom =
    E.obj (ι.obj X) ◁ u ≫ T (ι.obj X) (𝟙_ D) ≫ E.map (ρ_ (ι.obj X)).hom := by
  have h1 : T (ι.obj X) (𝟙_ D) ≫ E.map (ι.obj X ◁ ε ι) =
      E.obj (ι.obj X) ◁ E.map (ε ι) ≫ T (ι.obj X) (ι.obj (𝟙_ C)) := by
    simpa using (hT (𝟙 (ι.obj X)) (ε ι)).symm
  rw [← cancel_epi ((b X).hom ▷ 𝟙_ D'), rightUnitor_naturality,
    Functor.LaxMonoidal.right_unitality ι, Functor.LaxMonoidal.right_unitality ι',
    E.map_comp, E.map_comp, reassoc_of% h1, ← MonoidalCategory.whiskerLeft_comp_assoc, hu]
  simp only [Category.assoc]
  rw [hb, ← reassoc_of% hC, ← tensorHom_id, ← id_tensorHom, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  simp

end Obj

variable
  (hd : ∀ M : D, ∃ (J : Type v) (_ : SmallCategory J) (_ : IsFiltered J) (F : J ⥤ C)
    (c : Cocone (F ⋙ ι)), c.pt = M ∧ Nonempty (IsColimit c))
  [PreservesColimitsOfSize.{v, v} E] [∀ M : D', PreservesColimitsOfSize.{v, v} (tensorLeft M)]
  [∀ M : D', PreservesColimitsOfSize.{v, v} (tensorRight M)] [ι.Full]
  (hp : ∀ X : C, IsFinitelyPresentable.{v} (ι.obj X))
  [∀ M : D, PreservesColimitsOfSize.{v, v} (tensorLeft M)]
  [∀ M : D, PreservesColimitsOfSize.{v, v} (tensorRight M)] (e : ι ⋙ E ≅ ι')

include hd hp

/-- **Extension of monoidal functors**: a cocontinuous functor whose restriction to `C` is monoidal
is monoidal. -/
theorem exists_monoidal : ∃ _ : E.Monoidal, NatTrans.IsMonoidal e.hom := by
  let b (X : C) : ι'.obj X ≅ E.obj (ι.obj X) := (e.app X).symm
  have hb {X Y : C} (f : X ⟶ Y) : ι'.map f ≫ (b Y).hom = (b X).hom ≫ E.map (ι.map f) :=
    e.inv.naturality f
  let φ (X Y : C) : E.obj (ι.obj X) ⊗ E.obj (ι.obj Y) ≅ E.obj (ι.obj X ⊗ ι.obj Y) :=
    ((b X).symm ⊗ᵢ (b Y).symm) ≪≫ μIso ι' X Y ≪≫ b (X ⊗ Y) ≪≫ E.mapIso (μIso ι X Y).symm
  have hφ (X Y : C) : ((b X).hom ⊗ₘ (b Y).hom) ≫ (φ X Y).hom ≫ E.map (μ ι X Y) =
      μ ι' X Y ≫ (b (X ⊗ Y)).hom := by
    simp [φ, tensorHom_comp_tensorHom_assoc, ← E.map_comp]
  have hφn {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
      (E.map (ι.map f) ⊗ₘ E.map (ι.map g)) ≫ (φ X' Y').hom =
        (φ X Y).hom ≫ E.map (ι.map f ⊗ₘ ι.map g) := by
    rw [← cancel_epi ((b X).hom ⊗ₘ (b Y).hom), ← cancel_mono (E.map (μ ι X' Y'))]
    simp only [Category.assoc]
    rw [tensorHom_comp_tensorHom_assoc, ← hb, ← hb, ← tensorHom_comp_tensorHom_assoc, hφ,
      μ_natural_assoc, hb, ← E.map_comp, μ_natural, E.map_comp, reassoc_of% hφ]
  obtain ⟨Φ, hΦ⟩ := exists_natIso₂ hd hp
    (F := E ⋙ curriedTensor D' ⋙ (Functor.whiskeringLeft D D' D').obj E)
    (G := curriedTensor D ⋙ (Functor.whiskeringRight D D D').obj E)
    (fun M => inferInstanceAs (PreservesColimitsOfSize.{v, v} (E ⋙ tensorLeft (E.obj M))))
    (fun N => inferInstanceAs (PreservesColimitsOfSize.{v, v} (E ⋙ tensorRight (E.obj N))))
    (fun M => inferInstanceAs (PreservesColimitsOfSize.{v, v} (tensorLeft M ⋙ E)))
    (fun N => inferInstanceAs (PreservesColimitsOfSize.{v, v} (tensorRight N ⋙ E))) φ
    (fun f Y => by simpa using hφn f (𝟙 Y)) (fun X _ _ g => by simpa using hφn (𝟙 X) g)
  let T (M N : D) : E.obj M ⊗ E.obj N ≅ E.obj (M ⊗ N) := (Φ.app M).app N
  have hl {M M' : D} (f : M ⟶ M') (N : D) :
      E.map f ▷ E.obj N ≫ (T M' N).hom = (T M N).hom ≫ E.map (f ▷ N) :=
    congrArg (NatTrans.app · N) (Φ.hom.naturality f)
  have hr (M : D) {N N' : D} (g : N ⟶ N') :
      E.obj M ◁ E.map g ≫ (T M N').hom = (T M N).hom ≫ E.map (M ◁ g) :=
    (Φ.hom.app M).naturality g
  have hT {M M' N N' : D} (f : M ⟶ M') (g : N ⟶ N') :
      (E.map f ⊗ₘ E.map g) ≫ (T M' N').hom = (T M N).hom ≫ E.map (f ⊗ₘ g) := by
    rw [tensorHom_def, Category.assoc, hr, reassoc_of% hl, tensorHom_def, E.map_comp]
  have hC (X Y : C) : ((b X).hom ⊗ₘ (b Y).hom) ≫ (T (ι.obj X) (ι.obj Y)).hom ≫ E.map (μ ι X Y) =
      μ ι' X Y ≫ (b (X ⊗ Y)).hom := by
    rw [← hφ, ← hΦ]
    rfl
  let m : E.CoreMonoidal :=
    { εIso := εIso ι' ≪≫ b (𝟙_ C) ≪≫ E.mapIso (εIso ι).symm
      μIso := T
      μIso_hom_natural_left := hl
      μIso_hom_natural_right := fun M g => hr M g
      associativity := associativity_of_obj hT hd (associativity_obj hT hb hC)
      left_unitality := left_unitality_of_obj hT hd
        (left_unitality_obj hT hb hC (by simp [← E.map_comp]))
      right_unitality := right_unitality_of_obj hT hd
        (right_unitality_obj hT hb hC (by simp [← E.map_comp])) }
  let := m.toMonoidal
  refine ⟨m.toMonoidal, ?_, fun X Y => ?_⟩
  · change (m.εIso.hom ≫ E.map (ε ι)) ≫ e.hom.app (𝟙_ C) = ε ι'
    simp [m, b]
  · change ((T (ι.obj X) (ι.obj Y)).hom ≫ E.map (μ ι X Y)) ≫ (b (X ⊗ Y)).inv =
      ((b X).inv ⊗ₘ (b Y).inv) ≫ μ ι' X Y
    rw [Iso.comp_inv_eq, Category.assoc, ← hC]
    simp [tensorHom_comp_tensorHom_assoc]

end IndExtension
