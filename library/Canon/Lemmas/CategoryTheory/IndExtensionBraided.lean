/-
The braiding extends along an ind-completion.
-/
import Canon.Lemmas.CategoryTheory.IndExtensionMonoidal

/-!
# Extension of braidings along an ind-completion

Let `ι : C ⥤ D` be a full monoidal functor with finitely presentable values such that every object
of `D` is a small filtered colimit of them, and let the tensor product of `D` be cocontinuous in
each variable.

## Main results

* `IndExtension.exists_braiding`: a braiding of `C` extends to `D`.
* `IndExtension.exists_braided`: a cocontinuous functor on `D` whose restriction to `C` is braided
  is braided.
-/

universe v u₁ u₂ u₃

namespace IndExtension

open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal Functor.OplaxMonoidal
  Functor.Monoidal

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D] {ι : C ⥤ D} [ι.Monoidal]
  {B : ∀ M N : D, M ⊗ N ⟶ N ⊗ M}
  (hB : ∀ {M M' N N' : D} (f : M ⟶ M') (g : N ⟶ N'), (f ⊗ₘ g) ≫ B M' N' = B M N ≫ (g ⊗ₘ f))
  {c : ∀ X Y : C, X ⊗ Y ⟶ Y ⊗ X}
  (hc : ∀ X Y Z : C, (α_ X Y Z).hom ≫ c X (Y ⊗ Z) ≫ (α_ Y Z X).hom =
    c X Y ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ c X Z)
  (hBc : ∀ X Y : C, μ ι X Y ≫ ι.map (c X Y) = B (ι.obj X) (ι.obj Y) ≫ μ ι Y X)

include hB hc hBc

/-- The first hexagon identity on the objects of `C`. -/
theorem hexagon_obj (X Y Z : C) :
    (α_ (ι.obj X) (ι.obj Y) (ι.obj Z)).hom ≫ B (ι.obj X) (ι.obj Y ⊗ ι.obj Z) ≫
        (α_ (ι.obj Y) (ι.obj Z) (ι.obj X)).hom =
      B (ι.obj X) (ι.obj Y) ▷ ι.obj Z ≫ (α_ (ι.obj Y) (ι.obj X) (ι.obj Z)).hom ≫
        ι.obj Y ◁ B (ι.obj X) (ι.obj Z) := by
  have h1 : B (ι.obj X) (ι.obj Y ⊗ ι.obj Z) ≫ μ ι Y Z ▷ ι.obj X =
      ι.obj X ◁ μ ι Y Z ≫ B (ι.obj X) (ι.obj (Y ⊗ Z)) := by
    simpa using (hB (𝟙 (ι.obj X)) (μ ι Y Z)).symm
  rw [← cancel_mono (ι.obj Y ◁ μ ι Z X ≫ μ ι Y (Z ⊗ X))]
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← hBc, MonoidalCategory.whiskerLeft_comp_assoc,
    μ_natural_right, ← Functor.LaxMonoidal.associativity, reassoc_of% h1, ← reassoc_of% hBc,
    ← Functor.LaxMonoidal.associativity_assoc, ← Functor.LaxMonoidal.associativity_assoc,
    ← comp_whiskerRight_assoc, ← hBc, comp_whiskerRight_assoc, μ_natural_left_assoc]
  simp only [← ι.map_comp, hc]

variable
  (hd : ∀ M : D, ∃ (J : Type v) (_ : SmallCategory J) (_ : IsFiltered J) (F : J ⥤ C)
    (c : Cocone (F ⋙ ι)), c.pt = M ∧ Nonempty (IsColimit c))
  [∀ M : D, PreservesColimitsOfSize.{v, v} (tensorLeft M)]
  [∀ M : D, PreservesColimitsOfSize.{v, v} (tensorRight M)]

include hd

/-- The first hexagon identity holds if it holds on the objects of `C`. -/
theorem hexagon (M N P : D) : (α_ M N P).hom ≫ B M (N ⊗ P) ≫ (α_ N P M).hom =
    B M N ▷ P ≫ (α_ N M P).hom ≫ N ◁ B M P := by
  have hL {M M' N N' P P' : D} (f : M ⟶ M') (g : N ⟶ N') (k : P ⟶ P') :
      ((f ⊗ₘ g) ⊗ₘ k) ≫ (α_ M' N' P').hom ≫ B M' (N' ⊗ P') ≫ (α_ N' P' M').hom =
      ((α_ M N P).hom ≫ B M (N ⊗ P) ≫ (α_ N P M).hom) ≫ (g ⊗ₘ (k ⊗ₘ f)) := by
    rw [associator_naturality_assoc, reassoc_of% hB, associator_naturality]
    simp only [Category.assoc]
  have hR {M M' N N' P P' : D} (f : M ⟶ M') (g : N ⟶ N') (k : P ⟶ P') :
      ((f ⊗ₘ g) ⊗ₘ k) ≫ B M' N' ▷ P' ≫ (α_ N' M' P').hom ≫ N' ◁ B M' P' =
      (B M N ▷ P ≫ (α_ N M P).hom ≫ N ◁ B M P) ≫ (g ⊗ₘ (k ⊗ₘ f)) := by
    have h1 : ((f ⊗ₘ g) ⊗ₘ k) ≫ B M' N' ▷ P' = B M N ▷ P ≫ ((g ⊗ₘ f) ⊗ₘ k) := by
      rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hB,
        Category.comp_id, Category.id_comp]
    have h2 : (g ⊗ₘ (f ⊗ₘ k)) ≫ N' ◁ B M' P' = N ◁ B M P ≫ (g ⊗ₘ (k ⊗ₘ f)) := by
      rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hB,
        Category.comp_id, Category.id_comp]
    rw [reassoc_of% h1, associator_naturality_assoc, h2]
    simp only [Category.assoc]
  have key {M M' N N' P P' : D} (f : M ⟶ M') (g : N ⟶ N') (k : P ⟶ P')
      (H : (α_ M N P).hom ≫ B M (N ⊗ P) ≫ (α_ N P M).hom =
        B M N ▷ P ≫ (α_ N M P).hom ≫ N ◁ B M P) :=
    (hL f g k).trans ((congrArg (· ≫ (g ⊗ₘ (k ⊗ₘ f))) H).trans (hR f g k).symm)
  refine map_hom_ext hd (tensorRight N ⋙ tensorRight P) fun X p => ?_
  refine Eq.trans ?_ ((key p (𝟙 N) (𝟙 P) ?_).trans ?_)
  · simp
  · refine map_hom_ext hd (tensorLeft (ι.obj X) ⋙ tensorRight P) fun Y q => ?_
    refine Eq.trans ?_ ((key (𝟙 _) q (𝟙 P) ?_).trans ?_)
    · simp
    · refine map_hom_ext hd (tensorLeft (ι.obj X ⊗ ι.obj Y)) fun Z r => ?_
      refine Eq.trans ?_ ((key (𝟙 _) (𝟙 _) r (hexagon_obj hB hc hBc X Y Z)).trans ?_)
      · simp
      · simp
    · simp
  · simp

omit hB hc hBc

variable [ι.Full] (hp : ∀ X : C, IsFinitelyPresentable.{v} (ι.obj X))

include hp

/-- **Extension of the braiding**: if the tensor product of `D` is cocontinuous in each variable,
then a braiding of `C` extends to `D`. -/
theorem exists_braiding [BraidedCategory C] : ∃ _ : BraidedCategory D, ∀ X Y : C,
    μ ι X Y ≫ ι.map (β_ X Y).hom = (β_ (ι.obj X) (ι.obj Y)).hom ≫ μ ι Y X := by
  let φ (X Y : C) : ι.obj X ⊗ ι.obj Y ≅ ι.obj Y ⊗ ι.obj X :=
    μIso ι X Y ≪≫ ι.mapIso (β_ X Y) ≪≫ (μIso ι Y X).symm
  have hφ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
      (ι.map f ⊗ₘ ι.map g) ≫ (φ X' Y').hom = (φ X Y).hom ≫ (ι.map g ⊗ₘ ι.map f) := by
    change _ ≫ μ ι X' Y' ≫ ι.map (β_ X' Y').hom ≫ δ ι Y' X' =
      (μ ι X Y ≫ ι.map (β_ X Y).hom ≫ δ ι Y X) ≫ _
    rw [μ_natural_assoc, ← ι.map_comp_assoc, BraidedCategory.braiding_naturality,
      ι.map_comp_assoc, Category.assoc, Category.assoc, δ_natural]
  obtain ⟨Φ, hΦ⟩ := exists_natIso₂ hd hp (F := curriedTensor D) (G := (curriedTensor D).flip)
    (fun M => inferInstanceAs (PreservesColimitsOfSize.{v, v} (tensorLeft M)))
    (fun N => inferInstanceAs (PreservesColimitsOfSize.{v, v} (tensorRight N)))
    (fun M => inferInstanceAs (PreservesColimitsOfSize.{v, v} (tensorRight M)))
    (fun N => inferInstanceAs (PreservesColimitsOfSize.{v, v} (tensorLeft N))) φ
    (fun f Y => by simpa using hφ f (𝟙 Y)) (fun X _ _ g => by simpa using hφ (𝟙 X) g)
  let B (M N : D) : M ⊗ N ≅ N ⊗ M := (Φ.app M).app N
  have hl {M M' : D} (f : M ⟶ M') (N : D) : f ▷ N ≫ (B M' N).hom = (B M N).hom ≫ N ◁ f :=
    congrArg (NatTrans.app · N) (Φ.hom.naturality f)
  have hr (M : D) {N N' : D} (g : N ⟶ N') : M ◁ g ≫ (B M N').hom = (B M N).hom ≫ g ▷ M :=
    (Φ.hom.app M).naturality g
  have hB {M M' N N' : D} (f : M ⟶ M') (g : N ⟶ N') :
      (f ⊗ₘ g) ≫ (B M' N').hom = (B M N).hom ≫ (g ⊗ₘ f) := by
    rw [tensorHom_def, Category.assoc, hr, reassoc_of% hl, tensorHom_def']
  have hC (X Y : C) : μ ι X Y ≫ ι.map (β_ X Y).hom = (B (ι.obj X) (ι.obj Y)).hom ≫ μ ι Y X := by
    have : (B (ι.obj X) (ι.obj Y)).hom = μ ι X Y ≫ ι.map (β_ X Y).hom ≫ δ ι Y X := hΦ X Y
    simp [this]
  refine ⟨{
    braiding := B
    braiding_naturality_left := hl
    braiding_naturality_right := fun M _ _ g => hr M g
    hexagon_forward := hexagon hB BraidedCategory.hexagon_forward hC hd
    hexagon_reverse := fun M N P => ?_ }, hC⟩
  have h := hexagon (B := fun M N => (B N M).inv) (c := fun X Y => (β_ Y X).inv)
    (fun f g => by rw [Iso.comp_inv_eq, Category.assoc, hB, Iso.inv_hom_id_assoc])
    (reverseBraiding C).hexagon_forward
    (fun X Y => by
      rw [Iso.eq_inv_comp, ← reassoc_of% hC, ← ι.map_comp, Iso.hom_inv_id, ι.map_id,
        Category.comp_id]) hd P M N
  have h' : α_ P M N ≪≫ (B (M ⊗ N) P).symm ≪≫ α_ M N P =
      whiskerRightIso (B M P).symm N ≪≫ α_ M P N ≪≫ whiskerLeftIso M (B N P).symm := Iso.ext h
  simpa using congrArg Iso.inv h'

variable {D' : Type u₃} [Category.{v} D'] [MonoidalCategory D'] {ι' : C ⥤ D'} [ι'.Monoidal]
  {E : D ⥤ D'} [PreservesColimitsOfSize.{v, v} E]
  [∀ M : D', PreservesColimitsOfSize.{v, v} (tensorLeft M)]
  [∀ M : D', PreservesColimitsOfSize.{v, v} (tensorRight M)] (e : ι ⋙ E ≅ ι')

/-- **Extension of braided functors**: a cocontinuous functor whose restriction to `C` is braided is
braided. -/
theorem exists_braided [BraidedCategory C] [BraidedCategory D] [BraidedCategory D']
    (hβ : ∀ X Y : C, μ ι X Y ≫ ι.map (β_ X Y).hom = (β_ (ι.obj X) (ι.obj Y)).hom ≫ μ ι Y X)
    (hβ' : ∀ X Y : C, μ ι' X Y ≫ ι'.map (β_ X Y).hom = (β_ (ι'.obj X) (ι'.obj Y)).hom ≫ μ ι' Y X) :
    ∃ _ : E.Braided, NatTrans.IsMonoidal e.hom := by
  obtain ⟨m, hm⟩ := exists_monoidal hd hp e
  refine ⟨{ m with braided := fun M N => ?_ }, hm⟩
  have key {M M' N N' : D} (f : M ⟶ M') (g : N ⟶ N')
      (H : μ E M N ≫ E.map (β_ M N).hom = (β_ (E.obj M) (E.obj N)).hom ≫ μ E N M) :
      (E.map f ⊗ₘ E.map g) ≫ μ E M' N' ≫ E.map (β_ M' N').hom =
        (E.map f ⊗ₘ E.map g) ≫ (β_ (E.obj M') (E.obj N')).hom ≫ μ E N' M' := by
    rw [BraidedCategory.braiding_naturality_assoc, μ_natural_assoc, μ_natural, ← reassoc_of% H]
    simp only [← E.map_comp, BraidedCategory.braiding_naturality]
  have hC (X Y : C) : μ E (ι.obj X) (ι.obj Y) ≫ E.map (β_ (ι.obj X) (ι.obj Y)).hom =
      (β_ (E.obj (ι.obj X)) (E.obj (ι.obj Y))).hom ≫ μ E (ι.obj Y) (ι.obj X) := by
    obtain ⟨a, ha, hn⟩ : ∃ a : ∀ X : C, E.obj (ι.obj X) ≅ ι'.obj X,
        (∀ X Y : C, μ E (ι.obj X) (ι.obj Y) ≫ E.map (μ ι X Y) ≫ (a (X ⊗ Y)).hom =
          ((a X).hom ⊗ₘ (a Y).hom) ≫ μ ι' X Y) ∧ ∀ {X Y : C} (f : X ⟶ Y),
        E.map (ι.map f) ≫ (a Y).hom = (a X).hom ≫ ι'.map f :=
      ⟨fun X => e.app X, fun X Y => (Category.assoc ..).symm.trans (hm.tensor X Y),
        fun f => e.hom.naturality f⟩
    rw [← cancel_mono (E.map (μ ι Y X) ≫ (a (Y ⊗ X)).hom)]
    simp only [Category.assoc]
    rw [ha, ← BraidedCategory.braiding_naturality_assoc, ← hβ', ← reassoc_of% ha, ← hn,
      ← E.map_comp_assoc, ← E.map_comp_assoc, hβ]
  refine map_hom_ext hd (E ⋙ tensorRight (E.obj N)) fun X p => ?_
  refine Eq.trans ?_ ((key p (𝟙 N) ?_).trans ?_)
  · simp
  · refine map_hom_ext hd (E ⋙ tensorLeft (E.obj (ι.obj X))) fun Y q => ?_
    refine Eq.trans ?_ ((key (𝟙 _) q (hC X Y)).trans ?_)
    · simp
    · simp
  · simp

end IndExtension
