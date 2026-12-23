import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.CellFunctor
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.UnitEquivalence

/-!
# The strings of bimodule functors fix their ends

Restricted to either point of the edge, the string of a bimodule functor is the degenerate string
of the object there and the icon of a transformation the identity; restricted to its two vertices,
the icon of a transformation is the identity as well.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2; Lack,
*Icons*.
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite

namespace Canon

variable {k : Type w} [Field k] {m : ℕ} {P Q R : Type} [Preorder P] [Preorder Q] [Preorder R]

namespace LevelCondition

variable {C : LevelCondition k}

/-- Restrictions of strings of morphisms are strings of morphisms. -/
theorem restrictStrings_homString {m' : ℕ} {L L' : C.Obj m P} (F : LevelHom L.1 L'.1)
    (φ : ColourMap m' m) (f : Q →o P) :
    (restrictStrings φ f OrderHom.id).obj ((homString L L').obj F) =
      (homString (L.pullback φ f) (L'.pullback φ f)).obj (F.pullback φ f) := by
  refine Sigma.ext (funext fun β ↦ ?_) ((heq_of_eq (LevelString.ofHom_pullback
    (W := fun β : Fin 2 ↦ ((![L, L'] : Fin 2 → C.Obj m P) β).1) F φ f)).trans
      (LevelString.heq_ofHom (funext fun β ↦ ?_) HEq.rfl))
  · fin_cases β <;> rfl
  · fin_cases β <;> rfl

/-- The string of an identity is constant. -/
theorem homString_id (L : C.Obj m P) :
    (homString L L).obj (LevelHom.id L.1) = constString (R := Fin 2) L := by
  refine Sigma.ext (funext fun β ↦ ?_)
    (LevelString.heq_of_components (fun β ↦ ?_) (fun β γ h ↦ ?_) (fun β ↦ ?_) fun β γ δ h h' ↦ ?_)
  · fin_cases β <;> rfl
  · fin_cases β <;> rfl
  · fin_cases β <;> fin_cases γ <;> (try exact absurd h (by decide)) <;> rfl
  · fin_cases β <;> rfl
  · fin_cases β <;> fin_cases γ <;> (try exact absurd h (by decide)) <;>
      fin_cases δ <;> (try exact absurd h' (by decide)) <;> rfl

/-- Strings of equal morphisms between equal diagrams are equal. -/
theorem homString_congr {L₀ L₁ L₀' L₁' : C.Obj m P} (h₀ : L₀ = L₀') (h₁ : L₁ = L₁')
    {F : LevelHom L₀.1 L₁.1} {F' : LevelHom L₀'.1 L₁'.1} (h : HEq F F') :
    (homString L₀ L₁).obj F = (homString L₀' L₁').obj F' := by
  subst h₀ h₁
  rw [eq_of_heq h]

/-- An icon whose components are identities is the identity. -/
theorem heq_stringIncl_map {V : R → C.Obj m P} {x y : C.StringsWith V} (η : x ⟶ y)
    (e : (⟨V, x⟩ : C.StringCat m P R) = ⟨V, y⟩)
    (w : ∀ {β γ : R} (h : β ≤ γ) (S : Fin m → Bool) (i j : P) (hij : i ≤ j)
      (X : ((V β).1.collage S).Cell i j hij),
      HEq (LevelHom.Icon.cellApp (η.app h) S hij X) (𝟙 ((((x.map h).hom S).app i j hij).obj X))) :
    HEq ((C.stringIncl V).map η) (𝟙 (⟨V, x⟩ : C.StringCat m P R)) := by
  obtain rfl : x = y := eq_of_heq (Sigma.mk.inj e).2
  refine heq_of_eq ((congrArg (C.stringIncl V).map ?_).trans ((C.stringIncl V).map_id x))
  exact LevelString.hom_ext fun h ↦ LevelHom.hom_ext_cell fun S i j hij X ↦
    eq_of_heq (w h S i j hij X)

end LevelCondition

/-- Extensions of equal morphisms between equal collages are equal. -/
theorem LevelHom.heq_ofCollageHom {B₀ B₁ B₀' B₁' : Collage k P} (h₀ : B₀ = B₀') (h₁ : B₁ = B₁')
    {F : CollageHom B₀ B₁} {F' : CollageHom B₀' B₁'} (h : HEq F F') :
    HEq (LevelHom.ofCollageHom F) (LevelHom.ofCollageHom F') := by
  subst h₀ h₁
  rw [eq_of_heq h]

open LevelCondition

namespace FiniteBimoduleCat

variable {S T : FiniteTensorCat.{w, w, w + 1} k}
  (M N : FiniteBimoduleCat.{w, w, w + 1} k S.carrier T.carrier)

variable {M N}

/-- The source of the diagram of a bimodule category. -/
theorem moritaLevel_pullback_source :
    M.moritaLevel.pullback (ColourMap.id 1) (SimplexCategory.δ 1).toOrderHom =
      moritaCondition.ofCollage S.collage S.isMoritaDiagram_collage :=
  Subtype.ext ((LevelData.pullback_id_ofCollage M.collage _).trans
    (congrArg LevelData.ofCollage M.collage_source))

/-- The target of the diagram of a bimodule category. -/
theorem moritaLevel_pullback_target :
    M.moritaLevel.pullback (ColourMap.id 1) (SimplexCategory.δ 0).toOrderHom =
      moritaCondition.ofCollage T.collage T.isMoritaDiagram_collage :=
  Subtype.ext ((LevelData.pullback_id_ofCollage M.collage _).trans
    (congrArg LevelData.ofCollage M.collage_target))

/-- The morphism of a bimodule functor is the identity over the source. -/
theorem heq_pullback_source (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier) :
    HEq ((LevelHom.ofCollageHom ((M.collageMap N).obj F)).pullback (ColourMap.id 1)
        (SimplexCategory.δ 1).toOrderHom)
      (LevelHom.id (LevelData.ofCollage S.collage)) :=
  (LevelHom.pullback_ofCollageHom _ _).trans
    ((LevelHom.heq_ofCollageHom M.collage_source N.collage_source (M.collageMap_source N F)).trans
      (heq_of_eq (LevelHom.ofCollageHom_id _)))

/-- The morphism of a bimodule functor is the identity over the target. -/
theorem heq_pullback_target (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier) :
    HEq ((LevelHom.ofCollageHom ((M.collageMap N).obj F)).pullback (ColourMap.id 1)
        (SimplexCategory.δ 0).toOrderHom)
      (LevelHom.id (LevelData.ofCollage T.collage)) :=
  (LevelHom.pullback_ofCollageHom _ _).trans
    ((LevelHom.heq_ofCollageHom M.collage_target N.collage_target (M.collageMap_target N F)).trans
      (heq_of_eq (LevelHom.ofCollageHom_id _)))

variable (M N)

/-- The string of a bimodule functor over the source of the edge is degenerate. -/
theorem moritaFunctor_left (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier) :
    ((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 1).obj ((M.moritaFunctor N).obj F) =
      ((moritaStrings k).restrB 1 0 (SimplexCategory.σ 0)).obj S.moritaObj :=
  (restrictStrings_homString (C := moritaCondition k) (L := M.moritaLevel)
    (L' := N.moritaLevel) (LevelHom.ofCollageHom ((M.collageMap N).obj F)) (ColourMap.id 1)
    (SimplexCategory.δ 1).toOrderHom).trans ((homString_congr moritaLevel_pullback_source
      moritaLevel_pullback_source (heq_pullback_source F)).trans (homString_id _))

/-- The string of a bimodule functor over the target of the edge is degenerate. -/
theorem moritaFunctor_right (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier) :
    ((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 1).obj ((M.moritaFunctor N).obj F) =
      ((moritaStrings k).restrB 1 0 (SimplexCategory.σ 0)).obj T.moritaObj :=
  (restrictStrings_homString (C := moritaCondition k) (L := M.moritaLevel)
    (L' := N.moritaLevel) (LevelHom.ofCollageHom ((M.collageMap N).obj F)) (ColourMap.id 1)
    (SimplexCategory.δ 0).toOrderHom).trans ((homString_congr moritaLevel_pullback_target
      moritaLevel_pullback_target (heq_pullback_target F)).trans (homString_id _))

/-- The icon of a transformation has identity components over the two points of the edge. -/
theorem cellApp_collageMap {F G : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier}
    (η : F ⟶ G) (U : Fin 1 → Bool) (i : Fin ((⦋1⦌ : SimplexCategory).len + 1)) (h : i ≤ i)
    (X : ((LevelData.ofCollage M.collage).collage U).Cell i i h) :
    HEq (LevelHom.Icon.cellApp (LevelHom.ofCollageHomFunctor.map ((M.collageMap N).map η)) U h X)
      (𝟙 ((((LevelHom.ofCollageHom ((M.collageMap N).obj F)).hom U).app i i h).obj X)) := by
  revert X
  change ∀ X, HEq (((UnitVect.colourIcon ((M.collageMap N).map η) (U 0)).app i i h).app X)
    (𝟙 (((UnitVect.colourHom ((M.collageMap N).obj F) (U 0)).app i i h).obj X))
  cases U 0
  · exact fun X ↦ HEq.rfl
  · intro X
    fin_cases i <;> exact HEq.rfl

/-- The icon of a transformation fixes all ends. -/
theorem moritaFunctor_fixesEnds
    {F G : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier} (η : F ⟶ G) :
    TensorMoritaDiagram.FixesEnds (P := moritaStrings k) ((M.moritaFunctor N).map η) := by
  intro i
  fin_cases i <;> refine ⟨?_, ?_⟩
  · refine heq_stringIncl_map (C := moritaCondition k) _
      ((M.moritaFunctor_right N F).trans (M.moritaFunctor_right N G).symm) ?_
    intro β γ h U a b hab X
    fin_cases β <;> fin_cases γ <;> (try exact absurd h (by decide))
    · exact HEq.rfl
    · fin_cases a; fin_cases b
      exact M.cellApp_collageMap N η U _ _ X
    · exact HEq.rfl
  · refine heq_stringIncl_map (C := moritaCondition k) _
      ((M.moritaFunctor_target N F).trans (M.moritaFunctor_target N G).symm) ?_
    intro β γ h U a b hab X
    fin_cases β; fin_cases γ
    exact HEq.rfl
  · refine heq_stringIncl_map (C := moritaCondition k) _
      ((M.moritaFunctor_left N F).trans (M.moritaFunctor_left N G).symm) ?_
    intro β γ h U a b hab X
    fin_cases β <;> fin_cases γ <;> (try exact absurd h (by decide))
    · exact HEq.rfl
    · fin_cases a; fin_cases b
      exact M.cellApp_collageMap N η U _ _ X
    · exact HEq.rfl
  · refine heq_stringIncl_map (C := moritaCondition k) _
      ((M.moritaFunctor_source N F).trans (M.moritaFunctor_source N G).symm) ?_
    intro β γ h U a b hab X
    fin_cases β; fin_cases γ
    exact HEq.rfl

end FiniteBimoduleCat

end Canon

end
