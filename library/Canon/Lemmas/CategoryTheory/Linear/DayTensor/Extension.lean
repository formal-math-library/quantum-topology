/-
The Day convolution extension of the structure of a linear braided category exists.
-/
import Canon.CategoryTheory.Linear.DayConvolutionExtension
import Canon.Lemmas.CategoryTheory.Linear.DayConvolutionLine
import Canon.Lemmas.CategoryTheory.Linear.DayTensor.Monoidal
import Canon.Lemmas.CategoryTheory.Linear.LinearPresheafPresentable
import Canon.TensorCat.Ribbon

/-!
# Existence of the Day convolution extension

For a small linear braided category `A` with an automorphism `θ` of its identity functor, Day
convolution and the action of `θ` are the Day convolution extension of the structure of `A`: the
Yoneda embedding is braided monoidal, and the tensor product preserves small colimits in each
variable. If `θ` is a twist, so is its extension.

## Main results

* `CategoryTheory.Linear.exists_isDayConvolutionExtension_isTwist`
-/

noncomputable section

universe w

namespace CategoryTheory

open Opposite MonoidalCategory Limits
open scoped ExternalProduct TensorProduct

namespace Linear.DayTensor

variable (k : Type w) [CommRing k] {A : Type w} [SmallCategory A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

section Yoneda

variable {k}

/-- A morphism, as an element of the presheaf that its target represents. -/
def yElt {a X : A} (f : a ⟶ X) : ((yonedaModule k A).obj X).obj.obj (op a) := f

/-- An element of a representable presheaf, as a morphism. -/
def yHom {a X : A} (s : ((yonedaModule k A).obj X).obj.obj (op a)) : a ⟶ X := s

omit [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] in
theorem restr_yElt {X a a' : A} (g : a' ⟶ a) (f : a ⟶ X) :
    restr ((yonedaModule k A).obj X) g (yElt f) = yElt (g ≫ f) :=
  rfl

omit [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] in
theorem comp'_yonedaMap_yElt {X X' a : A} (u : X ⟶ X') (f : a ⟶ X) :
    comp' ((yonedaModule k A).map u) a (yElt f) = yElt (f ≫ u) :=
  rfl

theorem leftUnitHom_yElt (F : LeftModule k A) {X Y : A} (f : X ⟶ 𝟙_ A) (a : F.obj.obj (op Y)) :
    comp' (leftUnitHom F) (X ⊗ Y) (tmul (yElt f) a) = restr F (f ▷ Y ≫ (λ_ Y).hom) a :=
  leftUnitHom_tmul f a

theorem rightUnitHom_yElt (F : LeftModule k A) {X Y : A} (a : F.obj.obj (op X)) (f : Y ⟶ 𝟙_ A) :
    comp' (rightUnitHom F) (X ⊗ Y) (tmul a (yElt f)) = restr F (X ◁ f ≫ (ρ_ X).hom) a :=
  rightUnitHom_tmul a f

/-- The tensor product of morphisms, on the elements of representable presheaves. -/
def yonedaTmul (X Y a b : A) :
    ((yonedaModule k A).obj X).obj.obj (op a) →ₗ[k] ((yonedaModule k A).obj Y).obj.obj (op b) →ₗ[k]
      ((yonedaModule k A).obj (X ⊗ Y)).obj.obj (op (a ⊗ b)) :=
  tensorHomLinear a b X Y

theorem yonedaTmul_apply {X Y a b : A} (f : a ⟶ X) (g : b ⟶ Y) :
    yonedaTmul (k := k) X Y a b (yElt f) (yElt g) = yElt (f ⊗ₘ g) :=
  rfl

/-- The tensor product of morphisms, from the convolution of two representable presheaves. -/
def yonedaMu (X Y : A) :
    conv ((yonedaModule k A).obj X) ((yonedaModule k A).obj Y) ⟶
      (yonedaModule k A).obj (X ⊗ Y) :=
  desc (yonedaTmul X Y) fun ⦃a a' b b'⦄ g h f f' => by
    change yonedaTmul X Y a b (restr _ g (yElt (yHom f))) (restr _ h (yElt (yHom f'))) =
      restr _ (g ⊗ₘ h) (yonedaTmul X Y a' b' (yElt (yHom f)) (yElt (yHom f')))
    rw [restr_yElt, restr_yElt, yonedaTmul_apply, yonedaTmul_apply, restr_yElt,
      tensorHom_comp_tensorHom]

theorem yonedaMu_tmul {X Y a b : A} (f : a ⟶ X) (g : b ⟶ Y) :
    comp' (yonedaMu (k := k) X Y) (a ⊗ b) (tmul (yElt f) (yElt g)) = yElt (f ⊗ₘ g) := by
  rw [yonedaMu, desc_tmul, yonedaTmul_apply]

/-- The convolution of two representable presheaves is represented by the tensor product. -/
def yonedaMuIso (X Y : A) :
    conv ((yonedaModule k A).obj X) ((yonedaModule k A).obj Y) ≅
      (yonedaModule k A).obj (X ⊗ Y) where
  hom := yonedaMu X Y
  inv := yonedaModuleDesc _ (tmul (yElt (𝟙 X)) (yElt (𝟙 Y)))
  hom_inv_id := hom_ext fun a b f g => by
    change comp' (yonedaMu X Y ≫ _) _ (tmul (yElt (yHom f)) (yElt (yHom g))) =
      comp' _ _ (tmul (yElt (yHom f)) (yElt (yHom g)))
    rw [comp'_comp, comp'_id, yonedaMu_tmul]
    change restr (conv _ _) (yHom f ⊗ₘ yHom g) (tmul (yElt (𝟙 X)) (yElt (𝟙 Y))) = _
    rw [← tmul_restr, restr_yElt, restr_yElt, Category.comp_id, Category.comp_id]
  inv_hom_id := yonedaModule_hom_ext ((congrArg (comp' (yonedaMu X Y) (X ⊗ Y))
    (yonedaModuleDesc_app_id _ _)).trans ((yonedaMu_tmul (𝟙 X) (𝟙 Y)).trans
      (id_tensorHom_id X Y)))

variable (k A) in
/-- The Yoneda embedding is monoidal for Day convolution. -/
def yonedaCore : @Functor.CoreMonoidal A _ _ (LeftModule k A) _ (monoidal k A) (yonedaModule k A) :=
  letI := monoidal k A
  { εIso := Iso.refl _
    μIso := yonedaMuIso
    μIso_hom_natural_left := fun {X Y} u Z => hom_ext fun a b f g => by
      change comp' (map ((yonedaModule k A).map u) (𝟙 _) ≫ yonedaMu Y Z) (a ⊗ b)
          (tmul (yElt (yHom f)) (yElt (yHom g))) =
        comp' (yonedaMu X Z ≫ (yonedaModule k A).map (u ▷ Z)) (a ⊗ b)
          (tmul (yElt (yHom f)) (yElt (yHom g)))
      rw [comp'_comp, map_tmul, comp'_id, comp'_yonedaMap_yElt, yonedaMu_tmul, comp'_comp,
        yonedaMu_tmul, comp'_yonedaMap_yElt, ← tensorHom_id, tensorHom_comp_tensorHom,
        Category.comp_id]
    μIso_hom_natural_right := fun {X Y} Z u => hom_ext fun a b f g => by
      change comp' (map (𝟙 _) ((yonedaModule k A).map u) ≫ yonedaMu Z Y) (a ⊗ b)
          (tmul (yElt (yHom f)) (yElt (yHom g))) =
        comp' (yonedaMu Z X ≫ (yonedaModule k A).map (Z ◁ u)) (a ⊗ b)
          (tmul (yElt (yHom f)) (yElt (yHom g)))
      rw [comp'_comp, map_tmul, comp'_id, comp'_yonedaMap_yElt, yonedaMu_tmul, comp'_comp,
        yonedaMu_tmul, comp'_yonedaMap_yElt, ← id_tensorHom, tensorHom_comp_tensorHom,
        Category.comp_id]
    associativity := fun X Y Z => hom_ext₃ fun a b c f g h => by
      change comp' (map (yonedaMu X Y) (𝟙 _) ≫ yonedaMu (X ⊗ Y) Z ≫
            (yonedaModule k A).map (α_ X Y Z).hom) _
          (tmul (tmul (yElt (yHom f)) (yElt (yHom g))) (yElt (yHom h))) =
        comp' (assocHom _ _ _ ≫ map (𝟙 _) (yonedaMu Y Z) ≫ yonedaMu X (Y ⊗ Z)) _
          (tmul (tmul (yElt (yHom f)) (yElt (yHom g))) (yElt (yHom h)))
      rw [comp'_comp, comp'_comp, map_tmul, comp'_id, yonedaMu_tmul, yonedaMu_tmul,
        comp'_yonedaMap_yElt, comp'_comp, assocHom_tmul, comp'_restr, comp'_comp, map_tmul,
        comp'_id, yonedaMu_tmul, yonedaMu_tmul, restr_yElt, associator_naturality]
    left_unitality := fun X => hom_ext fun a b f g => by
      change comp' (leftUnitHom ((yonedaModule k A).obj X)) _
          (tmul (yElt (yHom f)) (yElt (yHom g))) =
        comp' (map (𝟙 _) (𝟙 _) ≫ yonedaMu (𝟙_ A) X ≫ (yonedaModule k A).map (λ_ X).hom) _
          (tmul (yElt (yHom f)) (yElt (yHom g)))
      rw [comp'_comp, comp'_comp, map_tmul, comp'_id, comp'_id, leftUnitHom_yElt, restr_yElt,
        yonedaMu_tmul, comp'_yonedaMap_yElt, tensorHom_def, Category.assoc, Category.assoc,
        leftUnitor_naturality]
    right_unitality := fun X => hom_ext fun a b f g => by
      change comp' (rightUnitHom ((yonedaModule k A).obj X)) _
          (tmul (yElt (yHom f)) (yElt (yHom g))) =
        comp' (map (𝟙 _) (𝟙 _) ≫ yonedaMu X (𝟙_ A) ≫ (yonedaModule k A).map (ρ_ X).hom) _
          (tmul (yElt (yHom f)) (yElt (yHom g)))
      rw [comp'_comp, comp'_comp, map_tmul, comp'_id, comp'_id, rightUnitHom_yElt, restr_yElt,
        yonedaMu_tmul, comp'_yonedaMap_yElt, tensorHom_def', Category.assoc, Category.assoc,
        rightUnitor_naturality] }

variable (k A) in
/-- The Yoneda embedding is braided monoidal for Day convolution. -/
@[instance_reducible]
def yonedaBraided [BraidedCategory A] :
    @Functor.Braided A _ _ _ (LeftModule k A) _ (monoidal k A) (braided k A) (yonedaModule k A) :=
  letI := monoidal k A
  letI := braided k A
  { (yonedaCore k A).toMonoidal with
    braided := fun X Y => hom_ext fun a b f g => by
      change comp' (yonedaMu X Y ≫ (yonedaModule k A).map (β_ X Y).hom) _
          (tmul (yElt (yHom f)) (yElt (yHom g))) =
        comp' (braidHom _ _ ≫ yonedaMu Y X) _ (tmul (yElt (yHom f)) (yElt (yHom g)))
      rw [comp'_comp, comp'_comp, braidHom_tmul, comp'_restr, yonedaMu_tmul,
        comp'_yonedaMap_yElt, yonedaMu_tmul, restr_yElt, BraidedCategory.braiding_naturality] }

end Yoneda

section Colimits

variable {k} {F P P' T : LeftModule k A}

/-- The linear presheaf of the values at the objects `X ⊗ Y`. -/
abbrev shift (X : A) (T : LeftModule k A) : LeftModule k A := (pullback k (tensorLeft X)).obj T

/-- The values of a morphism into a shifted presheaf. -/
def shiftApp {X : A} (φ : P ⟶ shift X T) (Y : A) :
    P.obj.obj (op Y) →ₗ[k] T.obj.obj (op (X ⊗ Y)) :=
  comp' φ Y

theorem shiftApp_restr {X : A} (φ : P ⟶ shift X T) {Y Y' : A} (h : Y ⟶ Y')
    (b : P.obj.obj (op Y')) :
    shiftApp φ Y (restr P h b) = restr T (X ◁ h) (shiftApp φ Y' b) :=
  comp'_restr φ h b

theorem shift_hom_ext {X : A} {φ ψ : P ⟶ shift X T}
    (h : ∀ (Y : A) (b : P.obj.obj (op Y)), shiftApp φ Y b = shiftApp ψ Y b) : φ = ψ :=
  hom_ext_comp' h

theorem shiftApp_comp {X : A} (u : P' ⟶ P) (φ : P ⟶ shift X T) (Y : A)
    (b : P'.obj.obj (op Y)) : shiftApp (u ≫ φ) Y b = shiftApp φ Y (comp' u Y b) :=
  rfl

/-- The change of the shift along a morphism. -/
def shiftMap {X X' : A} (g : X ⟶ X') (T : LeftModule k A) : shift X' T ⟶ shift X T :=
  homMk' (F := shift X' T) (G := shift X T) (fun Y => restr T (g ▷ Y)) fun {Y Y'} h x => by
    have key (x : T.obj.obj (op (X' ⊗ Y'))) : restr T (g ▷ Y) (restr T (X' ◁ h) x) =
        restr T (X ◁ h) (restr T (g ▷ Y') x) := by
      rw [restr_restr, restr_restr, whisker_exchange]
    exact key x

theorem shiftApp_comp_shiftMap {X X' : A} (g : X ⟶ X') (φ : P ⟶ shift X' T) (Y : A)
    (b : P.obj.obj (op Y)) :
    shiftApp (φ ≫ shiftMap g T) Y b = restr T (g ▷ Y) (shiftApp φ Y b) :=
  rfl

/-- A morphism out of a convolution, with the left entry fixed. -/
def partialMap (m : conv F P ⟶ T) {X : A} (a : F.obj.obj (op X)) : P ⟶ shift X T :=
  homMk' (G := shift X T) (fun Y => comp' m (X ⊗ Y) ∘ₗ tmul a) fun {Y Y'} h b => by
    have key : comp' m (X ⊗ Y) (tmul a (restr P h b)) =
        restr T (X ◁ h) (comp' m (X ⊗ Y') (tmul a b)) := by
      rw [tmul_restr_right, comp'_restr]
    exact key

theorem shiftApp_partialMap (m : conv F P ⟶ T) {X : A} (a : F.obj.obj (op X)) (Y : A)
    (b : P.obj.obj (op Y)) : shiftApp (partialMap m a) Y b = comp' m (X ⊗ Y) (tmul a b) :=
  rfl

theorem comp_partialMap (u : P' ⟶ P) (m : conv F P ⟶ T) {X : A} (a : F.obj.obj (op X)) :
    u ≫ partialMap m a = partialMap (map (𝟙 F) u ≫ m) a :=
  shift_hom_ext fun Y b => by
    rw [shiftApp_comp, shiftApp_partialMap, shiftApp_partialMap, comp'_comp, map_tmul, comp'_id]

theorem partialMap_add (m : conv F P ⟶ T) {X : A} (a a' : F.obj.obj (op X)) :
    partialMap m (a + a') = partialMap m a + partialMap m a' :=
  shift_hom_ext fun Y b => by
    change comp' m (X ⊗ Y) (tmul (a + a') b) =
      shiftApp (partialMap m a) Y b + shiftApp (partialMap m a') Y b
    rw [shiftApp_partialMap, shiftApp_partialMap, map_add, LinearMap.add_apply, map_add]

theorem partialMap_smul (m : conv F P ⟶ T) {X : A} (r : k) (a : F.obj.obj (op X)) :
    partialMap m (r • a) = r • partialMap m a :=
  shift_hom_ext fun Y b => by
    change comp' m (X ⊗ Y) (tmul (r • a) b) = r • shiftApp (partialMap m a) Y b
    rw [shiftApp_partialMap, map_smul, LinearMap.smul_apply, map_smul]

theorem partialMap_restr (m : conv F P ⟶ T) {X X' : A} (g : X ⟶ X') (a : F.obj.obj (op X')) :
    partialMap m (restr F g a) = partialMap m a ≫ shiftMap g T :=
  shift_hom_ext fun Y b => by
    rw [shiftApp_partialMap, shiftApp_comp_shiftMap, shiftApp_partialMap, tmul_restr_left,
      comp'_restr]

theorem preservesColimits_conv (F : LeftModule k A) :
    letI := monoidal k A
    PreservesColimitsOfSize.{w, w} (tensorLeft F) := by
  let := monoidal k A
  refine ⟨fun {J} _ => ⟨fun {D} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩
  let leg (s : Cocone (D ⋙ tensorLeft F)) (j : J) : conv F (D.obj j) ⟶ s.pt := s.ι.app j
  have leg_w (s : Cocone (D ⋙ tensorLeft F)) {j j' : J} (u : j ⟶ j') :
      map (𝟙 F) (D.map u) ≫ leg s j' = leg s j := s.w u
  let aux (s : Cocone (D ⋙ tensorLeft F)) {X : A} (a : F.obj.obj (op X)) : Cocone D :=
    { pt := shift X s.pt
      ι :=
        { app := fun j => partialMap (leg s j) a
          naturality := fun j j' u => by
            refine Eq.trans ?_ (Category.comp_id (partialMap (leg s j) a)).symm
            rw [comp_partialMap, leg_w] } }
  let lift (s : Cocone (D ⋙ tensorLeft F)) {X : A} (a : F.obj.obj (op X)) :
      c.pt ⟶ shift X s.pt := hc.desc (aux s a)
  have fac (s : Cocone (D ⋙ tensorLeft F)) {X : A} (a : F.obj.obj (op X)) (j : J) :
      c.ι.app j ≫ lift s a = partialMap (leg s j) a := hc.fac (aux s a) j
  have lift_add (s : Cocone (D ⋙ tensorLeft F)) {X : A} (a a' : F.obj.obj (op X)) :
      lift s (a + a') = lift s a + lift s a' :=
    hc.hom_ext fun j => by rw [Preadditive.comp_add, fac, fac, fac, partialMap_add]
  have lift_smul (s : Cocone (D ⋙ tensorLeft F)) {X : A} (r : k) (a : F.obj.obj (op X)) :
      lift s (r • a) = r • lift s a :=
    hc.hom_ext fun j => by rw [Linear.comp_smul, fac, fac, partialMap_smul]
  have lift_restr (s : Cocone (D ⋙ tensorLeft F)) {X X' : A} (g : X ⟶ X')
      (a : F.obj.obj (op X')) : lift s (restr F g a) = lift s a ≫ shiftMap g s.pt :=
    hc.hom_ext fun j => by rw [fac, ← Category.assoc, fac, partialMap_restr]
  let lin (s : Cocone (D ⋙ tensorLeft F)) (X Y : A) :
      F.obj.obj (op X) →ₗ[k] c.pt.obj.obj (op Y) →ₗ[k] s.pt.obj.obj (op (X ⊗ Y)) :=
    { toFun := fun a => shiftApp (lift s a) Y
      map_add' := fun a a' => congrArg (fun φ => shiftApp φ Y) (lift_add s a a')
      map_smul' := fun r a => congrArg (fun φ => shiftApp φ Y) (lift_smul s r a) }
  refine
    { desc := fun s => desc (lin s) fun ⦃X X' Y Y'⦄ g h a x => ?_
      fac := fun s j => hom_ext fun X Y a b => ?_
      uniq := fun s m hm => hom_ext fun X Y a x => ?_ }
  · change shiftApp (lift s (restr F g a)) Y (restr c.pt h x) =
      restr s.pt (g ⊗ₘ h) (shiftApp (lift s a) Y' x)
    rw [lift_restr, shiftApp_comp_shiftMap, shiftApp_restr, restr_restr, ← tensorHom_def]
  · change comp' (map (𝟙 F) (c.ι.app j) ≫ desc (lin s) _) _ (tmul a b) =
      comp' (leg s j) (X ⊗ Y) (tmul a b)
    rw [comp'_comp, map_tmul, comp'_id]
    refine (desc_tmul _ _ _ _).trans ?_
    change shiftApp (c.ι.app j ≫ lift s a) Y b = _
    rw [fac, shiftApp_partialMap]
  · refine Eq.trans ?_ (desc_tmul _ _ a x).symm
    let m' : conv F c.pt ⟶ s.pt := m
    have hm' (j : J) : map (𝟙 F) (c.ι.app j) ≫ m' = leg s j := hm j
    have e : partialMap m' a = lift s a :=
      hc.hom_ext fun j => by rw [comp_partialMap, fac, hm']
    change comp' m' (X ⊗ Y) (tmul a x) = shiftApp (lift s a) Y x
    rw [← e, shiftApp_partialMap]

end Colimits

section Universal

variable {k}

/-- The universal map of the convolution, as a morphism of functors on pairs. -/
def eta (F G : LeftModule k A) : F.obj ⊠ G.obj ⟶ tensor Aᵒᵖ ⋙ (conv F G).obj where
  app x := ModuleCat.ofHom (TensorProduct.lift (tmul (Y := x.1.unop) (Z := x.2.unop)))
  naturality x y f := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun a b => ?_
    exact tmul_restr f.1.unop f.2.unop a b

/-- The bilinear maps of a morphism out of an external tensor product. -/
def bilinear {F G H : LeftModule k A} (α : F.obj ⊠ G.obj ⟶ tensor Aᵒᵖ ⋙ H.obj) (Y Z : A) :
    F.obj.obj (op Y) →ₗ[k] G.obj.obj (op Z) →ₗ[k] H.obj.obj (op (Y ⊗ Z)) :=
  LinearMap.mk₂ k (fun a b => (α.app (op Y, op Z)).hom (a ⊗ₜ[k] b))
    (fun a a' b => (congrArg (α.app (op Y, op Z)).hom (TensorProduct.add_tmul a a' b)).trans
      (map_add _ _ _))
    (fun r a b => (congrArg (α.app (op Y, op Z)).hom (TensorProduct.smul_tmul' r a b).symm).trans
      (map_smul _ _ _))
    (fun a b b' => (congrArg (α.app (op Y, op Z)).hom (TensorProduct.tmul_add a b b')).trans
      (map_add _ _ _))
    (fun r a b => (congrArg (α.app (op Y, op Z)).hom (TensorProduct.tmul_smul r a b)).trans
      (map_smul _ _ _))

omit [MonoidalPreadditive A] [MonoidalLinear k A] in
theorem bilinear_natural {F G H : LeftModule k A} (α : F.obj ⊠ G.obj ⟶ tensor Aᵒᵖ ⋙ H.obj)
    ⦃Y Y' Z Z' : A⦄ (g : Y ⟶ Y') (h : Z ⟶ Z') (a : F.obj.obj (op Y'))
    (b : G.obj.obj (op Z')) :
    bilinear α Y Z (restr F g a) (restr G h b) = restr H (g ⊗ₘ h) (bilinear α Y' Z' a b) :=
  congrArg (fun φ => φ.hom (a ⊗ₜ[k] b))
    (α.naturality (X := (op Y', op Z')) (Y := (op Y, op Z)) (g.op, h.op))

/-- The convolution with its universal map is a Day convolution. -/
def dayConvolution (F G : LeftModule k A) : DayConvolution k F G where
  obj := conv F G
  unit := eta F G
  existsUnique_desc H α := by
    refine ⟨desc (bilinear α) (bilinear_natural α), ?_, fun β hβ => ?_⟩
    · refine NatTrans.ext (funext fun x => ModuleCat.MonoidalCategory.tensor_ext fun a b => ?_)
      exact desc_tmul (bilinear α) (bilinear_natural α) (Y := x.1.unop) (Z := x.2.unop) a b
    · refine hom_ext fun Y Z a b => ?_
      rw [desc_tmul]
      exact congrArg (fun γ => (γ.app (op Y, op Z)).hom (a ⊗ₜ[k] b)) hβ

end Universal

end Linear.DayTensor

namespace Linear

open DayTensor

variable (k : Type w) [CommRing k] {A : Type w} [SmallCategory A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [BraidedCategory A]

/-- Day convolution is the Day convolution extension. -/
theorem DayTensor.isDayConvolutionExtension :
    letI := monoidal k A
    letI := braided k A
    IsDayConvolutionExtension k A := by
  let := monoidal k A
  let := braided k A
  have hleft := fun F : LeftModule k A => preservesColimits_conv F
  refine ⟨⟨⟨yonedaBraided k A⟩, hleft, fun F => ?_, eta,
    ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (unitElt k A)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have := hleft F
    exact preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight F)
  · exact fun F G => ⟨dayConvolution F G, Iso.refl _, rfl⟩
  · intro F F' G G' f g X Y
    exact ModuleCat.MonoidalCategory.tensor_ext fun a b => map_tmul f g a b
  · intro F G H X Y Z
    refine ModuleCat.MonoidalCategory.tensor_ext₃' fun a b c => ?_
    exact assocHom_tmul a b c
  · intro F G X Y
    exact ModuleCat.MonoidalCategory.tensor_ext fun a b => braidHom_tmul F G a b
  · intro H v
    refine ⟨yonedaModuleDesc H (v.hom 1), ?_, fun β hβ => yonedaModule_hom_ext ?_⟩
    · refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      change restr H ((1 : k) • 𝟙 (𝟙_ A)) (v.hom 1) = v.hom 1
      rw [one_smul, restr_id]
    · rw [← hβ, yonedaModuleDesc_app_id]
      change (β.hom.app (op (𝟙_ A))).hom _ = (β.hom.app (op (𝟙_ A))).hom ((1 : k) • 𝟙 (𝟙_ A))
      rw [one_smul]
  · intro F X
    refine ModuleCat.MonoidalCategory.tensor_ext fun r a => ?_
    have key : comp' (leftUnitHom F) (𝟙_ A ⊗ X) (tmul (r • unitElt k A) a) =
        restr F (λ_ X).hom (r • a) := by
      rw [map_smul, LinearMap.smul_apply, map_smul, map_smul]
      refine congrArg (r • ·) ((leftUnitHom_yElt F (𝟙 (𝟙_ A)) a).trans ?_)
      rw [id_whiskerRight, Category.id_comp]
    exact key
  · intro F X
    refine ModuleCat.MonoidalCategory.tensor_ext fun a r => ?_
    have key : comp' (rightUnitHom F) (X ⊗ 𝟙_ A) (tmul a (r • unitElt k A)) =
        restr F (ρ_ X).hom (r • a) := by
      rw [map_smul, map_smul, map_smul]
      refine congrArg (r • ·) ((rightUnitHom_yElt F a (𝟙 (𝟙_ A))).trans ?_)
      rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
    exact key

/-- The extension of a twist is a twist. -/
theorem DayTensor.isTwist_presheafTwist {θ : 𝟭 A ≅ 𝟭 A} (hθ : TensorCat.IsTwist θ) :
    letI := monoidal k A
    letI := braided k A
    TensorCat.IsTwist (presheafTwist k θ) := by
  let := monoidal k A
  let := braided k A
  intro F G
  refine hom_ext fun X Y a b => ?_
  change restr (conv F G) (θ.hom.app (X ⊗ Y)) (tmul a b) = comp' (braidHom F G ≫ braidHom G F ≫
    map ((presheafTwist k θ).hom.app F) ((presheafTwist k θ).hom.app G)) _ (tmul a b)
  rw [comp'_comp, comp'_comp, braidHom_tmul, comp'_restr, braidHom_tmul, restr_restr,
    comp'_restr, map_tmul]
  change _ = restr (conv F G) ((β_ X Y).hom ≫ (β_ Y X).hom)
    (tmul (restr F (θ.hom.app X) a) (restr G (θ.hom.app Y) b))
  rw [tmul_restr, restr_restr, hθ, Category.assoc]

/-- **The Day convolution extension of a linear braided category with a twist exists**, and the
twist acts on it by an automorphism that satisfies the balancing axiom. -/
theorem exists_isDayConvolutionExtension_isTwist {θ : 𝟭 A ≅ 𝟭 A} (hθ : TensorCat.IsTwist θ) :
    ∃ (_ : MonoidalCategory (LeftModule k A)) (_ : BraidedCategory (LeftModule k A))
      (ϑ : 𝟭 (LeftModule k A) ≅ 𝟭 (LeftModule k A)),
      IsDayConvolutionExtension k A ∧
        (∀ (F : LeftModule k A) (X : A),
          (ϑ.hom.app F).hom.app (Opposite.op X) = F.obj.map (θ.hom.app X).op) ∧
        TensorCat.IsTwist ϑ :=
  ⟨monoidal k A, braided k A, presheafTwist k θ, DayTensor.isDayConvolutionExtension k,
    presheafTwist_hom_app_hom_app k θ,
    DayTensor.isTwist_presheafTwist k hθ⟩

end Linear

end CategoryTheory
