/-
The composite of symmetric monoidal homomorphism data.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymBicat
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricComposite.Cells
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricComposite.Chi

/-!
# Composition of symmetric monoidal homomorphisms

For symmetric monoidal homomorphism data `H : M → M′` and `K : M′ → M″` this file builds the
composite data `KH : M → M″` of Schommer-Pries's thesis, Definition 2.12, with every law of the
data proved.

* `SymBicatComp.compositeData`: the tensor transformation `χ_{KH}` of `SymmetricComposite.Chi` and
  the other cells of the composite, which are defined in `SymmetricComposite.Cells`, as
  homomorphism data, the data under `SymmetricMonoidalHomomorphism.comp`.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace SymBicatComp

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {M'' : Type u₃} [Bicategory.{w₃, v₃} M'']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {S'' : TensorAssociator M''}
  {π : Pentagonator S} {π' : Pentagonator S'} {π'' : Pentagonator S''}
  {hπ : π.Associahedron} {hπ' : π'.Associahedron} {hπ'' : π''.Associahedron}
  {U : TensorUnit S} {U' : TensorUnit S'} {U'' : TensorUnit S''}
  {ν : TwoUnitors U} {ν' : TwoUnitors U'} {ν'' : TwoUnitors U''}

section Monoidal

variable (H : MonoidalHomomorphismData U U') (K : MonoidalHomomorphismData U' U'')

/-- The composite homomorphism `KH`. -/
abbrev compPF : M ⥤ᵖ M'' := H.toPseudofunctor.comp K.toPseudofunctor

/-- The tensor comparison cells of `χ_K` are natural between the two pastings of a tensored
square with them: the move of `χ_K` past `K(-) ⊗ K(-)`. -/
theorem aux2_chiMove {a a' c c' b b' d d' : M'} {p₁ : a ⟶ a'} {x₁' : a' ⟶ c'} {x₁ : a ⟶ c}
    {q₁ : c ⟶ c'} {p₂ : b ⟶ b'} {x₂' : b' ⟶ d'} {x₂ : b ⟶ d} {q₂ : d ⟶ d'}
    (n₁ : p₁ ≫ x₁' ≅ x₁ ≫ q₁) (n₂ : p₂ ≫ x₂' ≅ x₂ ≫ q₂) :
    aux2_IsoNat (pasteNat (S''.tensorNat (K.mapSquare n₁) (K.mapSquare n₂))
        (tensorComparisonNat K.χ.hom q₁ q₂))
      (pasteNat (tensorComparisonNat K.χ.hom p₁ p₂) (K.mapSquare (S'.tensorNat n₁ n₂)))
      (tensorComparisonNat K.χ.hom x₁ x₂).hom (tensorComparisonNat K.χ.hom x₁' x₂').hom := by
  have h := aux2_strongNat K.χ.hom (p := p₁ ×ₘ p₂) (x' := x₁' ×ₘ x₂') (x := x₁ ×ₘ x₂)
    (q := q₁ ×ₘ q₂) (Iso.prod n₁ n₂)
  rw [comp_mapSquare, comp_mapSquare] at h
  exact h

/-- The modification law of `ω_{KH}`. -/
theorem law_ω_naturality {A B C A' B' C' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    S''.tensorHom (S''.tensorHom ((compPF H K).map f) ((compPF H K).map g))
        ((compPF H K).map h) ◁ (H.compAssoc K A' B' C').hom ≫
      (pasteNat (S''.assocNat ((compPF H K).map f) ((compPF H K).map g) ((compPF H K).map h))
        (pasteNat (S''.tensorNat (idNat ((compPF H K).map f))
            (H.compTensorNat K g h))
          (H.compTensorNat K f (S.tensorHom g h)))).hom =
    (pasteNat (S''.tensorNat (H.compTensorNat K f g)
          (idNat ((compPF H K).map h)))
        (pasteNat (H.compTensorNat K (S.tensorHom f g) h)
          ((compPF H K).mapSquare (S.assocNat f g h)))).hom ≫
      (H.compAssoc K A B C).hom ▷ (compPF H K).map (S.tensorHom f (S.tensorHom g h)) := by
  have key : aux2_IsoNat
      (pasteNat (S''.tensorNat (H.compTensorNat K f g) (idNat ((compPF H K).map h)))
        (pasteNat (H.compTensorNat K (S.tensorHom f g) h)
          ((compPF H K).mapSquare (S.assocNat f g h))))
      (pasteNat (S''.assocNat ((compPF H K).map f) ((compPF H K).map g) ((compPF H K).map h))
        (pasteNat (S''.tensorNat (idNat ((compPF H K).map f)) (H.compTensorNat K g h))
          (H.compTensorNat K f (S.tensorHom g h))))
      (H.compAssoc K A B C).hom (H.compAssoc K A' B' C').hom := by
    unfold MonoidalHomomorphismData.compAssoc
    refine aux2_comp (aux2_whiskerRight _ (aux2_comp (aux2_tensorHom S'' (aux2_id _)
      (aux2_unitor _)) (aux2_tensorator S'' _ _ _ _))) ?_
    refine aux2_comp (aux2_assoc _ _ _) ?_
    refine aux2_comp (aux2_whiskerLeft _ (aux2_comp (aux2_whiskerLeft _ (aux2_assoc _ _ _))
      (aux2_inv (aux2_assoc _ _ _)))) ?_
    refine aux2_comp (aux2_whiskerLeft _ (aux2_whiskerRight _ (aux2_comp
      (aux2_whiskerRight _ (aux2_tensorHom S'' (aux2_id _) (aux2_mapId K.toPseudofunctor _)))
      (aux2_chiMove K _ _)))) ?_
    refine aux2_comp (aux2_whiskerLeft _ (aux2_assoc _ _ _)) ?_
    refine aux2_comp (aux2_inv (aux2_assoc _ _ _)) ?_
    have mc3 := fun {a b c d a' b' c' d' : M'} {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'}
        {z : d ⟶ d'} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d} {x₁' : a' ⟶ b'} {x₂' : b' ⟶ c'}
        {x₃' : c' ⟶ d'} (n₁ : u ≫ x₁' ≅ x₁ ≫ v) (n₂ : v ≫ x₂' ≅ x₂ ≫ w)
        (n₃ : w ≫ x₃' ≅ x₃ ≫ z) =>
      (aux2_comp (aux2_mapComp K.toPseudofunctor n₁ (pasteNat n₂ n₃))
        (aux2_whiskerLeft _ (aux2_mapComp K.toPseudofunctor n₂ n₃)) :
        aux2_IsoNat _ _ (K.mapComp₃ x₁ x₂ x₃).hom (K.mapComp₃ x₁' x₂' x₃').hom)
    refine aux2_comp (aux2_whiskerLeft _ (aux2_comp
      (aux2_congr (by rw [comp_mapSquare]; rfl) rfl (aux2_inv (mc3 _ _ _)))
      (aux2_comp (aux2_map₂ K.toPseudofunctor (H.ω_naturality f g h : aux2_IsoNat _ _ _ _))
        (mc3 _ _ _)))) ?_
    refine aux2_comp (aux2_assoc _ _ _) ?_
    refine aux2_comp (aux2_whiskerLeft _ (aux2_inv (aux2_assoc _ _ _))) ?_
    refine aux2_comp (aux2_inv (aux2_assoc _ _ _)) ?_
    refine aux2_comp (aux2_whiskerRight _
      (K.ω_naturality (H.map f) (H.map g) (H.map h) : aux2_IsoNat _ _ _ _)) ?_
    refine aux2_comp (aux2_assoc _ _ _) ?_
    refine aux2_comp (aux2_whiskerLeft _ (aux2_assoc _ _ _)) ?_
    refine aux2_comp (aux2_whiskerLeft _ (aux2_whiskerLeft _ (aux2_comp
      (aux2_inv (aux2_assoc _ _ _)) (aux2_whiskerRight _
        (aux2_inv (e := tensorComparisonNat K.χ.hom _ _)
          (e' := tensorComparisonNat K.χ.hom _ _) (aux2_chiMove K _ _)))))) ?_
    refine aux2_comp (aux2_whiskerLeft _ (aux2_comp (aux2_whiskerLeft _ (aux2_assoc _ _ _))
      (aux2_inv (aux2_assoc _ _ _)))) ?_
    exact aux2_whiskerLeft _ (aux2_whiskerRight _ (aux2_comp (aux2_whiskerLeft _
      (aux2_tensorHom S'' (aux2_inv (e := (K.mapId _).symm) (e' := (K.mapId _).symm)
        (aux2_mapId K.toPseudofunctor _)) (aux2_id _)))
      (aux2_comp (aux2_inv (e := S''.tensor.mapComp _ _) (e' := S''.tensor.mapComp _ _)
        (aux2_tensorator S'' _ _ _ _))
        (aux2_tensorHom S'' (aux2_inv (e := (λ_ _).symm) (e' := (λ_ _).symm) (aux2_unitor _))
          (aux2_id _)))))
  exact key

/-- The part of `γ_{KH}` after `γ_K`: `K(γ_H)`, then `χ_K` moved past `K(ι_H ⊗ 1)` and the two
tensors merged. -/
def aux3_leftRest (A : M) :
    S''.tensorHom K.ι.hom (𝟙 (K.obj (H.obj A))) ≫ K.χ.hom.app (U'.unit, H.obj A) ≫
        K.map (U'.lApp (H.obj A)) ≅
      S''.tensorHom (K.ι.hom ≫ K.map H.ι.hom) (𝟙 _) ≫ H.compTensorApp K U.unit A ≫
        K.map (H.map (U.lApp A)) :=
  whiskerLeftIso _ (whiskerLeftIso _ (K.map₂Iso (H.γ A) ≪≫ K.mapComp₃ _ _ _)) ≪≫
  whiskerLeftIso _ (α_ _ _ _).symm ≪≫ whiskerLeftIso _ (whiskerRightIso
    (tensorComparisonNat K.χ.hom H.ι.hom (𝟙 (H.obj A))).symm _) ≪≫
  whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
  whiskerRightIso (whiskerLeftIso _ (S''.tensorHomIso (Iso.refl _) (K.mapId _)) ≪≫
    tensorator S''.tensor _ _ _ _ ≪≫ S''.tensorHomIso (Iso.refl _) (λ_ _)) _ ≪≫
  whiskerLeftIso _ (α_ _ _ _).symm

/-- `γ_{KH}` is `γ_K` followed by `aux3_leftRest`. -/
theorem aux3_compLeftUnit_hom (A : M) :
    (H.compLeftUnit K A).hom = (K.γ (H.obj A)).hom ≫ (aux3_leftRest H K A).hom :=
  rfl

/-- Two naturality squares for 2-cells `t'`, `B'` between horizontal 1-cells stack to one for
their composite. -/
theorem aux3_stack {a b c d : M''} {u : a ⟶ b} {y : c ⟶ d} {x₀ x₁ x₂ : b ⟶ d}
    {z₀ z₁ z₂ : a ⟶ c} {t' : x₀ ⟶ x₁} {B' : x₁ ⟶ x₂} {t : z₀ ⟶ z₁} {B : z₁ ⟶ z₂}
    {P : u ≫ x₀ ⟶ z₀ ≫ y} {Q : u ≫ x₁ ⟶ z₁ ≫ y} {R : u ≫ x₂ ⟶ z₂ ≫ y}
    (h₁ : u ◁ t' ≫ Q = P ≫ t ▷ y) (h₂ : u ◁ B' ≫ R = Q ≫ B ▷ y) :
    u ◁ (t' ≫ B') ≫ R = P ≫ (t ≫ B) ▷ y := by
  rw [whiskerLeft_comp, Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc,
    comp_whiskerRight]

/-- Inserting an isomorphism and its inverse before a whiskered 2-cell. -/
theorem aux3_cancel {a b c : M''} {w v : a ⟶ c} {x z r : a ⟶ b} {y : b ⟶ c}
    (X : w ⟶ v) (Mc : v ⟶ x ≫ y) (e : x ≅ z) (δ : x ⟶ r) :
    X ≫ Mc ≫ δ ▷ y = (X ≫ Mc ≫ e.hom ▷ y) ≫ (e.inv ≫ δ) ▷ y := by
  simp

/-- Pasting is natural in a 2-cell on the right-hand horizontal edge. -/
theorem aux3_pasteNat_natural_right {a b c a' b' c' : M''} {u : a ⟶ a'} {v : b ⟶ b'}
    {w : c ⟶ c'} {x₁ : a ⟶ b} {x₁' : a' ⟶ b'} {x₂ z₂ : b ⟶ c} {x₂' z₂' : b' ⟶ c'}
    (n₁ : u ≫ x₁' ≅ x₁ ≫ v) {n₂ : v ≫ x₂' ≅ x₂ ≫ w} {n₂' : v ≫ z₂' ≅ z₂ ≫ w}
    (s : x₂' ⟶ z₂') (t : x₂ ⟶ z₂) (h : v ◁ s ≫ n₂'.hom = n₂.hom ≫ t ▷ w) :
    u ◁ x₁' ◁ s ≫ (pasteNat n₁ n₂').hom = (pasteNat n₁ n₂).hom ≫ (x₁ ◁ t) ▷ w := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, h]
  simp

/-- `mapSquare` is natural in a 2-cell on the right-hand horizontal edge. -/
theorem aux3_mapSquare_natural_right (F : M' ⥤ᵖ M'') {a b c d : M'} {p : a ⟶ b}
    {x' y' : b ⟶ d} {x y : a ⟶ c} {q : c ⟶ d} {n : p ≫ x' ≅ x ≫ q} {n' : p ≫ y' ≅ y ≫ q}
    (s : x' ⟶ y') (t : x ⟶ y) (h : p ◁ s ≫ n'.hom = n.hom ≫ t ▷ q) :
    F.map p ◁ F.map₂ s ≫ (F.mapSquare n').hom = (F.mapSquare n).hom ≫ F.map₂ t ▷ F.map q := by
  simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom]
  simp only [PrelaxFunctor.map₂Iso, Functor.mapIso_hom, PrelaxFunctor.mapFunctor_map,
    Category.assoc]
  have e₁ : F.map p ◁ F.map₂ s ≫ (F.mapComp p y').inv = (F.mapComp p x').inv ≫ F.map₂ (p ◁ s) := by
    simp [Pseudofunctor.map₂_whisker_left]
  have e₂ : F.map₂ (t ▷ q) ≫ (F.mapComp y q).hom = (F.mapComp x q).hom ≫ F.map₂ t ▷ F.map q := by
    simp [Pseudofunctor.map₂_whisker_right]
  rw [reassoc_of% e₁, ← F.map₂_comp_assoc, h, F.map₂_comp_assoc, e₂]

/-- `mapSquare` of a pasting is the pasting of the `mapSquare`s, up to the composition
comparisons. -/
theorem aux3_mapSquare_pasteNat (F : M' ⥤ᵖ M'') {a b c a' b' c' : M'} {u : a ⟶ a'}
    {v : b ⟶ b'} {w : c ⟶ c'} {x₁ : a ⟶ b} {x₁' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'}
    (n₁ : u ≫ x₁' ≅ x₁ ≫ v) (n₂ : v ≫ x₂' ≅ x₂ ≫ w) :
    (F.mapSquare (pasteNat n₁ n₂)).hom = F.map u ◁ (F.mapComp x₁' x₂').hom ≫
      (pasteNat (F.mapSquare n₁) (F.mapSquare n₂)).hom ≫ (F.mapComp x₁ x₂).inv ▷ F.map w := by
  simp only [pasteNat, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom]
  simp only [PrelaxFunctor.map₂Iso, Functor.mapIso_hom, PrelaxFunctor.mapFunctor_map,
    Category.assoc]
  simp [core_map₂_associator_inv, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right]

/-- The target square of `K(γ_H)`: `K` of the naturality square of `H`'s `γ`-target, with the
threefold composites split. -/
def aux3_leftSq {A A' : M} (f : A ⟶ A') :
    K.map (S'.tensorHom (𝟙 U'.unit) (H.map f)) ≫ (K.map (S'.tensorHom H.ι.hom (𝟙 _)) ≫
        K.map (H.χ.hom.app (U.unit, A')) ≫ K.map (H.map (U.lApp A'))) ≅
      (K.map (S'.tensorHom H.ι.hom (𝟙 _)) ≫ K.map (H.χ.hom.app (U.unit, A)) ≫
        K.map (H.map (U.lApp A))) ≫ K.map (H.map f) :=
  whiskerLeftIso _ (K.mapComp₃ _ _ _).symm ≪≫
  K.mapSquare (pasteNat (S'.tensorNat (λ_ H.ι.hom ≪≫ (ρ_ H.ι.hom).symm ≪≫
      whiskerLeftIso H.ι.hom (H.mapId U.unit).symm) (idNat (H.map f)))
    (pasteNat (tensorComparisonNat H.χ.hom (𝟙 U.unit) f) (H.mapSquare (U.lNat f)))) ≪≫
  whiskerRightIso (K.mapComp₃ _ _ _) _

/-- `aux3_leftSq` is the pasting of the `K`-images of the three squares of `H`. -/
theorem aux3_leftSq_hom {A A' : M} (f : A ⟶ A') :
    (aux3_leftSq H K f).hom =
      (pasteNat (K.mapSquare (S'.tensorNat (λ_ H.ι.hom ≪≫ (ρ_ H.ι.hom).symm ≪≫
          whiskerLeftIso H.ι.hom (H.mapId U.unit).symm) (idNat (H.map f))))
        (pasteNat (K.mapSquare (tensorComparisonNat H.χ.hom (𝟙 U.unit) f))
          (K.mapSquare (H.mapSquare (U.lNat f))))).hom := by
  have hin := aux3_mapSquare_pasteNat K.toPseudofunctor
    (tensorComparisonNat H.χ.hom (𝟙 U.unit) f) (H.mapSquare (U.lNat f))
  have hin' : _ ◁ (K.mapComp _ _).inv ≫ (K.mapSquare (pasteNat
      (tensorComparisonNat H.χ.hom (𝟙 U.unit) f) (H.mapSquare (U.lNat f)))).hom =
      (pasteNat (K.mapSquare (tensorComparisonNat H.χ.hom (𝟙 U.unit) f))
        (K.mapSquare (H.mapSquare (U.lNat f)))).hom ≫ (K.mapComp _ _).inv ▷ _ := by
    rw [hin, whiskerLeft_inv_hom_assoc]
  have key := aux3_pasteNat_natural_right (K.mapSquare (S'.tensorNat (λ_ H.ι.hom ≪≫
    (ρ_ H.ι.hom).symm ≪≫ whiskerLeftIso H.ι.hom (H.mapId U.unit).symm) (idNat (H.map f))))
    _ _ hin'
  simp only [aux3_leftSq, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  rw [aux3_mapSquare_pasteNat]
  simp only [Pseudofunctor.mapComp₃, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc]
  rw [reassoc_of% key, ← comp_whiskerRight, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id,
    id_whiskerRight, Category.comp_id]

/-- The part of `aux3_leftRest` after `K(γ_H)`. -/
def aux3_leftRestB (A : M) :
    S''.tensorHom K.ι.hom (𝟙 (K.obj (H.obj A))) ≫ K.χ.hom.app (U'.unit, H.obj A) ≫
        (K.map (S'.tensorHom H.ι.hom (𝟙 _)) ≫ K.map (H.χ.hom.app (U.unit, A)) ≫
          K.map (H.map (U.lApp A))) ≅
      S''.tensorHom (K.ι.hom ≫ K.map H.ι.hom) (𝟙 _) ≫ H.compTensorApp K U.unit A ≫
        K.map (H.map (U.lApp A)) :=
  whiskerLeftIso _ (α_ _ _ _).symm ≪≫ whiskerLeftIso _ (whiskerRightIso
    (tensorComparisonNat K.χ.hom H.ι.hom (𝟙 (H.obj A))).symm _) ≪≫
  whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
  whiskerRightIso (whiskerLeftIso _ (S''.tensorHomIso (Iso.refl _) (K.mapId _)) ≪≫
    tensorator S''.tensor _ _ _ _ ≪≫ S''.tensorHomIso (Iso.refl _) (λ_ _)) _ ≪≫
  whiskerLeftIso _ (α_ _ _ _).symm

/-- `aux3_leftRest` is `K(γ_H)` followed by `aux3_leftRestB`. -/
theorem aux3_leftRest_hom (A : M) :
    (aux3_leftRest H K A).hom = _ ◁ _ ◁ (K.map₂ (H.γ A).hom ≫ (K.mapComp₃ _ _ _).hom) ≫
      (aux3_leftRestB H K A).hom :=
  rfl

/-- Naturality of `K(γ_H)`, pasted with the cells of `K`. -/
theorem aux3_leftRestA_natural {A A' : M} (f : A ⟶ A') :
    S''.tensorHom (𝟙 U''.unit) ((compPF H K).map f) ◁ _ ◁ _ ◁
        (K.map₂ (H.γ A').hom ≫ (K.mapComp₃ _ _ _).hom) ≫
      (pasteNat (S''.tensorNat (λ_ K.ι.hom ≪≫ (ρ_ K.ι.hom).symm ≪≫
            whiskerLeftIso K.ι.hom (K.mapId U'.unit).symm) (idNat (K.map (H.map f))))
          (pasteNat (tensorComparisonNat K.χ.hom (𝟙 U'.unit) (H.map f))
            (aux3_leftSq H K f))).hom =
      (pasteNat (S''.tensorNat (λ_ K.ι.hom ≪≫ (ρ_ K.ι.hom).symm ≪≫
            whiskerLeftIso K.ι.hom (K.mapId U'.unit).symm) (idNat (K.map (H.map f))))
          (pasteNat (tensorComparisonNat K.χ.hom (𝟙 U'.unit) (H.map f))
            (K.mapSquare (U'.lNat (H.map f))))).hom ≫
        (_ ◁ _ ◁ (K.map₂ (H.γ A).hom ≫ (K.mapComp₃ _ _ _).hom)) ▷ K.map (H.map f) := by
  refine aux3_pasteNat_natural_right _ _ _ ?_
  refine aux3_pasteNat_natural_right _ _ _ ?_
  have e := aux3_mapSquare_natural_right K.toPseudofunctor _ _ (H.γ_naturality f)
  simp only [aux3_leftSq, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  erw [whiskerLeft_comp_assoc, whiskerLeft_hom_inv_assoc, reassoc_of% e, comp_whiskerRight]
  simp only [Pseudofunctor.mapComp₃, Iso.trans_hom, whiskerLeftIso_hom]
  erw [comp_whiskerRight, comp_whiskerRight]
  rfl

/-- Two squares of a strong transformation `η`, along `m₁ ≫ m₂` and `n₁ ≫ n₂`, agree across an
invertible 2-cell `θ : m₁ ≫ m₂ ≅ n₁ ≫ n₂`. -/
theorem aux5_chiCore {B C : Type*} [Bicategory B] [Bicategory C] {P Q : B ⥤ᵖ C} (η : P ⟶ Q)
    {a b c d : B} {m₁ : a ⟶ b} {m₂ : b ⟶ d} {n₁ : a ⟶ c} {n₂ : c ⟶ d}
    (θ : m₁ ≫ m₂ ≅ n₁ ≫ n₂) :
    (pasteNat ((P.mapComp m₁ m₂).symm ≪≫ P.map₂Iso θ ≪≫ P.mapComp n₁ n₂)
        (η.naturality n₂)).hom ≫ (η.naturality n₁).hom ▷ Q.map n₂ =
      P.map m₁ ◁ (η.naturality m₂).hom ≫
        (pasteNat (η.naturality m₁) ((Q.mapComp m₁ m₂).symm ≪≫ Q.map₂Iso θ ≪≫
          Q.mapComp n₁ n₂)).hom := by
  have hn : (P.mapComp n₁ n₂).hom ▷ η.app d ≫ (α_ _ _ _).hom ≫
      P.map n₁ ◁ (η.naturality n₂).hom ≫ (α_ _ _ _).inv ≫ (η.naturality n₁).hom ▷ Q.map n₂ =
      (η.naturality (n₁ ≫ n₂)).hom ≫ η.app a ◁ (Q.mapComp n₁ n₂).hom ≫ (α_ _ _ _).inv := by
    simp [Pseudofunctor.StrongTrans.naturality_comp_hom]
  have hm : P.map m₁ ◁ (η.naturality m₂).hom ≫ (α_ _ _ _).inv ≫
      (η.naturality m₁).hom ▷ Q.map m₂ =
      (α_ _ _ _).inv ≫ (P.mapComp m₁ m₂).inv ▷ η.app d ≫ (η.naturality (m₁ ≫ m₂)).hom ≫
        η.app a ◁ (Q.mapComp m₁ m₂).hom ≫ (α_ _ _ _).inv := by
    simp [Pseudofunctor.StrongTrans.naturality_comp_hom]
  have hθ := η.naturality_naturality θ.hom
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [hn, reassoc_of% hm, reassoc_of% hθ]
  simp

/-- The form of `aux5_chiCore` with the inverse squares, as used in the fronts. -/
theorem aux5_chiCore' {B C : Type*} [Bicategory B] [Bicategory C] {P Q : B ⥤ᵖ C} (η : P ⟶ Q)
    {a b c d : B} {m₁ : a ⟶ b} {m₂ : b ⟶ d} {n₁ : a ⟶ c} {n₂ : c ⟶ d}
    (θ : m₁ ≫ m₂ ≅ n₁ ≫ n₂) :
    P.map m₁ ◁ (η.naturality m₂).inv ≫
        (pasteNat ((P.mapComp m₁ m₂).symm ≪≫ P.map₂Iso θ ≪≫ P.mapComp n₁ n₂)
          (η.naturality n₂)).hom =
      (pasteNat (η.naturality m₁) ((Q.mapComp m₁ m₂).symm ≪≫ Q.map₂Iso θ ≪≫
          Q.mapComp n₁ n₂)).hom ≫ (η.naturality n₁).inv ▷ Q.map n₂ := by
  rw [← cancel_mono ((η.naturality n₁).hom ▷ Q.map n₂), Category.assoc, aux5_chiCore,
    Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.comp_id,
    whiskerLeft_inv_hom_assoc]

/-- The merge `(ι_K ⊗ 1) ≫ (K ι_H ⊗ K 1) ≅ (ι_K ≫ K ι_H) ⊗ 1` of tensors in `aux3_leftRestB`. -/
def aux5_leftMerge (A : M) :
    S''.tensorHom K.ι.hom (𝟙 (K.obj (H.obj A))) ≫
        S''.tensorHom (K.map H.ι.hom) (K.map (𝟙 (H.obj A))) ≅
      S''.tensorHom (K.ι.hom ≫ K.map H.ι.hom) (𝟙 _) :=
  whiskerLeftIso _ (S''.tensorHomIso (Iso.refl _) (K.mapId _)) ≪≫
    tensorator S''.tensor _ _ _ _ ≪≫ S''.tensorHomIso (Iso.refl _) (λ_ _)

/-- The front of `aux3_leftRestB`: `χ_K` moved past `K(ι_H ⊗ 1)` and the two tensors merged. -/
def aux5_leftFront (A : M) :
    S''.tensorHom K.ι.hom (𝟙 (K.obj (H.obj A))) ≫ K.χ.hom.app (U'.unit, H.obj A) ≫
        K.map (S'.tensorHom H.ι.hom (𝟙 _)) ≅
      S''.tensorHom (K.ι.hom ≫ K.map H.ι.hom) (𝟙 _) ≫ K.χ.hom.app (H.obj U.unit, H.obj A) :=
  whiskerLeftIso _ (tensorComparisonNat K.χ.hom H.ι.hom (𝟙 (H.obj A))).symm ≪≫
  (α_ _ _ _).symm ≪≫ whiskerRightIso (aux5_leftMerge H K A) _

/-- The associativity bookkeeping of `aux3_leftRestB`, for plain cells. -/
theorem aux5_assoc_coh {a b c d e g c₂ : M''} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d}
    {p : b ⟶ c₂} {q : c₂ ⟶ d} {y₁ : a ⟶ c₂} {k : d ⟶ e} {n : e ⟶ g}
    (φ : x₂ ≫ x₃ ⟶ p ≫ q) (μ : x₁ ≫ p ⟶ y₁) :
    x₁ ◁ (α_ x₂ x₃ (k ≫ n)).inv ≫ x₁ ◁ (φ ▷ (k ≫ n)) ≫ x₁ ◁ (α_ p q (k ≫ n)).hom ≫
        (α_ x₁ p (q ≫ k ≫ n)).inv ≫ μ ▷ (q ≫ k ≫ n) ≫ y₁ ◁ (α_ q k n).inv =
      (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫ (α_ _ _ _).hom ▷ _ ≫
        (x₁ ◁ φ ≫ (α_ x₁ p q).inv ≫ μ ▷ q) ▷ (k ≫ n) ≫ (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).inv := by
  bicategory

/-- `aux3_leftRestB` is `aux5_leftFront` whiskered by the common tail. -/
theorem aux5_leftRestB_hom (A : M) :
    (aux3_leftRestB H K A).hom = (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫ (α_ _ _ _).hom ▷ _ ≫
      (aux5_leftFront H K A).hom ▷
        (K.map (H.χ.hom.app (U.unit, A)) ≫ K.map (H.map (U.lApp A))) ≫
      (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).inv := by
  simp only [aux3_leftRestB, aux5_leftFront, aux5_leftMerge, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom]
  exact aux5_assoc_coh _ _

/-- Pasting a common tail of squares onto a naturality identity of a front 2-cell. -/
theorem aux5_tail {a b c d e g a' b' c' d' e' g' b₂ b₂' : M''} {u : a ⟶ a'} {w : d ⟶ d'}
    {z₁ : e ⟶ e'} {z : g ⟶ g'} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ b₂}
    {y₂ : b₂ ⟶ d} {k : d ⟶ e} {n : e ⟶ g} {x₁' : a' ⟶ b'} {x₂' : b' ⟶ c'} {x₃' : c' ⟶ d'}
    {y₁' : a' ⟶ b₂'} {y₂' : b₂' ⟶ d'} {k' : d' ⟶ e'} {n' : e' ⟶ g'}
    {v₁ : b ⟶ b'} {v₂ : c ⟶ c'} {v₃ : b₂ ⟶ b₂'}
    {M₁ : u ≫ x₁' ≅ x₁ ≫ v₁} {M₂ : v₁ ≫ x₂' ≅ x₂ ≫ v₂} {M₃ : v₂ ≫ x₃' ≅ x₃ ≫ w}
    {N₁ : u ≫ y₁' ≅ y₁ ≫ v₃} {N₂ : v₃ ≫ y₂' ≅ y₂ ≫ w} {N₃ : w ≫ k' ≅ k ≫ z₁}
    {N₄ : z₁ ≫ n' ≅ n ≫ z} (E : x₁ ≫ x₂ ≫ x₃ ⟶ y₁ ≫ y₂) (E' : x₁' ≫ x₂' ≫ x₃' ⟶ y₁' ≫ y₂')
    (h : u ◁ E' ≫ (pasteNat N₁ N₂).hom = (pasteNat M₁ (pasteNat M₂ M₃)).hom ≫ E ▷ w) :
    u ◁ ((α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫ (α_ _ _ _).hom ▷ _ ≫ E' ▷ (k' ≫ n') ≫
        (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).inv) ≫
        (pasteNat N₁ (pasteNat (pasteNat N₂ N₃) N₄)).hom =
      (pasteNat M₁ (pasteNat M₂ (pasteNat M₃ (pasteNat N₃ N₄)))).hom ≫
        ((α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫ (α_ _ _ _).hom ▷ _ ≫ E ▷ (k ≫ n) ≫
          (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).inv) ▷ z := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc] at h ⊢
  refine Eq.trans (b := 𝟙 _ ⊗≫ (u ◁ E' ≫ (α_ _ _ _).inv ≫ N₁.hom ▷ y₂' ≫ (α_ _ _ _).hom ≫
      y₁ ◁ N₂.hom ≫ (α_ _ _ _).inv) ▷ (k' ≫ n') ⊗≫
      (y₁ ≫ y₂) ◁ ((α_ _ _ _).inv ≫ N₃.hom ▷ n' ≫ (α_ _ _ _).hom ≫ k ◁ N₄.hom ≫
        (α_ _ _ _).inv) ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [h]
  refine Eq.trans (b := 𝟙 _ ⊗≫ ((α_ _ _ _).inv ≫ M₁.hom ▷ (x₂' ≫ x₃') ≫ (α_ _ _ _).hom ≫
      x₁ ◁ ((α_ _ _ _).inv ≫ M₂.hom ▷ x₃' ≫ (α_ _ _ _).hom ≫ x₂ ◁ M₃.hom ≫
        (α_ _ _ _).inv) ≫ (α_ _ _ _).inv) ▷ (k' ≫ n') ⊗≫
      (E ▷ (w ≫ k' ≫ n') ≫ (y₁ ≫ y₂) ◁ ((α_ _ _ _).inv ≫ N₃.hom ▷ n' ≫ (α_ _ _ _).hom ≫
        k ◁ N₄.hom ≫ (α_ _ _ _).inv)) ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [← whisker_exchange]
  bicategory

/-- `K` of a tensor of squares is the square of the composite `⊗ ∘ K` at the pair of 2-cells. -/
theorem aux5_mapSquare_tensorNat {a b a' b' c d c' d' : M'} {u : a ⟶ a'} {u' : b ⟶ b'}
    {x : a ⟶ b} {x' : a' ⟶ b'} {v : c ⟶ c'} {v' : d ⟶ d'} {y : c ⟶ d} {y' : c' ⟶ d'}
    (σ : u ≫ x' ≅ x ≫ u') (τ : v ≫ y' ≅ y ≫ v') :
    K.mapSquare (S'.tensorNat σ τ) =
      ((S'.tensor.comp K.toPseudofunctor).mapComp (u ×ₘ v) (x' ×ₘ y')).symm ≪≫
        (S'.tensor.comp K.toPseudofunctor).map₂Iso (Iso.prod σ τ) ≪≫
        (S'.tensor.comp K.toPseudofunctor).mapComp (x ×ₘ y) (u' ×ₘ v') := by
  apply Iso.ext
  change (K.mapComp _ _).inv ≫ K.map₂ (S'.tensorNat σ τ).hom ≫ (K.mapComp _ _).hom =
    ((K.mapComp _ _).inv ≫ K.map₂ (S'.tensor.mapComp (u ×ₘ v) (x' ×ₘ y')).inv) ≫
      K.map₂ (S'.tensor.map₂ (Iso.prod σ τ).hom) ≫
      (K.map₂ (S'.tensor.mapComp (x ×ₘ y) (u' ×ₘ v')).hom ≫ (K.mapComp _ _).hom)
  simp [TensorAssociator.tensorNat, tensorator, TensorAssociator.tensorHomIso]

/-- Peeling a common right-hand square off a naturality identity of a front 2-cell. -/
theorem aux5_peel {a b c a' b' c' e e' : M''} {u : a ⟶ a'} {v₁ : b ⟶ b'} {v₃ : e ⟶ e'}
    {w : c ⟶ c'} {x₁ : a ⟶ b} {x₁' : a' ⟶ b'} {p : b ⟶ e} {p' : b' ⟶ e'} {y₁ : a ⟶ e}
    {y₁' : a' ⟶ e'} {q : e ⟶ c} {q' : e' ⟶ c'}
    (M₁ : u ≫ x₁' ≅ x₁ ≫ v₁) (Sq : v₁ ≫ p' ≅ p ≫ v₃) (N₁ : u ≫ y₁' ≅ y₁ ≫ v₃)
    (X : v₃ ≫ q' ≅ q ≫ w) (μ : x₁ ≫ p ⟶ y₁) (μ' : x₁' ≫ p' ⟶ y₁')
    (h : u ◁ μ' ≫ N₁.hom = (pasteNat M₁ Sq).hom ≫ μ ▷ v₃) :
    u ◁ ((α_ x₁' p' q').inv ≫ μ' ▷ q') ≫ (pasteNat N₁ X).hom =
      (pasteNat M₁ (pasteNat Sq X)).hom ≫ ((α_ x₁ p q).inv ≫ μ ▷ q) ▷ w := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc] at h ⊢
  refine Eq.trans (b := 𝟙 _ ⊗≫ (u ◁ μ' ≫ N₁.hom) ▷ q' ⊗≫ y₁ ◁ X.hom ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [h]
  refine Eq.trans (b := 𝟙 _ ⊗≫ ((α_ _ _ _).inv ≫ M₁.hom ▷ p' ≫ (α_ _ _ _).hom ≫
      x₁ ◁ Sq.hom ≫ (α_ _ _ _).inv) ▷ q' ⊗≫ (μ ▷ (v₃ ≫ q') ≫ y₁ ◁ X.hom) ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [← whisker_exchange]
  bicategory

/-- Solving a conjugation identity for the conjugated 2-cell. -/
theorem aux5_conj {a c : M''} {X X' Y Y' : a ⟶ c} (m : X ≅ X') (n : Y' ≅ Y) {P : X' ⟶ Y}
    {Q : X ⟶ Y'} (h : Q = m.hom ≫ P ≫ n.inv) : P = m.inv ≫ Q ≫ n.hom := by
  subst h
  simp

/-- The 2-cell of `mapSquare`. -/
theorem aux5_mapSquare_hom (F : M' ⥤ᵖ M'') {a b c d : M'} {p : a ⟶ b} {x' : b ⟶ d}
    {x : a ⟶ c} {q : c ⟶ d} (n : p ≫ x' ≅ x ≫ q) :
    (F.mapSquare n).hom = (F.mapComp p x').inv ≫ F.map₂ n.hom ≫ (F.mapComp x q).hom := by
  simp [Pseudofunctor.mapSquare]

/-- Splitting the whiskered unit comparison of a composite, for plain cells. -/
theorem aux5_unitWhisker {a b c : M''} (i : a ⟶ b) (j : b ⟶ c) {m n : c ⟶ c}
    (p : 𝟙 c ⟶ m) (q : m ⟶ n) :
    (λ_ (i ≫ j)).hom ≫ (ρ_ (i ≫ j)).inv ≫ (i ≫ j) ◁ (p ≫ q) =
      (λ_ (i ≫ j)).hom ≫ (ρ_ (i ≫ j)).inv ≫ (α_ i j (𝟙 c)).hom ≫ i ◁ j ◁ p ≫ i ◁ j ◁ q ≫
        (α_ i j n).inv := by
  bicategory

/-- Cancelling conjugating isomorphisms around a naturality identity. -/
theorem aux5_finish {a b c d : M''} {u : a ⟶ b} {w : c ⟶ d} {X₀ X₁ X₂ : b ⟶ d}
    {Y₀ Y₁ Z : a ⟶ c} (m : X₁ ≅ X₀) (n : Y₁ ≅ Y₀) {γ' : X₁ ⟶ X₂} {γ : Y₁ ⟶ Z}
    {S₁ : u ≫ X₂ ⟶ Z ≫ w} {S₂ : u ≫ X₁ ⟶ Y₁ ≫ w} (h : u ◁ γ' ≫ S₁ = S₂ ≫ γ ▷ w) :
    u ◁ (m.inv ≫ γ') ≫ S₁ = (u ◁ m.inv ≫ S₂ ≫ n.hom ▷ w) ≫ (n.inv ≫ γ) ▷ w := by
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, hom_inv_whiskerRight_assoc, h]

/-- The 2-cell `(1, H f) ≫ (ι_H, 1) ≅ (ι_H, 1) ≫ (H 1, H f)` of `M' × M'` behind `γ_{KH}`. -/
def aux5_leftθ {A A' : M} (f : A ⟶ A') :
    ((𝟙 U'.unit ×ₘ H.map f) ≫ (H.ι.hom ×ₘ 𝟙 (H.obj A')) :
        ((U'.unit, H.obj A) : M' × M') ⟶ (H.obj U.unit, H.obj A')) ≅
      (H.ι.hom ×ₘ 𝟙 (H.obj A)) ≫ (H.map (𝟙 U.unit) ×ₘ H.map f) :=
  Iso.prod (λ_ H.ι.hom ≪≫ (ρ_ H.ι.hom).symm ≪≫ whiskerLeftIso H.ι.hom (H.mapId U.unit).symm)
    (idNat (H.map f))

/-- The merge step of the naturality of `aux5_leftFront`: tensor coherence only. -/
theorem aux5_leftMerge_natural {A A' : M} (f : A ⟶ A') :
    S''.tensorHom (𝟙 U''.unit) ((compPF H K).map f) ◁ (aux5_leftMerge H K A').hom ≫
        (S''.tensorNat (λ_ (K.ι.hom ≫ K.map H.ι.hom) ≪≫
            (ρ_ (K.ι.hom ≫ K.map H.ι.hom)).symm ≪≫
            whiskerLeftIso (K.ι.hom ≫ K.map H.ι.hom) ((compPF H K).mapId U.unit).symm)
            (idNat ((compPF H K).map f))).hom =
      (pasteNat (S''.tensorNat (λ_ K.ι.hom ≪≫ (ρ_ K.ι.hom).symm ≪≫
            whiskerLeftIso K.ι.hom (K.mapId U'.unit).symm) (idNat (K.map (H.map f))))
          ((((K.toPseudofunctor.prod K.toPseudofunctor).comp S''.tensor).mapComp
              (𝟙 U'.unit ×ₘ H.map f) (H.ι.hom ×ₘ 𝟙 (H.obj A'))).symm ≪≫
            ((K.toPseudofunctor.prod K.toPseudofunctor).comp S''.tensor).map₂Iso
              (aux5_leftθ H f) ≪≫
            ((K.toPseudofunctor.prod K.toPseudofunctor).comp S''.tensor).mapComp
              (H.ι.hom ×ₘ 𝟙 (H.obj A)) (H.map (𝟙 U.unit) ×ₘ H.map f))).hom ≫
        (aux5_leftMerge H K A).hom ▷
          S''.tensorHom (K.map (H.map (𝟙 U.unit))) (K.map (H.map f)) := by
  have e1 : S''.tensorNat (λ_ (K.ι.hom ≫ K.map H.ι.hom) ≪≫
            (ρ_ (K.ι.hom ≫ K.map H.ι.hom)).symm ≪≫
            whiskerLeftIso (K.ι.hom ≫ K.map H.ι.hom) ((compPF H K).mapId U.unit).symm)
            (idNat ((compPF H K).map f)) =
      S''.tensor.mapSquare (Iso.prod (λ_ (K.ι.hom ≫ K.map H.ι.hom) ≪≫
            (ρ_ (K.ι.hom ≫ K.map H.ι.hom)).symm ≪≫
            whiskerLeftIso (K.ι.hom ≫ K.map H.ι.hom) ((compPF H K).mapId U.unit).symm)
            (idNat ((compPF H K).map f))) := rfl
  have e2 : S''.tensorNat (λ_ K.ι.hom ≪≫ (ρ_ K.ι.hom).symm ≪≫
            whiskerLeftIso K.ι.hom (K.mapId U'.unit).symm) (idNat (K.map (H.map f))) =
      S''.tensor.mapSquare (Iso.prod (λ_ K.ι.hom ≪≫ (ρ_ K.ι.hom).symm ≪≫
            whiskerLeftIso K.ι.hom (K.mapId U'.unit).symm) (idNat (K.map (H.map f)))) := rfl
  have e3 : (((K.toPseudofunctor.prod K.toPseudofunctor).comp S''.tensor).mapComp
              (𝟙 U'.unit ×ₘ H.map f) (H.ι.hom ×ₘ 𝟙 (H.obj A'))).symm ≪≫
            ((K.toPseudofunctor.prod K.toPseudofunctor).comp S''.tensor).map₂Iso
              (aux5_leftθ H f) ≪≫
            ((K.toPseudofunctor.prod K.toPseudofunctor).comp S''.tensor).mapComp
              (H.ι.hom ×ₘ 𝟙 (H.obj A)) (H.map (𝟙 U.unit) ×ₘ H.map f) =
      S''.tensor.mapSquare (Iso.prod (K.mapSquare (λ_ H.ι.hom ≪≫ (ρ_ H.ι.hom).symm ≪≫
        whiskerLeftIso H.ι.hom (H.mapId U.unit).symm)) (K.mapSquare (idNat (H.map f)))) := by
    apply Iso.ext
    change ((S''.tensor.mapComp _ _).inv ≫ S''.tensor.map₂ _) ≫ S''.tensor.map₂ _ ≫
      S''.tensor.map₂ _ ≫ (S''.tensor.mapComp _ _).hom =
      (S''.tensor.mapComp _ _).inv ≫ S''.tensor.map₂ _ ≫ (S''.tensor.mapComp _ _).hom
    rw [Category.assoc, ← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
    congr 2
    apply congrArg
    refine Prod.ext ?_ ?_
    · exact Category.assoc _ _ _
    · exact Category.assoc _ _ _
  have hm : ∀ B : M, (aux5_leftMerge H K B).hom =
      (S''.tensor.mapComp (K.ι.hom ×ₘ 𝟙 (K.obj (H.obj B)))
        (K.map H.ι.hom ×ₘ K.map (𝟙 (H.obj B)))).inv ≫
      S''.tensor.map₂ ((K.ι.hom ×ₘ 𝟙 (K.obj (H.obj B))) ◁
          (𝟙 (K.map H.ι.hom) ×ₘ (K.mapId (H.obj B)).hom) ≫
        (𝟙 (K.ι.hom ≫ K.map H.ι.hom) ×ₘ (λ_ (𝟙 (K.obj (H.obj B)))).hom)) := by
    intro B
    rw [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left]
    simp [aux5_leftMerge, tensorator, TensorAssociator.tensorHomIso]
  have hp := aux3_mapSquare_pasteNat S''.tensor
    (Iso.prod (λ_ K.ι.hom ≪≫ (ρ_ K.ι.hom).symm ≪≫
      whiskerLeftIso K.ι.hom (K.mapId U'.unit).symm) (idNat (K.map (H.map f))) :
      ((𝟙 U''.unit ×ₘ K.map (H.map f)) ≫ (K.ι.hom ×ₘ 𝟙 (K.obj (H.obj A'))) :
        ((U''.unit, K.obj (H.obj A)) : M'' × M'') ⟶ (K.obj U'.unit, K.obj (H.obj A'))) ≅
      (K.ι.hom ×ₘ 𝟙 (K.obj (H.obj A))) ≫ (K.map (𝟙 U'.unit) ×ₘ K.map (H.map f)))
    (Iso.prod (K.mapSquare (λ_ H.ι.hom ≪≫ (ρ_ H.ι.hom).symm ≪≫
      whiskerLeftIso H.ι.hom (H.mapId U.unit).symm)) (K.mapSquare (idNat (H.map f))) :
      ((K.map (𝟙 U'.unit) ×ₘ K.map (H.map f)) ≫ (K.map H.ι.hom ×ₘ K.map (𝟙 (H.obj A'))) :
        ((K.obj U'.unit, K.obj (H.obj A)) : M'' × M'') ⟶
          (K.obj (H.obj U.unit), K.obj (H.obj A'))) ≅
      (K.map H.ι.hom ×ₘ K.map (𝟙 (H.obj A))) ≫ (K.map (H.map (𝟙 U.unit)) ×ₘ K.map (H.map f)))
  have hp' := aux5_conj (whiskerLeftIso _ (S''.tensor.mapComp _ _))
    (whiskerRightIso (S''.tensor.mapComp _ _) _) hp
  rw [e1, e2]
  erw [e3]
  simp only [whiskerLeftIso_inv, whiskerRightIso_hom] at hp'
  refine Eq.trans ?_ (congrArg (· ≫ (aux5_leftMerge H K A).hom ▷ _) hp'.symm)
  rw [hm, hm]
  refine aux5_finish _ _ (aux3_mapSquare_natural_right S''.tensor _ _ ?_)
  refine Prod.ext ?_ ?_
  · change 𝟙 U''.unit ◁ (K.ι.hom ◁ 𝟙 (K.map H.ι.hom) ≫ 𝟙 (K.ι.hom ≫ K.map H.ι.hom)) ≫
        (λ_ (K.ι.hom ≫ K.map H.ι.hom) ≪≫ (ρ_ (K.ι.hom ≫ K.map H.ι.hom)).symm ≪≫
          whiskerLeftIso (K.ι.hom ≫ K.map H.ι.hom) ((compPF H K).mapId U.unit).symm).hom =
      (pasteNat (λ_ K.ι.hom ≪≫ (ρ_ K.ι.hom).symm ≪≫ whiskerLeftIso K.ι.hom (K.mapId U'.unit).symm)
        (K.mapSquare (λ_ H.ι.hom ≪≫ (ρ_ H.ι.hom).symm ≪≫
          whiskerLeftIso H.ι.hom (H.mapId U.unit).symm))).hom ≫
        (K.ι.hom ◁ 𝟙 (K.map H.ι.hom) ≫ 𝟙 (K.ι.hom ≫ K.map H.ι.hom)) ▷ K.map (H.map (𝟙 U.unit))
    have hρ : K.map₂ (ρ_ H.ι.hom).inv = (ρ_ (K.map H.ι.hom)).inv ≫
        K.map H.ι.hom ◁ (K.mapId _).inv ≫ (K.mapComp H.ι.hom (𝟙 _)).inv := by
      rw [← cancel_epi (K.map₂ (ρ_ H.ι.hom).hom), ← K.map₂_comp]
      simp [Pseudofunctor.map₂_right_unitor]
    simp [pasteNat, aux5_mapSquare_hom, Pseudofunctor.map₂_left_unitor, hρ,
      Pseudofunctor.map₂_whisker_left]
    exact aux5_unitWhisker _ _ _ _
  · change (K.map (H.map f)) ◁ (𝟙 (K.obj (H.obj A')) ◁ (K.mapId (H.obj A')).hom ≫
          (λ_ (𝟙 (K.obj (H.obj A')))).hom) ≫ (idNat (K.map (H.map f))).hom =
      (pasteNat (idNat (K.map (H.map f))) (K.mapSquare (idNat (H.map f)))).hom ≫
        (𝟙 (K.obj (H.obj A)) ◁ (K.mapId (H.obj A)).hom ≫
          (λ_ (𝟙 (K.obj (H.obj A)))).hom) ▷ K.map (H.map f)
    have hl : K.map₂ (λ_ (H.map f)).inv = (λ_ (K.map (H.map f))).inv ≫
        (K.mapId _).inv ▷ K.map (H.map f) ≫ (K.mapComp (𝟙 _) (H.map f)).inv := by
      rw [← cancel_epi (K.map₂ (λ_ (H.map f)).hom), ← K.map₂_comp]
      simp [Pseudofunctor.map₂_left_unitor]
    simp [pasteNat, idNat, aux5_mapSquare_hom, Pseudofunctor.map₂_right_unitor, hl]
    bicategory

/-- Naturality of `aux5_leftFront`: the core of the naturality of `γ_{KH}`, about `χ_K`. -/
theorem aux5_leftFront_natural {A A' : M} (f : A ⟶ A') :
    S''.tensorHom (𝟙 U''.unit) ((compPF H K).map f) ◁ (aux5_leftFront H K A').hom ≫
        (pasteNat (S''.tensorNat (λ_ (K.ι.hom ≫ K.map H.ι.hom) ≪≫
            (ρ_ (K.ι.hom ≫ K.map H.ι.hom)).symm ≪≫
            whiskerLeftIso (K.ι.hom ≫ K.map H.ι.hom) ((compPF H K).mapId U.unit).symm)
            (idNat ((compPF H K).map f)))
          (tensorComparisonNat K.χ.hom (H.map (𝟙 U.unit)) (H.map f))).hom =
      (pasteNat (S''.tensorNat (λ_ K.ι.hom ≪≫ (ρ_ K.ι.hom).symm ≪≫
            whiskerLeftIso K.ι.hom (K.mapId U'.unit).symm) (idNat (K.map (H.map f))))
          (pasteNat (tensorComparisonNat K.χ.hom (𝟙 U'.unit) (H.map f))
            (K.mapSquare (S'.tensorNat (λ_ H.ι.hom ≪≫ (ρ_ H.ι.hom).symm ≪≫
              whiskerLeftIso H.ι.hom (H.mapId U.unit).symm) (idNat (H.map f)))))).hom ≫
        (aux5_leftFront H K A).hom ▷ K.map (S'.tensorHom (H.map (𝟙 U.unit)) (H.map f)) := by
  rw [aux5_mapSquare_tensorNat]
  simp only [aux5_leftFront, Iso.trans_hom]
  refine aux3_stack (aux3_pasteNat_natural_right _ _ _
    (aux5_chiCore' K.χ.hom (aux5_leftθ H f))) ?_
  exact aux5_peel _ _ _ _ _ _ (aux5_leftMerge_natural H K f)

/-- Naturality of `aux3_leftRestB`. -/
theorem aux3_leftRestB_natural {A A' : M} (f : A ⟶ A') :
    S''.tensorHom (𝟙 U''.unit) ((compPF H K).map f) ◁ (aux3_leftRestB H K A').hom ≫
        (pasteNat (S''.tensorNat (λ_ (K.ι.hom ≫ K.map H.ι.hom) ≪≫
            (ρ_ (K.ι.hom ≫ K.map H.ι.hom)).symm ≪≫
            whiskerLeftIso (K.ι.hom ≫ K.map H.ι.hom) ((compPF H K).mapId U.unit).symm)
            (idNat ((compPF H K).map f)))
          (pasteNat (H.compTensorNat K (𝟙 U.unit) f)
            ((compPF H K).mapSquare (U.lNat f)))).hom =
      (pasteNat (S''.tensorNat (λ_ K.ι.hom ≪≫ (ρ_ K.ι.hom).symm ≪≫
            whiskerLeftIso K.ι.hom (K.mapId U'.unit).symm) (idNat (K.map (H.map f))))
          (pasteNat (tensorComparisonNat K.χ.hom (𝟙 U'.unit) (H.map f))
            (aux3_leftSq H K f))).hom ≫
        (aux3_leftRestB H K A).hom ▷ K.map (H.map f) := by
  rw [aux5_leftRestB_hom, aux5_leftRestB_hom, Iso.ext (aux3_leftSq_hom H K f), comp_mapSquare]
  exact aux5_tail _ _ (aux5_leftFront_natural H K f)

/-- Naturality of `aux3_leftRest`: it carries the naturality square of `γ_K`'s target at `H f`
to that of `γ_{KH}`'s target at `f`. -/
theorem aux3_leftRest_natural {A A' : M} (f : A ⟶ A') :
    S''.tensorHom (𝟙 U''.unit) ((compPF H K).map f) ◁ (aux3_leftRest H K A').hom ≫
        (pasteNat (S''.tensorNat (λ_ (K.ι.hom ≫ K.map H.ι.hom) ≪≫
            (ρ_ (K.ι.hom ≫ K.map H.ι.hom)).symm ≪≫
            whiskerLeftIso (K.ι.hom ≫ K.map H.ι.hom) ((compPF H K).mapId U.unit).symm)
            (idNat ((compPF H K).map f)))
          (pasteNat (H.compTensorNat K (𝟙 U.unit) f)
            ((compPF H K).mapSquare (U.lNat f)))).hom =
      (pasteNat (S''.tensorNat (λ_ K.ι.hom ≪≫ (ρ_ K.ι.hom).symm ≪≫
            whiskerLeftIso K.ι.hom (K.mapId U'.unit).symm) (idNat (K.map (H.map f))))
          (pasteNat (tensorComparisonNat K.χ.hom (𝟙 U'.unit) (H.map f))
            (K.mapSquare (U'.lNat (H.map f))))).hom ≫
        (aux3_leftRest H K A).hom ▷ K.map (H.map f) := by
  rw [aux3_leftRest_hom, aux3_leftRest_hom]
  exact aux3_stack (aux3_leftRestA_natural H K f) (aux3_leftRestB_natural H K f)

/-- The modification law of `γ_{KH}`. -/
theorem law_γ_naturality {A A' : M} (f : A ⟶ A') :
    S''.tensorHom (𝟙 U''.unit) ((compPF H K).map f) ◁ (H.compLeftUnit K A').hom ≫
        (pasteNat (S''.tensorNat (λ_ (K.ι.hom ≫ K.map H.ι.hom) ≪≫
            (ρ_ (K.ι.hom ≫ K.map H.ι.hom)).symm ≪≫
            whiskerLeftIso (K.ι.hom ≫ K.map H.ι.hom) ((compPF H K).mapId U.unit).symm)
            (idNat ((compPF H K).map f)))
          (pasteNat (H.compTensorNat K (𝟙 U.unit) f)
            ((compPF H K).mapSquare (U.lNat f)))).hom =
      (U''.lNat ((compPF H K).map f)).hom ≫ (H.compLeftUnit K A).hom ▷ (compPF H K).map f := by
  have hK := congrArg (· ≫ (aux3_leftRest H K A).hom ▷ K.map (H.map f))
    (K.γ_naturality (H.map f))
  simp only [Category.assoc, ← comp_whiskerRight] at hK
  rw [← aux3_leftRest_natural] at hK
  rw [aux3_compLeftUnit_hom, aux3_compLeftUnit_hom]
  exact (whiskerLeft_comp_assoc _ _ _ _).trans hK

/-- The part of `δ_{KH}` before `δ_K`: the tensors split, `χ_K` moved past `K(1 ⊗ ι_H)`, then
`K(δ_H)`. -/
def aux3_rightRest (A : M) :
    S''.tensorHom (𝟙 _) (K.ι.hom ≫ K.map H.ι.hom) ≫ H.compTensorApp K A U.unit ≫
        K.map (H.map (U.rApp A)) ≅
      S''.tensorHom (𝟙 (K.obj (H.obj A))) K.ι.hom ≫ K.χ.hom.app (H.obj A, U'.unit) ≫
        K.map (U'.rApp (H.obj A)) :=
  whiskerRightIso (S''.tensorHomIso (λ_ _).symm (Iso.refl _) ≪≫
    (tensorator S''.tensor _ _ _ _).symm ≪≫
    whiskerLeftIso _ (S''.tensorHomIso (K.mapId _).symm (Iso.refl _))) _ ≪≫ α_ _ _ _ ≪≫
  whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm) ≪≫
  whiskerLeftIso _ (whiskerRightIso (tensorComparisonNat K.χ.hom (𝟙 (H.obj A)) H.ι.hom) _) ≪≫
  whiskerLeftIso _ (α_ _ _ _) ≪≫
  whiskerLeftIso _ (whiskerLeftIso _ ((K.mapComp₃ _ _ _).symm ≪≫ K.map₂Iso (H.δ A)))

/-- `δ_{KH}` is `aux3_rightRest` followed by `δ_K`. -/
theorem aux3_compRightUnit_hom (A : M) :
    (H.compRightUnit K A).hom = (aux3_rightRest H K A).hom ≫ (K.δ (H.obj A)).hom := by
  simp only [aux3_rightRest, MonoidalHomomorphismData.compRightUnit, Iso.trans_hom,
    Category.assoc]

/-- The part of `aux3_rightRest` before `K(δ_H)`. -/
def aux3_rightFront (A : M) :
    S''.tensorHom (𝟙 _) (K.ι.hom ≫ K.map H.ι.hom) ≫ H.compTensorApp K A U.unit ≫
        K.map (H.map (U.rApp A)) ≅
      S''.tensorHom (𝟙 (K.obj (H.obj A))) K.ι.hom ≫ K.χ.hom.app (H.obj A, U'.unit) ≫
        (K.map (S'.tensorHom (𝟙 _) H.ι.hom) ≫ K.map (H.χ.hom.app (A, U.unit)) ≫
          K.map (H.map (U.rApp A))) :=
  whiskerRightIso (S''.tensorHomIso (λ_ _).symm (Iso.refl _) ≪≫
    (tensorator S''.tensor _ _ _ _).symm ≪≫
    whiskerLeftIso _ (S''.tensorHomIso (K.mapId _).symm (Iso.refl _))) _ ≪≫ α_ _ _ _ ≪≫
  whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm) ≪≫
  whiskerLeftIso _ (whiskerRightIso (tensorComparisonNat K.χ.hom (𝟙 (H.obj A)) H.ι.hom) _) ≪≫
  whiskerLeftIso _ (α_ _ _ _)

/-- `aux3_rightRest` is `aux3_rightFront` followed by `K(δ_H)`. -/
theorem aux3_rightRest_hom (A : M) :
    (aux3_rightRest H K A).hom = (aux3_rightFront H K A).hom ≫
      _ ◁ _ ◁ ((K.mapComp₃ _ _ _).inv ≫ K.map₂ (H.δ A).hom) := by
  simp only [aux3_rightRest, aux3_rightFront, Iso.trans_hom, Category.assoc]
  rfl

/-- The source square of `K(δ_H)`: `K` of the naturality square of `H`'s `δ`-source, with the
threefold composites split. -/
def aux3_rightSq {A A' : M} (f : A ⟶ A') :
    K.map (S'.tensorHom (H.map f) (𝟙 U'.unit)) ≫ (K.map (S'.tensorHom (𝟙 _) H.ι.hom) ≫
        K.map (H.χ.hom.app (A', U.unit)) ≫ K.map (H.map (U.rApp A'))) ≅
      (K.map (S'.tensorHom (𝟙 _) H.ι.hom) ≫ K.map (H.χ.hom.app (A, U.unit)) ≫
        K.map (H.map (U.rApp A))) ≫ K.map (H.map f) :=
  whiskerLeftIso _ (K.mapComp₃ _ _ _).symm ≪≫
  K.mapSquare (pasteNat (S'.tensorNat (idNat (H.map f)) (λ_ H.ι.hom ≪≫ (ρ_ H.ι.hom).symm ≪≫
      whiskerLeftIso H.ι.hom (H.mapId U.unit).symm))
    (pasteNat (tensorComparisonNat H.χ.hom f (𝟙 U.unit)) (H.mapSquare (U.rNat f)))) ≪≫
  whiskerRightIso (K.mapComp₃ _ _ _) _

/-- Naturality of `K(δ_H)`, pasted with the cells of `K`. -/
theorem aux3_rightRestD_natural {A A' : M} (f : A ⟶ A') :
    S''.tensorHom (K.map (H.map f)) (𝟙 U''.unit) ◁ _ ◁ _ ◁
        ((K.mapComp₃ _ _ _).inv ≫ K.map₂ (H.δ A').hom) ≫
      (pasteNat (S''.tensorNat (idNat (K.map (H.map f))) (λ_ K.ι.hom ≪≫
            (ρ_ K.ι.hom).symm ≪≫ whiskerLeftIso K.ι.hom (K.mapId U'.unit).symm))
          (pasteNat (tensorComparisonNat K.χ.hom (H.map f) (𝟙 U'.unit))
            (K.mapSquare (U'.rNat (H.map f))))).hom =
      (pasteNat (S''.tensorNat (idNat (K.map (H.map f))) (λ_ K.ι.hom ≪≫
            (ρ_ K.ι.hom).symm ≪≫ whiskerLeftIso K.ι.hom (K.mapId U'.unit).symm))
          (pasteNat (tensorComparisonNat K.χ.hom (H.map f) (𝟙 U'.unit))
            (aux3_rightSq H K f))).hom ≫
        (_ ◁ _ ◁ ((K.mapComp₃ _ _ _).inv ≫ K.map₂ (H.δ A).hom)) ▷ K.map (H.map f) := by
  refine aux3_pasteNat_natural_right _ _ _ ?_
  refine aux3_pasteNat_natural_right _ _ _ ?_
  have e := aux3_mapSquare_natural_right K.toPseudofunctor _ _ (H.δ_naturality f)
  simp only [aux3_rightSq, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  erw [whiskerLeft_comp_assoc, e]
  exact aux3_cancel _ _ _ _

/-- The split `(1 ⊗ (ι_K ≫ K ι_H)) ≅ (1 ⊗ ι_K) ≫ (K 1 ⊗ K ι_H)` of tensors in
`aux3_rightFront`. -/
def aux5_rightSplit (A : M) :
    S''.tensorHom (𝟙 (K.obj (H.obj A))) (K.ι.hom ≫ K.map H.ι.hom) ≅
      S''.tensorHom (𝟙 _) K.ι.hom ≫ S''.tensorHom (K.map (𝟙 (H.obj A))) (K.map H.ι.hom) :=
  S''.tensorHomIso (λ_ _).symm (Iso.refl _) ≪≫ (tensorator S''.tensor _ _ _ _).symm ≪≫
    whiskerLeftIso _ (S''.tensorHomIso (K.mapId _).symm (Iso.refl _))

/-- The core of `aux3_rightFront`: the tensors split, then `χ_K` moved past `K(1 ⊗ ι_H)`. -/
def aux5_rightCore (A : M) :
    S''.tensorHom (𝟙 _) (K.ι.hom ≫ K.map H.ι.hom) ≫ K.χ.hom.app (H.obj A, H.obj U.unit) ≅
      S''.tensorHom (𝟙 (K.obj (H.obj A))) K.ι.hom ≫ K.χ.hom.app (H.obj A, U'.unit) ≫
        K.map (S'.tensorHom (𝟙 _) H.ι.hom) :=
  whiskerRightIso (aux5_rightSplit H K A) _ ≪≫ α_ _ _ _ ≪≫
  whiskerLeftIso _ (tensorComparisonNat K.χ.hom (𝟙 (H.obj A)) H.ι.hom)

/-- The associativity bookkeeping of `aux3_rightFront`, for plain cells. -/
theorem aux5_assoc_coh' {a b c d e g c₂ : M''} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d}
    {p : b ⟶ c₂} {q : c₂ ⟶ d} {y₁ : a ⟶ c₂} {k : d ⟶ e} {n : e ⟶ g}
    (μ : y₁ ⟶ x₁ ≫ p) (φ : p ≫ q ⟶ x₂ ≫ x₃) :
    μ ▷ ((q ≫ k) ≫ n) ≫ (α_ x₁ p ((q ≫ k) ≫ n)).hom ≫
        x₁ ◁ (p ◁ (α_ q k n).hom ≫ (α_ p q (k ≫ n)).inv) ≫ x₁ ◁ (φ ▷ (k ≫ n)) ≫
        x₁ ◁ (α_ x₂ x₃ (k ≫ n)).hom =
      y₁ ◁ (α_ q k n).hom ≫ (α_ y₁ q (k ≫ n)).inv ≫
        (μ ▷ q ≫ (α_ x₁ p q).hom ≫ x₁ ◁ φ) ▷ (k ≫ n) ≫ (α_ x₁ x₂ x₃).inv ▷ (k ≫ n) ≫
        (α_ (x₁ ≫ x₂) x₃ (k ≫ n)).hom ≫ (α_ x₁ x₂ (x₃ ≫ k ≫ n)).hom := by
  bicategory

/-- `aux3_rightFront` is `aux5_rightCore` whiskered by the common tail. -/
theorem aux5_rightFront_hom (A : M) :
    (aux3_rightFront H K A).hom = _ ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
      (aux5_rightCore H K A).hom ▷
        (K.map (H.χ.hom.app (A, U.unit)) ≫ K.map (H.map (U.rApp A))) ≫
      (α_ _ _ _).inv ▷ _ ≫ (α_ _ _ _).hom ≫ (α_ _ _ _).hom := by
  simp only [aux3_rightFront, aux5_rightCore, aux5_rightSplit, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom]
  exact aux5_assoc_coh' _ _

/-- Pasting a common tail of squares onto a naturality identity of a front 2-cell (the mirror
of `aux5_tail`). -/
theorem aux5_tail' {a b c d e g a' b' c' d' e' g' b₂ b₂' : M''} {u : a ⟶ a'} {w : d ⟶ d'}
    {z₁ : e ⟶ e'} {z : g ⟶ g'} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ b₂}
    {y₂ : b₂ ⟶ d} {k : d ⟶ e} {n : e ⟶ g} {x₁' : a' ⟶ b'} {x₂' : b' ⟶ c'} {x₃' : c' ⟶ d'}
    {y₁' : a' ⟶ b₂'} {y₂' : b₂' ⟶ d'} {k' : d' ⟶ e'} {n' : e' ⟶ g'}
    {v₁ : b ⟶ b'} {v₂ : c ⟶ c'} {v₃ : b₂ ⟶ b₂'}
    {M₁ : u ≫ x₁' ≅ x₁ ≫ v₁} {M₂ : v₁ ≫ x₂' ≅ x₂ ≫ v₂} {M₃ : v₂ ≫ x₃' ≅ x₃ ≫ w}
    {N₁ : u ≫ y₁' ≅ y₁ ≫ v₃} {N₂ : v₃ ≫ y₂' ≅ y₂ ≫ w} {N₃ : w ≫ k' ≅ k ≫ z₁}
    {N₄ : z₁ ≫ n' ≅ n ≫ z} (E : y₁ ≫ y₂ ⟶ x₁ ≫ x₂ ≫ x₃) (E' : y₁' ≫ y₂' ⟶ x₁' ≫ x₂' ≫ x₃')
    (h : u ◁ E' ≫ (pasteNat M₁ (pasteNat M₂ M₃)).hom = (pasteNat N₁ N₂).hom ≫ E ▷ w) :
    u ◁ (_ ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ E' ▷ (k' ≫ n') ≫ (α_ _ _ _).inv ▷ _ ≫
        (α_ _ _ _).hom ≫ (α_ _ _ _).hom) ≫
        (pasteNat M₁ (pasteNat M₂ (pasteNat M₃ (pasteNat N₃ N₄)))).hom =
      (pasteNat N₁ (pasteNat (pasteNat N₂ N₃) N₄)).hom ≫
        (_ ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ E ▷ (k ≫ n) ≫ (α_ _ _ _).inv ▷ _ ≫
        (α_ _ _ _).hom ≫ (α_ _ _ _).hom) ▷ z := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc] at h ⊢
  refine Eq.trans (b := 𝟙 _ ⊗≫ (u ◁ E' ≫ (α_ _ _ _).inv ≫ M₁.hom ▷ (x₂' ≫ x₃') ≫
      (α_ _ _ _).hom ≫ x₁ ◁ ((α_ _ _ _).inv ≫ M₂.hom ▷ x₃' ≫ (α_ _ _ _).hom ≫ x₂ ◁ M₃.hom ≫
        (α_ _ _ _).inv) ≫ (α_ _ _ _).inv) ▷ (k' ≫ n') ⊗≫
      (x₁ ≫ x₂ ≫ x₃) ◁ ((α_ _ _ _).inv ≫ N₃.hom ▷ n' ≫ (α_ _ _ _).hom ≫ k ◁ N₄.hom ≫
        (α_ _ _ _).inv) ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [h]
  refine Eq.trans (b := 𝟙 _ ⊗≫ ((α_ _ _ _).inv ≫ N₁.hom ▷ y₂' ≫ (α_ _ _ _).hom ≫
      y₁ ◁ N₂.hom ≫ (α_ _ _ _).inv) ▷ (k' ≫ n') ⊗≫
      (E ▷ (w ≫ k' ≫ n') ≫ (x₁ ≫ x₂ ≫ x₃) ◁ ((α_ _ _ _).inv ≫ N₃.hom ▷ n' ≫ (α_ _ _ _).hom ≫
        k ◁ N₄.hom ≫ (α_ _ _ _).inv)) ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [← whisker_exchange]
  bicategory

/-- `aux3_rightSq` is the pasting of the `K`-images of the three squares of `H`. -/
theorem aux5_rightSq_hom {A A' : M} (f : A ⟶ A') :
    (aux3_rightSq H K f).hom =
      (pasteNat (K.mapSquare (S'.tensorNat (idNat (H.map f)) (λ_ H.ι.hom ≪≫
          (ρ_ H.ι.hom).symm ≪≫ whiskerLeftIso H.ι.hom (H.mapId U.unit).symm)))
        (pasteNat (K.mapSquare (tensorComparisonNat H.χ.hom f (𝟙 U.unit)))
          (K.mapSquare (H.mapSquare (U.rNat f))))).hom := by
  have hin := aux3_mapSquare_pasteNat K.toPseudofunctor
    (tensorComparisonNat H.χ.hom f (𝟙 U.unit)) (H.mapSquare (U.rNat f))
  have hin' : _ ◁ (K.mapComp _ _).inv ≫ (K.mapSquare (pasteNat
      (tensorComparisonNat H.χ.hom f (𝟙 U.unit)) (H.mapSquare (U.rNat f)))).hom =
      (pasteNat (K.mapSquare (tensorComparisonNat H.χ.hom f (𝟙 U.unit)))
        (K.mapSquare (H.mapSquare (U.rNat f)))).hom ≫ (K.mapComp _ _).inv ▷ _ := by
    rw [hin, whiskerLeft_inv_hom_assoc]
  have key := aux3_pasteNat_natural_right (K.mapSquare (S'.tensorNat (idNat (H.map f))
    (λ_ H.ι.hom ≪≫ (ρ_ H.ι.hom).symm ≪≫ whiskerLeftIso H.ι.hom (H.mapId U.unit).symm)))
    _ _ hin'
  simp only [aux3_rightSq, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  rw [aux3_mapSquare_pasteNat]
  simp only [Pseudofunctor.mapComp₃, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc]
  rw [reassoc_of% key, ← comp_whiskerRight, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id,
    id_whiskerRight, Category.comp_id]

/-- Peeling a common right-hand square off a naturality identity of a front 2-cell (the mirror
of `aux5_peel`). -/
theorem aux5_peel' {a b c a' b' c' e e' : M''} {u : a ⟶ a'} {v₁ : b ⟶ b'} {v₃ : e ⟶ e'}
    {w : c ⟶ c'} {x₁ : a ⟶ b} {x₁' : a' ⟶ b'} {p : b ⟶ e} {p' : b' ⟶ e'} {y₁ : a ⟶ e}
    {y₁' : a' ⟶ e'} {q : e ⟶ c} {q' : e' ⟶ c'}
    (M₁ : u ≫ x₁' ≅ x₁ ≫ v₁) (Sq : v₁ ≫ p' ≅ p ≫ v₃) (N₁ : u ≫ y₁' ≅ y₁ ≫ v₃)
    (X : v₃ ≫ q' ≅ q ≫ w) (μ : y₁ ⟶ x₁ ≫ p) (μ' : y₁' ⟶ x₁' ≫ p')
    (h : u ◁ μ' ≫ (pasteNat M₁ Sq).hom = N₁.hom ≫ μ ▷ v₃) :
    u ◁ (μ' ▷ q' ≫ (α_ x₁' p' q').hom) ≫ (pasteNat M₁ (pasteNat Sq X)).hom =
      (pasteNat N₁ X).hom ≫ (μ ▷ q ≫ (α_ x₁ p q).hom) ▷ w := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc] at h ⊢
  refine Eq.trans (b := 𝟙 _ ⊗≫ (u ◁ μ' ≫ (α_ _ _ _).inv ≫ M₁.hom ▷ p' ≫ (α_ _ _ _).hom ≫
      x₁ ◁ Sq.hom ≫ (α_ _ _ _).inv) ▷ q' ⊗≫ (x₁ ≫ p) ◁ X.hom ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [h]
  refine Eq.trans (b := 𝟙 _ ⊗≫ N₁.hom ▷ q' ⊗≫ (μ ▷ (v₃ ≫ q') ≫ (x₁ ≫ p) ◁ X.hom) ⊗≫
      𝟙 _) ?_ ?_
  · bicategory
  rw [← whisker_exchange]
  bicategory

/-- Cancelling conjugating isomorphisms around a naturality identity (the mirror of
`aux5_finish`). -/
theorem aux5_finish' {a b c d : M''} {u : a ⟶ b} {w : c ⟶ d} {X₀ X₁ X₂ : b ⟶ d}
    {Y₀ Y₁ Z : a ⟶ c} (m : X₁ ≅ X₀) (n : Y₁ ≅ Y₀) {γ' : X₂ ⟶ X₁} {γ : Z ⟶ Y₁}
    {S₁ : u ≫ X₂ ⟶ Z ≫ w} {S₂ : u ≫ X₁ ⟶ Y₁ ≫ w} (h : u ◁ γ' ≫ S₂ = S₁ ≫ γ ▷ w) :
    u ◁ (γ' ≫ m.hom) ≫ (u ◁ m.inv ≫ S₂ ≫ n.hom ▷ w) = S₁ ≫ (γ ≫ n.hom) ▷ w := by
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, whiskerLeft_hom_inv_assoc]
  rw [reassoc_of% h]

/-- The 2-cell `(H f, 1) ≫ (1, ι_H) ≅ (1, ι_H) ≫ (H f, H 1)` of `M' × M'` behind `δ_{KH}`. -/
def aux5_rightθ {A A' : M} (f : A ⟶ A') :
    ((H.map f ×ₘ 𝟙 U'.unit) ≫ (𝟙 (H.obj A') ×ₘ H.ι.hom) :
        ((H.obj A, U'.unit) : M' × M') ⟶ (H.obj A', H.obj U.unit)) ≅
      (𝟙 (H.obj A) ×ₘ H.ι.hom) ≫ (H.map f ×ₘ H.map (𝟙 U.unit)) :=
  Iso.prod (idNat (H.map f))
    (λ_ H.ι.hom ≪≫ (ρ_ H.ι.hom).symm ≪≫ whiskerLeftIso H.ι.hom (H.mapId U.unit).symm)

/-- The split step of the naturality of `aux5_rightCore`: tensor coherence only. -/
theorem aux5_rightSplit_natural {A A' : M} (f : A ⟶ A') :
    S''.tensorHom (K.map (H.map f)) (𝟙 U''.unit) ◁ (aux5_rightSplit H K A').hom ≫
        (pasteNat (S''.tensorNat (idNat (K.map (H.map f))) (λ_ K.ι.hom ≪≫
            (ρ_ K.ι.hom).symm ≪≫ whiskerLeftIso K.ι.hom (K.mapId U'.unit).symm))
          ((((K.toPseudofunctor.prod K.toPseudofunctor).comp S''.tensor).mapComp
              (H.map f ×ₘ 𝟙 U'.unit) (𝟙 (H.obj A') ×ₘ H.ι.hom)).symm ≪≫
            ((K.toPseudofunctor.prod K.toPseudofunctor).comp S''.tensor).map₂Iso
              (aux5_rightθ H f) ≪≫
            ((K.toPseudofunctor.prod K.toPseudofunctor).comp S''.tensor).mapComp
              (𝟙 (H.obj A) ×ₘ H.ι.hom) (H.map f ×ₘ H.map (𝟙 U.unit)))).hom =
      (S''.tensorNat (idNat ((compPF H K).map f))
            (λ_ (K.ι.hom ≫ K.map H.ι.hom) ≪≫
            (ρ_ (K.ι.hom ≫ K.map H.ι.hom)).symm ≪≫
              whiskerLeftIso (K.ι.hom ≫ K.map H.ι.hom) ((compPF H K).mapId U.unit).symm)).hom ≫
        (aux5_rightSplit H K A).hom ▷
          S''.tensorHom (K.map (H.map f)) (K.map (H.map (𝟙 U.unit))) := by
  have e1 : S''.tensorNat (idNat ((compPF H K).map f)) (λ_ (K.ι.hom ≫ K.map H.ι.hom) ≪≫
            (ρ_ (K.ι.hom ≫ K.map H.ι.hom)).symm ≪≫
            whiskerLeftIso (K.ι.hom ≫ K.map H.ι.hom) ((compPF H K).mapId U.unit).symm) =
      S''.tensor.mapSquare (Iso.prod (idNat ((compPF H K).map f))
        (λ_ (K.ι.hom ≫ K.map H.ι.hom) ≪≫ (ρ_ (K.ι.hom ≫ K.map H.ι.hom)).symm ≪≫
          whiskerLeftIso (K.ι.hom ≫ K.map H.ι.hom) ((compPF H K).mapId U.unit).symm)) := rfl
  have e2 : S''.tensorNat (idNat (K.map (H.map f))) (λ_ K.ι.hom ≪≫ (ρ_ K.ι.hom).symm ≪≫
            whiskerLeftIso K.ι.hom (K.mapId U'.unit).symm) =
      S''.tensor.mapSquare (Iso.prod (idNat (K.map (H.map f))) (λ_ K.ι.hom ≪≫
        (ρ_ K.ι.hom).symm ≪≫ whiskerLeftIso K.ι.hom (K.mapId U'.unit).symm)) := rfl
  have e3 : (((K.toPseudofunctor.prod K.toPseudofunctor).comp S''.tensor).mapComp
              (H.map f ×ₘ 𝟙 U'.unit) (𝟙 (H.obj A') ×ₘ H.ι.hom)).symm ≪≫
            ((K.toPseudofunctor.prod K.toPseudofunctor).comp S''.tensor).map₂Iso
              (aux5_rightθ H f) ≪≫
            ((K.toPseudofunctor.prod K.toPseudofunctor).comp S''.tensor).mapComp
              (𝟙 (H.obj A) ×ₘ H.ι.hom) (H.map f ×ₘ H.map (𝟙 U.unit)) =
      S''.tensor.mapSquare (Iso.prod (K.mapSquare (idNat (H.map f)))
        (K.mapSquare (λ_ H.ι.hom ≪≫ (ρ_ H.ι.hom).symm ≪≫
          whiskerLeftIso H.ι.hom (H.mapId U.unit).symm))) := by
    apply Iso.ext
    change ((S''.tensor.mapComp _ _).inv ≫ S''.tensor.map₂ _) ≫ S''.tensor.map₂ _ ≫
      S''.tensor.map₂ _ ≫ (S''.tensor.mapComp _ _).hom =
      (S''.tensor.mapComp _ _).inv ≫ S''.tensor.map₂ _ ≫ (S''.tensor.mapComp _ _).hom
    rw [Category.assoc, ← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
    congr 2
    apply congrArg
    refine Prod.ext ?_ ?_
    · exact Category.assoc _ _ _
    · exact Category.assoc _ _ _
  have hs : ∀ B : M, (aux5_rightSplit H K B).hom =
      S''.tensor.map₂ (((λ_ (𝟙 (K.obj (H.obj B)))).inv ×ₘ 𝟙 (K.ι.hom ≫ K.map H.ι.hom)) ≫
        (𝟙 (K.obj (H.obj B)) ×ₘ K.ι.hom) ◁
          ((K.mapId (H.obj B)).inv ×ₘ 𝟙 (K.map H.ι.hom))) ≫
      (S''.tensor.mapComp (𝟙 (K.obj (H.obj B)) ×ₘ K.ι.hom)
        (K.map (𝟙 (H.obj B)) ×ₘ K.map H.ι.hom)).hom := by
    intro B
    rw [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left]
    simp [aux5_rightSplit, tensorator, TensorAssociator.tensorHomIso]
  have hp := aux3_mapSquare_pasteNat S''.tensor
    (Iso.prod (idNat (K.map (H.map f))) (λ_ K.ι.hom ≪≫ (ρ_ K.ι.hom).symm ≪≫
      whiskerLeftIso K.ι.hom (K.mapId U'.unit).symm) :
      ((K.map (H.map f) ×ₘ 𝟙 U''.unit) ≫ (𝟙 (K.obj (H.obj A')) ×ₘ K.ι.hom) :
        ((K.obj (H.obj A), U''.unit) : M'' × M'') ⟶ (K.obj (H.obj A'), K.obj U'.unit)) ≅
      (𝟙 (K.obj (H.obj A)) ×ₘ K.ι.hom) ≫ (K.map (H.map f) ×ₘ K.map (𝟙 U'.unit)))
    (Iso.prod (K.mapSquare (idNat (H.map f))) (K.mapSquare (λ_ H.ι.hom ≪≫ (ρ_ H.ι.hom).symm ≪≫
      whiskerLeftIso H.ι.hom (H.mapId U.unit).symm)) :
      ((K.map (H.map f) ×ₘ K.map (𝟙 U'.unit)) ≫ (K.map (𝟙 (H.obj A')) ×ₘ K.map H.ι.hom) :
        ((K.obj (H.obj A), K.obj U'.unit) : M'' × M'') ⟶
          (K.obj (H.obj A'), K.obj (H.obj U.unit))) ≅
      (K.map (𝟙 (H.obj A)) ×ₘ K.map H.ι.hom) ≫ (K.map (H.map f) ×ₘ K.map (H.map (𝟙 U.unit))))
  have hp' := aux5_conj (whiskerLeftIso _ (S''.tensor.mapComp _ _))
    (whiskerRightIso (S''.tensor.mapComp _ _) _) hp
  rw [e1, e2]
  erw [e3]
  simp only [whiskerLeftIso_inv, whiskerRightIso_hom] at hp'
  refine Eq.trans (congrArg (_ ≫ ·) hp') ?_
  rw [hs, hs]
  refine aux5_finish' _ _ (aux3_mapSquare_natural_right S''.tensor _ _ ?_)
  refine Prod.ext ?_ ?_
  · change (K.map (H.map f)) ◁ ((λ_ (𝟙 (K.obj (H.obj A')))).inv ≫
          𝟙 (K.obj (H.obj A')) ◁ (K.mapId (H.obj A')).inv) ≫
        (pasteNat (idNat (K.map (H.map f))) (K.mapSquare (idNat (H.map f)))).hom =
      (idNat (K.map (H.map f))).hom ≫ ((λ_ (𝟙 (K.obj (H.obj A)))).inv ≫
          𝟙 (K.obj (H.obj A)) ◁ (K.mapId (H.obj A)).inv) ▷ K.map (H.map f)
    have hl : K.map₂ (λ_ (H.map f)).inv = (λ_ (K.map (H.map f))).inv ≫
        (K.mapId _).inv ▷ K.map (H.map f) ≫ (K.mapComp (𝟙 _) (H.map f)).inv := by
      rw [← cancel_epi (K.map₂ (λ_ (H.map f)).hom), ← K.map₂_comp]
      simp [Pseudofunctor.map₂_left_unitor]
    simp [pasteNat, idNat, aux5_mapSquare_hom, Pseudofunctor.map₂_right_unitor, hl]
    bicategory
  · change 𝟙 U''.unit ◁ (𝟙 (K.ι.hom ≫ K.map H.ι.hom) ≫ K.ι.hom ◁ 𝟙 (K.map H.ι.hom)) ≫
        (pasteNat (λ_ K.ι.hom ≪≫ (ρ_ K.ι.hom).symm ≪≫ whiskerLeftIso K.ι.hom (K.mapId U'.unit).symm)
          (K.mapSquare (λ_ H.ι.hom ≪≫ (ρ_ H.ι.hom).symm ≪≫
            whiskerLeftIso H.ι.hom (H.mapId U.unit).symm))).hom =
      (λ_ (K.ι.hom ≫ K.map H.ι.hom) ≪≫ (ρ_ (K.ι.hom ≫ K.map H.ι.hom)).symm ≪≫
          whiskerLeftIso (K.ι.hom ≫ K.map H.ι.hom) ((compPF H K).mapId U.unit).symm).hom ≫
        (𝟙 (K.ι.hom ≫ K.map H.ι.hom) ≫ K.ι.hom ◁ 𝟙 (K.map H.ι.hom)) ▷ K.map (H.map (𝟙 U.unit))
    have hρ : K.map₂ (ρ_ H.ι.hom).inv = (ρ_ (K.map H.ι.hom)).inv ≫
        K.map H.ι.hom ◁ (K.mapId _).inv ≫ (K.mapComp H.ι.hom (𝟙 _)).inv := by
      rw [← cancel_epi (K.map₂ (ρ_ H.ι.hom).hom), ← K.map₂_comp]
      simp [Pseudofunctor.map₂_right_unitor]
    simp [pasteNat, aux5_mapSquare_hom, Pseudofunctor.map₂_left_unitor, hρ,
      Pseudofunctor.map₂_whisker_left]
    exact (aux5_unitWhisker K.ι.hom (K.map H.ι.hom) _ _).symm.trans (Category.comp_id _).symm

/-- Naturality of `aux5_rightCore`: the core of the naturality of `δ_{KH}`, about `χ_K`. -/
theorem aux5_rightCore_natural {A A' : M} (f : A ⟶ A') :
    S''.tensorHom (K.map (H.map f)) (𝟙 U''.unit) ◁ (aux5_rightCore H K A').hom ≫
        (pasteNat (S''.tensorNat (idNat (K.map (H.map f))) (λ_ K.ι.hom ≪≫
            (ρ_ K.ι.hom).symm ≪≫ whiskerLeftIso K.ι.hom (K.mapId U'.unit).symm))
          (pasteNat (tensorComparisonNat K.χ.hom (H.map f) (𝟙 U'.unit))
            (K.mapSquare (S'.tensorNat (idNat (H.map f)) (λ_ H.ι.hom ≪≫ (ρ_ H.ι.hom).symm ≪≫
              whiskerLeftIso H.ι.hom (H.mapId U.unit).symm))))).hom =
      (pasteNat (S''.tensorNat (idNat ((compPF H K).map f))
            (λ_ (K.ι.hom ≫ K.map H.ι.hom) ≪≫
            (ρ_ (K.ι.hom ≫ K.map H.ι.hom)).symm ≪≫
              whiskerLeftIso (K.ι.hom ≫ K.map H.ι.hom) ((compPF H K).mapId U.unit).symm))
          (tensorComparisonNat K.χ.hom (H.map f) (H.map (𝟙 U.unit)))).hom ≫
        (aux5_rightCore H K A).hom ▷ K.map (S'.tensorHom (H.map f) (H.map (𝟙 U.unit))) := by
  rw [aux5_mapSquare_tensorNat]
  simp only [aux5_rightCore, Iso.trans_hom, whiskerLeftIso_hom]
  rw [← Category.assoc, ← Category.assoc]
  refine aux3_stack (aux5_peel' _ _ _ _ _ _ (aux5_rightSplit_natural H K f)) ?_
  exact aux3_pasteNat_natural_right _ _ _ (aux5_chiCore K.χ.hom (aux5_rightθ H f)).symm

/-- Naturality of `aux3_rightFront`. -/
theorem aux3_rightFront_natural {A A' : M} (f : A ⟶ A') :
    S''.tensorHom (K.map (H.map f)) (𝟙 U''.unit) ◁ (aux3_rightFront H K A').hom ≫
        (pasteNat (S''.tensorNat (idNat (K.map (H.map f))) (λ_ K.ι.hom ≪≫
            (ρ_ K.ι.hom).symm ≪≫ whiskerLeftIso K.ι.hom (K.mapId U'.unit).symm))
          (pasteNat (tensorComparisonNat K.χ.hom (H.map f) (𝟙 U'.unit))
            (aux3_rightSq H K f))).hom =
      (pasteNat (S''.tensorNat (idNat ((compPF H K).map f))
            (λ_ (K.ι.hom ≫ K.map H.ι.hom) ≪≫
            (ρ_ (K.ι.hom ≫ K.map H.ι.hom)).symm ≪≫
              whiskerLeftIso (K.ι.hom ≫ K.map H.ι.hom) ((compPF H K).mapId U.unit).symm))
          (pasteNat (H.compTensorNat K f (𝟙 U.unit))
            ((compPF H K).mapSquare (U.rNat f)))).hom ≫
        (aux3_rightFront H K A).hom ▷ K.map (H.map f) := by
  rw [aux5_rightFront_hom, aux5_rightFront_hom, Iso.ext (aux5_rightSq_hom H K f),
    comp_mapSquare]
  exact aux5_tail' _ _ (aux5_rightCore_natural H K f)

/-- Naturality of `aux3_rightRest`: it carries the naturality square of `δ_{KH}`'s source at `f`
to that of `δ_K`'s source at `H f`. -/
theorem aux3_rightRest_natural {A A' : M} (f : A ⟶ A') :
    S''.tensorHom (K.map (H.map f)) (𝟙 U''.unit) ◁ (aux3_rightRest H K A').hom ≫
        (pasteNat (S''.tensorNat (idNat (K.map (H.map f))) (λ_ K.ι.hom ≪≫
            (ρ_ K.ι.hom).symm ≪≫ whiskerLeftIso K.ι.hom (K.mapId U'.unit).symm))
          (pasteNat (tensorComparisonNat K.χ.hom (H.map f) (𝟙 U'.unit))
            (K.mapSquare (U'.rNat (H.map f))))).hom =
      (pasteNat (S''.tensorNat (idNat ((compPF H K).map f))
            (λ_ (K.ι.hom ≫ K.map H.ι.hom) ≪≫
            (ρ_ (K.ι.hom ≫ K.map H.ι.hom)).symm ≪≫
              whiskerLeftIso (K.ι.hom ≫ K.map H.ι.hom) ((compPF H K).mapId U.unit).symm))
          (pasteNat (H.compTensorNat K f (𝟙 U.unit))
            ((compPF H K).mapSquare (U.rNat f)))).hom ≫
        (aux3_rightRest H K A).hom ▷ K.map (H.map f) := by
  rw [aux3_rightRest_hom, aux3_rightRest_hom]
  exact aux3_stack (aux3_rightFront_natural H K f) (aux3_rightRestD_natural H K f)

/-- The modification law of `δ_{KH}`. -/
theorem law_δ_naturality {A A' : M} (f : A ⟶ A') :
    S''.tensorHom ((compPF H K).map f) (𝟙 U''.unit) ◁ (H.compRightUnit K A').hom ≫
        (U''.rNat ((compPF H K).map f)).hom =
      (pasteNat (S''.tensorNat (idNat ((compPF H K).map f))
            (λ_ (K.ι.hom ≫ K.map H.ι.hom) ≪≫
            (ρ_ (K.ι.hom ≫ K.map H.ι.hom)).symm ≪≫
              whiskerLeftIso (K.ι.hom ≫ K.map H.ι.hom) ((compPF H K).mapId U.unit).symm))
          (pasteNat (H.compTensorNat K f (𝟙 U.unit))
            ((compPF H K).mapSquare (U.rNat f)))).hom ≫
        (H.compRightUnit K A).hom ▷ (compPF H K).map f := by
  rw [aux3_compRightUnit_hom, aux3_compRightUnit_hom]
  refine (whiskerLeft_comp_assoc _ _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (K.δ_naturality (H.map f))).trans ?_
  refine ((reassoc_of% (aux3_rightRest_natural H K f)) _).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (comp_whiskerRight _ _ _).symm)

/-- The composite monoidal homomorphism data `KH` (Def. 2.12, Figs. 2.18–2.20). -/
def compMonoidal : MonoidalHomomorphismData U U'' where
  toPseudofunctor := compPF H K
  χ := compChi H.χ K.χ
  ι := compIota (K := K.toPseudofunctor) H.ι K.ι
  ω := compOmega H.χ K.χ H.ω K.ω
  ω_naturality := law_ω_naturality H K
  γ := compGamma H.χ K.χ H.γ K.γ
  γ_naturality := law_γ_naturality H K
  δ := compDelta H.χ K.χ H.δ K.δ
  δ_naturality := law_δ_naturality H K

end Monoidal

section Symmetric

variable {Sm : SymmetricMonoidalBicategory S π hπ U ν}
  {Sm' : SymmetricMonoidalBicategory S' π' hπ' U' ν'}
  {Sm'' : SymmetricMonoidalBicategory S'' π'' hπ'' U'' ν''}
  (H : SymmetricMonoidalHomomorphismData Sm Sm') (K : SymmetricMonoidalHomomorphismData Sm' Sm'')

/-- The modification law of `u_{KH}`. -/
theorem law_u_naturality {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    S''.tensorHom (K.map (H.map f)) (K.map (H.map g)) ◁
        (H.toBraidedMonoidalHomomorphismData.compBraid K.toBraidedMonoidalHomomorphismData
          A' B').hom ≫
      (pasteNat (H.toMonoidalHomomorphismData.compTensorNat
          K.toMonoidalHomomorphismData f g)
        ((compPF H.toMonoidalHomomorphismData K.toMonoidalHomomorphismData).mapSquare
          (Sm.braiding.bNat f g))).hom =
    (pasteNat (Sm''.braiding.bNat (K.map (H.map f)) (K.map (H.map g)))
        (H.toMonoidalHomomorphismData.compTensorNat
          K.toMonoidalHomomorphismData g f)).hom ≫
      (H.toBraidedMonoidalHomomorphismData.compBraid K.toBraidedMonoidalHomomorphismData
        A B).hom ▷ K.map (H.map (S.tensorHom g f)) := by
  refine core_grid (K.u_naturality (H.map f) (H.map g)) ?_
  rw [comp_mapSquare]
  exact core_mapSquare_law K.toPseudofunctor (H.u_naturality f g)

/-- The composite braided monoidal homomorphism data `KH` (Fig. 2.21). -/
def compBraided : BraidedMonoidalHomomorphismData Sm.toBraidedMonoidalBicategory
    Sm''.toBraidedMonoidalBicategory where
  toMonoidalHomomorphismData :=
    compMonoidal H.toMonoidalHomomorphismData K.toMonoidalHomomorphismData
  u := compBraidCell H.χ K.χ H.u K.u
  u_naturality := law_u_naturality H K

/-- A pseudofunctor carries an identity of the shape of (SHA1) to the identity of the same
shape between the images of its cells. -/
theorem aux4_map_sha1 {C D : Type*} [Bicategory C] [Bicategory D] (K : C ⥤ᵖ D)
    {p q r r' : C} {c1 : p ⟶ q} {c2 : q ⟶ p} {h1 : p ⟶ r} {h2 : q ⟶ r'} {d1 : r ⟶ r'}
    {d2 : r' ⟶ r} {ε : c1 ≫ c2 ⟶ 𝟙 p} {εH : d1 ≫ d2 ⟶ 𝟙 r}
    {u1 : c1 ≫ h2 ≅ h1 ≫ d1} {u2 : c2 ≫ h1 ≅ h2 ≫ d2}
    (hH : ε ▷ h1 ≫ (λ_ _).hom = (α_ _ _ _).hom ≫ c1 ◁ u2.hom ≫ (α_ _ _ _).inv ≫
      u1.hom ▷ d2 ≫ (α_ _ _ _).hom ≫ h1 ◁ εH ≫ (ρ_ _).hom) :
    ((K.mapComp c1 c2).inv ≫ K.map₂ ε ≫ (K.mapId p).hom) ▷ K.map h1 ≫ (λ_ _).hom =
      (α_ _ _ _).hom ≫ K.map c1 ◁ (K.mapSquare u2).hom ≫ (α_ _ _ _).inv ≫
      (K.mapSquare u1).hom ▷ K.map d2 ≫ (α_ _ _ _).hom ≫
      K.map h1 ◁ ((K.mapComp d1 d2).inv ≫ K.map₂ εH ≫ (K.mapId r).hom) ≫ (ρ_ _).hom := by
  have e₁ : ((K.mapComp c1 c2).inv ≫ K.map₂ ε ≫ (K.mapId p).hom) ▷ K.map h1 ≫ (λ_ _).hom =
      ((K.mapComp c1 c2).inv ▷ K.map h1 ≫ (K.mapComp (c1 ≫ c2) h1).inv) ≫
        K.map₂ (ε ▷ h1 ≫ (λ_ _).hom) := by
    simp [Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_left_unitor]
  have e₂ : (α_ _ _ _).hom ≫ K.map c1 ◁ (K.mapSquare u2).hom ≫ (α_ _ _ _).inv ≫
      (K.mapSquare u1).hom ▷ K.map d2 ≫ (α_ _ _ _).hom ≫
      K.map h1 ◁ ((K.mapComp d1 d2).inv ≫ K.map₂ εH ≫ (K.mapId r).hom) ≫ (ρ_ _).hom =
      ((K.mapComp c1 c2).inv ▷ K.map h1 ≫ (K.mapComp (c1 ≫ c2) h1).inv) ≫
        K.map₂ ((α_ _ _ _).hom ≫ c1 ◁ u2.hom ≫ (α_ _ _ _).inv ≫
          u1.hom ▷ d2 ≫ (α_ _ _ _).hom ≫ h1 ◁ εH ≫ (ρ_ _).hom) := by
    simp [Pseudofunctor.mapSquare, Pseudofunctor.map₂_whisker_right,
      Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_right_unitor,
      core_map₂_associator_inv]
  rw [e₁, e₂, hH]

/-- (SHA1) for a composite `χ = κ ≫ K(h)` with braid cells pasted from those of `κ` and `K` of
those of `h`: the (SHA1) identity of `κ` and the image under `K` of that of `h`. -/
theorem aux4_core_sha1 {C D : Type*} [Bicategory C] [Bicategory D] (K : C ⥤ᵖ D)
    {s t : D} {p q r r' : C} {b1 : s ⟶ t} {b2 : t ⟶ s} {κ1 : s ⟶ K.obj p} {κ2 : t ⟶ K.obj q}
    {c1 : p ⟶ q} {c2 : q ⟶ p} {h1 : p ⟶ r} {h2 : q ⟶ r'} {d1 : r ⟶ r'} {d2 : r' ⟶ r}
    {ε'' : b1 ≫ b2 ⟶ 𝟙 s} {ε : c1 ≫ c2 ⟶ 𝟙 p} {εH : d1 ≫ d2 ⟶ 𝟙 r}
    {v1 : b1 ≫ κ2 ≅ κ1 ≫ K.map c1} {v2 : b2 ≫ κ1 ≅ κ2 ≫ K.map c2}
    {u1 : c1 ≫ h2 ≅ h1 ≫ d1} {u2 : c2 ≫ h1 ≅ h2 ≫ d2}
    {U1 : b1 ≫ κ2 ≫ K.map h2 ≅ (κ1 ≫ K.map h1) ≫ K.map d1}
    {U2 : b2 ≫ κ1 ≫ K.map h1 ≅ (κ2 ≫ K.map h2) ≫ K.map d2}
    {E : K.map d1 ≫ K.map d2 ⟶ 𝟙 (K.obj r)}
    (hK : ε'' ▷ κ1 ≫ (λ_ _).hom = (α_ _ _ _).hom ≫ b1 ◁ v2.hom ≫ (α_ _ _ _).inv ≫
      v1.hom ▷ K.map c2 ≫ (α_ _ _ _).hom ≫
      κ1 ◁ ((K.mapComp c1 c2).inv ≫ K.map₂ ε ≫ (K.mapId p).hom) ≫ (ρ_ _).hom)
    (hH : ε ▷ h1 ≫ (λ_ _).hom = (α_ _ _ _).hom ≫ c1 ◁ u2.hom ≫ (α_ _ _ _).inv ≫
      u1.hom ▷ d2 ≫ (α_ _ _ _).hom ≫ h1 ◁ εH ≫ (ρ_ _).hom)
    (hU1 : U1.hom = (α_ _ _ _).inv ≫ v1.hom ▷ K.map h2 ≫
      (α_ _ _ _).hom ≫ κ1 ◁ (K.mapSquare u1).hom ≫ (α_ _ _ _).inv)
    (hU2 : U2.hom = (α_ _ _ _).inv ≫ v2.hom ▷ K.map h1 ≫
      (α_ _ _ _).hom ≫ κ2 ◁ (K.mapSquare u2).hom ≫ (α_ _ _ _).inv)
    (hE : E = (K.mapComp d1 d2).inv ≫ K.map₂ εH ≫ (K.mapId r).hom) :
    ε'' ▷ (κ1 ≫ K.map h1) ≫ (λ_ _).hom = (α_ _ _ _).hom ≫ b1 ◁ U2.hom ≫ (α_ _ _ _).inv ≫
      U1.hom ▷ K.map d2 ≫ (α_ _ _ _).hom ≫ (κ1 ≫ K.map h1) ◁ E ≫ (ρ_ _).hom := by
  subst hE
  rw [hU1, hU2]
  have hH' := aux4_map_sha1 K hH
  refine Eq.trans (b := 𝟙 _ ⊗≫ (ε'' ▷ κ1 ≫ (λ_ _).hom) ▷ K.map h1 ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [hK]
  refine Eq.trans (b := 𝟙 _ ⊗≫ b1 ◁ v2.hom ▷ K.map h1 ⊗≫ v1.hom ▷ K.map c2 ▷ K.map h1 ⊗≫
      κ1 ◁ (((K.mapComp c1 c2).inv ≫ K.map₂ ε ≫ (K.mapId p).hom) ▷ K.map h1 ≫
        (λ_ _).hom) ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [hH']
  refine Eq.trans (b := 𝟙 _ ⊗≫ b1 ◁ v2.hom ▷ K.map h1 ⊗≫
      (v1.hom ▷ (K.map c2 ≫ K.map h1) ≫ (κ1 ≫ K.map c1) ◁ (K.mapSquare u2).hom) ⊗≫
      κ1 ◁ (K.mapSquare u1).hom ▷ K.map d2 ⊗≫
      κ1 ◁ K.map h1 ◁ ((K.mapComp d1 d2).inv ≫ K.map₂ εH ≫ (K.mapId r).hom) ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [← whisker_exchange]
  bicategory

/-- (SHA1) for the composite `KH`. -/
theorem law_sha1 (A B : M) :
    (Sm''.syllepsis.fullTwistIso (K.obj (H.obj A)) (K.obj (H.obj B))).hom ▷
        (compBraided H K).χ.hom.app (A, B) ≫ (λ_ _).hom =
      (α_ _ _ _).hom ≫ _ ◁ ((compBraided H K).u B A).hom ≫ (α_ _ _ _).inv ≫
        ((compBraided H K).u A B).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        (compBraided H K).χ.hom.app (A, B) ◁ (((compBraided H K).mapComp _ _).inv ≫
          (compBraided H K).map₂ (Sm.syllepsis.fullTwistIso A B).hom ≫
          ((compBraided H K).mapId _).hom) ≫ (ρ_ _).hom := by
  refine aux4_core_sha1 K.toPseudofunctor (K.sha1 (H.obj A) (H.obj B)) (H.sha1 A B) rfl rfl ?_
  change (K.map₂Iso (H.mapComp _ _) ≪≫ K.mapComp _ _).inv ≫ K.map₂ (H.map₂ _) ≫
    (K.map₂Iso (H.mapId _) ≪≫ K.mapId _).hom = _
  simp only [Iso.trans_inv, Iso.trans_hom, PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂Iso_hom,
    Category.assoc]
  erw [K.map₂_comp, K.map₂_comp]
  simp only [Category.assoc]

/-- The data of the composite of `H` and `K`: the homomorphism `KH` with `χ_{KH}`, `ι_{KH}` and
the composite cells, satisfying their modification laws and (SHA1). These are the data under
`SymmetricMonoidalHomomorphism.comp`. -/
def compositeData : SymmetricMonoidalHomomorphismData Sm Sm'' where
  toBraidedMonoidalHomomorphismData := compBraided H K
  sha1 := law_sha1 H K

end Symmetric

end SymBicatComp
