import Canon.HigherFusion.FusionTwo.SyllepticCentre.Unit.Pastings

/-!
# Cells of a braided monoidal bicategory over an object

The naturality cells of the associator, the braiding and the unitors, and the hexagonators, respect
the triangles that cancel the unit object.

## Main definitions

* `tensorRightE`, `tensorLeftE`: the tensors of an equivalence with an object.
* `lastInvNat`, `firstInvNat`: the naturality cells of the inverse associator in one variable.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory Checks.MonoidalBicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace Supplements.UnitCentre

section Image

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u₁} [Bicategory.{w₁, v₁} C] (F : B ⥤ᵖ C)
  {a b c d b' c' t : B} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'}
  {y₃ : c' ⟶ d}

/-- The image of a 2-cell between composites of three 1-cells. -/
def mapHex (σ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) :
    F.map x₁ ≫ F.map x₂ ≫ F.map x₃ ≅ F.map y₁ ≫ F.map y₂ ≫ F.map y₃ :=
  whiskerLeftIso (F.map x₁) (F.mapComp x₂ x₃).symm ≪≫ (F.mapComp x₁ (x₂ ≫ x₃)).symm ≪≫
    F.map₂Iso σ ≪≫ F.mapComp y₁ (y₂ ≫ y₃) ≪≫ whiskerLeftIso (F.map y₁) (F.mapComp y₂ y₃)

/-- The image of such a 2-cell respects the images of the triangles. -/
theorem respects_mapHex {σ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃} {p : a ⟶ t} {p₂ : b ⟶ t} {p₃ : c ⟶ t}
    {q : d ⟶ t} {q₂ : b' ⟶ t} {q₃ : c' ⟶ t} {φ₁ : x₁ ≫ p₂ ≅ p} {φ₂ : x₂ ≫ p₃ ≅ p₂}
    {φ₃ : x₃ ≫ q ≅ p₃} {ψ₁ : y₁ ≫ q₂ ≅ p} {ψ₂ : y₂ ≫ q₃ ≅ q₂} {ψ₃ : y₃ ≫ q ≅ q₃}
    (h : Respects (triComp φ₁ (triComp φ₂ φ₃)) (triComp ψ₁ (triComp ψ₂ ψ₃)) σ.hom) :
    Respects (triComp (mapTri F φ₁) (triComp (mapTri F φ₂) (mapTri F φ₃)))
      (triComp (mapTri F ψ₁) (triComp (mapTri F ψ₂) (mapTri F ψ₃))) (mapHex F σ).hom :=
  ((mapTri_triComp F φ₂ φ₃).inverse.whiskerLeft (mapTri F φ₁)).comp
    ((mapTri_triComp F φ₁ (triComp φ₂ φ₃)).inverse.comp (h.map.comp
      ((mapTri_triComp F ψ₁ (triComp ψ₂ ψ₃)).comp
        ((mapTri_triComp F ψ₂ ψ₃).whiskerLeft (mapTri F ψ₁)))))

/-- The image of a 2-cell from a composite to an identity respects the images of the triangles. -/
theorem respects_mapCounit {f : a ⟶ b} {g : b ⟶ a} {p : a ⟶ t} {q : b ⟶ t} {φ : f ≫ q ≅ p}
    {ψ : g ≫ p ≅ q} {ε : g ≫ f ⟶ 𝟙 b} (h : Respects (triComp ψ φ) (λ_ q) ε) :
    Respects (triComp (mapTri F ψ) (mapTri F φ)) (λ_ (F.map q))
      ((F.mapComp g f).inv ≫ F.map₂ ε ≫ (F.mapId b).hom) := by
  refine (Respects.inverse (σ := F.mapComp g f) (mapTri_triComp F ψ φ)).comp (h.map.comp ?_)
  simp [Respects, mapTri]

end Image

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M}

section Tensor

variable {a b c d b' c' t : M}

/-- Tensoring a triangle with an object on the right. -/
theorem mapTri_tensorRightBy {f : a ⟶ b} {p : a ⟶ t} {q : b ⟶ t} (φ : f ≫ q ≅ p) (Z : M) :
    mapTri (HigherFusion.tensorRightBy S Z) φ = tensorTri S φ (λ_ (𝟙 Z)) := by
  ext
  show ((S.tensor.mapComp (f ×ₘ 𝟙 Z) (q ×ₘ 𝟙 Z)).inv ≫
    S.tensor.map₂ (𝟙 (f ≫ q) ×ₘ (λ_ (𝟙 Z)).hom)) ≫ S.tensor.map₂ (φ.hom ×ₘ 𝟙 (𝟙 Z)) = _
  rw [Category.assoc, ← S.tensor.map₂_comp]
  exact congrArg (fun z => _ ≫ S.tensor.map₂ z)
    (Prod.ext (Category.id_comp _) (Category.comp_id _))

/-- Tensoring a triangle with an object on the left. -/
theorem mapTri_tensorLeftBy (Z : M) {f : a ⟶ b} {p : a ⟶ t} {q : b ⟶ t} (φ : f ≫ q ≅ p) :
    mapTri (HigherFusion.tensorLeftBy S Z) φ = tensorTri S (λ_ (𝟙 Z)) φ := by
  ext
  show ((S.tensor.mapComp (𝟙 Z ×ₘ f) (𝟙 Z ×ₘ q)).inv ≫
    S.tensor.map₂ ((ρ_ (𝟙 Z)).hom ×ₘ 𝟙 (f ≫ q))) ≫ S.tensor.map₂ (𝟙 (𝟙 Z) ×ₘ φ.hom) = _
  rw [Category.assoc, ← S.tensor.map₂_comp]
  exact congrArg (fun z => _ ≫ S.tensor.map₂ z)
    (Prod.ext ((Category.comp_id _).trans unitors_equal.symm) (Category.id_comp _))

/-- The tensor with an object on the right of a 2-cell from a composite to an identity. -/
theorem respects_rightCounit {f : a ⟶ b} {g : b ⟶ a} {p : a ⟶ t} {q : b ⟶ t} {φ : f ≫ q ≅ p}
    {ψ : g ≫ p ≅ q} {ε : g ≫ f ⟶ 𝟙 b} (h : Respects (triComp ψ φ) (λ_ q) ε) (Z : M) :
    Respects (triComp (tensorTri S ψ (λ_ (𝟙 Z))) (tensorTri S φ (λ_ (𝟙 Z))))
      (λ_ (S.tensorHom q (𝟙 Z))) ((HigherFusion.rightComp g f Z).inv ≫
        HigherFusion.rightMap₂ ε Z ≫ (S.tensorIdIso b Z).hom) := by
  have h' := respects_mapCounit (HigherFusion.tensorRightBy S Z) h
  have e : ((HigherFusion.tensorRightBy S Z).mapId b).hom = (S.tensorIdIso b Z).hom := by
    show S.tensor.map₂ (𝟙 _) ≫ _ = _
    rw [S.tensor.map₂_id]
    exact Category.id_comp _
  rw [mapTri_tensorRightBy, mapTri_tensorRightBy, e] at h'
  exact h'

/-- The tensor with an object on the left of a 2-cell from a composite to an identity. -/
theorem respects_leftCounit (Z : M) {f : a ⟶ b} {g : b ⟶ a} {p : a ⟶ t} {q : b ⟶ t}
    {φ : f ≫ q ≅ p} {ψ : g ≫ p ≅ q} {ε : g ≫ f ⟶ 𝟙 b} (h : Respects (triComp ψ φ) (λ_ q) ε) :
    Respects (triComp (tensorTri S (λ_ (𝟙 Z)) ψ) (tensorTri S (λ_ (𝟙 Z)) φ))
      (λ_ (S.tensorHom (𝟙 Z) q)) ((HigherFusion.leftComp Z g f).inv ≫
        HigherFusion.leftMap₂ Z ε ≫ (S.tensorIdIso Z b).hom) := by
  have h' := respects_mapCounit (HigherFusion.tensorLeftBy S Z) h
  have e : ((HigherFusion.tensorLeftBy S Z).mapId b).hom = (S.tensorIdIso Z b).hom := by
    show S.tensor.map₂ (𝟙 _) ≫ _ = _
    rw [S.tensor.map₂_id]
    exact Category.id_comp _
  rw [mapTri_tensorLeftBy, mapTri_tensorLeftBy, e] at h'
  exact h'

/-- The tensor with an object on the right of a 2-cell between composites of three 1-cells. -/
theorem respects_tensorRightIso3 {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ b'}
    {y₂ : b' ⟶ c'} {y₃ : c' ⟶ d} {σ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃} {p : a ⟶ t} {p₂ : b ⟶ t}
    {p₃ : c ⟶ t} {q : d ⟶ t} {q₂ : b' ⟶ t} {q₃ : c' ⟶ t} {φ₁ : x₁ ≫ p₂ ≅ p} {φ₂ : x₂ ≫ p₃ ≅ p₂}
    {φ₃ : x₃ ≫ q ≅ p₃} {ψ₁ : y₁ ≫ q₂ ≅ p} {ψ₂ : y₂ ≫ q₃ ≅ q₂} {ψ₃ : y₃ ≫ q ≅ q₃}
    (h : Respects (triComp φ₁ (triComp φ₂ φ₃)) (triComp ψ₁ (triComp ψ₂ ψ₃)) σ.hom) {Z s : M}
    {r r₂ r₃ r₄ s₂ s₃ : Z ⟶ s} {θ₁ : 𝟙 Z ≫ r₂ ≅ r} {θ₂ : 𝟙 Z ≫ r₃ ≅ r₂} {θ₃ : 𝟙 Z ≫ r₄ ≅ r₃}
    {ζ₁ : 𝟙 Z ≫ s₂ ≅ r} {ζ₂ : 𝟙 Z ≫ s₃ ≅ s₂} {ζ₃ : 𝟙 Z ≫ r₄ ≅ s₃}
    (h' : triComp θ₁ (triComp θ₂ θ₃) = triComp ζ₁ (triComp ζ₂ ζ₃)) :
    Respects (triComp (tensorTri S φ₁ θ₁) (triComp (tensorTri S φ₂ θ₂) (tensorTri S φ₃ θ₃)))
      (triComp (tensorTri S ψ₁ ζ₁) (triComp (tensorTri S ψ₂ ζ₂) (tensorTri S ψ₃ ζ₃)))
      (S.tensorRightIso3 σ Z).hom :=
  respects_mapHex S.tensor (x₁ := x₁ ×ₘ 𝟙 Z) (x₂ := x₂ ×ₘ 𝟙 Z) (x₃ := x₃ ×ₘ 𝟙 Z)
    (y₁ := y₁ ×ₘ 𝟙 Z) (y₂ := y₂ ×ₘ 𝟙 Z) (y₃ := y₃ ×ₘ 𝟙 Z) (p := p ×ₘ r) (p₂ := p₂ ×ₘ r₂)
    (p₃ := p₃ ×ₘ r₃) (q := q ×ₘ r₄) (q₂ := q₂ ×ₘ s₂) (q₃ := q₃ ×ₘ s₃)
    (φ₁ := Iso.prod φ₁ θ₁) (φ₂ := Iso.prod φ₂ θ₂) (φ₃ := Iso.prod φ₃ θ₃)
    (ψ₁ := Iso.prod ψ₁ ζ₁) (ψ₂ := Iso.prod ψ₂ ζ₂) (ψ₃ := Iso.prod ψ₃ ζ₃)
    (σ := Iso.prod σ (Iso.refl (𝟙 Z ≫ 𝟙 Z ≫ 𝟙 Z)))
    (Prod.ext h (by
      show Respects (triComp θ₁ (triComp θ₂ θ₃)) (triComp ζ₁ (triComp ζ₂ ζ₃)) (𝟙 _)
      rw [h']
      exact Respects.refl _))

/-- The tensor with an object on the left of a 2-cell between composites of three 1-cells. -/
theorem respects_tensorLeftIso3 {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ b'}
    {y₂ : b' ⟶ c'} {y₃ : c' ⟶ d} {σ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃} {p : a ⟶ t} {p₂ : b ⟶ t}
    {p₃ : c ⟶ t} {q : d ⟶ t} {q₂ : b' ⟶ t} {q₃ : c' ⟶ t} {φ₁ : x₁ ≫ p₂ ≅ p} {φ₂ : x₂ ≫ p₃ ≅ p₂}
    {φ₃ : x₃ ≫ q ≅ p₃} {ψ₁ : y₁ ≫ q₂ ≅ p} {ψ₂ : y₂ ≫ q₃ ≅ q₂} {ψ₃ : y₃ ≫ q ≅ q₃}
    (h : Respects (triComp φ₁ (triComp φ₂ φ₃)) (triComp ψ₁ (triComp ψ₂ ψ₃)) σ.hom) {Z s : M}
    {r r₂ r₃ r₄ s₂ s₃ : Z ⟶ s} {θ₁ : 𝟙 Z ≫ r₂ ≅ r} {θ₂ : 𝟙 Z ≫ r₃ ≅ r₂} {θ₃ : 𝟙 Z ≫ r₄ ≅ r₃}
    {ζ₁ : 𝟙 Z ≫ s₂ ≅ r} {ζ₂ : 𝟙 Z ≫ s₃ ≅ s₂} {ζ₃ : 𝟙 Z ≫ r₄ ≅ s₃}
    (h' : triComp θ₁ (triComp θ₂ θ₃) = triComp ζ₁ (triComp ζ₂ ζ₃)) :
    Respects (triComp (tensorTri S θ₁ φ₁) (triComp (tensorTri S θ₂ φ₂) (tensorTri S θ₃ φ₃)))
      (triComp (tensorTri S ζ₁ ψ₁) (triComp (tensorTri S ζ₂ ψ₂) (tensorTri S ζ₃ ψ₃)))
      (S.tensorLeftIso3 Z σ).hom :=
  respects_mapHex S.tensor (x₁ := 𝟙 Z ×ₘ x₁) (x₂ := 𝟙 Z ×ₘ x₂) (x₃ := 𝟙 Z ×ₘ x₃)
    (y₁ := 𝟙 Z ×ₘ y₁) (y₂ := 𝟙 Z ×ₘ y₂) (y₃ := 𝟙 Z ×ₘ y₃) (p := r ×ₘ p) (p₂ := r₂ ×ₘ p₂)
    (p₃ := r₃ ×ₘ p₃) (q := r₄ ×ₘ q) (q₂ := s₂ ×ₘ q₂) (q₃ := s₃ ×ₘ q₃)
    (φ₁ := Iso.prod θ₁ φ₁) (φ₂ := Iso.prod θ₂ φ₂) (φ₃ := Iso.prod θ₃ φ₃)
    (ψ₁ := Iso.prod ζ₁ ψ₁) (ψ₂ := Iso.prod ζ₂ ψ₂) (ψ₃ := Iso.prod ζ₃ ψ₃)
    (σ := Iso.prod (Iso.refl (𝟙 Z ≫ 𝟙 Z ≫ 𝟙 Z)) σ)
    (Prod.ext (by
      show Respects (triComp θ₁ (triComp θ₂ θ₃)) (triComp ζ₁ (triComp ζ₂ ζ₃)) (𝟙 _)
      rw [h']
      exact Respects.refl _) h)

/-- The tensor of two squares respects tensors of triangles. -/
theorem respects_tensorNat {a b a' b' t c d c' d' s : M} {u : a ⟶ a'} {v : b ⟶ b'} {x : a ⟶ b}
    {x' : a' ⟶ b'} {u₂ : c ⟶ c'} {v₂ : d ⟶ d'} {y : c ⟶ d} {y' : c' ⟶ d'} {n : u ≫ x' ≅ x ≫ v}
    {m : u₂ ≫ y' ≅ y ≫ v₂} {p : a ⟶ t} {q : b ⟶ t} {p' : a' ⟶ t} {q' : b' ⟶ t} {p₂ : c ⟶ s}
    {q₂ : d ⟶ s} {p₂' : c' ⟶ s} {q₂' : d' ⟶ s} {φu : u ≫ p' ≅ p} {φv : v ≫ q' ≅ q} {φx : x ≫ q ≅ p}
    {φx' : x' ≫ q' ≅ p'} {ψu : u₂ ≫ p₂' ≅ p₂} {ψv : v₂ ≫ q₂' ≅ q₂} {ψy : y ≫ q₂ ≅ p₂}
    {ψy' : y' ≫ q₂' ≅ p₂'} (hn : Respects (triComp φu φx') (triComp φx φv) n.hom)
    (hm : Respects (triComp ψu ψy') (triComp ψy ψv) m.hom) :
    Respects (triComp (tensorTri S φu ψu) (tensorTri S φx' ψy'))
      (triComp (tensorTri S φx ψy) (tensorTri S φv ψv)) (S.tensorNat n m).hom :=
  (mapTri_triComp S.tensor (f := u ×ₘ u₂) (g := x' ×ₘ y') (p := p ×ₘ p₂) (q := p' ×ₘ p₂')
    (r := q' ×ₘ q₂') (Iso.prod φu ψu) (Iso.prod φx' ψy')).inverse.comp
    ((Respects.map (F := S.tensor) (f := (u ≫ x') ×ₘ (u₂ ≫ y')) (g := (x ≫ v) ×ₘ (y ≫ v₂))
      (p := p ×ₘ p₂) (q := q' ×ₘ q₂') (respects_prod hn hm)).comp
      (mapTri_triComp S.tensor (f := x ×ₘ y) (g := v ×ₘ v₂) (p := p ×ₘ p₂) (q := q ×ₘ q₂)
        (r := q' ×ₘ q₂') (Iso.prod φx ψy) (Iso.prod φv ψv)))

/-- The tensor with an object on the left of a square that respects a square over an edge. -/
theorem respects_tensorNat_left (Z : M) {a b a' b' t t' : M} {u : a ⟶ a'} {v : b ⟶ b'} {x : a ⟶ b}
    {x' : a' ⟶ b'} {n : u ≫ x' ≅ x ≫ v} {p : a ⟶ t} {q : b ⟶ t} {p' : a' ⟶ t'} {q' : b' ⟶ t'}
    {e : t ⟶ t'} {l : u ≫ p' ≅ p ≫ e} {r : v ≫ q' ≅ q ≫ e} {φ : x ≫ q ≅ p} {φ' : x' ≫ q' ≅ p'}
    (h : Respects (triComp l φ') (triComp (triPost φ e) r) n.hom) :
    Respects (triComp (S.tensorNat (idNat (𝟙 Z)) l) (tensorTri S (λ_ (𝟙 Z)) φ'))
      (triComp (triPost (tensorTri S (λ_ (𝟙 Z)) φ) (S.tensorHom (𝟙 Z) e))
        (S.tensorNat (idNat (𝟙 Z)) r)) (S.tensorNat (idNat (𝟙 Z)) n).hom := by
  have h₀ : Respects (triComp (idNat (𝟙 Z)) (λ_ (𝟙 Z)))
      (triComp (triPost (λ_ (𝟙 Z)) (𝟙 Z)) (idNat (𝟙 Z))) (idNat (𝟙 Z)).hom := by
    simp only [Respects, triComp, triPost, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    bicategory
  exact (respects_tensorNat h₀ h).of_carries
    ((carries_tensorTri_square S _ _).comp (Carries.refl _))
    ((carries_tensorTri_triPost S _ _ _ _).comp (carries_tensorTri_square S _ _))

/-- The unit of the tensor of an adjunction with an identity on the right. -/
theorem tensorAdjunction_unit_right (E : a ≌ b) (Z : M) :
    (S.tensorAdjunction (adj E) (Adjunction.id Z)).unit = (S.whiskerTensorRight E.unit Z).hom := by
  simp only [TensorAssociator.tensorAdjunction, Pseudofunctor.mapAdjunction_unit,
    TensorAssociator.whiskerTensorRight, Iso.trans_hom, Iso.symm_hom]
  exact congrArg (fun z => _ ≫ S.tensor.map₂ z ≫ _) (Prod.ext rfl unitors_inv_equal.symm)

/-- The counit of the tensor of an adjunction with an identity on the right. -/
theorem tensorAdjunction_counit_right (E : a ≌ b) (Z : M) :
    (S.tensorAdjunction (adj E) (Adjunction.id Z)).counit =
      (S.whiskerTensorRight E.counit.symm Z).inv := by
  simp only [TensorAssociator.tensorAdjunction, Pseudofunctor.mapAdjunction_counit,
    TensorAssociator.whiskerTensorRight, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  exact congrArg (fun z => _ ≫ S.tensor.map₂ z ≫ _) (Prod.ext rfl unitors_equal.symm)

/-- The unit of the tensor of an adjunction with an identity on the left. -/
theorem tensorAdjunction_unit_left (Z : M) (E : a ≌ b) :
    (S.tensorAdjunction (Adjunction.id Z) (adj E)).unit = (S.whiskerTensorLeft Z E.unit).hom := by
  simp only [TensorAssociator.tensorAdjunction, Pseudofunctor.mapAdjunction_unit,
    TensorAssociator.whiskerTensorLeft, Iso.trans_hom, Iso.symm_hom]
  exact congrArg (fun z => _ ≫ S.tensor.map₂ z ≫ _) (Prod.ext unitors_inv_equal.symm rfl)

/-- The counit of the tensor of an adjunction with an identity on the left. -/
theorem tensorAdjunction_counit_left (Z : M) (E : a ≌ b) :
    (S.tensorAdjunction (Adjunction.id Z) (adj E)).counit =
      (S.whiskerTensorLeft Z E.counit.symm).inv := by
  simp only [TensorAssociator.tensorAdjunction, Pseudofunctor.mapAdjunction_counit,
    TensorAssociator.whiskerTensorLeft, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  exact congrArg (fun z => _ ≫ S.tensor.map₂ z ≫ _) (Prod.ext unitors_equal.symm rfl)

variable (S) in
/-- An equivalence tensored with an object on the right. -/
abbrev tensorRightE (E : a ≌ b) (Z : M) : S.tensorObj a Z ≌ S.tensorObj b Z where
  hom := S.tensorHom E.hom (𝟙 Z)
  inv := S.tensorHom E.inv (𝟙 Z)
  unit := S.whiskerTensorRight E.unit Z
  counit := (S.whiskerTensorRight E.counit.symm Z).symm
  left_triangle := by
    have h := (S.tensorAdjunction (adj E) (Adjunction.id Z)).left_triangle
    rw [tensorAdjunction_unit_right, tensorAdjunction_counit_right] at h
    exact Iso.ext h

variable (S) in
/-- An equivalence tensored with an object on the left. -/
abbrev tensorLeftE (Z : M) (E : a ≌ b) : S.tensorObj Z a ≌ S.tensorObj Z b where
  hom := S.tensorHom (𝟙 Z) E.hom
  inv := S.tensorHom (𝟙 Z) E.inv
  unit := S.whiskerTensorLeft Z E.unit
  counit := (S.whiskerTensorLeft Z E.counit.symm).symm
  left_triangle := by
    have h := (S.tensorAdjunction (Adjunction.id Z) (adj E)).left_triangle
    rw [tensorAdjunction_unit_left, tensorAdjunction_counit_left] at h
    exact Iso.ext h

/-- The conjugate of the pentagonator is the conjugate of a pentagon of equivalences. -/
theorem conjApp_inv (π : Pentagonator S) (A B C D : M) :
    (π.conjApp A B C D).inv =
      mateC (x₁ := tensorRightE S (assocE S A B C) D) (x₂ := assocE S A (S.tensorObj B C) D)
        (x₃ := tensorLeftE S A (assocE S B C D)) (y₁ := assocE S (S.tensorObj A B) C D)
        (y₂ := assocE S A B (S.tensorObj C D)) (π.app A B C D) := by
  have h₁ : adj (tensorRightE S (assocE S A B C) D) =
      S.tensorAdjunction (S.assocAdjunction A B C) (Adjunction.id D) :=
    Adjunction.ext (tensorAdjunction_unit_right (assocE S A B C) D).symm
      (tensorAdjunction_counit_right (assocE S A B C) D).symm
  have h₂ : adj (tensorLeftE S A (assocE S B C D)) =
      S.tensorAdjunction (Adjunction.id A) (S.assocAdjunction B C D) :=
    Adjunction.ext (tensorAdjunction_unit_left A (assocE S B C D)).symm
      (tensorAdjunction_counit_left A (assocE S B C D)).symm
  unfold mateC
  rw [h₁, h₂]
  rfl

/-- The conjugate of the pentagonator respects triangles. -/
theorem respects_conjApp {π : Pentagonator S} (A B C D : M) {T : M}
    {p₁ : S.tensorObj (S.tensorObj (S.tensorObj A B) C) D ⟶ T}
    {p₂ : S.tensorObj (S.tensorObj A (S.tensorObj B C)) D ⟶ T}
    {p₃ : S.tensorObj A (S.tensorObj (S.tensorObj B C) D) ⟶ T}
    {p₄ : S.tensorObj A (S.tensorObj B (S.tensorObj C D)) ⟶ T}
    {p₅ : S.tensorObj (S.tensorObj A B) (S.tensorObj C D) ⟶ T}
    {φ₁ : S.tensorHom (S.assocApp A B C) (𝟙 D) ≫ p₂ ≅ p₁}
    {φ₂ : S.assocApp A (S.tensorObj B C) D ≫ p₃ ≅ p₂}
    {φ₃ : S.tensorHom (𝟙 A) (S.assocApp B C D) ≫ p₄ ≅ p₃}
    {ψ₁ : S.assocApp (S.tensorObj A B) C D ≫ p₅ ≅ p₁}
    {ψ₂ : S.assocApp A B (S.tensorObj C D) ≫ p₄ ≅ p₅}
    (h : Respects (triComp φ₁ (triComp φ₂ φ₃)) (triComp ψ₁ ψ₂) (π.app A B C D).hom) :
    Respects
      (triComp (invTri (assocE S A B (S.tensorObj C D)) ψ₂)
        (invTri (assocE S (S.tensorObj A B) C D) ψ₁))
      (triComp (triComp (invTri (tensorLeftE S A (assocE S B C D)) φ₃)
        (invTri (assocE S A (S.tensorObj B C) D) φ₂))
        (invTri (tensorRightE S (assocE S A B C) D) φ₁)) (π.conjApp A B C D).inv := by
  rw [conjApp_inv]
  exact respects_mateC (x₁ := tensorRightE S (assocE S A B C) D)
    (x₂ := assocE S A (S.tensorObj B C) D) (x₃ := tensorLeftE S A (assocE S B C D))
    (y₁ := assocE S (S.tensorObj A B) C D) (y₂ := assocE S A B (S.tensorObj C D)) h

/-- The identity cell of the identity respects unit triangles. -/
theorem respects_idUnit (Z : M) :
    Respects (triComp (λ_ (𝟙 Z)) (λ_ (𝟙 Z))) (λ_ (𝟙 Z)) (λ_ (𝟙 Z)).hom := by
  simp only [Respects, triComp, Iso.trans_hom, whiskerLeftIso_hom]
  bicategory

/-- The tensor with an object on the right of the triangle at an inverse. -/
theorem tensorTri_invTri_right (E : a ≌ b) {p : a ⟶ t} {q : b ⟶ t} (φ : E.hom ≫ q ≅ p) (Z : M) :
    tensorTri S (invTri E φ) (λ_ (𝟙 Z)) =
      invTri (tensorRightE S E Z) (tensorTri S φ (λ_ (𝟙 Z))) := by
  refine eq_invTri (E := tensorRightE S E Z) (φ := tensorTri S φ (λ_ (𝟙 Z))) ?_
  have h := respects_mapCounit S.tensor (a := (a, Z)) (b := (b, Z)) (t := (t, Z))
    (f := E.hom ×ₘ 𝟙 Z) (g := E.inv ×ₘ 𝟙 Z) (p := p ×ₘ 𝟙 Z) (q := q ×ₘ 𝟙 Z)
    (φ := Iso.prod φ (λ_ (𝟙 Z))) (ψ := Iso.prod (invTri E φ) (λ_ (𝟙 Z)))
    (ε := E.counit.hom ×ₘ (λ_ (𝟙 Z)).hom) (respects_prod (respects_counit E φ) (respects_idUnit Z))
  have e : (tensorRightE S E Z).counit.hom = (S.tensor.mapComp (E.inv ×ₘ 𝟙 Z) (E.hom ×ₘ 𝟙 Z)).inv ≫
      S.tensor.map₂ (E.counit.hom ×ₘ (λ_ (𝟙 Z)).hom) ≫ (S.tensor.mapId (b, Z)).hom :=
    Category.assoc _ _ _
  rw [e]
  exact h

/-- The tensor with an object on the left of the triangle at an inverse. -/
theorem tensorTri_invTri_left (Z : M) (E : a ≌ b) {p : a ⟶ t} {q : b ⟶ t} (φ : E.hom ≫ q ≅ p) :
    tensorTri S (λ_ (𝟙 Z)) (invTri E φ) =
      invTri (tensorLeftE S Z E) (tensorTri S (λ_ (𝟙 Z)) φ) := by
  refine eq_invTri (E := tensorLeftE S Z E) (φ := tensorTri S (λ_ (𝟙 Z)) φ) ?_
  have h := respects_mapCounit S.tensor (a := (Z, a)) (b := (Z, b)) (t := (Z, t))
    (f := 𝟙 Z ×ₘ E.hom) (g := 𝟙 Z ×ₘ E.inv) (p := 𝟙 Z ×ₘ p) (q := 𝟙 Z ×ₘ q)
    (φ := Iso.prod (λ_ (𝟙 Z)) φ) (ψ := Iso.prod (λ_ (𝟙 Z)) (invTri E φ))
    (ε := (λ_ (𝟙 Z)).hom ×ₘ E.counit.hom) (respects_prod (respects_idUnit Z) (respects_counit E φ))
  have e : (tensorLeftE S Z E).counit.hom = (S.tensor.mapComp (𝟙 Z ×ₘ E.inv) (𝟙 Z ×ₘ E.hom)).inv ≫
      S.tensor.map₂ ((λ_ (𝟙 Z)).hom ×ₘ E.counit.hom) ≫ (S.tensor.mapId (Z, b)).hom :=
    Category.assoc _ _ _
  rw [e]
  exact h

end Tensor

section Associator

variable (S) in
/-- The naturality cell of the inverse associator at a 1-cell in the last variable. -/
def lastInvNat (X Y : M) {Z Z' : M} (f : Z ⟶ Z') :
    S.tensorHom (𝟙 X) (S.tensorHom (𝟙 Y) f) ≫ S.assocInvApp X Y Z' ≅
      S.assocInvApp X Y Z ≫ S.tensorHom (𝟙 (S.tensorObj X Y)) f :=
  S.assocInvNat (𝟙 X) (𝟙 Y) f ≪≫
    whiskerLeftIso (S.assocInvApp X Y Z) (S.tensorHomIso (S.tensorIdIso X Y) (Iso.refl f))

variable (S) in
/-- The naturality cell of the inverse associator at a 1-cell in the first variable. -/
def firstInvNat {X X' : M} (f : X ⟶ X') (Y Z : M) :
    S.tensorHom f (𝟙 (S.tensorObj Y Z)) ≫ S.assocInvApp X' Y Z ≅
      S.assocInvApp X Y Z ≫ S.tensorHom (S.tensorHom f (𝟙 Y)) (𝟙 Z) :=
  whiskerRightIso (S.tensorHomIso (Iso.refl f) (S.tensorIdIso Y Z).symm) (S.assocInvApp X' Y Z) ≪≫
    S.assocInvNat f (𝟙 Y) (𝟙 Z)

/-- Inverse squares with their legs replaced. -/
theorem isInverseSquare_legs {B : Type u} [Bicategory.{w, v} B] {a b p q : B} {u u' : a ⟶ p}
    {x' : p ⟶ q} {x : a ⟶ b} {v v' : b ⟶ q} {y : b ⟶ a} {y' : q ⟶ p} {η : 𝟙 a ≅ x ≫ y}
    {η' : 𝟙 p ≅ x' ≫ y'} {n : u ≫ x' ≅ x ≫ v} {Z : v ≫ y' ≅ y ≫ u} {n' : u' ≫ x' ≅ x ≫ v'}
    {Z' : v' ≫ y' ≅ y ≫ u'} (h : IsInverseSquare η η' n Z) (e : u ≅ u') {f : v ≅ v'}
    (hn : LegsComm n n' e.hom f.hom) (hZ : LegsComm Z Z' f.hom e.hom) :
    IsInverseSquare η η' n' Z' :=
  SquareComm.of_legsComm_iso e e (by simp [LegsComm, idNat]) (hn.pasteNat hZ) h

/-- The identities of `lastInvNat` replace tensors of identities. -/
theorem legsComm_lastInvNat (X Y : M) {Z Z' : M} (f : Z ⟶ Z') :
    LegsComm (S.assocInvNat (𝟙 X) (𝟙 Y) f) (lastInvNat S X Y f) (Iso.refl _).hom
      (S.tensorHomIso (S.tensorIdIso X Y) (Iso.refl f)).hom := by
  unfold LegsComm lastInvNat
  rw [Iso.refl_hom, id_whiskerRight, Iso.trans_hom, whiskerLeftIso_hom]
  exact Category.id_comp _

/-- The identities of `firstInvNat` replace tensors of identities. -/
theorem legsComm_firstInvNat {X X' : M} (f : X ⟶ X') (Y Z : M) :
    LegsComm (S.assocInvNat f (𝟙 Y) (𝟙 Z)) (firstInvNat S f Y Z)
      (S.tensorHomIso (Iso.refl f) (S.tensorIdIso Y Z)).hom (Iso.refl _).hom := by
  have e : (S.tensorHomIso (Iso.refl f) (S.tensorIdIso Y Z) ≪≫
      S.tensorHomIso (Iso.refl f) (S.tensorIdIso Y Z).symm).hom = 𝟙 _ := by
    rw [← tensorHomIso_trans, Iso.refl_trans, Iso.self_symm_id, tensorHomIso_refl, Iso.refl_hom]
  unfold LegsComm firstInvNat
  rw [Iso.trans_hom, whiskerRightIso_hom, Iso.refl_hom, Bicategory.whiskerLeft_id,
    ← comp_whiskerRight_assoc, ← Iso.trans_hom, e, id_whiskerRight, Category.id_comp,
    Category.comp_id]

/-- The naturality cells of the inverse associator are inverse squares. -/
theorem isInverseSquare_lastNat (X Y : M) {Z Z' : M} (f : Z ⟶ Z') :
    IsInverseSquare (assocE S X Y Z).unit (assocE S X Y Z').unit (lastNat S X Y f)
      (lastInvNat S X Y f) := by
  have s := legsComm_lastNat S f (Iso.refl (𝟙 X)) (Iso.refl (𝟙 Y))
  simp only [tensorHomIso_refl, Iso.refl_trans] at s
  exact isInverseSquare_legs (S.assocUnitIso_squareComm (𝟙 X) (𝟙 Y) f) _ s
    (legsComm_lastInvNat X Y f)

/-- The same in the first variable. -/
theorem isInverseSquare_firstNat {X X' : M} (f : X ⟶ X') (Y Z : M) :
    IsInverseSquare (assocE S X Y Z).unit (assocE S X' Y Z).unit (firstNat S f Y Z)
      (firstInvNat S f Y Z) := by
  have s := legsComm_firstNat S f (Iso.refl (𝟙 Y)) (Iso.refl (𝟙 Z))
  simp only [tensorHomIso_refl, Iso.refl_trans] at s
  exact isInverseSquare_legs (S.assocUnitIso_squareComm f (𝟙 Y) (𝟙 Z)) _ s
    (legsComm_firstInvNat f Y Z)

end Associator

section Braiding

variable {β : Braiding S}

/-- The naturality cells of the braiding respect 2-cells between the legs. -/
theorem legsComm_bNat (β : Braiding S) {X Y X' Y' : M} {f f₂ : X ⟶ X'} {g g₂ : Y ⟶ Y'}
    (s : f ≅ f₂) (r : g ≅ g₂) :
    LegsComm (β.bNat f g) (β.bNat f₂ g₂) (S.tensorHomIso s r).hom (S.tensorHomIso r s).hom :=
  β.hom.naturality_naturality (f := f ×ₘ g) (g := f₂ ×ₘ g₂) (s.hom ×ₘ r.hom)

/-- The braiding is natural with respect to a pair of squares. -/
theorem bNat_squareComm (β : Braiding S) {a b a' b' c d c' d' : M} {u : a ⟶ a'} {v : b ⟶ b'}
    {x : a ⟶ b} {x' : a' ⟶ b'} {u₂ : c ⟶ c'} {v₂ : d ⟶ d'} {y : c ⟶ d} {y' : c' ⟶ d'}
    (σ : u ≫ x' ≅ x ≫ v) (τ : u₂ ≫ y' ≅ y ≫ v₂) :
    SquareComm (pasteNat (S.tensorNat σ τ) (β.bNat v v₂)) (pasteNat (β.bNat u u₂) (S.tensorNat τ σ))
      (β.bNat x y).hom (β.bNat x' y').hom := by
  have e₀ {p q r : M × M} (f : p ⟶ q) (g : q ⟶ r) :
      ((Bicategory.Prod.swap M M).toPseudofunctor.comp S.tensor).mapComp f g =
        S.tensor.mapComp (f.2 ×ₘ f.1) (g.2 ×ₘ g.1) := by
    ext
    show S.tensor.map₂ (𝟙 _) ≫ _ = _
    rw [S.tensor.map₂_id]
    exact Category.id_comp _
  have e : ((Bicategory.Prod.swap M M).toPseudofunctor.comp S.tensor).mapSquare (p := u ×ₘ u₂)
      (q := v ×ₘ v₂) (x := x ×ₘ y) (x' := x' ×ₘ y') (Iso.prod σ τ) = S.tensorNat τ σ := by
    unfold Pseudofunctor.mapSquare
    rw [e₀, e₀]
    rfl
  have h := Pseudofunctor.StrongTrans.naturality_squareComm β.hom (u := u ×ₘ u₂) (v := v ×ₘ v₂)
    (x := x ×ₘ y) (x' := x' ×ₘ y') (Iso.prod σ τ)
  rw [e] at h
  exact h

/-- The hexagonator `R` is natural in its first variable. -/
theorem hexR_first (H : Hexagonators β) {A A' : M} (f : A ⟶ A') (B C : M) :
    SquareComm
      (pasteNat (firstNat S f B C)
        (pasteNat (β.bNat f (𝟙 (S.tensorObj B C))) (lastNat S B C f)))
      (pasteNat (S.tensorNat (β.bNat f (𝟙 B)) (idNat (𝟙 C)))
        (pasteNat (S.assocNat (𝟙 B) f (𝟙 C)) (S.tensorNat (idNat (𝟙 B)) (β.bNat f (𝟙 C)))))
      (H.hexR A B C).hom (H.hexR A' B C).hom := by
  have s₁ := legsComm_firstNat S f (Iso.refl (𝟙 B)) (Iso.refl (𝟙 C))
  have s₂ := legsComm_bNat β (Iso.refl f) (S.tensorIdIso B C)
  have s₃ := legsComm_lastNat S f (Iso.refl (𝟙 B)) (Iso.refl (𝟙 C))
  simp only [tensorHomIso_refl, Iso.refl_trans] at s₁ s₂ s₃
  exact SquareComm.of_legsComm_iso (Iso.refl _) (Iso.refl _) (s₁.pasteNat (s₂.pasteNat s₃))
    (LegsComm.refl _) (H.hexR_naturality f (𝟙 B) (𝟙 C))

/-- The hexagonator `S` is natural in its last variable. -/
theorem hexS_last (H : Hexagonators β) (A B : M) {C C' : M} (f : C ⟶ C') :
    SquareComm
      (pasteNat (lastInvNat S A B f)
        (pasteNat (β.bNat (𝟙 (S.tensorObj A B)) f) (firstInvNat S f A B)))
      (pasteNat (S.tensorNat (idNat (𝟙 A)) (β.bNat (𝟙 B) f))
        (pasteNat (S.assocInvNat (𝟙 A) f (𝟙 B)) (S.tensorNat (β.bNat (𝟙 A) f) (idNat (𝟙 B)))))
      (H.hexS A B C).hom (H.hexS A B C').hom :=
  SquareComm.of_legsComm_iso (Iso.refl _) (Iso.refl _)
    ((legsComm_lastInvNat A B f).pasteNat ((legsComm_bNat β (S.tensorIdIso A B)
      (Iso.refl f)).pasteNat (legsComm_firstInvNat f A B)))
    (LegsComm.refl _) (H.hexS_naturality (𝟙 A) (𝟙 B) f)

/-- The interchange of `f` and `g` respects a triangle at `g`. -/
theorem respects_interchange {X X' Y Y' Y'' : M} (f : X ⟶ X') {g : Y ⟶ Y'} {q : Y' ⟶ Y''}
    {p : Y ⟶ Y''} (θ : g ≫ q ≅ p) :
    Respects
      (triComp (S.tensorNat (idNat f) (idNat p).symm) (tensorTri S (λ_ (𝟙 X')) θ))
      (triComp (triPost (tensorTri S (λ_ (𝟙 X)) θ) (S.tensorHom f (𝟙 Y'')))
        (S.tensorNat (idNat f) (idNat q).symm))
      (S.tensorInterchange f g).hom := by
  have h₁ : Respects (triComp (idNat f) (λ_ (𝟙 X'))) (triComp (triPost (λ_ (𝟙 X)) f) (idNat f))
      (ρ_ f ≪≫ (λ_ f).symm).hom := by
    simp only [Respects, triComp, triPost, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    bicategory
  have h₂ : Respects (triComp (idNat p).symm θ) (triComp (triPost θ (𝟙 Y'')) (idNat q).symm)
      (λ_ g ≪≫ (ρ_ g).symm).hom := by
    simp only [Respects, triComp, triPost, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv]
    bicategory
  have h := (mapTri_triComp S.tensor (f := f ×ₘ 𝟙 Y) (g := 𝟙 X' ×ₘ g)
      (p := (𝟙 X ≫ f) ×ₘ (p ≫ 𝟙 Y'')) (q := 𝟙 X' ×ₘ p) (r := 𝟙 X' ×ₘ q)
      (Iso.prod (idNat f) (idNat p).symm) (Iso.prod (λ_ (𝟙 X')) θ)).inverse.comp
    ((Respects.map (F := S.tensor) (f := (f ≫ 𝟙 X') ×ₘ (𝟙 Y ≫ g)) (g := (𝟙 X ≫ f) ×ₘ (g ≫ 𝟙 Y'))
      (p := (𝟙 X ≫ f) ×ₘ (p ≫ 𝟙 Y'')) (q := 𝟙 X' ×ₘ q) (respects_prod h₁ h₂)).comp
      (mapTri_triComp S.tensor (f := 𝟙 X ×ₘ g) (g := f ×ₘ 𝟙 Y') (p := (𝟙 X ≫ f) ×ₘ (p ≫ 𝟙 Y''))
        (q := (𝟙 X ≫ f) ×ₘ (q ≫ 𝟙 Y'')) (r := 𝟙 X' ×ₘ q)
        (Iso.prod (triPost (λ_ (𝟙 X)) f) (triPost θ (𝟙 Y''))) (Iso.prod (idNat f) (idNat q).symm)))
  exact Respects.of_carries (σ := (S.tensorInterchange f g).hom) h
    ((carries_tensorTri_square S _ _).comp (Carries.refl _))
    ((carries_tensorTri_triPost S _ _ _ _).comp (carries_tensorTri_square S _ _))

end Braiding

section Unit

variable {U : TensorUnit S} (ν : TwoUnitors U)

/-- The inverse of the 2-unitor `ρ` is natural in its first variable. -/
theorem right_first {X X' : M} (f : X ⟶ X') (Y : M) :
    SquareComm
      (pasteNat (firstNat S f Y U.unit) (S.tensorNat (idNat f) (idNat (U.rApp Y)).symm))
      (U.rNat (S.tensorHom f (𝟙 Y))) (ν.rightApp X Y).hom (ν.rightApp X' Y).hom := by
  have s₁ := legsComm_firstNat S f (Iso.refl (𝟙 Y)) (Iso.refl (𝟙 U.unit))
  have s₂ := legsComm_tensorNat S (legsComm_refl (idNat f)) (legsComm_rNat_id Y (U := U))
  simp only [tensorHomIso_refl, Iso.refl_trans] at s₁ s₂
  exact SquareComm.of_legsComm_iso (Iso.refl _) (Iso.refl _) (s₁.pasteNat s₂) (LegsComm.refl _)
    (ν.right_naturality f (𝟙 Y))

variable {ν}

/-- The cell `ρ` is natural in its first variable. -/
theorem respects_right_first {X X' : M} (f : X ⟶ X') (Y : M) :
    Respects
      (triComp (U.rNat (S.tensorHom f (𝟙 Y))) (ν.rightApp X' Y))
      (triComp (triPost (ν.rightApp X Y) (S.tensorHom f (𝟙 Y)))
        (S.tensorNat (idNat f) (idNat (U.rApp Y)).symm))
      (firstNat S f Y U.unit).hom := by
  have h := right_first ν f Y
  unfold SquareComm at h
  unfold Respects
  simp only [triComp, triPost, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, h]
  simp [pasteNat]

/-- The cell `ρ` is natural in its second variable. -/
theorem respects_right_second (X : M) {Y Y' : M} (f : Y ⟶ Y') :
    Respects
      (triComp (U.rNat (S.tensorHom (𝟙 X) f)) (ν.rightApp X Y'))
      (triComp (triPost (ν.rightApp X Y) (S.tensorHom (𝟙 X) f))
        (S.tensorNat (idNat (𝟙 X)) (U.rNat f)))
      (S.assocNat (𝟙 X) f (𝟙 U.unit)).hom := by
  have h := ν.right_naturality (𝟙 X) f
  unfold Respects
  simp only [triComp, triPost, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, h]
  simp [pasteNat]

/-- The unit equation with the unit in the last place, over plain cells. -/
theorem respects_of_prism₄ {B : Type u} [Bicategory.{w, v} B] {a b c d e s t : B} {x₁ : a ⟶ b}
    {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ e} {y₂ : e ⟶ d} {π : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂} {k : s ⟶ t}
    {p₁ : a ⟶ s} {p₂ : b ⟶ t} {p₃ : c ⟶ t} {p₄ : d ⟶ t} {p₅ p₅' : e ⟶ s} {φ₁ : x₁ ≫ p₂ ≅ p₁ ≫ k}
    {φ₂ : x₂ ≫ p₃ ≅ p₂} {φ₃ : x₃ ≫ p₄ ≅ p₃} {ψ₁ : y₁ ≫ p₅ ≅ p₁} {i : p₅ ≅ p₅'}
    {n : p₅' ≫ k ≅ y₂ ≫ p₄}
    (h : φ₁.inv ⊗≫ x₁ ◁ φ₂.inv ⊗≫ (x₁ ≫ x₂) ◁ φ₃.inv ⊗≫ 𝟙 (x₁ ≫ x₂ ≫ x₃ ≫ p₄) =
      ψ₁.inv ▷ k ⊗≫ y₁ ◁ (i.hom ▷ k ≫ n.hom) ⊗≫ π.inv ▷ p₄ ⊗≫ 𝟙 (x₁ ≫ x₂ ≫ x₃ ≫ p₄)) :
    Respects (triComp φ₁ (triComp φ₂ φ₃))
      (triComp (triPost ψ₁ k) (whiskerRightIso i k ≪≫ n).symm) π.hom := by
  have h' : (triComp φ₁ (triComp φ₂ φ₃)).inv =
      (triComp (triPost ψ₁ k) (whiskerRightIso i k ≪≫ n).symm).inv ≫ π.inv ▷ p₄ := by
    simp only [triComp, triPost, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, whiskerLeftIso_inv,
      whiskerRightIso_inv, whiskerRightIso_hom]
    refine Eq.trans ?_ ((congrArg (fun z => z ⊗≫ 𝟙 ((x₁ ≫ x₂ ≫ x₃) ≫ p₄)) h).trans ?_) <;>
      bicategory
  unfold Respects
  rw [← cancel_mono (triComp φ₁ (triComp φ₂ φ₃)).inv, Iso.hom_inv_id, h']
  simp

/-- The unit equation with the unit in the last place. -/
theorem unitPrism₄_respects {π : Pentagonator S} (h : ν.UnitPrism₄ π) (A B C : M) :
    Respects
      (triComp (U.rNat (S.assocApp A B C))
        (triComp (ν.rightApp A (S.tensorObj B C)) (tensorTri S (λ_ (𝟙 A)) (ν.rightApp B C))))
      (triComp (triPost (ν.rightApp (S.tensorObj A B) C) (S.assocApp A B C))
        (lastNat S A B (U.rApp C)).symm)
      (π.app A B C U.unit).hom :=
  respects_of_prism₄ (h A B C)

variable (U)

/-- A triangle tensored with the unit is carried along the right unitor to the triangle. -/
theorem carries_rNat {a b t : M} {x : a ⟶ b} {h : a ⟶ t} {h' : b ⟶ t} (k : x ≫ h' ≅ h) :
    Carries (triPost (tensorTri S k (λ_ (𝟙 U.unit))) (U.rApp t)) (overEdge (U.rNat x) k)
      (U.rNat h') (U.rNat h) := by
  have h₀ := respects_naturality U.rightUnitor.hom k
  rw [mapTri_tensorRightBy] at h₀
  have e' : mapTri (Pseudofunctor.id M) k = k := Iso.ext (Category.id_comp k.hom)
  have h₁ : (U.rNat x).hom ▷ h' ≫ (α_ (U.rApp a) x h').hom ≫ U.rApp a ◁ k.hom ≫ (U.rNat h).inv =
      (α_ _ _ _).hom ≫ S.tensorHom x (𝟙 U.unit) ◁ (U.rNat h').inv ≫ (α_ _ _ _).inv ≫
        (tensorTri S k (λ_ (𝟙 U.unit))).hom ▷ U.rApp t := by
    rw [← congrArg Iso.hom e']
    exact h₀
  have h₂ : (U.rNat x).hom ▷ h' ≫ (α_ (U.rApp a) x h').hom ≫ U.rApp a ◁ k.hom =
      (α_ _ _ _).hom ≫ S.tensorHom x (𝟙 U.unit) ◁ (U.rNat h').inv ≫ (α_ _ _ _).inv ≫
        (tensorTri S k (λ_ (𝟙 U.unit))).hom ▷ U.rApp t ≫ (U.rNat h).hom := by
    rw [← cancel_mono (U.rNat h).inv]
    simpa using h₁
  simp only [Carries, triPost, overEdge, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, h₂]
  simp

/-- The tensor with the unit of a square that respects triangles, followed by the right unitor. -/
theorem respects_tensorNat_unit {a b a' b' t : M} {u : a ⟶ a'} {v : b ⟶ b'} {x : a ⟶ b}
    {x' : a' ⟶ b'} {n : u ≫ x' ≅ x ≫ v} {p : a ⟶ t} {q : b ⟶ t} {p' : a' ⟶ t} {q' : b' ⟶ t}
    {φu : u ≫ p' ≅ p} {φv : v ≫ q' ≅ q} {φx : x ≫ q ≅ p} {φx' : x' ≫ q' ≅ p'}
    (h : Respects (triComp φu φx') (triComp φx φv) n.hom) :
    Respects (triComp (overEdge (U.rNat u) φu) (overEdge (U.rNat x') φx'))
      (triComp (overEdge (U.rNat x) φx) (overEdge (U.rNat v) φv))
      (S.tensorNat n (idNat (𝟙 U.unit))).hom := by
  have h₀ : Respects (triComp (λ_ (𝟙 U.unit)) (λ_ (𝟙 U.unit)))
      (triComp (λ_ (𝟙 U.unit)) (λ_ (𝟙 U.unit))) (idNat (𝟙 U.unit)).hom := by
    simp only [Respects, triComp, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
    bicategory
  have h₁ := (respects_tensorNat h h₀).post (U.rApp t)
  simp only [triPost_triComp] at h₁
  exact h₁.of_carries ((carries_rNat U _).comp (carries_rNat U _))
    ((carries_rNat U _).comp (carries_rNat U _))

end Unit

end Supplements.UnitCentre
