import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Robust

/-!
# Bending the first letter of a path

A path out of a list beginning with a letter of a pair is bent to a path out of the rest of the
list by inserting a pair and putting the partner in front. By the zigzag a 2-cell between paths is
determined by the bent one, and a robust cell is bent to a robust one.

## Main results

* `CobordismLow.eq_of_bendFst`, `CobordismLow.eq_of_bendSnd`: bending is injective on cells.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory SymmetricMonoidalComputad

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- A 2-cell out of a product is determined by its image in front of which a pair is inserted, if
the zigzag of the insertion and a natural removal is trivial. -/
theorem eq_of_whiskerLeft_tensorLeft {x y X Y : M} {H : X ⟶ tensorObj y (tensorObj x X)}
    {E₀ : tensorObj x (tensorObj y (tensorObj x X)) ⟶ tensorObj x X}
    {E₁ : tensorObj x (tensorObj y Y) ⟶ Y}
    (s : ∀ h : tensorObj x X ⟶ Y,
      BicatSquare E₀ E₁ (tensorHom (𝟙 x) (tensorHom (𝟙 y) h)) h)
    (hs : ∀ {h h' : tensorObj x X ⟶ Y} (ζ : h ⟶ h'), BicatSquare.IsNatural (s h) (s h')
      (tensorHom₂ (𝟙 (𝟙 x)) (tensorHom₂ (𝟙 (𝟙 y)) ζ)) ζ)
    (Z : tensorHom (𝟙 x) H ≫ E₀ ≅ 𝟙 _) {f g : tensorObj x X ⟶ Y} {κ κ' : f ⟶ g}
    (h : H ◁ tensorHom₂ (𝟙 (𝟙 y)) κ = H ◁ tensorHom₂ (𝟙 (𝟙 y)) κ') : κ = κ' := by
  set P := tensorHom (𝟙 x) H
  have h₁ : P ◁ tensorHom₂ (𝟙 (𝟙 x)) (tensorHom₂ (𝟙 (𝟙 y)) κ) =
      P ◁ tensorHom₂ (𝟙 (𝟙 x)) (tensorHom₂ (𝟙 (𝟙 y)) κ') := by
    rw [← cancel_mono (compTensorLeft x H (tensorHom (𝟙 y) g)).hom,
      HomFunctor.compTensorLeft_natural_right, HomFunctor.compTensorLeft_natural_right, h]
  have key : ∀ ζ : f ⟶ g, P ◁ E₀ ◁ ζ = P ◁ (s f).inv ≫ (α_ P _ E₁).inv ≫
      (P ◁ tensorHom₂ (𝟙 (𝟙 x)) (tensorHom₂ (𝟙 (𝟙 y)) ζ)) ▷ E₁ ≫ (α_ P _ E₁).hom ≫
        P ◁ (s g).hom := by
    intro ζ
    have hn := hs ζ
    simp only [BicatSquare.IsNatural] at hn
    rw [whisker_assoc]
    simp [← Bicategory.whiskerLeft_comp, hn]
  have h₂ : P ◁ E₀ ◁ κ = P ◁ E₀ ◁ κ' := by rw [key, key, h₁]
  have h₃ : (P ≫ E₀) ◁ κ = (P ≫ E₀) ◁ κ' := by rw [comp_whiskerLeft, comp_whiskerLeft, h₂]
  have h₄ : 𝟙 _ ◁ κ = 𝟙 _ ◁ κ' := by
    rw [← cancel_epi (Z.hom ▷ f), ← whisker_exchange, ← whisker_exchange, h₃]
  simpa using h₄

variable {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)} {L L' : List O}

/-- The path bent at a first letter `a`. -/
@[reducible]
def bendFst (p : Layers (ElbowLayer a b) (a :: L) L') : Layers (ElbowLayer a b) L (b :: L') :=
  .cons (.of (.coev L)) (.cons (.swap a b L) (p.lift b))

/-- The path bent at a first letter `b`. -/
@[reducible]
def bendSnd (p : Layers (ElbowLayer a b) (b :: L) L') : Layers (ElbowLayer a b) L (a :: L') :=
  .cons (.of (.coev L)) (p.lift a)

/-- A cell bent at a first letter `a`. -/
abbrev bendFstIso {p q : Layers (ElbowLayer a b) (a :: L) L'}
    (κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)) :
    (bendFst p).eval obj (ElbowLayer.eval obj e c) ≅
      (bendFst q).eval obj (ElbowLayer.eval obj e c) :=
  whiskerLeftIso _ (whiskerLeftIso _ (Layers.liftIso obj (ElbowLayer.eval obj e c) b κ))

/-- A cell bent at a first letter `b`. -/
abbrev bendSndIso {p q : Layers (ElbowLayer a b) (b :: L) L'}
    (κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)) :
    (bendSnd p).eval obj (ElbowLayer.eval obj e c) ≅
      (bendSnd q).eval obj (ElbowLayer.eval obj e c) :=
  whiskerLeftIso _ (Layers.liftIso obj (ElbowLayer.eval obj e c) a κ)

/-- The zigzag on the second letter with the pair inserted behind it, as moves. -/
def zigzagBehindMove (a b : O) (L : List O) :
    ElbowMove a b
      (.cons (.cons b (.of (.coev L)))
        (.cons (.swap b a (b :: L)) (.single (.of (.ev (b :: L))))))
      (.nil _) :=
  .trans
    (.prepend _ (.prepend _
      (.symm (.append (.lift a (.ofMove (.involution b b L))) (.single (.of (.ev (b :: L))))))))
    (.trans
      (.append (.slideCoev b L) (.cons (.cons a (.swap b b L)) (.single (.of (.ev (b :: L))))))
      (.trans
        (.prepend _
          (.trans
            (.symm (.append (.ofMove (.involution a b (b :: L)))
              (.cons (.cons a (.swap b b L)) (.single (.of (.ev (b :: L)))))))
            (.prepend _ (.slideEv b L))))
        (.zigzagSnd L)))

variable (d : ElbowIsos obj a b e c)

include d in
/-- A cell is determined by the cell bent at a first letter `a`. -/
theorem eq_of_bendFst {p q : Layers (ElbowLayer a b) (a :: L) L'}
    {κ κ' : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)}
    (h : bendFstIso κ = bendFstIso κ') : κ = κ' := by
  ext
  refine eq_of_whiskerLeft_tensorLeft
    (H := coevHead c (nest obj L) ≫ swapHead (obj a) (obj b) (nest obj L))
    (fun k => evHeadNat e k) (fun ζ => evHeadNat_natural e ζ)
    (whiskerRightIso (compTensorLeft (obj a) _ _).symm _ ≪≫ α_ _ _ _ ≪≫ d.zigzagFst L) ?_
  have h' := congrArg Iso.hom h
  simp only [bendFstIso, Layers.liftIso, whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeft_comp, cancel_epi, cancel_mono] at h'
  exact (comp_whiskerLeft _ _ _).trans
    ((congrArg (fun t => _ ≫ t ≫ _) h').trans (comp_whiskerLeft _ _ _).symm)

include d in
/-- A cell is determined by the cell bent at a first letter `b`. -/
theorem eq_of_bendSnd {p q : Layers (ElbowLayer a b) (b :: L) L'}
    {κ κ' : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)}
    (h : bendSndIso κ = bendSndIso κ') : κ = κ' := by
  ext
  refine eq_of_whiskerLeft_tensorLeft (H := coevHead c (nest obj L))
    (E₀ := swapHead (obj b) (obj a) (nest obj (b :: L)) ≫ evHead e (nest obj (b :: L)))
    (E₁ := swapHead (obj b) (obj a) (nest obj L') ≫ evHead e (nest obj L'))
    (fun k => BicatSquare.paste (swapHeadNat (𝟙 (obj b)) (𝟙 (obj a)) k) (evHeadNat e k))
    (fun ζ => (swapHeadNat_natural (𝟙 _) (𝟙 _) ζ).paste (evHeadNat_natural e ζ))
    (whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _).symm) ≪≫ (zigzagBehindMove a b L).eval d) ?_
  have h' := congrArg Iso.hom h
  simp only [bendSndIso, Layers.liftIso, whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeft_comp, cancel_epi, cancel_mono] at h'
  exact h'

end CobordismLow
