/-
The slide past pants commutes with their associativity.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Heads
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Passage.ZigzagFst
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Passage.Zigzag

/-!
# Slides past associated pants

A factor passes the pants at the head by the slide.  Passing the pants applied twice it passes
their associativity: it passes the pentagonator on inverse associators, the squares of these
associators and every 2-cell between tensored 1-morphisms.

## Main results

* `Push.Forest.isNatural_pass_pentagonatorInv`: a factor passes the inverse pentagonator.
* `Push.Forest.isNatural_pass_pantsAssoc`: a factor passes the associativity of pants.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData SymmetricMonoidalBicategory BicatSquare
  BicategoricalCoherence

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}

section Inverse

variable {x p q p' q' : M} {i : tensorObj x p ⟶ p'} {j : tensorObj x q ⟶ q'} {f g : p ⟶ q}
  {f' g' : q ⟶ p} {F G : p' ⟶ q'} {F' G' : q' ⟶ p'}
  {s : BicatSquare i j (tensorHom (𝟙 x) f) F} {t : BicatSquare i j (tensorHom (𝟙 x) g) G}
  {s' : BicatSquare j i (tensorHom (𝟙 x) f') F'} {t' : BicatSquare j i (tensorHom (𝟙 x) g') G'}
  {w : WeakInverse f f'} {W : WeakInverse F F'} {o : WeakInverse g g'} {O : WeakInverse G G'}
  {θ : f ≅ g} {Θ : F ≅ G}

/-- A factor passing a 2-cell and the cancellations passes the cell between inverses. -/
theorem isNatural_passIsoInv (h : IsNatural s t (tensorHom₂ (𝟙 (𝟙 x)) θ.hom) Θ.hom)
    (hw : IsNatural (passComp s' s) (passId j) (tensorHom₂ (𝟙 (𝟙 x)) w.counit.hom) W.counit.hom)
    (ho : IsNatural (passId i) (passComp t t') (tensorHom₂ (𝟙 (𝟙 x)) o.unit.hom) O.unit.hom) :
    IsNatural s' t' (tensorHom₂ (𝟙 (𝟙 x)) (WeakInverse.isoInv w o θ).hom)
      (WeakInverse.isoInv W O Θ).hom :=
  (isNatural_passComp_id s').passSymm.passTransIso
    (((ho.passTransIso (h.passSymm.passWhiskerRightIso)).passWhiskerLeftIso).passTransIso
      ((isNatural_passComp_assoc s' s t').passSymm.passTransIso
        (hw.passWhiskerRightIso.passTransIso (isNatural_passId_comp t'))))

end Inverse

/-- A factor passes the square of the inverse associator of a 1-morphism on the second member. -/
theorem isNatural_passUnder_back {q q' : M} (h : q ⟶ q') (x b z : M) :
    IsNatural (passComp (BicatSquare.passUnder b (passMap h x z)) (swapPairBack x b q' z))
      (passComp (swapPairBack x b q z) (passMap (tensorHom (𝟙 b) h) x z))
      (tensorHom₂ (𝟙 (𝟙 x)) (associatorInvNatSecond b h z).hom)
      (associatorInvNatSecond b h (tensorObj x z)).hom := by
  have h₁ := isNatural_changeSides (swapHeadNat (𝟙 x) (tensorHom (𝟙 b) h) (𝟙 z)) (Iso.refl _)
    (tensorIso (Iso.refl (tensorHom (𝟙 b) h)) (tensorId x z))
  rw [← passMap_eq] at h₁
  have h₂ := isNatural_changeSides (swapHeadNat (𝟙 x) h (𝟙 z)) (Iso.refl _)
    (tensorIso (Iso.refl h) (tensorId x z))
  rw [← passMap_eq] at h₂
  have h₂' : IsNatural (swapHeadNat (𝟙 x) h (𝟙 z)) (passMap h x z)
      (tensorHom₂ (𝟙 (𝟙 x)) (𝟙 (tensorHom h (𝟙 z))))
      (tensorIso (Iso.refl h) (tensorId x z)).hom := by
    rw [HomFunctor.tensorHom₂_id]
    exact h₂
  have h₃ := (swapHeadNat_natural (𝟙 (𝟙 x)) (𝟙 (𝟙 b)) (𝟙 (tensorHom h (𝟙 z)))).paste
    (s := swapHeadNat (𝟙 x) (𝟙 b) (tensorHom h (𝟙 z))) ((isNatural_id (𝟙 (𝟙 b))).tensor h₂')
  have k := (((IsNatural.inv_cells
      (p := tensorIso (Iso.refl (𝟙 x)) (tensorIso (Iso.refl (𝟙 b))
        (Iso.refl (tensorHom h (𝟙 z)))))
      (q := tensorIso (Iso.refl (𝟙 b)) (tensorIso (Iso.refl h) (tensorId x z)))
      h₃).comp (isNatural_refl (swapPairBack x b q' z))).trans
        (isNatural_swapPairBack_nat (𝟙 b) h x z)).trans
      ((isNatural_refl (swapPairBack x b q z)).comp h₁)
  refine k.changeSides ?_ ?_
  · simp only [associatorInvNatSecond]
    generalize associatorInvNat (𝟙 b) h (𝟙 z) = A
    simp
    erw [tensor.map₂_id, tensor.map₂_id, id_whiskerRight, Category.id_comp, ← tensor.map₂_comp,
      ← tensor.map₂_comp]
    simp
  · simp only [associatorInvNatSecond]
    have n := associatorInvNat_natural (𝟙 (𝟙 b)) (𝟙 h) (tensorId x z).hom
    simp only [IsNatural] at n
    generalize associatorInvNat (𝟙 b) h (tensorHom (𝟙 x) (𝟙 z)) = A at n ⊢
    generalize associatorInvNat (𝟙 b) h (𝟙 (tensorObj x z)) = A' at n ⊢
    simp [HomFunctor.tensorHom₂_id] at n ⊢
    erw [← n, ← comp_whiskerRight_assoc, ← tensor.map₂_comp]
    simp
    erw [← tensor.map₂_comp]
    simp
    erw [tensor.map₂_id, tensor.map₂_id, id_whiskerRight, Category.id_comp]

/-- A factor passes the pentagonator on inverse associators. -/
theorem isNatural_pass_pentagonatorInv (x a b c z : M) :
    IsNatural
      (passComp (BicatSquare.passUnder a (swapPairBack x b c z))
        (passComp (swapPairBack x a (tensorObj b c) z) (passMap (associator a b c).inv x z)))
      (passComp (pairSecondBack x c a b z) (swapPairBack x (tensorObj a b) c z))
      (tensorHom₂ (𝟙 (𝟙 x)) (pentagonatorInv a b c z).hom)
      (pentagonatorInv a b c (tensorObj x z)).hom := by
  refine isNatural_passIsoInv (isNatural_pass_pentagonator a b x c z) ?_ ?_
  · repeat' first
      | with_reducible first
        | apply isNatural_pass_isoRefl
        | exact isNatural_swapPair_counit _ _ _ _
        | exact isNatural_passMap_comp _ _ _ _
        | exact isNatural_passMap_id _ _
        | exact IsNatural.passUnderIso _ (isNatural_swapPair_counit _ _ _ _)
        | exact isNatural_passUnder_comp _ _ _
        | exact isNatural_passUnder_id _ _
        | exact isNatural_passComp_id _
        | exact isNatural_passId_comp _
        | exact (isNatural_passComp_id _).passSymm
        | exact (isNatural_passId_comp _).passSymm
        | apply isNatural_passComp_assoc
        | apply (isNatural_passComp_assoc _ _ _).passSymm
        | apply IsNatural.passWhiskerLeftIso
        | apply IsNatural.passWhiskerRightIso
        | apply IsNatural.passTransIso
      | exact isNatural_passMap (associator a b c).counit.hom x z
  · repeat' first
      | with_reducible first
        | apply isNatural_pass_isoRefl
        | exact isNatural_swapPair_unit _ _ _ _
        | exact isNatural_pairSecond_unit _ _ _ _ _
        | exact isNatural_passComp_id _
        | exact isNatural_passId_comp _
        | exact (isNatural_passComp_id _).passSymm
        | exact (isNatural_passId_comp _).passSymm
        | apply isNatural_passComp_assoc
        | apply (isNatural_passComp_assoc _ _ _).passSymm
        | apply IsNatural.passWhiskerLeftIso
        | apply IsNatural.passWhiskerRightIso
        | apply IsNatural.passTransIso

variable (m : tensorObj a a ⟶ a)

/-- The slide past the pants, read as the passage of their two 1-morphisms. -/
theorem pantsSlide_symm (c : M) :
    (pantsSlide m c).symm = passComp (swapPairBack a a a c) (passMap m a c) := by
  simp only [pantsSlide, passComp, swapPairBack, passMap]
  generalize swapPairSquare a a a c = S, swapElbowSquare m a c = E
  generalize compTensorLeft a (associator a a c).inv (tensorHom m (𝟙 c)) = C
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

variable (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)

set_option maxHeartbeats 800000 in
-- The chain of the associativity of pants is long.
/-- A factor passes the associativity of the pants at the head. -/
theorem isNatural_pass_pantsAssoc (z : M) :
    IsNatural
      (passComp (BicatSquare.passUnder a (passComp (swapPairBack a a a z) (passMap m a z)))
        (passComp (swapPairBack a a a z) (passMap m a z)))
      (passComp (passComp (pairSecondBack a a a a z) (passFirst m a a z))
        (passComp (swapPairBack a a a z) (passMap m a z)))
      (tensorHom₂ (𝟙 (𝟙 a)) (pantsAssoc α z).hom) (pantsAssoc α (tensorObj a z)).hom := by
  refine IsNatural.passSymm ?_
  simp only [bicategoricalIsoComp, assoc_iso, assoc'_iso, refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, left_iso,
    comp₃TensorRight]
  repeat' first
    | with_reducible first
      | apply isNatural_pass_isoRefl
      | exact isNatural_passFirst_back _ _ _ _
      | exact (isNatural_passUnder_back _ _ _ _).passSymm
      | exact isNatural_passMap_comp _ _ _ _
      | exact (isNatural_passMap_comp _ _ _ _).passSymm
      | exact (isNatural_pass_pentagonatorInv _ _ _ _ _).passSymm
      | exact isNatural_passUnder_comp _ _ _
      | exact (isNatural_passUnder_comp _ _ _).passSymm
      | exact isNatural_passMap_id _ _
      | apply (isNatural_passComp_id _).passSymm
      | apply isNatural_passComp_id
      | apply isNatural_passId_comp
      | apply (isNatural_passId_comp _).passSymm
      | apply isNatural_passComp_assoc
      | apply (isNatural_passComp_assoc _ _ _).passSymm
      | apply IsNatural.passWhiskerLeftIso
      | apply IsNatural.passWhiskerRightIso
      | apply IsNatural.passTransIso
      | apply IsNatural.passSymm
    | exact isNatural_passMap α.hom _ _
    | exact isNatural_passMap (associator a a a).counit.hom _ _

end BordismPresentation.Push.Forest
