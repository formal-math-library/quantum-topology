import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Exact
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.SnakeTriangle

/-!
# A cap beside a strand is universal

An arrow out of two bracketed pairs of three labels whose first part is a universal arrow to the
unit on a dualizable object and whose second part is invertible folds to a universal arrow, read
with the last two labels bracketed.

## Main results

* `CobordismLow.DimensionOne.isUniversalArrow_beside`: the cap beside a strand.
-/

open CategoryTheory MonoidalCategory HigherCat

namespace CobordismLow.DimensionOne

section Algebra

universe v u

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- An arrow whose mate under an exact pairing is invertible pairs bijectively. -/
theorem bijective_whiskerLeft_comp_of_mate {x a y W U : D} (p : ExactPairing y a) (j : a ≅ x)
    (m : W ≅ y ⊗ U) (e : x ⊗ W ⟶ U)
    (he : j.hom ▷ W ≫ e = a ◁ m.hom ≫ (α_ _ _ _).inv ≫ p.evaluation' ▷ U ≫ (λ_ U).hom) (z : D) :
    Function.Bijective fun b : z ⟶ W => x ◁ b ≫ e := by
  have h : (fun b : z ⟶ W => x ◁ b ≫ e) =
      (fun t => j.inv ▷ z ≫ t) ∘ (tensorLeftHomEquiv z y a U).symm ∘ fun b => b ≫ m.hom := by
    funext b
    have he' : e = j.inv ▷ W ≫ j.hom ▷ W ≫ e := by simp [← comp_whiskerRight_assoc]
    rw [he', he, ← Category.assoc (x ◁ b), whisker_exchange, Category.assoc]
    simp [tensorLeftHomEquiv, ExactPairing.evaluation]
  have h' : (fun t : a ⊗ z ⟶ U => j.inv ▷ z ≫ t) =
      ⇑((whiskerRightIso j z).homCongr (Iso.refl U)) := by
    funext t
    simp
  rw [h, h']
  exact (Equiv.bijective _).comp ((Equiv.bijective _).comp (Iso.homToEquiv m).bijective)

/-- A pairing followed by an invertible part slides past the tensor product with the third
object. -/
theorem whiskerLeft_comp_pairing {a b c W P x c' : D} (F : a ⊗ b ⟶ P) (u : P ⟶ x)
    (υ : x ≅ 𝟙_ D) (k : c ⟶ c') (t : x ⊗ c' ⟶ W) :
    a ◁ b ◁ ((λ_ c).inv ≫ (υ.inv ⊗ₘ k) ≫ t) ≫ (α_ a b W).inv ≫
        (F ≫ u ≫ υ.hom) ▷ W ≫ (λ_ W).hom =
      (α_ a b c).inv ≫ F ▷ c ≫ (u ⊗ₘ k) ≫ t := by
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    leftUnitor_naturality, Iso.hom_inv_id_assoc]
  simp [tensorHom_def, comp_whiskerRight, ← comp_whiskerRight_assoc υ.hom υ.inv]

end Algebra

open Labels

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)}
  [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]

/-- The first two of three labels, with their own labels. -/
abbrev Labels.pair : @Quiver.Hom SegalGamma _ (3 : ℕ) (2 : ℕ) := SegalGamma.ofFun ![1, 2, 0]

/-- The first two labels fold to their fold. -/
theorem Labels.pair_fold : pair ≫ gammaFold = firstPair := SegalGamma.hom_ext (by decide)

/-- If the first part of an arrow out of the bracketing of the first two of three labels is a
universal arrow to the unit on a dualizable object and its second part is invertible, then its
fold, out of the bracketing of the last two, is universal. -/
theorem isUniversalArrow_beside (h : InducedComparisons A) (hA : IsSymmetricMonoidal A)
    (T : hoCat (A.obj (3 : ℕ))) {S : hoCat (A.obj (2 : ℕ))} (g : (hoLabels A first).obj T ⟶ S)
    [IsIso ((hoLabels A pr₁).map g)] (υ : (hoLabels A pr₀).obj S ≅ 𝟙_ _)
    (hd : Nonempty (HasRightDual ((hoLabels A pr₀).obj ((hoLabels A pair).obj T))))
    (hu : IsUniversalArrow A ((hoGammaCompIso A pair gammaFold pair_fold T).inv ≫
      (hoGammaCompIso A first pr₀ first_pr₀ T).hom ≫ (hoLabels A pr₀).map g)) :
    IsUniversalArrow A ((hoGammaCompIso A last gammaFold last_fold T).inv ≫
      (hoGammaCompIso A first gammaFold first_fold T).hom ≫ (hoLabels A gammaFold).map g) := by
  have := HigherCat.Bridge.isEquivalence_segalPair hA
  obtain ⟨p, hp⟩ := hu.exists_exactPairing h υ hA hd
  let ja := hoGammaCompIso A pair pr₀ (SegalGamma.hom_ext (by decide) :
    pair ≫ pr₀ = SegalGamma.segalMorphism 3 0) T
  let jb := hoGammaCompIso A pair pr₁ (SegalGamma.hom_ext (by decide) :
    pair ≫ pr₁ = SegalGamma.segalMorphism 3 1) T
  obtain ⟨q, hq⟩ := exists_exactPairing_congr p ja jb
  let j := hoGammaCompIso A last pr₀ last_pr₀ T
  let k := (hoGammaCompIso A first pr₁ first_pr₁ T).hom ≫ (hoLabels A pr₁).map g
  let κ := (λ_ _).symm ≪≫ (υ.symm ⊗ᵢ asIso k) ≪≫ h.tensorIso.app S
  let m := (hoGammaCompIso A last pr₁ last_pr₁ T).symm ≪≫ (lastTensor h T).symm ≪≫
    whiskerLeftIso ((hoLabels A (SegalGamma.segalMorphism 3 1)).obj T) κ
  intro S' i r
  refine existsUnique_lift_of_bijective h.tensorIso _
    (bijective_whiskerLeft_comp_of_mate q j m _ ?_ _) i r
  have e₁ : (firstTensor h T).hom ≫
      ((hoGammaCompIso A first pr₀ first_pr₀ T).hom ≫ (hoLabels A pr₀).map g) ≫ υ.hom =
        q.evaluation' := by
    rw [hq, hp]
    simp [ja, jb, firstTensor, tensorIsoAt]
  have e₂ := compIso_hom_comp_fold_map h first first_pr₀ first_pr₁ first_fold T g
  have e₃ := h.associator_eq T
  have e₄ : j.hom ▷ (hoLabels A pr₁).obj ((hoLabels A last).obj T) ≫
      h.tensorIso.hom.app ((hoLabels A last).obj T) ≫
        (hoGammaCompIso A last gammaFold last_fold T).inv =
      ((hoLabels A (SegalGamma.segalMorphism 3 0)).obj T ◁
          (hoGammaCompIso A last pr₁ last_pr₁ T).inv) ≫
        (tensorIsoAt A h.tensorIso last last_pr₀ last_pr₁ last_fold T).hom := by
    simp [j, tensorIsoAt, tensorHom_def, ← whiskerLeft_comp_assoc, whisker_exchange_assoc]
  rw [reassoc_of% e₄]
  have e₅ : (tensorIsoAt A h.tensorIso last last_pr₀ last_pr₁ last_fold T).hom =
      (hoLabels A (SegalGamma.segalMorphism 3 0)).obj T ◁ (lastTensor h T).inv ≫
        (α_ _ _ _).inv ≫ (firstTensor h T).hom ▷ _ ≫
          (tensorIsoAt A h.tensorIso first first_pr₀ first_pr₁ first_fold T).hom := by
    rw [← e₃]
    simp [← whiskerLeft_comp_assoc]
  rw [e₅, ← e₁]
  simp only [Category.assoc]
  rw [e₂]
  simp only [m, κ, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      MonoidalCategory.whiskerLeft_comp,
    Category.assoc, tensorIso_hom, Iso.symm_hom, asIso_hom]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ((whiskerLeft_comp_pairing (firstTensor h T).hom
    ((hoGammaCompIso A first pr₀ first_pr₀ T).hom ≫ (hoLabels A pr₀).map g) υ k
    (h.tensorIso.app S).hom).symm.trans ?_))
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

end CobordismLow.DimensionOne
