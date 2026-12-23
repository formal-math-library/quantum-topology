import Canon.CobordismLow.DimensionOne.Proofs.Pairing.SnakeAlgebra
import Canon.HigherCat.HoMonoidal

/-!
# Snakes in the homotopy category of a symmetric monoidal Segal space

Two arrows over `⟨2⟩` whose common end comes from an object over `⟨3⟩`, bracketed in the two
ways, fold to composable arrows over `⟨1⟩`.  If the outer labels carry isomorphisms and the
composite of the folds is invertible, the inner labels carry a cup and a cap with an invertible
snake.

## Main results

* `CobordismLow.DimensionOne.isIso_snake_left_of_fold`, `isIso_snake_right_of_fold`.
-/

open CategoryTheory MonoidalCategory HigherCat

namespace CobordismLow.DimensionOne

universe u

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
  [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]

variable (A) in
/-- The functor of homotopy categories of a map of labels. -/
noncomputable abbrev hoLabels {m m' : SegalGamma} (f : m ⟶ m') :
    hoCat (A.obj m) ⥤ hoCat (A.obj m') :=
  hoCat.map (A.map f)

/-- The fold of an arrow into the image of an object is the tensor product of its two parts. -/
theorem fold_map_comp_compIso_inv (h : InducedComparisons A) {m : SegalGamma}
    (φ : m ⟶ (2 : ℕ)) {a b c : m ⟶ (1 : ℕ)}
    (ha : φ ≫ SegalGamma.segalMorphism 2 0 = a) (hb : φ ≫ SegalGamma.segalMorphism 2 1 = b)
    (hc : φ ≫ SegalGamma.ofFun ![1, 1] = c) (T : hoCat (A.obj m)) {S : hoCat (A.obj (2 : ℕ))}
    (f : S ⟶ (hoLabels A φ).obj T) :
    h.tensorIso.hom.app S ≫ (hoLabels A (SegalGamma.ofFun ![1, 1])).map f ≫
        (hoGammaCompIso A φ _ hc T).inv =
      (((hoLabels A (SegalGamma.segalMorphism 2 0)).map f ≫ (hoGammaCompIso A φ _ ha T).inv) ⊗ₘ
          ((hoLabels A (SegalGamma.segalMorphism 2 1)).map f ≫
            (hoGammaCompIso A φ _ hb T).inv)) ≫
        (tensorIsoAt A h.tensorIso φ ha hb hc T).hom := by
  simp only [tensorIsoAt, Iso.trans_hom, Iso.symm_hom, tensorIso_hom,
      tensorHom_comp_tensorHom_assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (Category.assoc _ _ _).symm.trans
    (((h.tensorIso.hom.naturality f).symm =≫ _).trans (Category.assoc _ _ _))

/-- The fold of an arrow out of the image of an object is the tensor product of its two
parts. -/
theorem compIso_hom_comp_fold_map (h : InducedComparisons A) {m : SegalGamma}
    (φ : m ⟶ (2 : ℕ)) {a b c : m ⟶ (1 : ℕ)}
    (ha : φ ≫ SegalGamma.segalMorphism 2 0 = a) (hb : φ ≫ SegalGamma.segalMorphism 2 1 = b)
    (hc : φ ≫ SegalGamma.ofFun ![1, 1] = c) (T : hoCat (A.obj m)) {S : hoCat (A.obj (2 : ℕ))}
    (g : (hoLabels A φ).obj T ⟶ S) :
    (tensorIsoAt A h.tensorIso φ ha hb hc T).hom ≫ (hoGammaCompIso A φ _ hc T).hom ≫
        (hoLabels A (SegalGamma.ofFun ![1, 1])).map g =
      (((hoGammaCompIso A φ _ ha T).hom ≫ (hoLabels A (SegalGamma.segalMorphism 2 0)).map g) ⊗ₘ
          ((hoGammaCompIso A φ _ hb T).hom ≫
            (hoLabels A (SegalGamma.segalMorphism 2 1)).map g)) ≫
        h.tensorIso.hom.app S := by
  simp only [tensorIsoAt, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Category.assoc,
    Iso.inv_hom_id_assoc, ← tensorHom_comp_tensorHom]
  exact congrArg (_ ≫ ·) (h.tensorIso.hom.naturality g).symm

namespace Labels

/-- The bracketing of three labels which folds the last two. -/
abbrev last : @Quiver.Hom SegalGamma _ (3 : ℕ) (2 : ℕ) := SegalGamma.ofFun ![1, 2, 2]

/-- The bracketing of three labels which folds the first two. -/
abbrev first : @Quiver.Hom SegalGamma _ (3 : ℕ) (2 : ℕ) := SegalGamma.ofFun ![1, 1, 2]

/-- The fold of the last two of three labels. -/
abbrev lastPair : @Quiver.Hom SegalGamma _ (3 : ℕ) (1 : ℕ) := SegalGamma.ofFun ![0, 1, 1]

/-- The fold of the first two of three labels. -/
abbrev firstPair : @Quiver.Hom SegalGamma _ (3 : ℕ) (1 : ℕ) := SegalGamma.ofFun ![1, 1, 0]

/-- The fold of three labels. -/
abbrev total : @Quiver.Hom SegalGamma _ (3 : ℕ) (1 : ℕ) := SegalGamma.ofFun ![1, 1, 1]

/-- The first label of two. -/
abbrev pr₀ : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ) := SegalGamma.segalMorphism 2 0

/-- The second label of two. -/
abbrev pr₁ : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ) := SegalGamma.segalMorphism 2 1

/-- The second label of the last bracketing is the last pair. -/
theorem last_pr₁ : last ≫ pr₁ = lastPair := SegalGamma.hom_ext (by decide)

/-- The first label of the first bracketing is the first pair. -/
theorem first_pr₀ : first ≫ pr₀ = firstPair := SegalGamma.hom_ext (by decide)

/-- The last bracketing folds to the fold of three labels. -/
theorem last_fold : last ≫ gammaFold = total := SegalGamma.hom_ext (by decide)

/-- The first bracketing folds to the fold of three labels. -/
theorem first_fold : first ≫ gammaFold = total := SegalGamma.hom_ext (by decide)

/-- The first label of the last bracketing is the first of three. -/
theorem last_pr₀ : last ≫ pr₀ = SegalGamma.segalMorphism 3 0 := SegalGamma.hom_ext (by decide)

/-- The second label of the first bracketing is the last of three. -/
theorem first_pr₁ : first ≫ pr₁ = SegalGamma.segalMorphism 3 2 := SegalGamma.hom_ext (by decide)

end Labels

open Labels

/-- The comparison along a map of labels is that at the image of the object, also when the image
is renamed by an equality. -/
theorem tensorIsoAt_hom_comp_eqToHom (h : InducedComparisons A) {m : SegalGamma}
    (φ : m ⟶ (2 : ℕ)) {a b c : m ⟶ (1 : ℕ)}
    (ha : φ ≫ SegalGamma.segalMorphism 2 0 = a) (hb : φ ≫ SegalGamma.segalMorphism 2 1 = b)
    (hc : φ ≫ SegalGamma.ofFun ![1, 1] = c) {T : hoCat (A.obj m)} {X : hoCat (A.obj (2 : ℕ))}
    (hX : (hoLabels A φ).obj T = X) {W : hoCat (A.obj (1 : ℕ))}
    (hW : (hoLabels A c).obj T = W) :
    (tensorIsoAt A h.tensorIso φ ha hb hc T).hom ≫ eqToHom hW =
      (eqToHom (by subst hX ha; simp only [hoLabels, A.map_comp, hoCat.map_comp]; rfl) ⊗ₘ
          eqToHom (by subst hX hb; simp only [hoLabels, A.map_comp, hoCat.map_comp]; rfl)) ≫
        h.tensorIso.hom.app X ≫
          eqToHom (by subst hX hW hc; simp only [hoLabels, A.map_comp, hoCat.map_comp]; rfl) := by
  subst hX hW
  simp [tensorIsoAt, hoGammaCompIso]

variable (h : InducedComparisons A) (T : hoCat (A.obj (3 : ℕ))) {S S' : hoCat (A.obj (2 : ℕ))}

/-- The comparison of the first two of three labels. -/
noncomputable abbrev firstTensor :
    (hoLabels A (SegalGamma.segalMorphism 3 0)).obj T ⊗
        (hoLabels A (SegalGamma.segalMorphism 3 1)).obj T ≅ (hoLabels A firstPair).obj T :=
  tensorIsoAt A h.tensorIso (SegalGamma.ofFun ![1, 2, 0]) (SegalGamma.hom_ext (by decide))
    (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) T

/-- The comparison of the last two of three labels. -/
noncomputable abbrev lastTensor :
    (hoLabels A (SegalGamma.segalMorphism 3 1)).obj T ⊗
        (hoLabels A (SegalGamma.segalMorphism 3 2)).obj T ≅ (hoLabels A lastPair).obj T :=
  tensorIsoAt A h.tensorIso (SegalGamma.ofFun ![0, 1, 2]) (SegalGamma.hom_ext (by decide))
    (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) T

/-- The cup and cap inside two composable bracketings have an invertible snake on the first
label. -/
theorem isIso_snake_left_of_fold (f : S ⟶ (hoLabels A last).obj T)
    (g : (hoLabels A first).obj T ⟶ S')
    [IsIso ((hoLabels A pr₀).map f)] [IsIso ((hoLabels A pr₁).map g)]
    (hfg : IsIso ((hoLabels A gammaFold).map f ≫ (hoGammaCompIso A last gammaFold last_fold T).inv ≫
      (hoGammaCompIso A first gammaFold first_fold T).hom ≫ (hoLabels A gammaFold).map g)) :
    IsIso ((hoLabels A (SegalGamma.segalMorphism 3 0)).obj T ◁
        (((hoLabels A pr₁).map f ≫ (hoGammaCompIso A last pr₁ last_pr₁ T).inv) ≫
          (lastTensor h T).inv) ≫
        (α_ _ _ _).inv ≫
        ((firstTensor h T).hom ≫ (hoGammaCompIso A first pr₀ first_pr₀ T).hom ≫
            (hoLabels A pr₀).map g) ▷
          (hoLabels A (SegalGamma.segalMorphism 3 2)).obj T) := by
  let t₁₂₂ := tensorIsoAt A h.tensorIso last last_pr₀ last_pr₁ last_fold T
  let t₁₁₂ := tensorIsoAt A h.tensorIso first first_pr₀ first_pr₁ first_fold T
  refine isIso_snake_left t₁₂₂ t₁₁₂ (lastTensor h T) (firstTensor h T) (h.associator_eq T)
    (f₀ := (hoLabels A pr₀).map f ≫ (hoGammaCompIso A last pr₀ last_pr₀ T).inv)
    (g₁ := (hoGammaCompIso A first pr₁ first_pr₁ T).hom ≫ (hoLabels A pr₁).map g) ?_
  have e₁ := fold_map_comp_compIso_inv h last last_pr₀ last_pr₁ last_fold T f
  have e₂ := compIso_hom_comp_fold_map h first first_pr₀ first_pr₁ first_fold T g
  rw [← Iso.eq_inv_comp] at e₂
  rw [← Category.assoc, ← e₁, Category.assoc, Category.assoc, isIso_comp_left_iff,
    ← isIso_comp_right_iff _ (h.tensorIso.hom.app S')]
  simp only [Category.assoc]
  rw [← e₂]
  exact hfg

/-- The cup and cap inside two composable bracketings have an invertible snake on the last
label. -/
theorem isIso_snake_right_of_fold (f : S ⟶ (hoLabels A first).obj T)
    (g : (hoLabels A last).obj T ⟶ S')
    [IsIso ((hoLabels A pr₁).map f)] [IsIso ((hoLabels A pr₀).map g)]
    (hfg : IsIso ((hoLabels A gammaFold).map f ≫
      (hoGammaCompIso A first gammaFold first_fold T).inv ≫
      (hoGammaCompIso A last gammaFold last_fold T).hom ≫ (hoLabels A gammaFold).map g)) :
    IsIso ((((hoLabels A pr₀).map f ≫ (hoGammaCompIso A first pr₀ first_pr₀ T).inv) ≫
          (firstTensor h T).inv) ▷ (hoLabels A (SegalGamma.segalMorphism 3 2)).obj T ≫
        (α_ _ _ _).hom ≫
        (hoLabels A (SegalGamma.segalMorphism 3 0)).obj T ◁
          ((lastTensor h T).hom ≫ (hoGammaCompIso A last pr₁ last_pr₁ T).hom ≫
            (hoLabels A pr₁).map g)) := by
  let t₁₂₂ := tensorIsoAt A h.tensorIso last last_pr₀ last_pr₁ last_fold T
  let t₁₁₂ := tensorIsoAt A h.tensorIso first first_pr₀ first_pr₁ first_fold T
  refine isIso_snake_right t₁₂₂ t₁₁₂ (lastTensor h T) (firstTensor h T) (h.associator_eq T)
    (f₁ := (hoLabels A pr₁).map f ≫ (hoGammaCompIso A first pr₁ first_pr₁ T).inv)
    (g₀ := (hoGammaCompIso A last pr₀ last_pr₀ T).hom ≫ (hoLabels A pr₀).map g) ?_
  have e₁ := fold_map_comp_compIso_inv h first first_pr₀ first_pr₁ first_fold T f
  have e₂ := compIso_hom_comp_fold_map h last last_pr₀ last_pr₁ last_fold T g
  rw [← Iso.eq_inv_comp] at e₂
  rw [← Category.assoc, ← e₁, Category.assoc, Category.assoc, isIso_comp_left_iff,
    ← isIso_comp_right_iff _ (h.tensorIso.hom.app S')]
  simp only [Category.assoc]
  rw [← e₂]
  exact hfg

end CobordismLow.DimensionOne
