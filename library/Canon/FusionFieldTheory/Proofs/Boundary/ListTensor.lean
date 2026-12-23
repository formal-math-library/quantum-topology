/-
Tensor products in the values of theories of lists.
-/
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.SnakeTarget

/-!
# The value of a pair of lists is the tensor product

A theory of lists in a symmetric monoidal Segal space sends a family over two labels to the
tensor product of the values of its two parts: naturally in arrows of families, compatibly with
three labels, with the exchange of the labels and with families without components.

## Main definitions

* `FusionFieldTheory.Boundary.pairClassIso`: the comparison.
* `FusionFieldTheory.Boundary.emptyClassIso`: the unit is the value of no component.

## Main results

* `FusionFieldTheory.Boundary.pairClassIso_naturality`, `pairClassIso_associator`,
  `pairClassIso_braiding`, `pairClassIso_leftUnitor`, `pairClassIso_rightUnitor`.
-/

open CategoryTheory MonoidalCategory HigherCat Simplicial Opposite
open CobordismLow.DimensionOne CobordismLow.DimensionOne.Lists CobordismLow.DimensionOne.Labels

noncomputable section

namespace FusionFieldTheory.Boundary

variable {G : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)}
  [MonoidalCategory (hoCat (G.obj (1 : ℕ)))] [SymmetricCategory (hoCat (G.obj (1 : ℕ)))]
  (z : listsGamma ⟶ G) (h : InducedComparisons G)

/-- The tensor product of the values of two parts of a family is the value of their fold. -/
def pairClassIso (P : Family 2 0) {x y w : Family 1 0}
    (hx : P.pull (labelMap pr₀) OrderHom.id = x) (hy : P.pull (labelMap pr₁) OrderHom.id = y)
    (hw : P.pull (labelMap gammaFold) OrderHom.id = w) :
    pointClass z x ⊗ pointClass z y ≅ pointClass z w :=
  (eqToIso ((hoMap_obj_pointClass z pr₀ P).trans (congrArg (pointClass z) hx)).symm ⊗ᵢ
      eqToIso ((hoMap_obj_pointClass z pr₁ P).trans (congrArg (pointClass z) hy)).symm) ≪≫
    h.tensorIso.app (pointClass z P) ≪≫
      eqToIso ((hoMap_obj_pointClass z gammaFold P).trans (congrArg (pointClass z) hw))

omit [MonoidalCategory (hoCat (G.obj (1 : ℕ)))] [SymmetricCategory (hoCat (G.obj (1 : ℕ)))] in
/-- A square of tensor products moves along equalities of objects. -/
private theorem tensorHom_comp_eqToHom {D : Type*} [Category D] [MonoidalCategory D]
    {X X' Y Y' W W' a a' b b' c c' : D} (hX : a = X) (hX' : a' = X') (hY : b = Y) (hY' : b' = Y')
    (hW : c = W) (hW' : c' = W') {A : X ⟶ X'} {B : Y ⟶ Y'} {C : W ⟶ W'} {f : a ⟶ a'}
    {g : b ⟶ b'} {k : c ⟶ c'} {t : a ⊗ b ⟶ c} {t' : a' ⊗ b' ⟶ c'}
    (hf : f = eqToHom hX ≫ A ≫ eqToHom hX'.symm) (hg : g = eqToHom hY ≫ B ≫ eqToHom hY'.symm)
    (hk : k = eqToHom hW ≫ C ≫ eqToHom hW'.symm) (e : (f ⊗ₘ g) ≫ t' = t ≫ k) :
    (A ⊗ₘ B) ≫ (eqToHom hX'.symm ⊗ₘ eqToHom hY'.symm) ≫ t' ≫ eqToHom hW' =
      ((eqToHom hX.symm ⊗ₘ eqToHom hY.symm) ≫ t ≫ eqToHom hW) ≫ C := by
  subst hX hX' hY hY' hW hW' hf hg hk
  simpa using e

/-- The unit is the value of the family without components. -/
def emptyClassIso : 𝟙_ (hoCat (G.obj (1 : ℕ))) ≅ pointClass z (Family.empty 1 0) :=
  h.unitIso.app (pointClass z (Family.empty 0 0)) ≪≫
    eqToIso ((hoMap_obj_pointClass z _ _).trans (congrArg (pointClass z) (Family.pull_empty _ _)))

/-- The comparison is natural in arrows of families. -/
theorem pairClassIso_naturality (F : Family 2 1) {A B C : Family 1 1} {P P' : Family 2 0}
    (hA : F.pull (labelMap pr₀) OrderHom.id = A) (hB : F.pull (labelMap pr₁) OrderHom.id = B)
    (hC : F.pull (labelMap gammaFold) OrderHom.id = C)
    (hP : F.pull some (faceLevels 0 1) = P) (hP' : F.pull some (faceLevels 0 0) = P')
    {x y w x' y' w' : Family 1 0}
    (hAx : A.pull some (faceLevels 0 1) = x) (hBy : B.pull some (faceLevels 0 1) = y)
    (hCw : C.pull some (faceLevels 0 1) = w) (hAx' : A.pull some (faceLevels 0 0) = x')
    (hBy' : B.pull some (faceLevels 0 0) = y') (hCw' : C.pull some (faceLevels 0 0) = w')
    (px : P.pull (labelMap pr₀) OrderHom.id = x) (py : P.pull (labelMap pr₁) OrderHom.id = y)
    (pw : P.pull (labelMap gammaFold) OrderHom.id = w)
    (px' : P'.pull (labelMap pr₀) OrderHom.id = x') (py' : P'.pull (labelMap pr₁) OrderHom.id = y')
    (pw' : P'.pull (labelMap gammaFold) OrderHom.id = w') :
    (arrowClass z A hAx hAx' ⊗ₘ arrowClass z B hBy hBy') ≫ (pairClassIso z h P' px' py' pw').hom =
      (pairClassIso z h P px py pw).hom ≫ arrowClass z C hCw hCw' := by
  have e₀ := hoMap_map_arrowClass z pr₀ hP hP' hA hAx hAx'
  have e₁ := hoMap_map_arrowClass z pr₁ hP hP' hB hBy hBy'
  have e₂ := hoMap_map_arrowClass z gammaFold hP hP' hC hCw hCw'
  exact tensorHom_comp_eqToHom ((hoMap_obj_pointClass z pr₀ P).trans (congrArg (pointClass z) px))
    ((hoMap_obj_pointClass z pr₀ P').trans (congrArg (pointClass z) px'))
    ((hoMap_obj_pointClass z pr₁ P).trans (congrArg (pointClass z) py))
    ((hoMap_obj_pointClass z pr₁ P').trans (congrArg (pointClass z) py'))
    ((hoMap_obj_pointClass z gammaFold P).trans (congrArg (pointClass z) pw))
    ((hoMap_obj_pointClass z gammaFold P').trans (congrArg (pointClass z) pw')) e₀ e₁ e₂
    (h.tensorIso.hom.naturality (arrowClass z F hP hP'))

/-- The comparison along a map of labels is that of the image. -/
theorem tensorIsoAt_pointClass {m : ℕ} (φ : @Quiver.Hom SegalGamma _ m (2 : ℕ))
    {a b c : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (ha : φ ≫ SegalGamma.segalMorphism 2 0 = a)
    (hb : φ ≫ SegalGamma.segalMorphism 2 1 = b) (hc : φ ≫ SegalGamma.ofFun ![1, 1] = c)
    (T : Family m 0) {P : Family 2 0} (hP : T.pull (labelMap φ) OrderHom.id = P)
    {x y w : Family 1 0} (hx : T.pull (labelMap a) OrderHom.id = x)
    (hy : T.pull (labelMap b) OrderHom.id = y) (hw : T.pull (labelMap c) OrderHom.id = w)
    (px : P.pull (labelMap pr₀) OrderHom.id = x) (py : P.pull (labelMap pr₁) OrderHom.id = y)
    (pw : P.pull (labelMap gammaFold) OrderHom.id = w) :
    (tensorIsoAt G h.tensorIso φ ha hb hc (pointClass z T)).hom =
      (eqToHom ((hoMap_obj_pointClass z a T).trans (congrArg (pointClass z) hx)) ⊗ₘ
          eqToHom ((hoMap_obj_pointClass z b T).trans (congrArg (pointClass z) hy))) ≫
        (pairClassIso z h P px py pw).hom ≫
          eqToHom ((hoMap_obj_pointClass z c T).trans (congrArg (pointClass z) hw)).symm := by
  have hX : (hoCat.map (G.map φ)).obj (pointClass z T) = pointClass z P :=
    (hoMap_obj_pointClass z φ T).trans (congrArg (pointClass z) hP)
  simp only [tensorIsoAt, pairClassIso, hoGammaCompIso, Iso.trans_hom, tensorIso_hom,
    Iso.symm_hom, eqToIso.hom, eqToIso.inv, Iso.app_hom, Category.assoc,
    NatTrans.congr h.tensorIso.hom hX]
  simp [tensorHom_comp_tensorHom_assoc, eqToHom_map]

/-- The comparisons of the two bracketings of three labels differ by the associator. -/
theorem pairClassIso_associator (T : Family 3 0) {P₀₁ P₁₂ L F : Family 2 0}
    (hP₀₁ : T.pull (labelMap (SegalGamma.ofFun ![1, 2, 0])) OrderHom.id = P₀₁)
    (hP₁₂ : T.pull (labelMap (SegalGamma.ofFun ![0, 1, 2])) OrderHom.id = P₁₂)
    (hL : T.pull (labelMap Labels.last) OrderHom.id = L)
    (hF : T.pull (labelMap Labels.first) OrderHom.id = F) {x₀ x₁ x₂ u v w : Family 1 0}
    (hx₀ : T.pull (labelMap (SegalGamma.segalMorphism 3 0)) OrderHom.id = x₀)
    (hx₁ : T.pull (labelMap (SegalGamma.segalMorphism 3 1)) OrderHom.id = x₁)
    (hx₂ : T.pull (labelMap (SegalGamma.segalMorphism 3 2)) OrderHom.id = x₂)
    (hu : T.pull (labelMap lastPair) OrderHom.id = u)
    (hv : T.pull (labelMap firstPair) OrderHom.id = v)
    (hw : T.pull (labelMap total) OrderHom.id = w)
    (a₀ : P₁₂.pull (labelMap pr₀) OrderHom.id = x₁) (a₁ : P₁₂.pull (labelMap pr₁) OrderHom.id = x₂)
    (aw : P₁₂.pull (labelMap gammaFold) OrderHom.id = u)
    (b₀ : P₀₁.pull (labelMap pr₀) OrderHom.id = x₀) (b₁ : P₀₁.pull (labelMap pr₁) OrderHom.id = x₁)
    (bw : P₀₁.pull (labelMap gammaFold) OrderHom.id = v)
    (l₀ : L.pull (labelMap pr₀) OrderHom.id = x₀) (l₁ : L.pull (labelMap pr₁) OrderHom.id = u)
    (lw : L.pull (labelMap gammaFold) OrderHom.id = w)
    (f₀ : F.pull (labelMap pr₀) OrderHom.id = v) (f₁ : F.pull (labelMap pr₁) OrderHom.id = x₂)
    (fw : F.pull (labelMap gammaFold) OrderHom.id = w) :
    (α_ (pointClass z x₀) (pointClass z x₁) (pointClass z x₂)).hom ≫
        pointClass z x₀ ◁ (pairClassIso z h P₁₂ a₀ a₁ aw).hom ≫
          (pairClassIso z h L l₀ l₁ lw).hom =
      (pairClassIso z h P₀₁ b₀ b₁ bw).hom ▷ pointClass z x₂ ≫
        (pairClassIso z h F f₀ f₁ fw).hom := by
  have key := h.associator_eq (pointClass z T)
  rw [tensorIsoAt_pointClass z h _ _ _ _ T hP₁₂ hx₁ hx₂ hu a₀ a₁ aw,
    tensorIsoAt_pointClass z h _ _ _ _ T hL hx₀ hu hw l₀ l₁ lw,
    tensorIsoAt_pointClass z h _ _ _ _ T hP₀₁ hx₀ hx₁ hv b₀ b₁ bw,
    tensorIsoAt_pointClass z h _ _ _ _ T hF hv hx₂ hw f₀ f₁ fw] at key
  subst hx₀ hx₁ hx₂ hu hv hw
  rw [← cancel_mono (eqToHom (hoMap_obj_pointClass z total T).symm),
    ← cancel_epi ((eqToHom (hoMap_obj_pointClass z _ T) ⊗ₘ
      eqToHom (hoMap_obj_pointClass z _ T)) ⊗ₘ eqToHom (hoMap_obj_pointClass z _ T))]
  simp only [Category.assoc]
  rw [associator_naturality_assoc]
  simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id] at key ⊢
  exact key

/-- Exchanging the two labels braids. -/
theorem pairClassIso_braiding {P P' : Family 2 0}
    (hP : P.pull (labelMap (SegalGamma.ofFun ![2, 1])) OrderHom.id = P') {x y w : Family 1 0}
    (hx : P.pull (labelMap pr₀) OrderHom.id = x) (hy : P.pull (labelMap pr₁) OrderHom.id = y)
    (hw : P.pull (labelMap gammaFold) OrderHom.id = w)
    (hy' : P'.pull (labelMap pr₀) OrderHom.id = y) (hx' : P'.pull (labelMap pr₁) OrderHom.id = x)
    (hw' : P'.pull (labelMap gammaFold) OrderHom.id = w) :
    (β_ (pointClass z x) (pointClass z y)).hom ≫ (pairClassIso z h P' hy' hx' hw').hom =
      (pairClassIso z h P hx hy hw).hom := by
  have key := h.braiding_eq (pointClass z P)
  rw [tensorIsoAt_pointClass z h _ _ _ _ P hP hy hx hw hy' hx' hw'] at key
  subst hx hy hw
  have e : (pairClassIso z h P rfl rfl rfl).hom =
      (eqToHom (hoMap_obj_pointClass z pr₀ P).symm ⊗ₘ
        eqToHom (hoMap_obj_pointClass z pr₁ P).symm) ≫
        h.tensorIso.hom.app (pointClass z P) ≫ eqToHom (hoMap_obj_pointClass z gammaFold P) := rfl
  rw [e, ← key]
  simp only [Category.assoc, BraidedCategory.braiding_naturality_assoc,
    tensorHom_comp_tensorHom_assoc, eqToHom_trans, eqToHom_refl, id_tensorHom_id,
    Category.id_comp, Category.comp_id]

/-- An empty first part is the unit. -/
theorem pairClassIso_leftUnitor {P : Family 2 0} {x : Family 1 0}
    (hP : x.pull (labelMap (SegalGamma.ofFun ![2])) OrderHom.id = P)
    (hx : P.pull (labelMap pr₀) OrderHom.id = Family.empty 1 0)
    (hy : P.pull (labelMap pr₁) OrderHom.id = x)
    (hw : P.pull (labelMap gammaFold) OrderHom.id = x) :
    (emptyClassIso z h).hom ▷ pointClass z x ≫ (pairClassIso z h P hx hy hw).hom =
      (λ_ (pointClass z x)).hom := by
  have key := h.leftUnitor_eq (pointClass z x)
  have e₀ : (hoCat.map (G.map (SegalGamma.ofFun (m' := 0) ![0]))).obj (pointClass z x) =
      pointClass z (Family.empty 0 0) :=
    (hoMap_obj_pointClass z _ x).trans (congrArg (pointClass z) (Family.ext
      (funext fun β ↦ β.elim0)))
  have hi : ∀ F : Family 1 0, F.pull (labelMap (𝟙 _)) OrderHom.id = F := fun F ↦ by
    rw [labelMap_id]; exact Family.pull_id
  rw [tensorIsoAt_pointClass z h (SegalGamma.ofFun ![2]) _ _ _ x hP
    (by
      rw [← hx, ← hP, Family.pull_pull]
      refine congrArg (fun φ ↦ x.pull φ _) ?_
      exact funext (Fin.forall_fin_one.2 rfl))
    (hi x) (hi x) hx hy hw] at key
  rw [key, emptyClassIso, NatTrans.congr h.unitIso.hom e₀]
  simp only [hoGammaIdIso, hoGammaCompIso, Iso.trans_hom, eqToIso.hom, eqToIso.inv,
    Iso.app_hom, tensorHom_comp_tensorHom_assoc, Category.assoc, eqToHom_trans, eqToHom_map,
    eqToHom_refl, Category.comp_id, Functor.const_obj_map, tensorHom_id]
  simp

/-- An empty second part is the unit. -/
theorem pairClassIso_rightUnitor {P P' : Family 2 0} {x : Family 1 0}
    (hP' : x.pull (labelMap (SegalGamma.ofFun ![2])) OrderHom.id = P')
    (hP : P.pull (labelMap (SegalGamma.ofFun ![2, 1])) OrderHom.id = P')
    (hx : P.pull (labelMap pr₀) OrderHom.id = x)
    (hy : P.pull (labelMap pr₁) OrderHom.id = Family.empty 1 0)
    (hw : P.pull (labelMap gammaFold) OrderHom.id = x)
    (hy' : P'.pull (labelMap pr₀) OrderHom.id = Family.empty 1 0)
    (hx' : P'.pull (labelMap pr₁) OrderHom.id = x)
    (hw' : P'.pull (labelMap gammaFold) OrderHom.id = x) :
    pointClass z x ◁ (emptyClassIso z h).hom ≫ (pairClassIso z h P hx hy hw).hom =
      (ρ_ (pointClass z x)).hom := by
  rw [← pairClassIso_braiding z h hP hx hy hw hy' hx' hw',
    BraidedCategory.braiding_naturality_right_assoc, pairClassIso_leftUnitor z h hP' hy' hx' hw',
    braiding_leftUnitor]

end FusionFieldTheory.Boundary
