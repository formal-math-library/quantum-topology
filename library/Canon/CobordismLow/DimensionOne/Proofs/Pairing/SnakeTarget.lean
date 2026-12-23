import Canon.CobordismLow.DimensionOne.Proofs.Pairing.ListArrows
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.SnakeLists
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.SnakeTriangle

/-!
# The cap is nondegenerate in every target

For a map from the diagram of families of lists to a symmetric monoidal Segal space, the two
snakes make the class of the cap the evaluation of an exact pairing of the classes of the
negative and the positive point.

## Main results

* `CobordismLow.DimensionOne.capPairing`: the pairing read off the cap.
* `CobordismLow.DimensionOne.exists_exactPairing_capPairing`: it is nondegenerate.
-/

open CategoryTheory MonoidalCategory HigherCat

namespace CobordismLow.DimensionOne

open Lists Labels

variable {G : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)}
  [MonoidalCategory (hoCat (G.obj (1 : ℕ)))] [SymmetricCategory (hoCat (G.obj (1 : ℕ)))]
  (z : listsGamma ⟶ G) {a b c : Name}

/-- The class of the cap as an arrow from the tensor product of its two points to the unit. -/
noncomputable def capPairing (h : InducedComparisons G) (hab : a ≠ b)
    (υ : 𝟙_ (hoCat (G.obj (1 : ℕ))) ≅ pointClass z (Family.empty 1 0)) :
    pointClass z (singlePoint true a) ⊗ pointClass z (singlePoint false b) ⟶ 𝟙_ _ :=
  (eqToHom ((hoMap_obj_pointClass z pr₀ (capPoints hab)).trans
        (congrArg (pointClass z) capPoints_first)).symm ⊗ₘ
      eqToHom ((hoMap_obj_pointClass z pr₁ (capPoints hab)).trans
        (congrArg (pointClass z) capPoints_second)).symm) ≫
    h.tensorIso.hom.app (pointClass z (capPoints hab)) ≫
      eqToHom (hoMap_obj_pointClass z gammaFold (capPoints hab)) ≫
        arrowClass z (capFamily hab) capFamily_face_one capFamily_face_zero ≫ υ.inv

variable (hG : IsSymmetricMonoidal G)

include hG in
omit [MonoidalCategory (hoCat (G.obj (1 : ℕ)))] [SymmetricCategory (hoCat (G.obj (1 : ℕ)))] in
/-- Straight components have invertible classes. -/
theorem isIso_arrowClass_singleStrand (s : Bool) (a' : Name) {F : Family 1 1}
    (hF : F = singleStrand s a a') {x y : Family 1 0} (hx : F.pull some (faceLevels 0 1) = x)
    (hy : F.pull some (faceLevels 0 0) = y) : IsIso (arrowClass z F hx hy) :=
  isIso_arrowClass z hG hx hy (singlePoint s a)
    (eqToHom (singlePoint_pull_degLevels s) ≫ renameStrand s a a a a' ≫ eqToHom hF.symm)

include hG in
omit [MonoidalCategory (hoCat (G.obj (1 : ℕ)))] [SymmetricCategory (hoCat (G.obj (1 : ℕ)))] in
/-- Points with the same sign have isomorphic classes. -/
theorem nonempty_pointClass_iso (s : Bool) (a a' : Name) :
    Nonempty (pointClass z (singlePoint s a) ≅ pointClass z (singlePoint s a')) := by
  have := isIso_arrowClass_singleStrand z hG s a' rfl (singleStrand_faces s a a').1
    (singleStrand_faces s a a').2
  exact ⟨asIso (arrowClass z (singleStrand s a a') (singleStrand_faces s a a').1
    (singleStrand_faces s a a').2)⟩

include hG in
omit [MonoidalCategory (hoCat (G.obj (1 : ℕ)))] [SymmetricCategory (hoCat (G.obj (1 : ℕ)))] in
/-- The two halves of a straightening snake compose to an isomorphism. -/
theorem isIso_arrowClass_comp (σ : Family 1 2) (s : Bool) (a' : Name)
    (h₁ : σ.pull some (faceLevels 1 1) = singleStrand s a a') {F F' : Family 1 1}
    (h₂ : σ.pull some (faceLevels 1 2) = F) (h₀ : σ.pull some (faceLevels 1 0) = F')
    {x y y' w : Family 1 0} (hx : F.pull some (faceLevels 0 1) = x)
    (hy : F.pull some (faceLevels 0 0) = y) (hy' : F'.pull some (faceLevels 0 1) = y')
    (hw : F'.pull some (faceLevels 0 0) = w) (e : pointClass z y = pointClass z y') :
    IsIso (arrowClass z F hx hy ≫ eqToHom e ≫ arrowClass z F' hy' hw) := by
  have hθ : ∀ (i j : Fin 2) (p q : Fin 3),
      (∀ t, p.succAbove (i.succAbove t) = q.succAbove (j.succAbove t)) →
        (faceLevels 1 p).comp (faceLevels 0 i) = (faceLevels 1 q).comp (faceLevels 0 j) :=
    fun i j p q h => OrderHom.ext _ _ (funext h)
  have e₁ := hθ 0 1 2 0 (by decide)
  have e₂ := hθ 1 1 1 2 (by decide)
  have e₃ := hθ 0 0 1 0 (by decide)
  have hyy : y = y' := by
    rw [← hy, ← hy', ← h₂, ← h₀, Family.pull_pull, Family.pull_pull, e₁]
  subst hyy
  have := isIso_arrowClass_singleStrand z hG s a' h₁
    (x := x) (y := w)
    (by rw [← hx, ← h₂, Family.pull_pull, Family.pull_pull, e₂])
    (by rw [← hw, ← h₀, Family.pull_pull, Family.pull_pull, e₃])
  rw [eqToHom_refl, Category.id_comp, arrowClass_comp z σ h₂ h₀ rfl hx hy hy' hw
    (by rw [← hx, ← h₂, Family.pull_pull, Family.pull_pull, e₂])
    (by rw [← hw, ← h₀, Family.pull_pull, Family.pull_pull, e₃])]
  exact this

variable (h : InducedComparisons G)

include hG in
/-- The upward snake gives a copairing with an invertible snake on the positive point. -/
theorem exists_isIso_snake_up (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (υ : 𝟙_ (hoCat (G.obj (1 : ℕ))) ≅ pointClass z (Family.empty 1 0)) :
    ∃ c₀ : 𝟙_ _ ⟶ pointClass z (singlePoint false b) ⊗ pointClass z (singlePoint true a),
      IsIso (pointClass z (singlePoint true a) ◁ c₀ ≫ (α_ _ _ _).inv ≫
        capPairing z h hab υ ▷ pointClass z (singlePoint true a)) := by
  let T := pointClass z (upPoints hab hac hbc)
  let lo := arrowClass z (upLower hab hac hbc) rfl upLower_target
  let hi := arrowClass z (upUpper hab hac hbc) upUpper_source rfl
  let f : _ ⟶ (hoLabels G last).obj T := lo ≫ eqToHom (hoMap_obj_pointClass z last _).symm
  let g : (hoLabels G first).obj T ⟶ _ := eqToHom (hoMap_obj_pointClass z first _) ≫ hi
  have hf : IsIso ((hoLabels G pr₀).map f) := by
    have := isIso_arrowClass_singleStrand z hG true a
      (F := (upLower hab hac hbc).pull (labelMap pr₀) OrderHom.id) upLower_first rfl rfl
    simp only [f, lo, Functor.map_comp, eqToHom_map,
      hoMap_map_arrowClass z pr₀ _ _ rfl rfl rfl]
    infer_instance
  have hg : IsIso ((hoLabels G pr₁).map g) := by
    have := isIso_arrowClass_singleStrand z hG true c
      (F := (upUpper hab hac hbc).pull (labelMap pr₁) OrderHom.id) upUpper_second rfl rfl
    simp only [g, hi, Functor.map_comp, eqToHom_map,
      hoMap_map_arrowClass z pr₁ _ _ rfl rfl rfl]
    infer_instance
  have hfg : IsIso ((hoLabels G gammaFold).map f ≫
      (hoGammaCompIso G last gammaFold last_fold T).inv ≫
      (hoGammaCompIso G first gammaFold first_fold T).hom ≫ (hoLabels G gammaFold).map g) := by
    simp only [f, g, lo, hi, Functor.map_comp, eqToHom_map, hoGammaCompIso, eqToIso.hom,
      eqToIso.inv, hoMap_map_arrowClass z gammaFold _ _ rfl rfl rfl, Category.assoc, eqToHom_trans,
      eqToHom_trans_assoc, isIso_comp_left_iff]
    rw [← Category.assoc, ← Category.assoc, isIso_comp_right_iff, Category.assoc]
    exact isIso_arrowClass_comp z hG (upSnake hab hac hbc) true c upSnake_face_one
      upSnake_face_two upSnake_face_zero _ _ _ _ _
  have key := isIso_snake_left_of_fold h T f g hfg
  obtain ⟨k⟩ := nonempty_pointClass_iso z hG true a c
  have ha : pointClass z (singlePoint true a) =
      (hoLabels G (SegalGamma.segalMorphism 3 0)).obj T :=
    ((hoMap_obj_pointClass z _ (upPoints hab hac hbc)).trans (congrArg (pointClass z)
      (Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl)))).symm
  have hb : pointClass z (singlePoint false b) =
      (hoLabels G (SegalGamma.segalMorphism 3 1)).obj T :=
    ((hoMap_obj_pointClass z _ (upPoints hab hac hbc)).trans (congrArg (pointClass z)
      (Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl)))).symm
  have hc : pointClass z (singlePoint true c) =
      (hoLabels G (SegalGamma.segalMorphism 3 2)).obj T :=
    ((hoMap_obj_pointClass z _ (upPoints hab hac hbc)).trans
      (congrArg (pointClass z) upPoints_last)).symm
  have hu : pointClass z (Family.empty 1 0) = (hoLabels G pr₀).obj
      (pointClass z ((upUpper hab hac hbc).pull some (faceLevels 0 0))) := by
    refine ((hoMap_obj_pointClass z pr₀ _).trans (congrArg (pointClass z) ?_)).symm
    rw [upUpper, Family.pull_pull]
    exact Family.pull_ofVec_eq_empty (Fin.forall_fin_one.2 rfl)
  have hu' : pointClass z (Family.empty 1 0) = (hoLabels G pr₁).obj
      (pointClass z ((upLower hab hac hbc).pull some (faceLevels 0 1))) :=
    ((hoMap_obj_pointClass z pr₁ _).trans (congrArg (pointClass z) upLower_source_second)).symm
  refine exists_isIso_snake_left (eqToIso ha) (eqToIso hb) (k ≪≫ eqToIso hc) (υ ≪≫ eqToIso hu)
    (υ ≪≫ eqToIso hu') (capPairing z h hab υ) ?_ key
  simp only [g, hi, Functor.map_comp, eqToHom_map, hoGammaCompIso, eqToIso.hom,
    hoMap_map_arrowClass z pr₀ _ _ upUpper_first capFamily_face_one capFamily_face_zero,
    eqToHom_trans_assoc, firstTensor]
  rw [← Category.assoc, tensorIsoAt_hom_comp_eqToHom h _ _ _ _
    ((hoMap_obj_pointClass z _ (upPoints hab hac hbc)).trans
      (congrArg (pointClass z) upPoints_pair))]
  simp [capPairing, tensorHom_comp_tensorHom_assoc]

include hG in
/-- The downward snake gives a copairing with an invertible snake on the negative point. -/
theorem exists_isIso_snake_down (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b)
    (υ : 𝟙_ (hoCat (G.obj (1 : ℕ))) ≅ pointClass z (Family.empty 1 0)) :
    ∃ c₀ : 𝟙_ _ ⟶ pointClass z (singlePoint false b) ⊗ pointClass z (singlePoint true a),
      IsIso (c₀ ▷ pointClass z (singlePoint false b) ≫ (α_ _ _ _).hom ≫
        pointClass z (singlePoint false b) ◁ capPairing z h hab υ) := by
  let T := pointClass z (downPoints hca hcb hab)
  let lo := arrowClass z (downLower hca hcb hab) rfl downLower_target
  let hi := arrowClass z (downUpper hca hcb hab) downUpper_source rfl
  let f : _ ⟶ (hoLabels G first).obj T := lo ≫ eqToHom (hoMap_obj_pointClass z first _).symm
  let g : (hoLabels G last).obj T ⟶ _ := eqToHom (hoMap_obj_pointClass z last _) ≫ hi
  have hf : IsIso ((hoLabels G pr₁).map f) := by
    have := isIso_arrowClass_singleStrand z hG false b
      (F := (downLower hca hcb hab).pull (labelMap pr₁) OrderHom.id) downLower_second rfl rfl
    simp only [f, lo, Functor.map_comp, eqToHom_map,
      hoMap_map_arrowClass z pr₁ _ _ rfl rfl rfl]
    infer_instance
  have hg : IsIso ((hoLabels G pr₀).map g) := by
    have := isIso_arrowClass_singleStrand z hG false c
      (F := (downUpper hca hcb hab).pull (labelMap pr₀) OrderHom.id) downUpper_first rfl rfl
    simp only [g, hi, Functor.map_comp, eqToHom_map,
      hoMap_map_arrowClass z pr₀ _ _ rfl rfl rfl]
    infer_instance
  have hfg : IsIso ((hoLabels G gammaFold).map f ≫
      (hoGammaCompIso G first gammaFold first_fold T).inv ≫
      (hoGammaCompIso G last gammaFold last_fold T).hom ≫ (hoLabels G gammaFold).map g) := by
    simp only [f, g, lo, hi, Functor.map_comp, eqToHom_map, hoGammaCompIso, eqToIso.hom,
      eqToIso.inv, hoMap_map_arrowClass z gammaFold _ _ rfl rfl rfl, Category.assoc, eqToHom_trans,
      eqToHom_trans_assoc, isIso_comp_left_iff]
    rw [← Category.assoc, ← Category.assoc, isIso_comp_right_iff, Category.assoc]
    exact isIso_arrowClass_comp z hG (downSnake hca hcb hab) false c downSnake_face_one
      downSnake_face_two downSnake_face_zero _ _ _ _ _
  have key := isIso_snake_right_of_fold h T f g hfg
  obtain ⟨k⟩ := nonempty_pointClass_iso z hG false b c
  have ha : pointClass z (singlePoint true a) =
      (hoLabels G (SegalGamma.segalMorphism 3 1)).obj T :=
    ((hoMap_obj_pointClass z _ (downPoints hca hcb hab)).trans (congrArg (pointClass z)
      (Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl)))).symm
  have hb : pointClass z (singlePoint false b) =
      (hoLabels G (SegalGamma.segalMorphism 3 2)).obj T :=
    ((hoMap_obj_pointClass z _ (downPoints hca hcb hab)).trans (congrArg (pointClass z)
      (Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl)))).symm
  have hc : pointClass z (singlePoint false c) =
      (hoLabels G (SegalGamma.segalMorphism 3 0)).obj T :=
    ((hoMap_obj_pointClass z _ (downPoints hca hcb hab)).trans
      (congrArg (pointClass z) downPoints_first)).symm
  have hu : pointClass z (Family.empty 1 0) = (hoLabels G pr₁).obj
      (pointClass z ((downUpper hca hcb hab).pull some (faceLevels 0 0))) := by
    refine ((hoMap_obj_pointClass z pr₁ _).trans (congrArg (pointClass z) ?_)).symm
    rw [downUpper, Family.pull_pull]
    exact Family.pull_ofVec_eq_empty (Fin.forall_fin_one.2 rfl)
  have hu' : pointClass z (Family.empty 1 0) = (hoLabels G pr₀).obj
      (pointClass z ((downLower hca hcb hab).pull some (faceLevels 0 1))) :=
    ((hoMap_obj_pointClass z pr₀ _).trans (congrArg (pointClass z) downLower_source_first)).symm
  refine exists_isIso_snake_right (eqToIso ha) (eqToIso hb) (k ≪≫ eqToIso hc) (υ ≪≫ eqToIso hu)
    (υ ≪≫ eqToIso hu') (capPairing z h hab υ) ?_ key
  simp only [g, hi, Functor.map_comp, eqToHom_map, hoGammaCompIso, eqToIso.hom,
    hoMap_map_arrowClass z pr₁ _ _ downUpper_second capFamily_face_one capFamily_face_zero,
    eqToHom_trans_assoc, lastTensor]
  rw [← Category.assoc, tensorIsoAt_hom_comp_eqToHom h _ _ _ _
    ((hoMap_obj_pointClass z _ (downPoints hca hcb hab)).trans
      (congrArg (pointClass z) downPoints_pair))]
  simp [capPairing, tensorHom_comp_tensorHom_assoc]

include hG in
/-- The pairing read off the cap is the evaluation of an exact pairing. -/
theorem exists_exactPairing_capPairing (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (υ : 𝟙_ (hoCat (G.obj (1 : ℕ))) ≅ pointClass z (Family.empty 1 0)) :
    ∃ p : ExactPairing (pointClass z (singlePoint false b)) (pointClass z (singlePoint true a)),
      p.evaluation' = capPairing z h hab υ := by
  obtain ⟨c₁, h₁⟩ := exists_isIso_snake_up z hG h hab hac hbc υ
  obtain ⟨c₂, h₂⟩ := exists_isIso_snake_down z hG h hac.symm hbc.symm hab υ
  exact exists_exactPairing_of_isIso_snakes _ c₁ c₂ h₁ h₂

end CobordismLow.DimensionOne
