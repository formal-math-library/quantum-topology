/-
A multiplication by strips moved to round discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.NaturalHoms
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.StripStages
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Laws

/-!
# From strips to round discs

A multiplication at two strips and a unit give, moved along the comparison of the two halves with
the half-planes, a multiplication at two round discs. The words of generators of the round discs
are the words of strips moved along the comparisons of their ends.

## Main definitions

* `FactorizationHomology.Bridge.StripMultiplication`: a multiplication and a unit by strips.
* `StripMultiplication.toPlane`: the multiplication at round discs.
* `StripMultiplication.leftS`, `rightS`, `unitLeftS`, `unitRightS`, `swapS`: the words of strips.

## Main results

* `StripMultiplication.assocLeft_π`, `assocRight_π`, `unitLeftWord_π`, `unitRightWord_π`,
  `braidRight_π`, `braidLeft_π`.
-/

universe vA uA v u w

open CategoryTheory MonoidalCategory Canon InfinityCat InfinityCat.OperadicNerve
  FactorizationHomology.Disk2Op
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements PlaneCoordinates

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A] [MonoidalCategory A]
  (K : PlaneCoordinates F A)

/-- A multiplication at two strips and a unit, on coordinates. -/
structure StripMultiplication where
  /-- The multiplication. -/
  mul : K.mult 2 ⋙ F.app (X := K.planesObj 2) (Y := K.planesObj 1) mulMap.toHom ≅
    tensorAt 0 1 ⋙ K.one
  /-- The unit. -/
  unit : K.mult 0 ⋙ F.app (X := K.planesObj 0) (Y := K.planesObj 1) unitMap.toHom ≅
    (Functor.const _).obj (𝟙_ A) ⋙ K.one

/-- The comparison of the half-planes with the halves, backwards. -/
def pairBack : Path mulMap.toHom.{w} (configHom (DiscConfiguration.pair 0)) :=
  ((tamePath.{w} isTame_pairFamily).symm).cast
    (congrArg PlanesEmbedding.toHom pairFamily_one).symm
    (congrArg PlanesEmbedding.toHom pairFamily_zero).symm

theorem pairBack_apply (t : I) : pairBack.{w} t = (pairFamily (σ t)).toHom :=
  rfl

namespace StripMultiplication

variable {K} (S : StripMultiplication K) {l : ℕ}

/-- The multiplication at two strips. -/
def mulS (x : Fin 2 → A) : K.pt 2 x ⟶ K.val (x 0 ⊗ x 1) :=
  K.ofNatIso S.mul x

instance (x : Fin 2 → A) : IsIso (Hom.fibre (S.mulS x)) :=
  (S.mul.app x).isIso_hom

/-- The multiplication and the unit at round discs. -/
def toPlane : PlaneMultiplication K where
  mul x := Elements.move (S.mulS x) pairBack
  mul_base _ := rfl
  isIso_mul x := DiskFunctor.Elements.isIso_fibre_move (S.mulS x) pairBack
  mul_natural {x y} φ := by
    refine (comp_move _ _ _).trans (Eq.trans ?_ (move_comp _ _ _).symm)
    refine move_ext (K.lift_comp_ofNatIso S.mul φ) _ _ fun t => ?_
    show 𝟙 _ ≫ pairBack t = pairBack t ≫ 𝟙 _
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  unit x := K.ofNatIso S.unit x
  unit_base _ := congrArg PlanesEmbedding.toHom spreadConfig_drop_zero.symm
  isIso_unit x := (S.unit.app x).isIso_hom
  unit_natural φ := by
    exact (K.lift_comp_ofNatIso S.unit φ).trans
      ((congrArg (fun e => _ ≫ Elements.lift e) (K.one.map_id _)).trans
        ((congrArg (_ ≫ ·) (lift_id _)).trans (Category.comp_id _)))

/-! ### Words of strips -/

/-- The unit among any planes. -/
def unitS (x : Fin l → A) : K.pt l x ⟶ K.val (𝟙_ A) :=
  K.sel Fin.elim0 elim0_injective x Fin.elim0 (fun i => i.elim0) ≫ K.ofNatIso S.unit Fin.elim0

theorem unitAt_eq (x : Fin l → A) : S.toPlane.unitAt x rfl = S.unitS x := by
  rw [PlaneMultiplication.unitAt, eqToHom_refl, CategoryTheory.Functor.map_id, lift_id,
    Category.comp_id]
  rfl

/-- The first two of three planes multiplied, beside the third. -/
def leftS (x : Fin 3 → A) : K.pt 3 x ⟶ K.pt 2 (pairObj (x 0 ⊗ x 1) (x 2)) :=
  K.pairTo mulLeftMap.toHom (K.sel (firstTwo 1) (firstTwo_injective 1) x _ (fun _ => rfl) ≫
      S.mulS _) (K.π x 2)
    ((congrArg (fun e => PlanesEmbedding.toHom e ≫ planeProj 0)
      besideEmbedding_one_mulMap).symm.trans (besideEmbedding_comp_planeProj_zero mulMap))
    ((congrArg (fun e => PlanesEmbedding.toHom e ≫ planeProj 1)
      besideEmbedding_one_mulMap).symm.trans (besideEmbedding_comp_planeProj_one mulMap))

/-- The last two of three planes multiplied, after the first. -/
def rightS (x : Fin 3 → A) : K.pt 3 x ⟶ K.pt 2 (pairObj (x 0) (x 1 ⊗ x 2)) :=
  K.pairTo mulRightMap.toHom (K.π x 0) (K.sel Fin.succ (Fin.succ_injective 2) x _ (fun _ => rfl) ≫
      S.mulS _)
    ((congrArg (fun e => PlanesEmbedding.toHom e ≫ planeProj 0) besideRight_mulMap).symm.trans
      (besideRight_comp_planeProj_zero mulMap))
    ((congrArg (fun e => PlanesEmbedding.toHom e ≫ planeProj 1) besideRight_mulMap).symm.trans
      (besideRight_comp_planeProj_one mulMap))

/-- The unit before a plane. -/
def unitLeftS (x : Fin 1 → A) : K.pt 1 x ⟶ K.pt 2 (pairObj (𝟙_ A) (x 0)) :=
  K.pairTo unitLeftMap.toHom (S.unitS x) (K.π x 0) unitLeftMap_comp_planeProj_zero
    unitLeftMap_comp_planeProj_one

/-- The unit after a plane. -/
def unitRightS (x : Fin 1 → A) : K.pt 1 x ⟶ K.pt 2 (pairObj (x 0) (𝟙_ A)) :=
  K.pairTo unitRightMap.toHom (K.π x 0) (S.unitS x) unitRightMap_comp_planeProj_zero
    unitRightMap_comp_planeProj_one

variable (K) in
/-- Two planes exchanged. -/
def swapS (a b : A) : K.pt 2 (pairObj a b) ⟶ K.pt 2 (pairObj b a) :=
  K.sel _ (swapFirst 0).symm.injective _ _ (cons_swapFirst_symm a b Fin.elim0)

/-! ### Words of round discs as moved words of strips -/

variable (a b c : A) {g : planes.{w} 3 ⟶ planes.{w} 2}

theorem mulAt_eq_move (x : Fin l → A) (s : Fin 2 → Fin l) (hs : Function.Injective s) :
    S.toPlane.mulAt x s hs rfl = K.sel s hs x _ (fun _ => rfl) ≫
      Elements.move (S.mulS fun j => x (s j)) pairBack :=
  congrArg (_ ≫ ·) (S.toPlane.mulTo_rfl _)

theorem fuseTo_pairObj :
    S.toPlane.fuseTo (pairObj a b) _ (merge_cons a b Fin.elim0) ≫
        K.πTo (Fin.cons (a ⊗ b) Fin.elim0) 0 rfl =
      Elements.move (S.mulS (pairObj a b)) pairBack := by
  refine (S.toPlane.fuseTo_πTo_zero _ _ _ _).trans ?_
  refine (S.mulAt_eq_move _ _ _).trans ?_
  have e : (fun j => pairObj a b (firstTwo 0 j)) = pairObj a b :=
    funext fun j => by fin_cases j <;> rfl
  have h : ∀ (y : Fin 2 → A) (hy : pairObj a b = y) (e' : ∀ j, pairObj a b (firstTwo 0 j) = y j),
      K.sel (firstTwo 0) (firstTwo_injective 0) (pairObj a b) y e' =
        Elements.lift ((K.mult 2).map (eqToHom hy)) := by
    rintro _ rfl e'
    rw [K.sel_id _ (funext fun j => by fin_cases j <;> rfl), eqToHom_refl,
      CategoryTheory.Functor.map_id, lift_id]
  rw [h _ e.symm]
  have h' : ∀ (y : Fin 2 → A) (hy : pairObj a b = y),
      Elements.lift ((K.mult 2).map (eqToHom hy)) ≫ Elements.move (S.mulS y) pairBack =
        Elements.move (S.mulS (pairObj a b)) pairBack ≫
          Elements.lift (K.one.map (eqToHom (by rw [hy]))) := by
    rintro _ rfl
    rw [eqToHom_refl, eqToHom_refl, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      lift_id, lift_id, Category.id_comp, Category.comp_id]
  exact (h' _ e.symm).trans
    ((congrArg (fun e => _ ≫ Elements.lift e) (K.one.map_id _)).trans
      ((congrArg (_ ≫ ·) (lift_id _)).trans (Category.comp_id _)))

theorem fuseTo_beside (γ : Path (Hom.base (S.leftS (Fin.cons a (pairObj b c)))) g)
    (ht : ∀ t, γ t = (besideEmbedding 1 (pairFamily (σ t))).toHom) :
    S.toPlane.fuseTo (Fin.cons a (pairObj b c)) _ (merge_cons a b (Fin.cons c Fin.elim0)) =
      Elements.move (S.leftS (Fin.cons a (pairObj b c))) γ := by
  refine K.hom_ext_πTo (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
  · refine (S.toPlane.fuseTo_πTo_zero _ _ _ _).trans ((S.mulAt_eq_move _ _ _).trans ?_)
    refine (comp_move _ _ _).trans (Eq.trans ?_ (move_comp _ _ γ).symm)
    refine move_ext ?_ _ _ fun t => ?_
    · exact ((congrArg (_ ≫ ·) (K.πTo_rfl _ _)).trans (K.pairTo_π_zero _ _ _ _ _)).symm
    · show pick (firstTwo 1) ≫ pairBack t = γ t ≫ Hom.base (K.πTo _ 0 rfl)
      rw [ht, K.πTo_base, pairBack_apply]
      exact (besideEmbedding_comp_planeProj_zero _).symm
  · refine (S.toPlane.fuseTo_πTo_succ _ _ _ 0 rfl).trans (Eq.trans ?_ (move_comp _ _ γ).symm)
    refine Eq.trans ?_ (move_eq_self _ _ fun t => ?_).symm
    · exact (K.πTo_rfl _ _).trans
        ((congrArg (_ ≫ ·) (K.πTo_rfl _ _)).trans (K.pairTo_π_one _ _ _ _ _)).symm
    · show γ t ≫ Hom.base (K.πTo _ (Fin.succ 0) rfl) =
        mulLeftMap.toHom ≫ Hom.base (K.πTo _ (Fin.succ 0) rfl)
      rw [ht, K.πTo_base, ← besideEmbedding_one_mulMap]
      exact (besideEmbedding_comp_planeProj_one _).trans
        (besideEmbedding_comp_planeProj_one _).symm

/-- The last two multiplied after the first, at round discs, from the same at strips. -/
theorem rotate_fuseTo_swap (γ : Path (Hom.base (S.rightS (Fin.cons a (pairObj b c)))) g)
    (ht : ∀ t, γ t = (besideRight (pairFamily (σ t))).toHom) :
    K.sel _ (rotateThree 0).symm.injective _ _ (cons_rotateThree_symm a b c Fin.elim0) ≫
        S.toPlane.fuseTo _ _ (merge_cons b c (Fin.cons a Fin.elim0)) ≫
          K.sel _ (swapFirst 0).symm.injective _ _ (cons_swapFirst_symm (b ⊗ c) a Fin.elim0) =
      Elements.move (S.rightS (Fin.cons a (pairObj b c))) γ := by
  refine K.hom_ext_πTo (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
  · refine Eq.trans ?_ (Eq.trans ?_ (move_comp _ _ γ).symm)
      (b := K.π (Fin.cons a (pairObj b c)) 0)
    · simp only [Category.assoc]
      refine (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (K.sel_πTo (swapFirst 0).symm.injective
        (Fin.cons (b ⊗ c) (Fin.cons a Fin.elim0)) (pairObj a (b ⊗ c))
        (cons_swapFirst_symm (b ⊗ c) a Fin.elim0) 0 (a := a) rfl)).trans
        (S.toPlane.fuseTo_πTo_succ (Fin.cons b (Fin.cons c (Fin.cons a Fin.elim0)))
          (Fin.cons (b ⊗ c) (Fin.cons a Fin.elim0)) (merge_cons b c _) 0 (a := a) rfl))).trans ?_
      exact (K.sel_πTo (rotateThree 0).symm.injective (Fin.cons a (pairObj b c))
        (Fin.cons b (Fin.cons c (Fin.cons a Fin.elim0)))
        (cons_rotateThree_symm a b c Fin.elim0) _ (a := a) rfl).trans (K.πTo_rfl _ _)
    · refine Eq.trans ?_ (move_eq_self _ _ fun t => ?_).symm
      · exact ((congrArg (_ ≫ ·) (K.πTo_rfl _ _)).trans (K.pairTo_π_zero _ _ _ _ _)).symm
      · show γ t ≫ Hom.base (K.πTo _ 0 rfl) = mulRightMap.toHom ≫ Hom.base (K.πTo _ 0 rfl)
        rw [ht, K.πTo_base, ← besideRight_mulMap]
        exact (besideRight_comp_planeProj_zero _).trans (besideRight_comp_planeProj_zero _).symm
  · refine Eq.trans ?_ (Eq.trans ?_ (move_comp _ _ γ).symm)
      (b := K.sel Fin.succ (Fin.succ_injective 2) (Fin.cons a (pairObj b c)) _ (fun _ => rfl) ≫
        Elements.move (S.mulS fun j => (Fin.cons a (pairObj b c) : Fin 3 → A) j.succ) pairBack)
    · simp only [Category.assoc]
      refine (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (K.sel_πTo _ _ _ _ (Fin.succ 0) rfl)).trans
        (S.toPlane.fuseTo_πTo_zero _ _ _ _))).trans ?_
      refine (S.toPlane.sel_mulAt _ _ _ _ _ _).trans ?_
      refine (S.toPlane.mulAt_eq _ (σ' := Fin.succ)
        (funext fun j => by fin_cases j <;> rfl)).trans ?_
      exact S.mulAt_eq_move _ _ _
    · refine (comp_move _ _ _).trans ?_
      refine move_ext ?_ _ _ fun t => ?_
      · exact ((congrArg (_ ≫ ·) (K.πTo_rfl _ _)).trans (K.pairTo_π_one _ _ _ _ _)).symm
      · show pick Fin.succ ≫ pairBack t = γ t ≫ Hom.base (K.πTo _ (Fin.succ 0) rfl)
        rw [ht, K.πTo_base, pairBack_apply]
        exact (besideRight_comp_planeProj_one _).symm

end StripMultiplication

end FactorizationHomology.Bridge

end
