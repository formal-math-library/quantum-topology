/-
The five equations at round discs from the five equations of strips.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.RowMoves
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.StripWords

/-!
# From the isotopies of strips to the motions of round discs

A multiplication by strips has the cells of given isomorphisms when the standard isotopies move
its words to one another with them. When these are the associator, the unitors, the braiding and
the twist, the multiplication at round discs is balanced: the motions of round discs are
homotopic to the isotopies between the comparisons of their ends.

## Main definitions

* `StripMultiplication.HasCells`: the cells with given isomorphisms.

## Main results

* `StripMultiplication.HasCells.isBalanced_toPlane`.
-/

universe vA uA v u w

open CategoryTheory MonoidalCategory Canon InfinityCat InfinityCat.OperadicNerve
  FactorizationHomology.Disk2Op
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements PlaneCoordinates

/-- Two squares of moves with homotopic paths move alike. -/
theorem DiskFunctor.Elements.move_move_congr {C : Type*} [Category C]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {hC : ContinuousComp C} {P : C → Prop}
    {F : DiskFunctor.{v, u} hC P} {X Y : F.Elements} (f : X ⟶ Y)
    {e e' g : X.base.1 ⟶ Y.base.1} (p : Path (Hom.base f) e) (q : Path e g)
    (p' : Path (Hom.base f) e') (q' : Path e' g)
    (h : (p.trans q).Homotopic (p'.trans q')) :
    Elements.move (Elements.move f p) q = Elements.move (Elements.move f p') q' :=
  (move_trans f p q).trans ((move_congr f h).trans (move_trans f p' q').symm)

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A] [MonoidalCategory A]
  {K : PlaneCoordinates F A}

namespace StripMultiplication

variable (S : StripMultiplication K)

/-- The isotopies of associativity, of the units and of the braiding, and the rotation, move the
words of strips to one another with given isomorphisms. -/
structure HasCells (α' : ∀ a b c : A, (a ⊗ b) ⊗ c ≅ a ⊗ (b ⊗ c)) (l' : ∀ a : A, 𝟙_ A ⊗ a ≅ a)
    (r' : ∀ a : A, a ⊗ 𝟙_ A ≅ a) (β' : ∀ a b : A, a ⊗ b ≅ b ⊗ a) (θ : ∀ a : A, a ≅ a) : Prop where
  assoc : ∀ a b c, RowEq (S.rightS (Fin.cons a (pairObj b c)) ≫ S.mulS (pairObj a (b ⊗ c)))
    ((S.leftS (Fin.cons a (pairObj b c)) ≫ S.mulS (pairObj (a ⊗ b) c)) ≫
      Elements.lift (K.one.map (α' a b c).hom))
  unit_left : ∀ a, RowEq (K.π (Fin.cons a Fin.elim0) (0 : Fin 1))
    ((S.unitLeftS (Fin.cons a Fin.elim0) ≫ S.mulS (pairObj (𝟙_ A) a)) ≫
      Elements.lift (K.one.map (l' a).hom))
  unit_right : ∀ a, RowEq (K.π (Fin.cons a Fin.elim0) (0 : Fin 1))
    ((S.unitRightS (Fin.cons a Fin.elim0) ≫ S.mulS (pairObj a (𝟙_ A))) ≫
      Elements.lift (K.one.map (r' a).hom))
  braiding : ∀ a b g (γ : Path (Hom.base (swapS K a b ≫ S.mulS (pairObj b a))) g),
    (∀ t, γ t = (braidIsotopy (σ t)).toHom) →
      Elements.move (swapS K a b ≫ S.mulS (pairObj b a)) γ =
        S.mulS (pairObj a b) ≫ Elements.lift (K.one.map (β' a b).hom)
  twist : ∀ a g (γ : Path (Hom.base (K.π (Fin.cons a Fin.elim0) (0 : Fin 1))) g),
    (∀ t, γ t = (rotationIsotopy (σ t)).toHom) →
      Elements.move (K.π (Fin.cons a Fin.elim0) (0 : Fin 1)) γ =
        K.π (Fin.cons a Fin.elim0) (0 : Fin 1) ≫ Elements.lift (K.one.map (θ a).hom)

variable {S} (a b c : A)

omit [MonoidalCategory A] in
theorem base_comp_πTo_zero {l : ℕ} {x : Fin l → A} {y : Fin 1 → A} (m : K.pt l x ⟶ K.pt 1 y)
    {d : A} (h : y 0 = d) : Hom.base (m ≫ K.πTo y 0 h) = Hom.base m :=
  (congrArg (_ ≫ ·) ((K.πTo_base _ _ _).trans planeProj_zero)).trans (Category.comp_id _)

theorem rightS_mulS_base :
    Hom.base (S.rightS (Fin.cons a (pairObj b c)) ≫ S.mulS (pairObj a (b ⊗ c))) =
      (assocEnd 1).toHom := by
  rw [assocEnd, pairFamily_one, besideRight_mulMap]
  exact (PlanesEmbedding.toHom_comp _ _).symm

theorem leftS_mulS_base :
    Hom.base (S.leftS (Fin.cons a (pairObj b c)) ≫ S.mulS (pairObj (a ⊗ b) c)) =
      (assocStart 1).toHom := by
  rw [assocStart, pairFamily_one, besideEmbedding_one_mulMap]
  exact (PlanesEmbedding.toHom_comp _ _).symm

theorem unitLeftS_mulS_base :
    Hom.base (S.unitLeftS (Fin.cons a Fin.elim0) ≫ S.mulS (pairObj (𝟙_ A) a)) =
      (unitLeftStart 1).toHom := by
  rw [unitLeftStart, pairFamily_one, spreadConfig_drop_one]
  exact (PlanesEmbedding.toHom_comp _ _).symm

theorem unitRightS_mulS_base :
    Hom.base (S.unitRightS (Fin.cons a Fin.elim0) ≫ S.mulS (pairObj a (𝟙_ A))) =
      (unitRightStart 1).toHom := by
  rw [unitRightStart, pairFamily_one, ← comp_assoc, drop_one_comp_swap]
  exact (PlanesEmbedding.toHom_comp _ _).symm

theorem swapS_mulS_base :
    Hom.base (swapS K a b ≫ S.mulS (pairObj b a)) = (halfTurnEnd 1).toHom := by
  rw [halfTurnEnd, pairFamily_one]
  refine Eq.trans ?_ (PlanesEmbedding.toHom_comp _ _).symm
  rw [spreadConfig_relabel_toHom]
  rfl

theorem braidIsotopy_zero' : braidIsotopy 0 = mulMap := by
  refine eq_of_complexMap (funext fun i => Subsingleton.elim (α := Fin 1) _ _) fun i z => ?_
  have hi : ∀ θ, (turn 2 θ).index = id := fun θ => rfl
  simp [braidIsotopy, complexMap_comp, complexMap_turn, hi]

theorem braidIsotopy_one' : braidIsotopy 1 = halfTurnEnd 1 := by
  refine eq_of_complexMap (funext fun i => Subsingleton.elim (α := Fin 1) _ _) fun i z => ?_
  have hi : ∀ θ, (turn 2 θ).index = id := fun θ => rfl
  rw [halfTurnEnd, pairFamily_one, spreadConfig_relabel_swapFirst, complexMap_comp (f := swapMap),
    Function.comp_apply]
  fin_cases i <;>
    simp [braidIsotopy, complexMap_comp, complexMap_turn, hi, Complex.exp_neg,
      Complex.exp_pi_mul_I, mulMap, swapMap, strips, -Complex.ofReal_exp] <;>
    simp [complexMap, planeCoords] <;> ring_nf

theorem growMotion_one_norm_zero : growMotion 1 norm_one 0 = unitLeftStart 0 := by
  rw [growMotion, config_grow_one_zero, spreadConfig_compConfig, unitLeftStart, pairFamily_zero]

theorem growMotion_neg_one_zero : growMotion (-1) (by simp) 0 = unitRightStart 0 := by
  rw [growMotion, config_grow_neg_one_zero]
  simp only [spreadConfig_compConfig, unitRightStart, pairFamily_zero]

variable [BraidedCategory A] [BalancedBraided A]
  (h : S.HasCells (fun a b c => α_ a b c) (fun a => λ_ a) (fun a => ρ_ a) (fun a b => β_ a b)
    fun a => BalancedBraided.twist a)
include h

theorem HasCells.move_assocRight {g : planes.{w} (0 + 3) ⟶ planes.{w} (0 + 1)}
    (γ : Path (Hom.base (S.toPlane.assocRight a b c (Fin.elim0 : Fin 0 → A))) g)
    (hγ : ∀ t, γ t = configHom ((DiscMotion.assoc 0).config (σ t))) :
    Elements.move (S.toPlane.assocRight a b c Fin.elim0) γ =
      S.toPlane.assocLeft a b c Fin.elim0 := by
  refine K.hom_ext_πTo (Fin.cases ?_ fun i => i.elim0)
  let εR := familyPath (H := fun t => assocEnd (σ t))
    (isTame_assocEnd.comp_right unitInterval.continuous_symm)
    (a := Hom.base (S.rightS (Fin.cons a (pairObj b c)) ≫ S.mulS (pairObj a (b ⊗ c))))
    (b := (assocEnd 0).toHom) (by rw [unitInterval.symm_zero]; exact rightS_mulS_base a b c)
    (by rw [unitInterval.symm_one])
  let εL := familyPath (H := fun t => assocStart (σ t))
    (isTame_assocStart.comp_right unitInterval.continuous_symm)
    (a := Hom.base (S.leftS (Fin.cons a (pairObj b c)) ≫ S.mulS (pairObj (a ⊗ b) c)))
    (b := (assocStart 0).toHom) (by rw [unitInterval.symm_zero]; exact leftS_mulS_base a b c)
    (by rw [unitInterval.symm_one])
  have eR := S.assocRight_π a b c εR fun _ => rfl
  have eL := S.assocLeft_π a b c εL fun _ => rfl
  have h₁ : RowEq (S.rightS (Fin.cons a (pairObj b c)) ≫ S.mulS (pairObj a (b ⊗ c)))
      (Elements.move (S.toPlane.assocRight a b c Fin.elim0) γ ≫ K.πTo _ 0 rfl) := by
    refine RowEq.trans ?_ (RowEq.of_move_comp _ γ rfl (H := fun t => assocMotion (σ t))
      (isTame_assocMotion.comp_right unitInterval.continuous_symm)
      (fun t => isAxial_assocMotion _) hγ)
    refine (congrArg (RowEq _) eR).mpr ?_
    exact RowEq.of_family (fun t => (isAxial_besideRight (isAxial_pairFamily _)).comp
      (isAxial_pairFamily _)) (isTame_assocEnd.comp_right unitInterval.continuous_symm) εR
      fun _ => rfl
  have h₂ : RowEq (S.rightS (Fin.cons a (pairObj b c)) ≫ S.mulS (pairObj a (b ⊗ c)))
      (S.toPlane.assocLeft a b c Fin.elim0 ≫ K.πTo _ 0 rfl) := by
    refine (h.assoc a b c).trans ?_
    refine (congrArg (RowEq _) eL).mpr ?_
    exact (RowEq.of_family (fun t => (isAxial_besideEmbedding 1 (isAxial_pairFamily _)).comp
      (isAxial_pairFamily _)) (isTame_assocStart.comp_right unitInterval.continuous_symm) εL
      fun _ => rfl).comp_lift _
  refine h₁.eq_of_base h₂ ((base_comp_πTo_zero _ rfl).trans
    (Eq.trans ?_ ((congrArg Hom.base eL).trans (Category.comp_id _)).symm))
  show g = (assocStart 0).toHom
  rw [← assocMotion_zero, ← γ.target, hγ, unitInterval.symm_one]
  rfl

theorem HasCells.move_unitLeft {g : planes.{w} (0 + 1) ⟶ planes.{w} (0 + 1)}
    (γ : Path (Hom.base (𝟙 (K.pt (0 + 1) (Fin.cons a (Fin.elim0 : Fin 0 → A))))) g)
    (hγ : ∀ t, γ t = configHom ((DiscMotion.grow 0 1 norm_one).config (σ t))) :
    Elements.move (𝟙 _) γ = S.toPlane.unitLeftWord a Fin.elim0 := by
  refine K.hom_ext_πTo (Fin.cases ?_ fun i => i.elim0)
  let ε := familyPath (H := fun t => unitLeftStart (σ t))
    (isTame_unitLeftStart.comp_right unitInterval.continuous_symm)
    (a := Hom.base (S.unitLeftS (Fin.cons a Fin.elim0) ≫ S.mulS (pairObj (𝟙_ A) a)))
    (b := (unitLeftStart 0).toHom) (by rw [unitInterval.symm_zero]; exact unitLeftS_mulS_base a)
    (by rw [unitInterval.symm_one])
  have eL := S.unitLeftWord_π a ε fun _ => rfl
  have h₁ : RowEq (K.π (Fin.cons a Fin.elim0) (0 : Fin 1))
      (Elements.move (𝟙 (K.pt (0 + 1) (Fin.cons a Fin.elim0))) γ ≫ K.πTo _ 0 rfl) := by
    have h' := RowEq.of_move_comp _ γ rfl (H := fun t => growMotion 1 norm_one (σ t))
      ((isTame_growMotion _ _).comp_right unitInterval.continuous_symm)
      (fun t => by simpa using isAxial_growMotion 1 (by simp) (σ t)) hγ
    exact ((Category.id_comp _).trans (K.πTo_rfl _ _)) ▸ h'
  have h₂ : RowEq (K.π (Fin.cons a Fin.elim0) (0 : Fin 1))
      (S.toPlane.unitLeftWord a Fin.elim0 ≫ K.πTo _ 0 rfl) := by
    refine (h.unit_left a).trans ?_
    refine (congrArg (RowEq _) eL).mpr ?_
    exact (RowEq.of_family (fun t => isAxial_unitLeftStart _)
      (isTame_unitLeftStart.comp_right unitInterval.continuous_symm) ε fun _ => rfl).comp_lift _
  refine h₁.eq_of_base h₂ ?_
  refine (base_comp_πTo_zero _ rfl).trans
    (Eq.trans ?_ ((congrArg Hom.base eL).trans (Category.comp_id _)).symm)
  show g = (unitLeftStart 0).toHom
  rw [← growMotion_one_norm_zero, ← γ.target, hγ, unitInterval.symm_one]
  rfl

theorem HasCells.move_unitRight {g : planes.{w} (0 + 1) ⟶ planes.{w} (0 + 1)}
    (γ : Path (Hom.base (𝟙 (K.pt (0 + 1) (Fin.cons a (Fin.elim0 : Fin 0 → A))))) g)
    (hγ : ∀ t, γ t = configHom ((DiscMotion.grow 0 (-1) (by simp)).config (σ t))) :
    Elements.move (𝟙 _) γ = S.toPlane.unitRightWord a Fin.elim0 := by
  refine K.hom_ext_πTo (Fin.cases ?_ fun i => i.elim0)
  let ε := familyPath (H := fun t => unitRightStart (σ t))
    (isTame_unitRightStart.comp_right unitInterval.continuous_symm)
    (a := Hom.base (S.unitRightS (Fin.cons a Fin.elim0) ≫ S.mulS (pairObj a (𝟙_ A))))
    (b := (unitRightStart 0).toHom) (by rw [unitInterval.symm_zero]; exact unitRightS_mulS_base a)
    (by rw [unitInterval.symm_one])
  have eR := S.unitRightWord_π a ε fun _ => rfl
  have h₁ : RowEq (K.π (Fin.cons a Fin.elim0) (0 : Fin 1))
      (Elements.move (𝟙 (K.pt (0 + 1) (Fin.cons a Fin.elim0))) γ ≫ K.πTo _ 0 rfl) := by
    have h' := RowEq.of_move_comp _ γ rfl
      (H := fun t => growMotion (-1) ((norm_neg (1 : ℂ)).trans norm_one) (σ t))
      ((isTame_growMotion _ _).comp_right unitInterval.continuous_symm)
      (fun t => by simpa using isAxial_growMotion (-1) (by simp) (σ t)) hγ
    exact ((Category.id_comp _).trans (K.πTo_rfl _ _)) ▸ h'
  have h₂ : RowEq (K.π (Fin.cons a Fin.elim0) (0 : Fin 1))
      (S.toPlane.unitRightWord a Fin.elim0 ≫ K.πTo _ 0 rfl) := by
    refine (h.unit_right a).trans ?_
    refine (congrArg (RowEq _) eR).mpr ?_
    exact (RowEq.of_family (fun t => isAxial_unitRightStart _)
      (isTame_unitRightStart.comp_right unitInterval.continuous_symm) ε fun _ => rfl).comp_lift _
  refine h₁.eq_of_base h₂ ?_
  refine (base_comp_πTo_zero _ rfl).trans
    (Eq.trans ?_ ((congrArg Hom.base eR).trans (Category.comp_id _)).symm)
  show g = (unitRightStart 0).toHom
  rw [← growMotion_neg_one_zero, ← γ.target, hγ, unitInterval.symm_one]
  rfl

theorem HasCells.move_braidRight {g : planes.{w} (0 + 2) ⟶ planes.{w} (0 + 1)}
    (γ : Path (Hom.base (S.toPlane.braidRight a b (Fin.elim0 : Fin 0 → A))) g)
    (hγ : ∀ t, γ t = configHom ((DiscMotion.halfTurn 0).config (σ t))) :
    Elements.move (S.toPlane.braidRight a b Fin.elim0) γ =
      S.toPlane.braidLeft a b Fin.elim0 := by
  refine K.hom_ext_πTo (Fin.cases ?_ fun i => i.elim0)
  obtain rfl : g = configHom (DiscConfiguration.pair 0) := by
    rw [← γ.target, hγ, unitInterval.symm_one, config_halfTurn_zero]
  let ε := familyPath (H := fun t => halfTurnEnd (σ t))
    (((isTame_const _).comp isTame_pairFamily).comp_right unitInterval.continuous_symm)
    (a := Hom.base (swapS K a b ≫ S.mulS (pairObj b a)))
    (b := (halfTurnEnd 0).toHom) (by rw [unitInterval.symm_zero]; exact swapS_mulS_base a b)
    (by rw [unitInterval.symm_one])
  let δ := familyPath (H := fun t => braidIsotopy (σ t))
    (isTame_braidIsotopy.comp_right unitInterval.continuous_symm)
    (a := Hom.base (swapS K a b ≫ S.mulS (pairObj b a))) (b := mulMap.toHom)
    (by rw [unitInterval.symm_zero, braidIsotopy_one']; exact swapS_mulS_base a b)
    (by rw [unitInterval.symm_one, braidIsotopy_zero'])
  let γ' := familyPath (H := fun t => halfTurnMotion (σ t))
    ((isTame_spreadConfig (DiscMotion.halfTurn 0).target_eq
      (DiscMotion.halfTurn 0).continuous_centre
      (DiscMotion.halfTurn 0).continuous_scale).comp_right unitInterval.continuous_symm)
    (a := (halfTurnEnd 0).toHom) (b := configHom.{w} (DiscConfiguration.pair 0))
    (by rw [unitInterval.symm_zero, halfTurnEnd, halfTurnMotion, config_halfTurn_one,
      spreadConfig_compConfig, pairFamily_zero])
    (by rw [unitInterval.symm_one, halfTurnMotion, config_halfTurn_zero]; rfl)
  let R : K.pt 2 (pairObj a b) ⟶ K.val (b ⊗ a) := swapS K a b ≫ S.mulS (pairObj b a)
  have hl : Elements.move (S.toPlane.braidRight a b Fin.elim0) γ ≫
      K.πTo (Fin.cons (b ⊗ a) Fin.elim0) 0 rfl = Elements.move (Elements.move R ε) γ' :=
    (move_comp _ _ γ).trans (move_ext (S.braidRight_π a b ε fun _ => rfl) _ γ' fun t =>
      ((congrArg (γ t ≫ ·) ((K.πTo_base _ _ _).trans planeProj_zero)).trans
        (Category.comp_id _)).trans (hγ t))
  have hβ : S.mulS (pairObj a b) ≫ Elements.lift (K.one.map (β_ a b).hom) =
      Elements.move R δ := (h.braiding a b _ δ fun _ => rfl).symm
  have hr : S.toPlane.braidLeft a b Fin.elim0 ≫ K.πTo (Fin.cons (b ⊗ a) Fin.elim0) 0 rfl =
      Elements.move (Elements.move R δ) pairBack := by
    refine (S.braidLeft_π a b).trans ?_
    refine (move_comp (S.mulS (pairObj a b)) (Elements.lift (K.one.map (β_ a b).hom))
      pairBack).trans ?_
    exact move_ext hβ _ pairBack fun t => Category.comp_id (pairBack t)
  refine hl.trans (Eq.trans ?_ hr.symm)
  refine move_move_congr R ε γ' δ pairBack ?_
  have e := pathClass_halfTurn γ'.symm ε.symm pairBack.symm δ.symm
    (fun t => congrArg (fun x => (halfTurnMotion x).toHom) (unitInterval.symm_symm t))
    (fun t => congrArg (fun x => (halfTurnEnd x).toHom) (unitInterval.symm_symm t))
    (fun t => congrArg (fun x => (pairFamily x).toHom) (unitInterval.symm_symm t))
    (fun t => congrArg (fun x => (braidIsotopy x).toHom) (unitInterval.symm_symm t))
  rw [← pathClass_trans, ← pathClass_trans] at e
  have e' := ((FundamentalGroupoid.fromPath_eq_iff_homotopic _ _).1 e).symm₂
  rwa [Path.trans_symm, Path.trans_symm, Path.symm_symm, Path.symm_symm, Path.symm_symm,
    Path.symm_symm] at e'

theorem HasCells.move_twist {g : planes.{w} (0 + 1) ⟶ planes.{w} (0 + 1)}
    (γ : Path (Hom.base (𝟙 (K.pt (0 + 1) (Fin.cons a (Fin.elim0 : Fin 0 → A))))) g)
    (hγ : ∀ t, γ t = configHom ((DiscMotion.fullTurn 0).config (σ t))) :
    Elements.move (𝟙 _) γ =
      Elements.lift ((K.mult 1).map
        (DiscTuple.consIso (BalancedBraided.twist a) (Fin.elim0 : Fin 0 → A)).hom) := by
  refine K.hom_ext_πTo (Fin.cases ?_ fun i => i.elim0)
  refine Eq.trans ?_ (K.lift_consIso_πTo_zero _ _).symm
  refine (move_comp _ _ γ).trans (Eq.trans ?_ (congrArg (· ≫ _) (K.πTo_rfl _ _).symm))
  let δ := familyPath (H := fun t => rotationIsotopy (σ t))
    (isTame_rotationIsotopy.comp_right unitInterval.continuous_symm)
    (a := Hom.base (K.π (Fin.cons a Fin.elim0) (0 : Fin 1)))
    (b := (rotationIsotopy 0).toHom) (by
      rw [unitInterval.symm_zero, ← spreadConfig_fullTurn, config_fullTurn_one]
      exact planeProj_zero.trans (configHom_relabel_one 1).symm)
    (by rw [unitInterval.symm_one])
  refine Eq.trans ?_ (h.twist a _ δ fun _ => rfl)
  refine move_ext ((Category.id_comp _).trans (K.πTo_rfl _ _)) _ _ fun t => ?_
  refine (congrArg (_ ≫ ·) ((K.πTo_base _ _ _).trans planeProj_zero)).trans ?_
  rw [Category.comp_id, hγ, familyPath_apply, ← spreadConfig_fullTurn]
  rfl

/-- With the cells of the balanced structure, the multiplication at round discs is balanced. -/
theorem HasCells.isBalanced_toPlane : S.toPlane.IsBalanced where
  assoc a b c _ γ := h.move_assocRight a b c γ
  unit_left a _ γ := h.move_unitLeft a γ
  unit_right a _ γ := h.move_unitRight a γ
  braiding a b _ γ := h.move_braidRight a b γ
  twist a _ γ := h.move_twist a γ

end StripMultiplication

end FactorizationHomology.Bridge

end
