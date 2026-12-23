/-
The product of two bimodules of pairs of local modules.
-/
import Canon.Lemmas.DefectTQFT.Walls.BraidedBalanced
import Canon.Lemmas.DefectTQFT.Walls.Dolphin

/-!
# The product of two dolphins

* `DefectTQFT.Walls.dolMul`: the morphism of the centre
  `(N ⊗ K) ⊗ (N' ⊗ K') ⟶ (N ⊗_A N') ⊗ (K ⊗_B K')`.
* `DefectTQFT.Walls.dolMul_balanced_left`, `DefectTQFT.Walls.dolMul_balanced_right`,
  `DefectTQFT.Walls.dolMul_outer_left`, `DefectTQFT.Walls.dolMul_outer_right`: it is balanced over
  `(A, B)` and commutes with the outer actions.
-/

universe v u

open CategoryTheory MonoidalCategory Limits MonObj BraidedCategory
open TensorCat

noncomputable section

namespace DefectTQFT.Walls

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E] {A B : E}
  [MonObj A] [MonObj B]

/-- The left action on a local module as a morphism of the centre, with the braiding. -/
def lactPos (N : LocalMod A) :
    (Center.ofBraided E).obj A ⊗ (Center.ofBraided E).obj N.X ⟶ (Center.ofBraided E).obj N.X :=
  (β_ ((Center.ofBraided E).obj A) ((Center.ofBraided E).obj N.X)).hom ≫ actPos N

/-- The underlying morphism of the left action in the centre. -/
theorem lactPos_f (N : LocalMod A) : (lactPos N).f = (β_ A N.X).hom ≫ N.act := by
  change (β_ A N.X).hom ≫ (actPos N).f = _
  rw [actPos_f]
  rfl

/-- The left action on a dolphin as a morphism of the centre. -/
def dolLC (N : LocalMod A) (K : LocalMod B) :
    (Center.ofBraided E).obj A ⊗ dolObj N K ⟶ dolObj N K :=
  (α_ ((Center.ofBraided E).obj A) ((Center.ofBraided E).obj N.X) (revLift K.X)).inv ≫
    lactPos N ▷ revLift K.X

/-- The right action on a dolphin as a morphism of the centre. -/
def dolRC (N : LocalMod A) (K : LocalMod B) : dolObj N K ⊗ revLift B ⟶ dolObj N K :=
  (α_ ((Center.ofBraided E).obj N.X) (revLift K.X) (revLift B)).hom ≫
    (Center.ofBraided E).obj N.X ◁ actNeg K

/-- The underlying morphism of the left action on a dolphin. -/
theorem dolLC_f (N : LocalMod A) (K : LocalMod B) : (dolLC N K).f = dolL N K := by
  refine (congrArg₂ (· ≫ ·) (Center.associator_inv_f ..) rfl).trans ?_
  change (α_ A N.X K.X).inv ≫ (lactPos N).f ▷ K.X = _
  rw [lactPos_f]
  rfl

/-- The underlying morphism of the right action on a dolphin. -/
theorem dolRC_f (N : LocalMod A) (K : LocalMod B) : (dolRC N K).f = dolR N K := by
  change (α_ N.X K.X B).hom ≫ N.X ◁ (actNeg K).f = _
  rw [actNeg_f]
  rfl

variable [IsCommMonObj A] [IsCommMonObj B] [HasCoequalizers E]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The projection to a product of local modules as a morphism of the centre, with the braiding. -/
def projPos (N N' : LocalMod A) :
    (Center.ofBraided E).obj N.X ⊗ (Center.ofBraided E).obj N'.X ⟶
      (Center.ofBraided E).obj (N ⊗ N').X :=
  Functor.LaxMonoidal.μ (Center.ofBraided E) N.X N'.X ≫
    (Center.ofBraided E).map (LocalMod.tensorπ N N')

/-- The projection to a product of local modules as a morphism of the centre, with the inverse
braiding. -/
def projNeg (K K' : LocalMod B) : revLift K.X ⊗ revLift K'.X ⟶ revLift (K ⊗ K').X :=
  revLiftμ K.X K'.X ≫ revLiftMap (LocalMod.tensorπ K K')

/-- The underlying morphism of the projection in the centre. -/
theorem projPos_f (N N' : LocalMod A) : (projPos N N').f = LocalMod.tensorπ N N' :=
  Category.id_comp _

/-- The underlying morphism of the projection in the centre. -/
theorem projNeg_f (K K' : LocalMod B) : (projNeg K K').f = LocalMod.tensorπ K K' :=
  Category.id_comp _

/-- The product of two dolphins mapped to the dolphin of the products, in the centre. -/
def dolMul (N N' : LocalMod A) (K K' : LocalMod B) :
    dolObj N K ⊗ dolObj N' K' ⟶ dolObj (N ⊗ N') (K ⊗ K') :=
  tensorμ _ _ _ _ ≫ (projPos N N' ⊗ₘ projNeg K K')

variable (N N' : LocalMod A) (K K' : LocalMod B)

/-- The product of dolphins is balanced over `A`. -/
theorem dolMul_balanced_left :
    dolL N K ▷ (N'.X ⊗ K'.X) ≫ (dolMul N N' K K').f =
      (β_ A (N.X ⊗ K.X)).hom ▷ (N'.X ⊗ K'.X) ≫ (α_ _ _ _).hom ≫
        (N.X ⊗ K.X) ◁ dolL N' K' ≫ (dolMul N N' K K').f := by
  have hp : lactPos N ▷ _ ≫ projPos N N' =
      (β_ _ _).hom ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ lactPos N' ≫ projPos N N' := by
    apply Center.ext
    change (lactPos N).f ▷ N'.X ≫ (projPos N N').f =
      (β_ A N.X).hom ▷ N'.X ≫ (α_ N.X A N'.X).hom ≫ N.X ◁ (lactPos N').f ≫ (projPos N N').f
    rw [lactPos_f, lactPos_f, projPos_f]
    have e : ((β_ A N.X).hom ≫ N.act) ▷ N'.X ≫ LocalMod.tensorπ N N' =
        (β_ A N.X).hom ▷ N'.X ≫ (α_ N.X A N'.X).hom ≫
          N.X ◁ ((β_ A N'.X).hom ≫ N'.act) ≫ LocalMod.tensorπ N N' := by
      rw [comp_whiskerRight, Category.assoc, LocalMod.tensorπ_condition]
    exact e
  have hc : (β_ ((Center.ofBraided E).obj A) (revLift K.X)).hom ≫
      (β_ (revLift K.X) ((Center.ofBraided E).obj A)).hom = 𝟙 _ := by
    apply Center.ext
    exact (β_ A K.X).hom_inv_id
  have h : dolLC N K ▷ dolObj N' K' ≫ dolMul N N' K K' =
      (β_ ((Center.ofBraided E).obj A) (dolObj N K)).hom ▷ dolObj N' K' ≫ (α_ _ _ _).hom ≫
        dolObj N K ◁ dolLC N' K' ≫ dolMul N N' K K' :=
    balanced_left (lactPos N) (lactPos N') (projPos N N') (projNeg K K') hp hc
  have h' := congrArg Center.Hom.f h
  rw [← dolLC_f, ← dolLC_f]
  exact h'

/-- The product of dolphins is balanced over `B`. -/
theorem dolMul_balanced_right :
    dolR N K ▷ (N'.X ⊗ K'.X) ≫ (dolMul N N' K K').f =
      (α_ _ _ _).hom ≫ (N.X ⊗ K.X) ◁ ((β_ (N'.X ⊗ K'.X) B).inv ≫ dolR N' K') ≫
        (dolMul N N' K K').f := by
  have hp : actNeg K ▷ _ ≫ projNeg K K' =
      (α_ _ _ _).hom ≫ _ ◁ ((β_ _ _).hom ≫ actNeg K') ≫ projNeg K K' := by
    apply Center.ext
    change (actNeg K).f ▷ K'.X ≫ (projNeg K K').f =
      (α_ K.X B K'.X).hom ≫ K.X ◁ ((β_ K'.X B).inv ≫ (actNeg K').f) ≫ (projNeg K K').f
    rw [actNeg_f, actNeg_f, projNeg_f]
    have e : K.act ▷ K'.X ≫ LocalMod.tensorπ K K' = (α_ K.X B K'.X).hom ≫
        K.X ◁ ((β_ K'.X B).inv ≫ K'.act) ≫ LocalMod.tensorπ K K' := by
      rw [LocalMod.tensorπ_condition, LocalMod.lact_eq_inv]
    exact e
  have h : dolRC N K ▷ dolObj N' K' ≫ dolMul N N' K K' =
      (α_ _ _ _).hom ≫ dolObj N K ◁ ((β_ (revLift B) (dolObj N' K')).hom ≫ dolRC N' K') ≫
        dolMul N N' K K' :=
    balanced_right (actNeg K) (actNeg K') (projPos N N') (projNeg K K') hp
  have h' := congrArg Center.Hom.f h
  rw [← dolRC_f, ← dolRC_f]
  exact h'

/-- `A` acts on the product of dolphins through the first factor. -/
theorem dolMul_outer_left :
    (α_ A (N.X ⊗ K.X) (N'.X ⊗ K'.X)).inv ≫ dolL N K ▷ (N'.X ⊗ K'.X) ≫
        (dolMul N N' K K').f =
      A ◁ (dolMul N N' K K').f ≫ dolL (N ⊗ N') (K ⊗ K') := by
  have hp : (α_ _ _ _).inv ≫ lactPos N ▷ _ ≫ projPos N N' =
      _ ◁ projPos N N' ≫ lactPos (N ⊗ N') := by
    apply Center.ext
    refine (congrArg₂ (· ≫ ·) (Center.associator_inv_f ..) rfl).trans ?_
    change (α_ A N.X N'.X).inv ≫ (lactPos N).f ▷ N'.X ≫ (projPos N N').f =
      A ◁ (projPos N N').f ≫ (lactPos (N ⊗ N')).f
    rw [lactPos_f, lactPos_f, projPos_f]
    exact (LocalMod.bimodπ_actLeft N N').symm.trans
      (congrArg (A ◁ LocalMod.tensorπ N N' ≫ ·) (LocalMod.tensor_actLeft N N'))
  have h : (α_ _ _ _).inv ≫ dolLC N K ▷ dolObj N' K' ≫ dolMul N N' K K' =
      _ ◁ dolMul N N' K K' ≫ dolLC (N ⊗ N') (K ⊗ K') :=
    outer_left (lactPos N) (lactPos (N ⊗ N')) (projPos N N') (projNeg K K') hp
  have h' := congrArg Center.Hom.f h
  rw [← dolLC_f, ← dolLC_f]
  refine (congrArg₂ (· ≫ ·) (Center.associator_inv_f ..) rfl).symm.trans h'

/-- `B` acts on the product of dolphins through the second factor. -/
theorem dolMul_outer_right :
    (α_ (N.X ⊗ K.X) (N'.X ⊗ K'.X) B).hom ≫ (N.X ⊗ K.X) ◁ dolR N' K' ≫
        (dolMul N N' K K').f =
      (dolMul N N' K K').f ▷ B ≫ dolR (N ⊗ N') (K ⊗ K') := by
  have hp : (α_ _ _ _).hom ≫ _ ◁ actNeg K' ≫ projNeg K K' =
      projNeg K K' ▷ _ ≫ actNeg (K ⊗ K') := by
    apply Center.ext
    change (α_ K.X K'.X B).hom ≫ K.X ◁ (actNeg K').f ≫ (projNeg K K').f =
      (projNeg K K').f ▷ B ≫ (actNeg (K ⊗ K')).f
    rw [actNeg_f, actNeg_f, projNeg_f]
    exact (LocalMod.tensorπ_act K K').symm
  have h : (α_ _ _ _).hom ≫ dolObj N K ◁ dolRC N' K' ≫ dolMul N N' K K' =
      dolMul N N' K K' ▷ _ ≫ dolRC (N ⊗ N') (K ⊗ K') :=
    outer_right (actNeg K') (actNeg (K ⊗ K')) (projPos N N') (projNeg K K') hp
  have h' := congrArg Center.Hom.f h
  rw [← dolRC_f, ← dolRC_f]
  exact h'

end DefectTQFT.Walls
