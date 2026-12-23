import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.MovingSaddle
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.TurnedFrame
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Standard
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Sweep

/-!
# The standard saddle

Saddle models whose frames are constant on each member and whose labels are the first coordinates
of the frames deform to the standard one: first the critical values go linearly to the parabola
with the same top which leaves the box at the nearest interval of the first time, then the
intervals, the critical times and the second coordinates of the frames go linearly to the standard
ones.  So a map into the families of saddles of one slot given by such models is homotopic to the
standard saddles over the first coordinates of the frames.

## Main definitions

* `CobordismLow.Sites.standardSaddle`: the standard saddles over simplices read in the directions.

## Main results

* `CobordismLow.Sites.isHomotopic_standardSaddle`: models deform to standard saddles.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.Local (unitIndex vertexMap)
open CobordismLow.Opens (fieldBord)
open scoped ContDiff Topology unitInterval

noncomputable section

namespace CobordismLow.Sites

variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {k : Fin 2 → ℕ}
  {θ : ∀ i, Fin (k i + 1) →o Fin 2} {m : ℕ}

/-! ### Maps of models -/

variable (d : Local.Index 2) (β : Fin (Bridge.toCanonGamma.obj d.1).card)
  {η : ∀ i, Fin ((d.2.unop i).len + 1) →o Fin 2} {K : SSet.{0}}

/-- Models over each simplex, agreeing on faces, give a map into the families of saddles. -/
def saddleMap (S : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
      SaddleModel (Canon.TopologicalSimplex L.unop.len) η)
    (hS : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L),
      (S (K.map f x)).AgreesAlong (S x) (Canon.TopologicalSimplex.map f.unop)) :
    K ⟶ (saddlePart d β η : SSet.{0}) where
  app L := ↾fun x ↦ ⟨(S x).labelled β (a := L.unop) (ContinuousMap.id _),
    (S x).isSaddleAt_labelled β _⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext <|
    ((hS f x).labelled_eq β (ContinuousMap.id _)).trans
      ((S x).labelled_comp_map β (ContinuousMap.id _) f.unop)

/-- Models over each simplex times the interval, agreeing on faces, give a deformation. -/
def saddleSweep (S : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
      SaddleModel (Canon.TopologicalSimplex L.unop.len × I) η)
    (hS : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L),
      (S (K.map f x)).AgreesAlong (S x)
        ((Canon.TopologicalSimplex.map f.unop).prodMap (ContinuousMap.id I))) :
    Sweep K (saddlePart d β η : SSet.{0}) where
  value _ x b w := ⟨(S x).labelled β (a := ⦋b⦌) w, (S x).isSaddleAt_labelled β w⟩
  map_value _ x b c α w :=
    Subtype.ext ((S x).labelled_comp_map β (a := ⦋b⦌) (b := ⦋c⦌) w α).symm
  value_map _ _ f x b w := Subtype.ext ((hS f x).labelled_eq β (a := ⦋b⦌) w)

/-! ### The standard saddle -/

/-- The rotated frames are positively oriented. -/
theorem frameDet_rotatedFrames_pos (b : Slices.Directions) :
    0 < frameDet (rotatedFrames.frame b) := by
  have h : 0 ≤ frameDet (rotatedFrames.frame b) := by
    simp [frameDet, rotatedFrames]
    nlinarith [mul_self_nonneg (b.1 0), mul_self_nonneg (b.1 1)]
  exact h.lt_of_ne' (rotatedFrames.aligned b 0).1

/-- Zero has the slots in the standard intervals. -/
theorem hasSlots_standardGrid (θ : ∀ i, Fin (k i + 1) →o Fin 2) :
    HasSlots (standardGrid P θ) θ fun _ ↦ ![0, 0] := fun p i j ↦ by
  rcases Fin.exists_fin_two.1 ⟨θ i j, rfl⟩ with e | e <;> fin_cases i <;>
    simp_all [standardGrid, Exchange.boxGrid]

/-- The standard model of a saddle over the directions. -/
def standardSaddleModel (θ : ∀ i, Fin (k i + 1) →o Fin 2)
    (hθ : ∀ i, θ i 0 = 0 ∧ θ i (Fin.last _) = 1) : SaddleModel Slices.Directions θ :=
  .parabolic (standardGrid _ θ) (.const _ 0) (.const _ 0) rotatedFrames.frame
    (hasSlots_standardGrid θ) hθ frameDet_rotatedFrames_pos

variable {S₀ : SSet.{0}} (Rd : DimensionOne.SimplexReading S₀ Slices.Directions)

/-- **The standard saddles over simplices read in the directions.** -/
def standardSaddle (hη : ∀ i, η i 0 = 0 ∧ η i (Fin.last _) = 1) :
    S₀ ⟶ (saddlePart d β η : SSet.{0}) :=
  saddleMap d β
    (fun L u ↦ (standardSaddleModel η hη).comap (Rd.read u))
    fun L L' f u ↦ by
      rw [Rd.read_map f u]
      exact ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- A standard saddle is the labelled family of the standard model. -/
theorem standardSaddle_app (hη : ∀ i, η i 0 = 0 ∧ η i (Fin.last _) = 1)
    {L : SimplexCategoryᵒᵖ} (u : S₀.obj L) :
    (((standardSaddle d β Rd hη).app L u).1 :
        StructuredFamily (fieldStructure labelType) _ _ L.unop) =
      (standardSaddleModel η hη).labelled β (Rd.read u) :=
  ((standardSaddleModel η hη).agreesAlong_comap _).labelled_eq β (ContinuousMap.id _)

/-! ### The deformation -/

/-- A strict inequality kept along a segment. -/
theorem convexMix_lt {x y x' y' : ℝ} (h : x < y) (h' : x' < y') (t : I) :
    (1 - (t : ℝ)) * x + t * x' < (1 - (t : ℝ)) * y + t * y' := by
  rcases t.2.1.lt_or_eq with ht | ht
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 t.2.2))
      (mul_lt_mul_of_pos_left h' ht)
  · simp [← ht, h]

namespace SaddleModel

variable (S : SaddleModel P θ)

/-- The model with the parabola of the same top. -/
def toParabola : SaddleModel P θ :=
  .parabolic S.grid S.centre S.value S.frame S.hasSlots S.isSaddleGrid.ends S.det_pos

/-- The profile going linearly to the parabola. -/
def straighten : SaddleModel (P × I) θ where
  grid := S.grid.comap .fst
  profile q := (1 - (q.2.2 : ℝ)) * S.profile (q.1, q.2.1) +
    (q.2.2 : ℝ) * S.toParabola.profile (q.1, q.2.1)
  centre := S.centre.comp .fst
  frame := S.frame.comp .fst
  isSaddleGrid :=
    have hμ := (S.isSaddleGrid.smooth.pullback (continuous_fst : Continuous
      (Prod.fst : P × I → P))).mono (fun _ _ ↦ trivial : univ ⊆ _)
    have hp := (S.toParabola.isSaddleGrid.smooth.pullback (continuous_fst : Continuous
      (Prod.fst : P × I → P))).mono (fun _ _ ↦ trivial : univ ⊆ _)
    { smooth := IsSmoothAlongFibres.comp_contDiff
        (g := fun z : (ℝ × ℝ) × ℝ ↦ (1 - z.2) * z.1.1 + z.2 * z.1.2) (by fun_prop)
        ((hμ.prodMk hp).prodMk (IsSmoothAlongFibres.of_contDiff_param
          (g := fun z : ℝ × ℝ ↦ z.2) contDiff_snd (φ := fun p : P × I ↦ (p.2 : ℝ))
          (by fun_prop) univ)) isOpen_univ
      concave := fun ⟨p, t⟩ X ↦ by
        have h₁ : ContDiff ℝ 2 fun x ↦ S.profile (x, p) := contDiff_iff_contDiffAt.2 fun x ↦
          (S.isSaddleGrid.smooth.1 (x, p) trivial).of_le (WithTop.coe_le_coe.2 le_top)
        have h₂ : ContDiff ℝ 2 fun x ↦ S.toParabola.profile (x, p) :=
          contDiff_iff_contDiffAt.2 fun x ↦
            (S.toParabola.isSaddleGrid.smooth.1 (x, p) trivial).of_le
              (WithTop.coe_le_coe.2 le_top)
        show iteratedDeriv 2
          (fun x ↦ (1 - (t : ℝ)) * S.profile (x, p) + t * S.toParabola.profile (x, p)) X < 0
        rw [iteratedDeriv_fun_add (contDiffAt_const.mul h₁.contDiffAt)
          (contDiffAt_const.mul h₂.contDiffAt), iteratedDeriv_const_mul_field,
          iteratedDeriv_const_mul_field]
        exact (convexMix_lt (S.isSaddleGrid.concave p X) (S.toParabola.isSaddleGrid.concave p X)
          t).trans_eq (by ring)
      deriv_centre := fun ⟨p, t⟩ ↦ by
        show deriv (fun x ↦ (1 - (t : ℝ)) * S.profile (x, p) + t * S.toParabola.profile (x, p))
          (S.centre p) = 0
        rw [deriv_fun_add (((S.isSaddleGrid.smooth.1 (S.centre p, p) trivial).differentiableAt
            (by simp)).const_mul _)
          (((S.toParabola.isSaddleGrid.smooth.1 (S.centre p, p) trivial).differentiableAt
            (by simp)).const_mul _), deriv_const_mul_field, deriv_const_mul_field,
          S.isSaddleGrid.deriv_centre p,
          show deriv (fun x ↦ S.toParabola.profile (x, p)) (S.centre p) = 0 from
            S.toParabola.isSaddleGrid.deriv_centre p]
        simp
      slots := fun ⟨p, t⟩ ↦ by
        have e : (1 - (t : ℝ)) * S.profile (S.centre p, p) +
            t * S.toParabola.profile (S.centre p, p) = S.value p := by
          show _ + (t : ℝ) * parabola _ _ _ (S.centre p, p) = _
          rw [parabola_centre]
          show (1 - (t : ℝ)) * S.profile _ + t * S.profile _ = S.profile _
          ring
        intro i j
        simp only [ContinuousMap.comp_apply, ContinuousMap.fst_apply, e]
        exact S.hasSlots p i j
      ends := S.isSaddleGrid.ends
      le := fun ⟨p, t⟩ j X hX ↦ by
        refine (add_le_add (mul_le_mul_of_nonneg_left (S.isSaddleGrid.le p j X hX)
          (sub_nonneg.2 t.2.2)) (mul_le_mul_of_nonneg_left
            (S.toParabola.isSaddleGrid.le p j X hX) t.2.1)).trans_eq ?_
        show (1 - (t : ℝ)) * S.grid.lo 1 0 p + t * S.grid.lo 1 0 p = S.grid.lo 1 0 p
        ring }
  det_pos p := S.det_pos p.1

/-- The frames going linearly to the rotated ones with the same first coordinates. -/
def turnedFrame : C(P × I, Fin 2 → Fin 2 → ℝ) :=
  ⟨fun z ↦ turnedTowards z.2 (S.frame z.1), by unfold turnedTowards; fun_prop⟩

/-- The turning frames stay positively oriented. -/
theorem frameDet_turnedFrame_pos (z : P × I) : 0 < frameDet (S.turnedFrame z) :=
  frameDet_turnedTowards_pos (S.det_pos z.1) z.2.2

/-- Parabolas going linearly to the standard one. -/
def toStandard : SaddleModel (P × I) θ :=
  .parabolic (S.grid.mix (standardGrid P θ))
    ⟨fun z ↦ (1 - (z.2 : ℝ)) * S.centre z.1, by fun_prop⟩
    ⟨fun z ↦ (1 - (z.2 : ℝ)) * S.value z.1, by fun_prop⟩ S.turnedFrame
    (fun ⟨p, t⟩ i j ↦ by
      have h := S.hasSlots p i j
      have h₀ := hasSlots_standardGrid (P := P) θ p i j
      split_ifs at h h₀ ⊢ with e
      all_goals
        refine (show _ = _ from ?_).trans_lt ((convexMix_lt h h₀ t).trans_eq ?_) <;>
          fin_cases i <;> simp [MovingGrid.mix])
    S.isSaddleGrid.ends S.frameDet_turnedFrame_pos

variable {S} {S' : SaddleModel Q θ} {φ : C(Q, P)} (h : S'.AgreesAlong S φ)
include h

/-- Agreeing models have agreeing parabolas. -/
theorem AgreesAlong.toParabola : S'.toParabola.AgreesAlong S.toParabola φ :=
  ⟨h.lo, h.hi, h.centre, h.frame, fun q _ _ ↦
    parabola_congr (fun r j ↦ h.lo r j q) (fun r j ↦ h.hi r j q) (h.centre q) (h.value_eq q) _⟩

/-- Agreeing models straighten agreeing. -/
theorem AgreesAlong.straighten :
    S'.straighten.AgreesAlong S.straighten (φ.prodMap (ContinuousMap.id I)) where
  lo r j q := h.lo r j q.1
  hi r j q := h.hi r j q.1
  centre q := h.centre q.1
  frame q := h.frame q.1
  profile q X hX := by
    show (1 - (q.2 : ℝ)) * S'.profile (X, q.1) + q.2 * S'.toParabola.profile (X, q.1) = _
    rw [h.profile q.1 X hX, h.toParabola.profile q.1 X hX]
    rfl

/-- Agreeing models go to the standard one agreeing. -/
theorem AgreesAlong.toStandard :
    S'.toStandard.AgreesAlong S.toStandard (φ.prodMap (ContinuousMap.id I)) where
  lo r j q := by
    show (1 - (q.2 : ℝ)) * S'.grid.lo r j q.1 + _ = _
    rw [h.lo]
    rfl
  hi r j q := by
    show (1 - (q.2 : ℝ)) * S'.grid.hi r j q.1 + _ = _
    rw [h.hi]
    rfl
  centre q := congrArg (fun x ↦ (1 - (q.2 : ℝ)) * x) (h.centre q.1)
  frame q := by
    simp [SaddleModel.toStandard, SaddleModel.parabolic, turnedFrame, h.frame]
  profile q X _ := parabola_congr
    (fun r j ↦ by
      show (1 - (q.2 : ℝ)) * S'.grid.lo r j q.1 + _ = _
      rw [h.lo]
      rfl)
    (fun r j ↦ by
      show (1 - (q.2 : ℝ)) * S'.grid.hi r j q.1 + _ = _
      rw [h.hi]
      rfl)
    (congrArg (fun x ↦ (1 - (q.2 : ℝ)) * x) (h.centre q.1))
    (congrArg (fun x ↦ (1 - (q.2 : ℝ)) * x) (h.value_eq q.1)) _

omit h

/-- The model at the start of the straightening. -/
theorem agreesAlong_straighten_zero : S.AgreesAlong S.straighten
    ((ContinuousMap.id P).prodMk (.const P 0)) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun q X _ ↦ by
    show _ = (1 - ((0 : I) : ℝ)) * S.profile (X, q) + ((0 : I) : ℝ) * _
    simp⟩

/-- The parabola at the end of the straightening. -/
theorem agreesAlong_straighten_one : S.toParabola.AgreesAlong S.straighten
    ((ContinuousMap.id P).prodMk (.const P 1)) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun q X _ ↦ by
    show _ = (1 - ((1 : I) : ℝ)) * S.profile (X, q) + ((1 : I) : ℝ) * S.toParabola.profile (X, q)
    simp⟩

/-- The parabola at the start of the way to the standard one. -/
theorem agreesAlong_toStandard_zero : S.toParabola.AgreesAlong S.toStandard
    ((ContinuousMap.id P).prodMk (.const P 0)) where
  lo r j q := by simp [SaddleModel.toParabola, SaddleModel.toStandard, parabolic, MovingGrid.mix]
  hi r j q := by simp [SaddleModel.toParabola, SaddleModel.toStandard, parabolic, MovingGrid.mix]
  centre q := by simp [SaddleModel.toParabola, SaddleModel.toStandard, parabolic]
  frame q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SaddleModel.toParabola, SaddleModel.toStandard, parabolic, turnedFrame, turnedTowards]
  profile q X _ := parabola_congr (fun r j ↦ by simp [MovingGrid.mix])
    (fun r j ↦ by simp [MovingGrid.mix]) (by simp) (by simp) X

/-- The standard model at the end of the way to it. -/
theorem agreesAlong_toStandard_one (ρ : C(P, Slices.Directions))
    (hρ : ∀ p j, (ρ p).1 j = S.frame p j 0) :
    ((standardSaddleModel θ S.isSaddleGrid.ends).comap ρ).AgreesAlong S.toStandard
      ((ContinuousMap.id P).prodMk (.const P 1)) where
  lo r j q := by
    simp [SaddleModel.comap, SaddleModel.toStandard, standardSaddleModel, parabolic,
      MovingGrid.comap, MovingGrid.mix, standardGrid, Exchange.boxGrid]
  hi r j q := by
    simp [SaddleModel.comap, SaddleModel.toStandard, standardSaddleModel, parabolic,
      MovingGrid.comap, MovingGrid.mix, standardGrid, Exchange.boxGrid]
  centre q := by simp [SaddleModel.comap, SaddleModel.toStandard, standardSaddleModel, parabolic]
  frame q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SaddleModel.comap, SaddleModel.toStandard, standardSaddleModel, parabolic,
        turnedFrame, turnedTowards, rotatedFrames, hρ]
  profile q X _ := parabola_congr
    (fun r j ↦ by simp [MovingGrid.mix, standardGrid, Exchange.boxGrid])
    (fun r j ↦ by simp [MovingGrid.mix, standardGrid, Exchange.boxGrid]) (by simp) (by simp) X

end SaddleModel

/-- **Models deform to standard saddles.** A map into the families of saddles given by models over
each simplex, agreeing on faces, is homotopic to the standard saddles over the first coordinates
of the frames. -/
theorem isHomotopic_standardSaddle (hη : ∀ i, η i 0 = 0 ∧ η i (Fin.last _) = 1)
    (S : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
      SaddleModel (Canon.TopologicalSimplex L.unop.len) η)
    (hS : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L),
      (S (K.map f x)).AgreesAlong (S x) (Canon.TopologicalSimplex.map f.unop))
    (u : K ⟶ (saddlePart d β η : SSet.{0}))
    (hu : ∀ (L : SimplexCategoryᵒᵖ) (x : K.obj L),
      ((u.app L x).1 : StructuredFamily (fieldStructure labelType) _ _ L.unop) =
        (S x).labelled β (ContinuousMap.id _))
    {S₀ : SSet.{0}} (Rd : DimensionOne.SimplexReading S₀ Slices.Directions) (r : K ⟶ S₀)
    (hr : ∀ (L : SimplexCategoryᵒᵖ) (x : K.obj L) (s : Canon.TopologicalSimplex L.unop.len) j,
      (Rd.read (r.app L x) s).1 j = (S x).frame s j 0) :
    Canon.IsHomotopic u (r ≫ standardSaddle d β Rd hη) := by
  have h₁ : Canon.IsHomotopic u
      (saddleMap d β (fun L x ↦ (S x).toParabola) fun L L' f x ↦ (hS f x).toParabola) := by
    refine (saddleSweep d β (fun L x ↦ (S x).straighten)
      fun L L' f x ↦ (hS f x).straighten).isHomotopic (fun L x ↦ Subtype.ext ?_)
      fun L x ↦ Subtype.ext ?_
    · exact ((SaddleModel.agreesAlong_straighten_zero (S := S x)).labelled_eq β
        (ContinuousMap.id _)).symm.trans (hu L x).symm
    · exact ((SaddleModel.agreesAlong_straighten_one (S := S x)).labelled_eq β
        (ContinuousMap.id _)).symm
  refine h₁.trans ((saddleSweep d β (fun L x ↦ (S x).toStandard)
    fun L L' f x ↦ (hS f x).toStandard).isHomotopic (fun L x ↦ Subtype.ext ?_)
    fun L x ↦ Subtype.ext ?_)
  · exact ((SaddleModel.agreesAlong_toStandard_zero (S := S x)).labelled_eq β
      (ContinuousMap.id _)).symm
  · exact ((SaddleModel.agreesAlong_toStandard_one (S := S x) _ (hr L x)).labelled_eq β
      (ContinuousMap.id _)).symm

end CobordismLow.Sites
