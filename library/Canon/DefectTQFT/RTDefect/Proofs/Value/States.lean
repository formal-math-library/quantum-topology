/-
States of surfaces with topological circles and their disjoint unions.
-/
import Canon.DefectTQFT.Proofs.RTDefect.Value.Pattern
import Canon.Lemmas.DGGPR.Universal.SurfaceIso
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# States of surfaces with circles

The states of a surface with topological circles are the smooth models of the circles.  Here are
the hypotheses under which a pattern of walls in a bordism is read between two such surfaces, the
pattern of a disjoint union, and the models and states of a disjoint union.

## Main definitions and results

* `FieldTheoryResults.RTDefect.IsWallBordism`: walls that are tame inside and products near both ends.
* `FieldTheoryResults.RTDefect.circleModelSum`, `FieldTheoryResults.RTDefect.marked_circleModelSum`: the model of a
  disjoint union and its decorated surface.
* `FieldTheoryResults.RTDefect.sumPattern`, `FieldTheoryResults.RTDefect.circleMarksSum`: the same for patterns and
  states.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory BordismB DGGPR
open DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

variable {S S' T T' : BordismB.ExtendedSurface}

/-- The walls `W` in the bordism `V` are those of a bordism between the surfaces with the circles
`Wᵢ` and `Wₒ`: tame in the interior and near each end the product of the circles with the depth. -/
structure IsWallBordism (V : BordismB S.surface S'.surface) (W : WallPattern θ V.carrier)
    (Wᵢ : WallPattern θ S.surface.carrier) (Wₒ : WallPattern θ S'.surface.carrier) : Prop where
  isTameOn : W.IsTameOn 3 ((𝓡∂ (2 + 1)).interior V.carrier)
  inEnd : WallPattern.IsProductNearEnd V.inCollar W Wᵢ
  outEnd : WallPattern.IsProductNearEnd V.outCollar W Wₒ

section Models

variable (P : CircleModel θ S) (Q : CircleModel θ T)

/-- The annuli of a disjoint union, those of the first summand first. -/
def sumAnnulus : Fin (P.count + Q.count) → Circle × ℝ → (S.sum T).surface.carrier :=
  Fin.addCases (motive := fun _ => Circle × ℝ → (S.sum T).surface.carrier)
    (fun a => Sum.inl ∘ P.annulus a) fun a => Sum.inr ∘ Q.annulus a

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The annuli of the first summand of a disjoint union. -/
theorem sumAnnulus_left (a : Fin P.count) :
    sumAnnulus P Q (Fin.castAdd Q.count a) = Sum.inl ∘ P.annulus a :=
  Fin.addCases_left a

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The annuli of the second summand of a disjoint union. -/
theorem sumAnnulus_right (a : Fin Q.count) :
    sumAnnulus P Q (Fin.natAdd P.count a) = Sum.inr ∘ Q.annulus a :=
  Fin.addCases_right a

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The annuli of a disjoint union are disjoint and embedded. -/
theorem injective_sumAnnulus :
    Injective fun p : Fin (P.count + Q.count) × (Circle × ℝ) => sumAnnulus P Q p.1 p.2 := by
  rintro ⟨a, q⟩ ⟨b, r⟩ h
  induction a using Fin.addCases with
  | left a =>
    induction b using Fin.addCases with
    | left b =>
      simp only [sumAnnulus_left, comp_apply] at h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (P.injective (a₁ := (a, q)) (a₂ := (b, r))
        (Sum.inl_injective h))
      rfl
    | right b =>
      simp only [sumAnnulus_left, sumAnnulus_right, comp_apply] at h
      exact (Sum.inl_ne_inr h).elim
  | right a =>
    induction b using Fin.addCases with
    | left b =>
      simp only [sumAnnulus_left, sumAnnulus_right, comp_apply] at h
      exact (Sum.inr_ne_inl h).elim
    | right b =>
      simp only [sumAnnulus_right, comp_apply] at h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Q.injective (a₁ := (a, q)) (a₂ := (b, r))
        (Sum.inr_injective h))
      rfl

/-- The model of circles on a disjoint union of surfaces. -/
def circleModelSum : CircleModel θ (S.sum T) where
  count := P.count + Q.count
  annulus := sumAnnulus P Q
  isLocalDiffeomorph a := by
    induction a using Fin.addCases with
    | left a =>
      rw [sumAnnulus_left]
      exact fun x => isLocalDiffeomorphAt_inl_comp_iff.2 (P.isLocalDiffeomorph a x)
    | right a =>
      rw [sumAnnulus_right]
      exact fun x => isLocalDiffeomorphAt_inr_comp_iff.2 (Q.isLocalDiffeomorph a x)
  preserves a := by
    induction a using Fin.addCases with
    | left a =>
      rw [sumAnnulus_left]
      exact (Manifold.Orientation.preserves_inl_comp_iff S.surface.orientation
        T.surface.orientation _ _).2 (P.preserves a)
    | right a =>
      rw [sumAnnulus_right]
      exact (Manifold.Orientation.preserves_inr_comp_iff S.surface.orientation
        T.surface.orientation _ _).2 (Q.preserves a)
  injective := injective_sumAnnulus P Q
  algebra := Fin.addCases (motive := fun _ => WallAlgebra θ) P.algebra Q.algebra

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The decorated surface of the model of a disjoint union is the disjoint union of those of
the models. -/
theorem marked_circleModelSum (positive : Bool) :
    (circleModelSum P Q).marked positive = (P.marked positive).sum (Q.marked positive) := by
  have vecl : ∀ (b : Fin (P.count + Q.count)) (a : Fin P.count),
      (circleModelSum P Q).annulus b = Sum.inl ∘ P.annulus a →
      (circleModelSum P Q).algebra b = P.algebra a →
      (circleModelSum P Q).mark positive b = MarkedPoint.inl (P.mark positive a) := fun b a h h' =>
    MarkedPoint.ext_of (congrFun h (1, 0)) rfl
      ((congrArg (fun f : Circle × ℝ → (S.sum T).surface.carrier =>
          ((mfderiv ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) f (1, 0)
            ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ))) : EuclideanSpace ℝ (Fin 2))) h).trans
        (congrArg (fun L : EuclideanSpace ℝ (Fin 1) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
          L (0, 1)) (Manifold.mfderiv_inl_comp (P.annulus a) (1, 0))))
      (congrArg WallAlgebra.obj h')
  have vecr : ∀ (b : Fin (P.count + Q.count)) (a : Fin Q.count),
      (circleModelSum P Q).annulus b = Sum.inr ∘ Q.annulus a →
      (circleModelSum P Q).algebra b = Q.algebra a →
      (circleModelSum P Q).mark positive b = MarkedPoint.inr (Q.mark positive a) := fun b a h h' =>
    MarkedPoint.ext_of (congrFun h (1, 0)) rfl
      ((congrArg (fun f : Circle × ℝ → (S.sum T).surface.carrier =>
          ((mfderiv ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) f (1, 0)
            ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ))) : EuclideanSpace ℝ (Fin 2))) h).trans
        (congrArg (fun L : EuclideanSpace ℝ (Fin 1) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
          L (0, 1)) (Manifold.mfderiv_inr_comp (Q.annulus a) (1, 0))))
      (congrArg WallAlgebra.obj h')
  have hl := fun a => vecl (Fin.castAdd Q.count a) a (sumAnnulus_left P Q a)
    (Fin.addCases_left (motive := fun _ => WallAlgebra θ) a)
  have hr := fun a => vecr (Fin.natAdd P.count a) a (sumAnnulus_right P Q a)
    (Fin.addCases_right (motive := fun _ => WallAlgebra θ) a)
  simp only [CircleModel.marked, DecoratedSurface.sum]
  congr 1
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    induction a using Fin.addCases with
    | left a => exact Or.inl ⟨_, mem_range_self a, (hl a).symm⟩
    | right a => exact Or.inr ⟨_, mem_range_self a, (hr a).symm⟩
  · rintro (⟨_, ⟨a, rfl⟩, rfl⟩ | ⟨_, ⟨a, rfl⟩, rfl⟩)
    · exact ⟨_, hl a⟩
    · exact ⟨_, hr a⟩

end Models

section Patterns

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The walls on a disjoint union made of walls on the summands. -/
def sumPattern (W : WallPattern θ X) (W' : WallPattern θ Y) : WallPattern θ (X ⊕ Y) where
  support := Sum.inl '' W.support ∪ Sum.inr '' W'.support
  front := Sum.inl '' W.front ∪ Sum.inr '' W'.front
  colour
    | ⟨.inl x, h⟩ => W.colour ⟨x, by simpa using h⟩
    | ⟨.inr y, h⟩ => W'.colour ⟨y, by simpa using h⟩

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The walls of a disjoint union in the first summand. -/
theorem inl_mem_support_sumPattern (W : WallPattern θ X) (W' : WallPattern θ Y) (x : X) :
    Sum.inl x ∈ (sumPattern W W').support ↔ x ∈ W.support := by
  simp [sumPattern]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The walls of a disjoint union in the second summand. -/
theorem inr_mem_support_sumPattern (W : WallPattern θ X) (W' : WallPattern θ Y) (y : Y) :
    Sum.inr y ∈ (sumPattern W W').support ↔ y ∈ W'.support := by
  simp [sumPattern]

/-- Two motions performed on the two summands of a disjoint union. -/
def motionSum (m : Motion X) (m' : Motion Y) : Motion (X ⊕ Y) where
  toHomeomorph s := (m.toHomeomorph s).sumCongr (m'.toHomeomorph s)
  continuous_uncurry := by
    have h : Continuous (Sum.elim (fun p : unitInterval × X => Sum.inl (m.toHomeomorph p.1 p.2))
        (fun p : unitInterval × Y => Sum.inr (m'.toHomeomorph p.1 p.2) :
          unitInterval × Y → X ⊕ Y)) :=
      Continuous.sumElim (continuous_inl.comp m.continuous_uncurry)
        (continuous_inr.comp m'.continuous_uncurry)
    refine (h.comp
      (Homeomorph.prodSumDistrib (X := unitInterval) (Y := X) (Z := Y)).continuous).congr
      ?_
    rintro ⟨s, x | y⟩ <;> rfl
  zero_apply x := by
    cases x with
    | inl x => exact congrArg Sum.inl (m.zero_apply x)
    | inr y => exact congrArg Sum.inr (m'.zero_apply y)

variable {W : WallPattern θ S.surface.carrier} {W' : WallPattern θ T.surface.carrier}

/-- The state of a disjoint union made of states of the summands. -/
def circleMarksSum (a : CircleMarks W) (b : CircleMarks W') :
    CircleMarks (S := S.sum T) (sumPattern W W') where
  motion := motionSum a.motion b.motion
  model := circleModelSum a.model b.model
  image_support := by
    change Sum.map a.motion.last b.motion.last '' (Sum.inl '' W.support ∪ Sum.inr '' W'.support) =
      range fun p : Fin (a.model.count + b.model.count) × Circle =>
        sumAnnulus a.model b.model p.1 (p.2, 0)
    ext x
    rw [image_union, image_image, image_image]
    simp only [Sum.map_inl, Sum.map_inr]
    rw [show (fun y => (Sum.inl (a.motion.last y) : S.surface.carrier ⊕ T.surface.carrier)) =
      Sum.inl ∘ a.motion.last from rfl,
      show (fun y => (Sum.inr (b.motion.last y) : S.surface.carrier ⊕ T.surface.carrier)) =
      Sum.inr ∘ b.motion.last from rfl, image_comp, image_comp, a.image_support, b.image_support]
    constructor
    · rintro (⟨_, ⟨⟨i, z⟩, rfl⟩, rfl⟩ | ⟨_, ⟨⟨i, z⟩, rfl⟩, rfl⟩)
      · exact ⟨(Fin.castAdd _ i, z), congrFun (sumAnnulus_left a.model b.model i) (z, 0)⟩
      · exact ⟨(Fin.natAdd _ i, z), congrFun (sumAnnulus_right a.model b.model i) (z, 0)⟩
    · rintro ⟨⟨i, z⟩, rfl⟩
      induction i using Fin.addCases with
      | left i =>
        exact Or.inl ⟨_, ⟨(i, z), rfl⟩, (congrFun (sumAnnulus_left a.model b.model i) (z, 0)).symm⟩
      | right i =>
        exact Or.inr ⟨_, ⟨(i, z), rfl⟩, (congrFun (sumAnnulus_right a.model b.model i) (z, 0)).symm⟩
  front i z := by
    change (∀ᶠ r in 𝓝[>] (0 : ℝ), Sum.map a.motion.last.symm b.motion.last.symm
        (sumAnnulus a.model b.model i (z, r)) ∈ Sum.inl '' W.front ∪ Sum.inr '' W'.front) ∧
      ∀ᶠ r in 𝓝[<] (0 : ℝ), Sum.map a.motion.last.symm b.motion.last.symm
        (sumAnnulus a.model b.model i (z, r)) ∉ Sum.inl '' W.front ∪ Sum.inr '' W'.front
    induction i using Fin.addCases with
    | left i =>
      simp only [sumAnnulus_left, comp_apply, Sum.map_inl, mem_union, mem_image, Sum.inl.injEq,
        reduceCtorEq, and_false, exists_false, or_false, exists_eq_right]
      exact a.front i z
    | right i =>
      simp only [sumAnnulus_right, comp_apply, Sum.map_inr, mem_union, mem_image, Sum.inr.injEq,
        reduceCtorEq, and_false, exists_false, false_or, exists_eq_right]
      exact b.front i z
  colour_eq i z h := by
    induction i using Fin.addCases with
    | left i =>
      have e : (motionSum a.motion b.motion).last.symm
          ((circleModelSum a.model b.model).annulus (Fin.castAdd b.model.count i) (z, 0)) =
          Sum.inl (a.motion.last.symm (a.model.annulus i (z, 0))) :=
        congrArg (motionSum a.motion b.motion).last.symm
          (congrFun (sumAnnulus_left a.model b.model i) (z, 0))
      have hx : Sum.inl (a.motion.last.symm (a.model.annulus i (z, 0))) ∈
          (sumPattern W W').support := e ▸ h
      exact (congrArg (sumPattern W W').colour (Subtype.ext (a2 := ⟨_, hx⟩) e)).trans
        ((a.colour_eq i z ((inl_mem_support_sumPattern W W' _).1 hx)).trans
          (Fin.addCases_left (motive := fun _ => WallAlgebra θ) i).symm)
    | right i =>
      have e : (motionSum a.motion b.motion).last.symm
          ((circleModelSum a.model b.model).annulus (Fin.natAdd a.model.count i) (z, 0)) =
          Sum.inr (b.motion.last.symm (b.model.annulus i (z, 0))) :=
        congrArg (motionSum a.motion b.motion).last.symm
          (congrFun (sumAnnulus_right a.model b.model i) (z, 0))
      have hx : Sum.inr (b.motion.last.symm (b.model.annulus i (z, 0))) ∈
          (sumPattern W W').support := e ▸ h
      exact (congrArg (sumPattern W W').colour (Subtype.ext (a2 := ⟨_, hx⟩) e)).trans
        ((b.colour_eq i z ((inr_mem_support_sumPattern W W' _).1 hx)).trans
          (Fin.addCases_right (motive := fun _ => WallAlgebra θ) i).symm)

end Patterns

end FieldTheoryResults.RTDefect

end
