import Canon.FactorizationHomology.PunctureLoop
import Canon.Lemmas.FactorizationHomology.PunctureInversion
import Canon.Lemmas.FactorizationHomology.PunctureLift
import Canon.Lemmas.FactorizationHomology.PunctureLoopContraction
import Canon.Lemmas.FactorizationHomology.PunctureLoopDirections
import Canon.Lemmas.FactorizationHomology.PunctureMonodromy
import Canon.Lemmas.FactorizationHomology.PunctureTurn
import Canon.Lemmas.FactorizationHomology.ZeroAlgebraMonoidal
import Canon.Lemmas.FactorizationHomology.ZeroAlgebraTriangle
import Canon.Lemmas.FactorizationHomology.SurfaceSmall
import Canon.Lemmas.FactorizationHomology.ZeroRingAlgebra
import Canon.Lemmas.FactorizationHomology.ZeroRingIntervalModule
import Canon.Lemmas.PrOperad.Cells
import Canon.Lemmas.PrOperad.Reading.LoopConjugate
import Canon.Lemmas.PrOperad.RepresentationMonodromy
import Canon.Lemmas.PrOperad.Simplices
import Canon.PrTensor.MonodromyCells

/-!
# Tests for the monodromy around a puncture

* Every chart has a plane beside a puncture, in the complement of its centre; it is proper at
  the end `x = +∞`, so discs can be attached along it; in the chart it lies left of the centre;
  the identity of the surface is not the inclusion of a punctured surface.
* In the middle of the loop of the nearer of two discs the moving disc is on the right of the
  puncture and has not been turned, at a quarter it is below it and at three quarters above it;
  the other disc stays on the left; outside `[0, 1]` the loop stays at its start.
* There is exactly one turn around a puncture, and one turn cell, the homotopy of the turn; in the plane that cell is the homotopy of a
  path that carries the disc below and then above the puncture, not of the motionless disc.  It takes the attached disc below the puncture at
  a quarter of the time and to the right of it in the middle, unturned both times, and above it at
  three quarters.  With a first disc attached before, it is homotopic to the loop of the nearer disc.
* Seen from the puncture, the turned disc moves as the first plane does in the half-turn of
  braidings and then as the second: two braidings, counterclockwise, not their inverse.  A disc
  turned before a second one is attached goes round that one by the same double half-turn, as in
  (3.1): the segments between the two vectors of centres avoid zero.
* Factorization homology with the module category of the punctured surface at the collar has
  exactly one monodromy around the puncture; its components are the values of the algebra on the
  turn, not their inverses, and are identities where the value is one.
* On the representations of `ℚˣ` an automorphism of the action may be the operator of `2`, which
  is no involution; its homotopy has the component `2`, and is no identity.  A homotopy of the
  action determines its automorphisms, and for a braided module category it is the monodromy cell.
* In the plane the monodromy on the object of the empty surface becomes trivial when the puncture
  is filled in, whatever the algebra: it carries no twist.
* Turned inside out by `z ↦ 1 / z`, the punctured plane maps to the plane, and there the
  monodromy on the object of the empty surface is the inverse of the twist applied twice: a
  counterclockwise turn becomes two clockwise rotations.  So it is tied to the balancing of the
  braiding, and `Γ` is told apart from its inverse unless the fourth power of the twist is trivial.
* Over the zero ring the constant algebra has the identity as its monodromy around every
  puncture and no other; over a nontrivial ring the zero map has none.

No example here has a monodromy other than the identity: such an algebra over surfaces is a
factorization homology, whose existence is a clause of Theorem 5.4
(`FactorizationHomology.nonempty_end_linearEquiv_reduction`).
-/

namespace PunctureLoopSanity.Cells

open CategoryTheory MonoidalCategory MonoidalRightAction PrTensor PrTensor.PrOp.Fam
open PrTensor.MonodromyModels

noncomputable section

/-- The operator of `2` on the second factor is natural in both factors. -/
theorem natural_scaling_two {m m' a a' : reps.carrier} (f : m ⟶ m') (g : a ⟶ a') :
    (f ⊙ᵣₘ g) ≫ (whiskerLeftIso m' ((scaling (Units.mk0 (2 : ℚ) two_ne_zero)).app a')).hom =
      (whiskerLeftIso m ((scaling (Units.mk0 (2 : ℚ) two_ne_zero)).app a)).hom ≫ (f ⊙ᵣₘ g) := by
  change (f ⊗ₘ g) ≫ m' ◁ _ = m ◁ _ ≫ (f ⊗ₘ g)
  rw [tensorHom_def, Category.assoc, whisker_exchange_assoc, ← whiskerLeft_comp,
    ← whiskerLeft_comp]
  exact congrArg (fun z => _ ≫ _ ◁ z) ((scaling _).hom.naturality g)

/-- As an automorphism of the action the operator of `2` on the second factor takes `1 ⊗ 1` to
`1 ⊗ 2` on the representation in which every `q` acts as `q`. -/
theorem actionAutomorphism_scaling_two :
    ((Hom.multiIso (actionAutomorphism reps reps act_reps
        (fun m a => whiskerLeftIso m ((scaling (Units.mk0 (2 : ℚ) two_ne_zero)).app a))
        natural_scaling_two)).hom.app
      ((pairFunctor reps reps).obj (𝟙_ reps.carrier, tautological))).hom.hom
        ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = (1 : ℚ) ⊗ₜ[ℚ] ((2 : ℚ) * 1) :=
  rfl

/-- Any cell with the homotopy given by the operator of `2` takes `1 ⊗ 1` to `1 ⊗ 2`. -/
theorem homotopy_scaling_two_app {p : actionHom reps reps act_reps ⟶ actionHom reps reps act_reps}
    (hp : PrTensor.PrOp.homotopy p = PrTensor.PrOp.homotopy (actionAutomorphism reps reps act_reps
      (fun m a => whiskerLeftIso m ((scaling (Units.mk0 (2 : ℚ) two_ne_zero)).app a))
      natural_scaling_two)) :
    ((Hom.multiIso p).hom.app
      ((pairFunctor reps reps).obj (𝟙_ reps.carrier, tautological))).hom.hom
        ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = (1 : ℚ) ⊗ₜ[ℚ] ((2 : ℚ) * 1) := by
  obtain rfl := PrTensor.PrOp.homotopy_injective hp
  exact actionAutomorphism_scaling_two

/-- The homotopy given by the operator of `2` is not the homotopy of an identity. -/
theorem homotopy_scaling_two_ne :
    PrTensor.PrOp.homotopy (actionAutomorphism reps reps act_reps
        (fun m a => whiskerLeftIso m ((scaling (Units.mk0 (2 : ℚ) two_ne_zero)).app a))
        natural_scaling_two) ≠
      PrTensor.PrOp.homotopy (𝟙 (actionHom reps reps act_reps)) := fun h => by
  have h₁ := homotopy_scaling_two_app h.symm
  change (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) = (1 : ℚ) ⊗ₜ[ℚ] ((2 : ℚ) * 1) at h₁
  have h₂ := congrArg (TensorProduct.lid ℚ ℚ) h₁
  simp at h₂

section General

universe w

variable {k : Type w} [CommRing k] (A M : CategoryTheory.Pr.{w, w, w+1} k)
  [MonoidalCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
  {hM : IsCocontinuousMultilinear k
    (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip)}
  {Γ Γ' : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a}
  {hΓ : ∀ {m m' : M.carrier} {a a' : A.carrier} (f : m ⟶ m') (g : a ⟶ a'),
    (f ⊙ᵣₘ g) ≫ (Γ m' a').hom = (Γ m a).hom ≫ (f ⊙ᵣₘ g)}
  {hΓ' : ∀ {m m' : M.carrier} {a a' : A.carrier} (f : m ⟶ m') (g : a ⟶ a'),
    (f ⊙ᵣₘ g) ≫ (Γ' m' a').hom = (Γ' m a).hom ≫ (f ⊙ᵣₘ g)}

/-- The homotopy determines the automorphisms. -/
theorem homotopy_actionAutomorphism_injective (h : PrTensor.PrOp.homotopy (actionAutomorphism A M hM Γ hΓ) = PrTensor.PrOp.homotopy (actionAutomorphism A M hM Γ' hΓ')) :
    Γ = Γ' :=
  funext fun m => funext fun a => Iso.ext
    (congrArg (fun q => (Hom.multiIso q).hom.app ((pairFunctor M A).obj (m, a)))
      (PrTensor.PrOp.homotopy_injective h))

/-- Its long edge and its first edge are the action. -/
theorem δ_one_homotopy_actionAutomorphism : (PrTensor.PrOp.{w} k).δ 1 (PrTensor.PrOp.homotopy (actionAutomorphism A M hM Γ hΓ)) =
      PrTensor.PrOp.edge (actionHom A M hM) ∧
    (PrTensor.PrOp.{w} k).δ 2 (PrTensor.PrOp.homotopy (actionAutomorphism A M hM Γ hΓ)) =
      PrTensor.PrOp.edge (actionHom A M hM) :=
  ⟨PrTensor.PrOp.δ_one_triangle _ _ _, PrTensor.PrOp.δ_two_triangle _ _ _⟩

/-- For a braided module category the homotopy given by its automorphisms is its monodromy
cell, and there is no other. -/
theorem isMonodromyCell_iff_homotopy [BraidedCategory A.carrier]
    (E : TensorCat.BraidedModuleCategory A.carrier M.carrier)
    (H : (PrTensor.PrOp.{w} k).obj (Opposite.op (SimplexCategory.mk 2))) :
    PrTensor.PrOp.IsMonodromyCell A M E H ↔
      ∃ hM, H = PrTensor.PrOp.homotopy (actionAutomorphism A M hM E.aut E.aut_naturality) :=
  Iff.rfl

end General

end

end PunctureLoopSanity.Cells

namespace PunctureLoopSanity

universe u w

open CategoryTheory Simplicial Opposite FactorizationHomology FactorizationHomology.Surface
open InfinityCat InfinityCat.OperadicNerve FactorizationHomology.Mfld2Op
open IncreasingMap (mix bounded beyond)

noncomputable section

/-- Every chart has a plane beside a puncture. -/
theorem exists_isPlaneBesidePuncture {S : Surface.{u} false} (e : Surface.plane.{u} false ⟶ S) :
    ∃ (S' : Surface.{u} false) (j : S' ⟶ S) (c : Surface.plane.{u} false ⟶ S'),
      IsPlaneBesidePuncture e j c := by
  let U : TopologicalSpace.Opens S :=
    ⟨{Hom.toContinuousMap e (ModelDisk.ofPlane 0)}ᶜ, isClosed_singleton.isOpen_compl⟩
  have hr : Set.range ((Surface.forget false).map (S.ofRestrict U)) =
      {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ := Subtype.range_coe
  obtain ⟨c, hc⟩ := exists_comp_eq_of_range_subset (S.ofRestrict U) (punctureMap ≫ e)
    (range_comp_subset hr punctureMap punctureMap_ne_zero)
  exact ⟨S.restrict U, S.ofRestrict U, c, hr, hc⟩

/-- A plane beside a puncture is proper at the end `x = +∞`. -/
theorem isProperAtEnd_of_isPlaneBesidePuncture {S S' : Surface.{u} false}
    {e : Surface.plane.{u} false ⟶ S} {j : S' ⟶ S} {c : Surface.plane.{u} false ⟶ S'}
    (h : IsPlaneBesidePuncture e j c) : IsProperAtEnd c :=
  isProperAtEnd_of_comp_eq h.1 h.2

/-- The identity of the plane does not miss the centre. -/
theorem not_isPlaneBesidePuncture_id (c : Surface.plane.{u} false ⟶ Surface.plane.{u} false) :
    ¬ IsPlaneBesidePuncture (𝟙 (Surface.plane.{u} false)) (𝟙 _) c := fun h =>
  h.1.subset ⟨ModelDisk.ofPlane 0, rfl⟩ rfl

/-- In the chart the collar lies to the left of the centre and its middle line is the negative
horizontal axis. -/
theorem collar_values {S S' : Surface.{u} false} {e : Surface.plane.{u} false ⟶ S}
    {j : S' ⟶ S} {c : Surface.plane.{u} false ⟶ S'} (h : IsPlaneBesidePuncture e j c)
    (q : Surface.plane.{u} false) :
    ∃ p, (Surface.forget false).map (c ≫ j) q = (Surface.forget false).map e p ∧
      ModelDisk.toPlane p 0 < 0 ∧ (ModelDisk.toPlane q 1 = 0 → ModelDisk.toPlane p 1 = 0) := by
  refine ⟨(Surface.forget false).map punctureMap q, ?_, toPlane_punctureMap_zero_neg q, ?_⟩
  · rw [h.2]
    exact forget_map_comp_apply punctureMap e q
  · intro hq
    rw [toPlane_punctureMap]
    simp [hq]

/-- The end `x = +∞` of the plane is the one at the puncture: along its middle line the distance
from the centre is `exp (-x)`, which tends to zero there and grows without bound at the other
end. -/
theorem collar_end {S S' : Surface.{u} false} {e : Surface.plane.{u} false ⟶ S}
    {j : S' ⟶ S} {c : Surface.plane.{u} false ⟶ S'} (h : IsPlaneBesidePuncture e j c)
    (x : ℝ) :
    ∃ p, (Surface.forget false).map (c ≫ j) (ModelDisk.ofPlane !₂[x, 0]) =
        (Surface.forget false).map e p ∧
      ModelDisk.toPlane p 0 = -Real.exp (-x) := by
  refine ⟨(Surface.forget false).map punctureMap (ModelDisk.ofPlane !₂[x, 0]), ?_, ?_⟩
  · rw [h.2]
    exact forget_map_comp_apply punctureMap e _
  · refine (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) (toPlane_punctureMap _)).trans ?_
    change -Real.exp (-(ModelDisk.toPlane (ModelDisk.ofPlane.{u} !₂[x, 0]) 0 +
      ModelDisk.toPlane (ModelDisk.ofPlane.{u} !₂[x, 0]) 1 ^ 2)) = _
    rw [ModelDisk.toPlane_ofPlane]
    simp

/-- In the middle of the loop the nearer disc is right of the centre and is not turned, and the
other disc is left of it; at a quarter of the turn the nearer disc is below the centre. -/
theorem twoNearLoop_values :
    (∃ f g : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
      (twoNearLoop (𝟙 _) (1 / 2)).1 (0 : Fin 2) = Sum.inr ⟨0, f⟩ ∧
        (twoNearLoop (𝟙 _) (1 / 2)).1 (1 : Fin 2) = Sum.inr ⟨0, g⟩ ∧
          (∀ p, ModelDisk.toPlane ((Surface.forget false).map f p) 0 < 0 ∧
            0 < ModelDisk.toPlane ((Surface.forget false).map g p) 0) ∧
          ModelDisk.toPlane ((Surface.forget false).map g (ModelDisk.ofPlane 0)) 0 <
            ModelDisk.toPlane ((Surface.forget false).map g (ModelDisk.ofPlane !₂[(1 : ℝ), 0])) 0) ∧
      ∃ g : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
        (twoNearLoop (𝟙 _) (5 / 12)).1 (1 : Fin 2) = Sum.inr ⟨0, g⟩ ∧
          ∀ p, ModelDisk.toPlane ((Surface.forget false).map g p) 1 < 0 := by
  have ha : LoopTime.angle (1 / 2) = Real.pi := by
    rw [LoopTime.angle_of_mem (by norm_num) (by norm_num)]
    ring
  have ha' : LoopTime.angle (5 / 12) = Real.pi / 2 := by
    rw [LoopTime.angle_of_mem (by norm_num) (by norm_num)]
    ring
  refine ⟨⟨_, _, rfl, rfl, fun p => ⟨toPlane_punctureMap_zero_neg _, ?_⟩, ?_⟩, _, rfl, fun p => ?_⟩
  · change 0 < Real.cos (LoopTime.angle (1 / 2)) * ModelDisk.toPlane ((Surface.forget false).map
      punctureMap.{u} _) 0 - Real.sin (LoopTime.angle (1 / 2)) * _
    rw [ha, Real.cos_pi, Real.sin_pi, zero_mul, sub_zero, neg_one_mul]
    exact neg_pos_of_neg (toPlane_punctureMap_zero_neg _)
  · let a := mix (LoopTime.shrink (1 / 2)) beyond nearMap
    let b := mix (LoopTime.shrink (1 / 2)) IncreasingMap.id bounded
    let θ := LoopTime.angle (1 / 2)
    let C := fun x y : ℝ => Real.exp (-(x + y ^ 2))
    let A := fun v : EuclideanSpace ℝ (Fin 2) =>
      a (Real.cos (-θ) * v 0 - Real.sin (-θ) * v 1)
    let B := fun v : EuclideanSpace ℝ (Fin 2) =>
      b (Real.sin (-θ) * v 0 + Real.cos (-θ) * v 1)
    change Real.cos θ * -C (A (ModelDisk.toPlane (ModelDisk.ofPlane.{u} 0)))
          (B (ModelDisk.toPlane (ModelDisk.ofPlane.{u} 0))) -
        Real.sin θ * (C (A (ModelDisk.toPlane (ModelDisk.ofPlane.{u} 0)))
          (B (ModelDisk.toPlane (ModelDisk.ofPlane.{u} 0))) * _) <
      Real.cos θ * -C (A (ModelDisk.toPlane (ModelDisk.ofPlane.{u} !₂[(1 : ℝ), 0])))
          (B (ModelDisk.toPlane (ModelDisk.ofPlane.{u} !₂[(1 : ℝ), 0]))) -
        Real.sin θ * (C (A (ModelDisk.toPlane (ModelDisk.ofPlane.{u} !₂[(1 : ℝ), 0])))
          (B (ModelDisk.toPlane (ModelDisk.ofPlane.{u} !₂[(1 : ℝ), 0]))) * _)
    rw [ModelDisk.toPlane_ofPlane, ModelDisk.toPlane_ofPlane]
    simp only [θ, ha, Real.cos_pi, Real.sin_pi, zero_mul, sub_zero, neg_mul_neg, one_mul]
    have h₁ : A !₂[(1 : ℝ), 0] = a (-1) := by simp [A, θ, ha]
    have h₂ : A 0 = a 0 := by simp [A]
    have h₃ : B !₂[(1 : ℝ), 0] = b 0 := by simp [B, θ, ha]
    have h₄ : B 0 = b 0 := by simp [B]
    rw [h₁, h₂, h₃, h₄]
    refine Real.exp_lt_exp.2 ?_
    have := a.strictMono (by norm_num : (-1 : ℝ) < 0)
    linarith
  · change Real.sin (LoopTime.angle (5 / 12)) * ModelDisk.toPlane ((Surface.forget false).map
      punctureMap.{u} _) 0 + Real.cos (LoopTime.angle (5 / 12)) * _ < 0
    rw [ha', Real.sin_pi_div_two, Real.cos_pi_div_two, zero_mul, add_zero, one_mul]
    exact toPlane_punctureMap_zero_neg _

/-- At three quarters of the turn the nearer disc is above the centre: it goes round and does
not come back the way it went. -/
theorem twoNearLoop_above :
    ∃ g : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
      (twoNearLoop (𝟙 _) (7 / 12)).1 (1 : Fin 2) = Sum.inr ⟨0, g⟩ ∧
        ∀ p, 0 < ModelDisk.toPlane ((Surface.forget false).map g p) 1 := by
  have ha : LoopTime.angle (7 / 12) = Real.pi + Real.pi / 2 := by
    rw [LoopTime.angle_of_mem (by norm_num) (by norm_num)]
    ring
  refine ⟨_, rfl, fun p => ?_⟩
  change 0 < Real.sin (LoopTime.angle (7 / 12)) * ModelDisk.toPlane ((Surface.forget false).map
    punctureMap.{u} _) 0 + Real.cos (LoopTime.angle (7 / 12)) * _
  rw [ha, Real.sin_add, Real.cos_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two,
    Real.cos_pi_div_two]
  simp only [mul_zero, zero_mul, zero_add, sub_zero, add_zero, neg_mul, one_mul]
  exact neg_pos_of_neg (toPlane_punctureMap_zero_neg _)

/-- At a quarter of the turn, below the centre, the nearer disc still has its first axis pointing
to the right: it is carried round without being turned. -/
theorem twoNearLoop_frame :
    ∃ g : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
      (twoNearLoop (𝟙 _) (5 / 12)).1 (1 : Fin 2) = Sum.inr ⟨0, g⟩ ∧
        ModelDisk.toPlane ((Surface.forget false).map g (ModelDisk.ofPlane 0)) 0 <
          ModelDisk.toPlane ((Surface.forget false).map g (ModelDisk.ofPlane !₂[(1 : ℝ), 0])) 0 := by
  refine ⟨_, rfl, ?_⟩
  have ha : LoopTime.angle (5 / 12) = Real.pi / 2 := by
    rw [LoopTime.angle_of_mem (by norm_num) (by norm_num)]
    ring
  have hs : LoopTime.shrink (5 / 12) = 1 := LoopTime.shrink_of_mem (by norm_num) (by norm_num)
  let a := mix (LoopTime.shrink (5 / 12)) beyond nearMap
  let b := mix (LoopTime.shrink (5 / 12)) IncreasingMap.id bounded
  let θ := LoopTime.angle (5 / 12)
  let C := fun x y : ℝ => Real.exp (-(x + y ^ 2))
  let A := fun v : EuclideanSpace ℝ (Fin 2) => a (Real.cos (-θ) * v 0 - Real.sin (-θ) * v 1)
  let B := fun v : EuclideanSpace ℝ (Fin 2) => b (Real.sin (-θ) * v 0 + Real.cos (-θ) * v 1)
  let X := fun v : EuclideanSpace ℝ (Fin 2) =>
    Real.cos θ * -C (A v) (B v) - Real.sin θ * (C (A v) (B v) * Real.arctan (B v))
  change X (ModelDisk.toPlane (ModelDisk.ofPlane.{u} 0)) <
    X (ModelDisk.toPlane (ModelDisk.ofPlane.{u} !₂[(1 : ℝ), 0]))
  rw [ModelDisk.toPlane_ofPlane, ModelDisk.toPlane_ofPlane]
  have hb : ∀ x, b x = bounded x := fun x => by simp [b, hs]
  have h₁ : B !₂[(1 : ℝ), 0] = bounded (-1) := by simp [B, θ, ha, hb]
  have h₀ : B 0 = 0 := by simp [B, hb, IncreasingMap.bounded_zero]
  simp only [X, h₀, h₁, θ, ha, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul,
    zero_sub, Real.arctan_zero, mul_zero, neg_zero]
  have hn : bounded (-1) < 0 :=
    (bounded.strictMono (by norm_num : (-1 : ℝ) < 0)).trans_eq IncreasingMap.bounded_zero
  exact neg_pos.2 (mul_neg_of_pos_of_neg (Real.exp_pos _)
    ((Real.arctan_strictMono hn).trans_eq Real.arctan_zero))

/-- The loop lifts continuously to the punctured surface. -/
theorem exists_loop_lift {S S' : Surface.{u} false} {e : Surface.plane.{u} false ⟶ S}
    {j : S' ⟶ S} {c : Surface.plane.{u} false ⟶ S'} (h : IsPlaneBesidePuncture e j c) :
    ∃ G : unitInterval → (twoPlanes.{u} ⟶ single S'),
      Continuous G ∧ ∀ t, G t ≫ singleHom j = twoNearLoop e t := by
  let f₀ : unitInterval → (Surface.plane.{u} false ⟶ S) := fun t =>
    planeProd farMap (mix (LoopTime.shrink t) IncreasingMap.id bounded) ≫ punctureMap ≫ e
  let f₁ : unitInterval → (Surface.plane.{u} false ⟶ S) := fun t =>
    planeRot (-(LoopTime.angle t)) ≫ planeProd (mix (LoopTime.shrink t) beyond nearMap)
      (mix (LoopTime.shrink t) IncreasingMap.id bounded) ≫ punctureMap ≫
        planeRot (LoopTime.angle t) ≫ e
  have hi₀ : ∀ t : unitInterval, (twoNearLoop e t).1 (0 : Fin 2) = Sum.inr ⟨0, f₀ t⟩ := fun _ => rfl
  have hi₁ : ∀ t : unitInterval, (twoNearLoop e t).1 (1 : Fin 2) = Sum.inr ⟨0, f₁ t⟩ := fun _ => rfl
  have hf : ∀ (i : Fin 2) (f : unitInterval → (Surface.plane.{u} false ⟶ S)),
      Continuous (fun t : unitInterval => (Sum.inr ⟨0, f t⟩ :
        PUnit.{u + 1} ⊕ (Σ _ : Fin 1, Surface.plane.{u} false ⟶ S))) → Continuous f :=
    fun _ f h' => (Topology.IsOpenEmbedding.inr.comp (Topology.IsOpenEmbedding.sigmaMk
      (i := (0 : Fin 1))
      (σ := fun _ => Surface.plane.{u} false ⟶ S))).isInducing.continuous_iff.2 h'
  have hf₀ : Continuous f₀ := hf 0 f₀ (((continuous_apply (0 : Fin 2)).comp
    (continuous_subtype_val.comp (continuous_twoNearLoop e))).congr hi₀)
  have hf₁ : Continuous f₁ := hf 1 f₁ (((continuous_apply (1 : Fin 2)).comp
    (continuous_subtype_val.comp (continuous_twoNearLoop e))).congr hi₁)
  have hrot : ∀ θ, (Surface.forget false).map (planeRot.{u} θ) (ModelDisk.ofPlane 0) =
      ModelDisk.ofPlane 0 := fun θ => congrArg ModelDisk.ofPlane (PiLp.ext fun i => by
        rw [ModelDisk.toPlane_ofPlane]
        fin_cases i <;> simp [PlaneMap.rot])
  have hr₀ : ∀ t, Set.range (Hom.toContinuousMap (f₀ t)) ⊆
      Set.range (Hom.toContinuousMap j) := fun t => by
    have := range_comp_subset h.1
      (planeProd farMap (mix (LoopTime.shrink t) IncreasingMap.id bounded) ≫ punctureMap)
      fun x hx => punctureMap_ne_zero _ ((forget_map_comp_apply _ punctureMap x).symm.trans hx)
    simpa only [f₀, Category.assoc] using this
  have hr₁ : ∀ t, Set.range (Hom.toContinuousMap (f₁ t)) ⊆
      Set.range (Hom.toContinuousMap j) := fun t => by
    have := range_comp_subset h.1
      ((planeRot (-(LoopTime.angle t)) ≫ planeProd (mix (LoopTime.shrink t) beyond nearMap)
        (mix (LoopTime.shrink t) IncreasingMap.id bounded) ≫ punctureMap) ≫
          planeRot (LoopTime.angle t))
      fun x hx => by
        have h' := injective_forget_false_map (planeRot (LoopTime.angle t))
          (((forget_map_comp_apply _ _ x).symm.trans hx).trans (hrot _).symm)
        exact punctureMap_ne_zero _
          (((forget_map_comp_apply _ (planeProd _ _ ≫ punctureMap) x).trans
          (forget_map_comp_apply _ punctureMap _)).symm.trans h')
    simpa only [f₁, Category.assoc] using this
  obtain ⟨g₀, hg₀, hgj₀⟩ := exists_continuous_lift j f₀ hf₀ hr₀
  obtain ⟨g₁, hg₁, hgj₁⟩ := exists_continuous_lift j f₁ hf₁ hr₁
  have hd : ∀ (t : unitInterval) x x',
      (Surface.forget false).map (g₀ t) x ≠ (Surface.forget false).map (g₁ t) x' := by
    intro t x x' he
    refine nearComponent_ne e (nearDisjoint_loop t) x x' ?_
    have h₁ := congrArg ((Surface.forget false).map j) he
    exact ((congrArg (fun k : Surface.plane.{u} false ⟶ S => (Surface.forget false).map k x)
      (hgj₀ t)).symm.trans (forget_map_comp_apply _ j x)).trans (h₁.trans
        ((forget_map_comp_apply _ j x').symm.trans
          (congrArg (fun k : Surface.plane.{u} false ⟶ S => (Surface.forget false).map k x')
            (hgj₁ t))))
  let g : unitInterval → ∀ i : Fin 2, twoPlanes.{u}.2 i ⟶ (single S').2 0 := fun t i => match i with
    | 0 => g₀ t
    | 1 => g₁ t
  let G : unitInterval → (twoPlanes.{u} ⟶ single S') := fun t =>
    Fam.Hom.ofIndexed (fun _ => 0) (g t) (fun _ => injective_forget_false_map _)
      fun i i' hii' x x' => by
        obtain ⟨rfl, rfl⟩ := Disk2Op.fin_two_lt hii'
        exact Fam.sigma_mk_ne (hd t x x')
  have hG : Continuous G :=
    Fam.Hom.continuous_ofIndexed (X := twoPlanes) (Y := single S') (fun _ => 0) g _ _ fun i => by
      fin_cases i
      · exact hg₀
      · exact hg₁
  have hGj : ∀ t, G t ≫ singleHom j = twoNearLoop e t := fun t => Subtype.ext (funext fun i => by
    fin_cases i
    · exact (congrArg (fun z : Surface.plane.{u} false ⟶ S => (Sum.inr ⟨0, z⟩ :
        PUnit.{u + 1} ⊕ (Σ _ : Fin 1, Surface.plane.{u} false ⟶ S))) (hgj₀ t)).trans (hi₀ t).symm
    · exact (congrArg (fun z : Surface.plane.{u} false ⟶ S => (Sum.inr ⟨0, z⟩ :
        PUnit.{u + 1} ⊕ (Σ _ : Fin 1, Surface.plane.{u} false ⟶ S))) (hgj₁ t)).trans (hi₁ t).symm)
  exact ⟨G, hG, hGj⟩

/-- The loop starts at the two discs attached one after the other. -/
theorem attach_twice_comp {S S' : Surface.{u} false} {e : Surface.plane.{u} false ⟶ S}
    {j : S' ⟶ S} {c : Surface.plane.{u} false ⟶ S'} (h : IsPlaneBesidePuncture e j c)
    (hc : IsProperAtEnd c) :
    (discsHom S' ≫ attachLeftHom c hc ≫ attachHom c hc) ≫ singleHom j = twoNearLoop e 0 := by
  rw [attachLeftHom_comp_attachHom]
  have hs : LoopTime.shrink 0 = 0 := LoopTime.shrink_of_le le_rfl
  have hθ : LoopTime.angle 0 = 0 := LoopTime.angle_of_le (by norm_num)
  have hn : LoopTime.angle 0 = 0 → planeRot.{u} (-(LoopTime.angle 0)) = 𝟙 _ := fun h' =>
    planeRot_eq_id (by simp [h']) (by simp [h'])
  have h₀ : (planeProd farMap IncreasingMap.id ≫ c) ≫ j = planeProd farMap
      (mix (LoopTime.shrink 0) IncreasingMap.id bounded) ≫ punctureMap ≫ e := by
    rw [hs, IncreasingMap.mix_zero, Category.assoc, h.2]
  have h₁ : (planeProd beyond IncreasingMap.id ≫ c) ≫ j = planeRot (-(LoopTime.angle 0)) ≫
      planeProd (mix (LoopTime.shrink 0) beyond nearMap)
        (mix (LoopTime.shrink 0) IncreasingMap.id bounded) ≫ punctureMap ≫
          planeRot (LoopTime.angle 0) ≫ e := by
    rw [hs, hn hθ, IncreasingMap.mix_zero, IncreasingMap.mix_zero,
      planeRot_eq_id (by simp [hθ]) (by simp [hθ]), Category.id_comp, Category.id_comp,
      Category.assoc, h.2]
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  · exact congrArg (fun z : Surface.plane.{u} false ⟶ S => (Sum.inr ⟨0, z⟩ :
      PUnit.{u + 1} ⊕ (Σ _ : Fin 1, Surface.plane.{u} false ⟶ S)))
        ((congrArg (· ≫ j) (Category.id_comp _)).trans h₀)
  · exact congrArg (fun z : Surface.plane.{u} false ⟶ S => (Sum.inr ⟨0, z⟩ :
      PUnit.{u + 1} ⊕ (Σ _ : Fin 1, Surface.plane.{u} false ⟶ S)))
        ((congrArg (· ≫ j) (Category.id_comp _)).trans h₁)

/-- Before the time `0` and after the time `1` the loop stays at its start. -/
theorem twoNearLoop_default {S : Surface.{u} false} (e : Surface.plane.{u} false ⟶ S) {t : ℝ}
    (ht : t ≤ 0 ∨ 1 ≤ t) : twoNearLoop e t = twoNearLoop e 0 := by
  rcases ht with ht | ht
  · exact twoNearHom_congr e
      (by rw [LoopTime.shrink_of_le ht, LoopTime.shrink_of_le le_rfl])
      (by rw [LoopTime.shrink_of_le ht, LoopTime.shrink_of_le le_rfl])
      (by rw [LoopTime.angle_of_le (ht.trans (by norm_num)),
        LoopTime.angle_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)])
      (by rw [LoopTime.angle_of_le (ht.trans (by norm_num)),
        LoopTime.angle_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)]) _ _
  · have h1 : twoNearLoop e t = twoNearLoop e 1 := twoNearHom_congr e
      (by rw [LoopTime.shrink_of_ge ht, LoopTime.shrink_of_ge le_rfl])
      (by rw [LoopTime.shrink_of_ge ht, LoopTime.shrink_of_ge le_rfl])
      (by rw [LoopTime.angle_of_ge (le_trans (by norm_num) ht),
        LoopTime.angle_of_ge (by norm_num : (2 : ℝ) / 3 ≤ 1)])
      (by rw [LoopTime.angle_of_ge (le_trans (by norm_num) ht),
        LoopTime.angle_of_ge (by norm_num : (2 : ℝ) / 3 ≤ 1)]) _ _
    exact h1.trans (twoNearLoop_one e)

/-- The attached disc of a turn around the origin of the plane at the time `t`: the plane is turned
back by the angle `2πt`, goes into the collar to the left of the origin and is turned with it. -/
theorem isPunctureTurn_apply {S' : Surface.{u} false} {j : S' ⟶ Surface.plane.{u} false}
    {c : Surface.plane.{u} false ⟶ S'} {hc : IsProperAtEnd c}
    {γ : Path (attachHom c hc) (attachHom c hc)} (hγ : IsPunctureTurn (𝟙 _) j c hc γ)
    (t : unitInterval) :
    (γ t ≫ singleHom j).1 (1 : Fin 2) = Sum.inr ⟨0,
      planeRot (-(2 * Real.pi * t)) ≫ planeProd beyond IncreasingMap.id ≫ punctureMap ≫
        planeRot (2 * Real.pi * t)⟩ := by
  obtain ⟨c', hc', h', e'⟩ := hγ t
  rw [e']
  exact congrArg (fun z : Surface.plane.{u} false ⟶ Surface.plane.{u} false =>
    (Sum.inr ⟨0, z⟩ : PUnit.{u + 1} ⊕ (Σ _ : Fin 1, _))) (show (planeRot _ ≫
      planeProd beyond IncreasingMap.id ≫ c') ≫ j = _ by
        rw [Category.assoc, Category.assoc, h'.2, Category.comp_id]
        rfl)

/-- Around the origin of the plane there is a turn, and it takes the
attached disc below the origin at a quarter of the time, to the right of it, its first axis still
pointing to the right, in the middle, and above it at three quarters. -/
theorem exists_isPunctureTurn_values {S' : Surface.{u} false}
    {j : S' ⟶ Surface.plane.{u} false} {c : Surface.plane.{u} false ⟶ S'}
    (h : IsPlaneBesidePuncture (𝟙 _) j c) (hc : IsProperAtEnd c) :
    ∃ γ : Path (attachHom c hc) (attachHom c hc), IsPunctureTurn (𝟙 _) j c hc γ ∧
      (∃ g : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
        (γ ⟨1 / 4, by norm_num⟩ ≫ singleHom j).1 (1 : Fin 2) = Sum.inr ⟨0, g⟩ ∧
          ∀ p, ModelDisk.toPlane ((Surface.forget false).map g p) 1 < 0) ∧
      (∃ g : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
        (γ ⟨1 / 2, by norm_num⟩ ≫ singleHom j).1 (1 : Fin 2) = Sum.inr ⟨0, g⟩ ∧
          (∀ p, 0 < ModelDisk.toPlane ((Surface.forget false).map g p) 0) ∧
          ModelDisk.toPlane ((Surface.forget false).map g (ModelDisk.ofPlane 0)) 0 <
            ModelDisk.toPlane
              ((Surface.forget false).map g (ModelDisk.ofPlane !₂[(1 : ℝ), 0])) 0) ∧
      ∃ g : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
        (γ ⟨3 / 4, by norm_num⟩ ≫ singleHom j).1 (1 : Fin 2) = Sum.inr ⟨0, g⟩ ∧
          ∀ p, 0 < ModelDisk.toPlane ((Surface.forget false).map g p) 1 := by
  obtain ⟨γ, hγ⟩ := exists_isPunctureTurn h hc
  have key := isPunctureTurn_apply hγ
  refine ⟨γ, hγ, ⟨_, key _, fun p => ?_⟩, ⟨_, key _, fun p => ?_, ?_⟩, _, key _, fun p => ?_⟩
  · have hθ : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
    change Real.sin (2 * Real.pi * (1 / 4)) * ModelDisk.toPlane ((Surface.forget false).map
      punctureMap.{u} _) 0 + Real.cos (2 * Real.pi * (1 / 4)) * _ < 0
    rw [hθ, Real.sin_pi_div_two, Real.cos_pi_div_two, zero_mul, add_zero, one_mul]
    exact toPlane_punctureMap_zero_neg _
  · have hθ : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    change 0 < Real.cos (2 * Real.pi * (1 / 2)) * ModelDisk.toPlane ((Surface.forget false).map
      punctureMap.{u} _) 0 - Real.sin (2 * Real.pi * (1 / 2)) * _
    rw [hθ, Real.cos_pi, Real.sin_pi, zero_mul, sub_zero, neg_one_mul]
    exact neg_pos_of_neg (toPlane_punctureMap_zero_neg _)
  · let θ := 2 * Real.pi * (1 / 2 : ℝ)
    let C := fun x y : ℝ => Real.exp (-(x + y ^ 2))
    let A := fun v : EuclideanSpace ℝ (Fin 2) =>
      beyond (Real.cos (-θ) * v 0 - Real.sin (-θ) * v 1)
    let B := fun v : EuclideanSpace ℝ (Fin 2) =>
      IncreasingMap.id (Real.sin (-θ) * v 0 + Real.cos (-θ) * v 1)
    let X := fun v : EuclideanSpace ℝ (Fin 2) =>
      Real.cos θ * -C (A v) (B v) - Real.sin θ * (C (A v) (B v) * Real.arctan (B v))
    change X (ModelDisk.toPlane (ModelDisk.ofPlane.{u} 0)) <
      X (ModelDisk.toPlane (ModelDisk.ofPlane.{u} !₂[(1 : ℝ), 0]))
    have hθ : θ = Real.pi := by simp only [θ]; ring
    rw [ModelDisk.toPlane_ofPlane, ModelDisk.toPlane_ofPlane]
    have h₁ : A !₂[(1 : ℝ), 0] = beyond (-1) := by simp [A, hθ]
    have h₂ : A 0 = beyond 0 := by simp [A]
    have h₃ : B !₂[(1 : ℝ), 0] = B 0 := by simp [B, hθ]
    simp only [X, h₁, h₂, h₃, hθ, Real.cos_pi, Real.sin_pi, zero_mul, sub_zero, neg_mul_neg,
      one_mul]
    refine Real.exp_lt_exp.2 ?_
    have := beyond.strictMono (by norm_num : (-1 : ℝ) < 0)
    linarith
  · have hθ : 2 * Real.pi * (3 / 4 : ℝ) = Real.pi + Real.pi / 2 := by ring
    change 0 < Real.sin (2 * Real.pi * (3 / 4)) * ModelDisk.toPlane ((Surface.forget false).map
      punctureMap.{u} _) 0 + Real.cos (2 * Real.pi * (3 / 4)) * _
    rw [hθ, Real.sin_add, Real.cos_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two,
      Real.cos_pi_div_two]
    simp only [mul_zero, zero_mul, zero_add, sub_zero, add_zero, neg_mul, one_mul]
    exact neg_pos_of_neg (toPlane_punctureMap_zero_neg _)

/-- At a quarter of the time, below the origin, the first axis of the attached disc still points to
the right: the disc is turned back by as much as the collar is turned. -/
theorem exists_isPunctureTurn_frame {S' : Surface.{u} false}
    {j : S' ⟶ Surface.plane.{u} false} {c : Surface.plane.{u} false ⟶ S'}
    (h : IsPlaneBesidePuncture (𝟙 _) j c) (hc : IsProperAtEnd c) :
    ∃ γ : Path (attachHom c hc) (attachHom c hc), IsPunctureTurn (𝟙 _) j c hc γ ∧
      ∃ g : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
        (γ ⟨1 / 4, by norm_num⟩ ≫ singleHom j).1 (1 : Fin 2) = Sum.inr ⟨0, g⟩ ∧
          ModelDisk.toPlane ((Surface.forget false).map g (ModelDisk.ofPlane 0)) 0 <
            ModelDisk.toPlane
              ((Surface.forget false).map g (ModelDisk.ofPlane !₂[(1 : ℝ), 0])) 0 := by
  obtain ⟨γ, hγ⟩ := exists_isPunctureTurn h hc
  refine ⟨γ, hγ, _, isPunctureTurn_apply hγ _, ?_⟩
  let θ := 2 * Real.pi * (1 / 4 : ℝ)
  let C := fun x y : ℝ => Real.exp (-(x + y ^ 2))
  let A := fun v : EuclideanSpace ℝ (Fin 2) =>
    beyond (Real.cos (-θ) * v 0 - Real.sin (-θ) * v 1)
  let B := fun v : EuclideanSpace ℝ (Fin 2) =>
    IncreasingMap.id (Real.sin (-θ) * v 0 + Real.cos (-θ) * v 1)
  let X := fun v : EuclideanSpace ℝ (Fin 2) =>
    Real.cos θ * -C (A v) (B v) - Real.sin θ * (C (A v) (B v) * Real.arctan (B v))
  change X (ModelDisk.toPlane (ModelDisk.ofPlane.{u} 0)) <
    X (ModelDisk.toPlane (ModelDisk.ofPlane.{u} !₂[(1 : ℝ), 0]))
  have hθ : θ = Real.pi / 2 := by simp only [θ]; ring
  rw [ModelDisk.toPlane_ofPlane, ModelDisk.toPlane_ofPlane]
  have h₁ : B !₂[(1 : ℝ), 0] = -1 := by simp [B, hθ]
  have h₂ : B 0 = 0 := by simp [B]
  simp only [X, h₁, h₂, hθ, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_sub,
    Real.arctan_zero, mul_zero, neg_zero, Real.arctan_neg, mul_neg, neg_neg]
  exact mul_pos (Real.exp_pos _) (Real.arctan_pos.2 one_pos)

/-- The constant path is no turn around the origin of the plane. -/
theorem not_isPunctureTurn_refl {S' : Surface.{u} false}
    {j : S' ⟶ Surface.plane.{u} false} {c : Surface.plane.{u} false ⟶ S'}
    (h : IsPlaneBesidePuncture (𝟙 _) j c) (hc : IsProperAtEnd c) :
    ¬ IsPunctureTurn (𝟙 _) j c hc (Path.refl (attachHom c hc)) := fun hr => by
  obtain ⟨γ, hγ, ⟨g, hg, hg'⟩, -, g', hg₃, hg₃'⟩ := exists_isPunctureTurn_values h hc
  obtain rfl := isPunctureTurn_unique hγ hr
  have e := Sum.inr.inj (hg.symm.trans hg₃)
  obtain rfl : g = g' := eq_of_heq (Sigma.mk.inj e).2
  exact lt_asymm (hg' (ModelDisk.ofPlane 0)) (hg₃' (ModelDisk.ofPlane 0))

/-- There is exactly one turn around a puncture. -/
theorem existsUnique_isPunctureTurn {S S' : Surface.{u} false}
    {e : Surface.plane.{u} false ⟶ S} {j : S' ⟶ S} {c : Surface.plane.{u} false ⟶ S'}
    (h : IsPlaneBesidePuncture e j c) (hc : IsProperAtEnd c) :
    ∃! γ : Path (attachHom c hc) (attachHom c hc), IsPunctureTurn e j c hc γ := by
  obtain ⟨γ, hγ⟩ := exists_isPunctureTurn h hc
  exact ⟨γ, hγ, fun γ' hγ' => isPunctureTurn_unique hγ' hγ⟩

/-- Every puncture has exactly one turn cell. -/
theorem existsUnique_isPunctureTurnCell {S S' : Surface.{u} false}
    {e : Surface.plane.{u} false ⟶ S} {j : S' ⟶ S} {c : Surface.plane.{u} false ⟶ S'}
    (h : IsPlaneBesidePuncture e j c) :
    ∃! x, IsPunctureTurnCell e j c x := by
  obtain ⟨γ, hγ⟩ := exists_isPunctureTurn h (isProperAtEnd_of_isPlaneBesidePuncture h)
  refine ⟨_, ⟨_, γ, hγ, rfl⟩, ?_⟩
  rintro x ⟨hc, γ', hγ', rfl⟩
  rw [isPunctureTurn_unique hγ hγ']

/-- The turn cell is the homotopy of the turn itself, not of the turn run backwards or of the
constant path. -/
theorem eq_homotopy_of_isPunctureTurnCell {S S' : Surface.{u} false}
    {e : Surface.plane.{u} false ⟶ S} {j : S' ⟶ S} {c : Surface.plane.{u} false ⟶ S'}
    {x : (Mfld2Op.{u} false).1 _⦋2⦌} (hx : IsPunctureTurnCell e j c x) {hc : IsProperAtEnd c}
    {γ : Path (attachHom c hc) (attachHom c hc)} (hγ : IsPunctureTurn e j c hc γ) :
    x = OperadicNerve.homotopy γ := by
  obtain ⟨hc', γ', hγ', rfl⟩ := hx
  rw [isPunctureTurn_unique hγ hγ']

/-- Around the origin of the plane the turn cell has as long and first edges the attaching of a
disc, and is the homotopy of a path on which the disc is below the origin at a quarter of the
time and above it at three quarters. -/
theorem turnCell_values {S' : Surface.{u} false}
    {j : S' ⟶ Surface.plane.{u} false} {c : Surface.plane.{u} false ⟶ S'}
    (h : IsPlaneBesidePuncture (𝟙 _) j c) {x : (Mfld2Op.{u} false).1 _⦋2⦌}
    (hx : IsPunctureTurnCell (𝟙 _) j c x) :
    ∃ (hc : IsProperAtEnd c) (p : Path (attachHom c hc) (attachHom c hc)),
      x = OperadicNerve.homotopy p ∧
      (∃ g : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
        (p ⟨1 / 4, by norm_num⟩ ≫ singleHom j).1 (1 : Fin 2) = Sum.inr ⟨0, g⟩ ∧
          ∀ q, ModelDisk.toPlane ((Surface.forget false).map g q) 1 < 0) ∧
      ∃ g : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
        (p ⟨3 / 4, by norm_num⟩ ≫ singleHom j).1 (1 : Fin 2) = Sum.inr ⟨0, g⟩ ∧
          ∀ q, 0 < ModelDisk.toPlane ((Surface.forget false).map g q) 1 := by
  obtain ⟨hc, γ, hγ, rfl⟩ := hx
  obtain ⟨γ', hγ', hq, -, hq₃⟩ := exists_isPunctureTurn_values h hc
  obtain rfl := isPunctureTurn_unique hγ hγ'
  exact ⟨hc, _, rfl, hq, hq₃⟩

/-- Around the origin of the plane the turn cell is not the cell of the motionless disc. -/
theorem turnCell_ne_refl {S' : Surface.{u} false}
    {j : S' ⟶ Surface.plane.{u} false} {c : Surface.plane.{u} false ⟶ S'}
    (h : IsPlaneBesidePuncture (𝟙 _) j c) (hc : IsProperAtEnd c)
    {x : (Mfld2Op.{u} false).1 _⦋2⦌} (hx : IsPunctureTurnCell (𝟙 _) j c x) :
    x ≠ OperadicNerve.homotopy (Path.refl (attachHom c hc)) := by
  intro he
  obtain ⟨hc', p, rfl, ⟨g, hg, hg'⟩, g', hg₃, hg₃'⟩ := turnCell_values h hx
  obtain rfl := homotopy_injective he
  have e := Sum.inr.inj (hg.symm.trans hg₃)
  obtain rfl : g = g' := eq_of_heq (Sigma.mk.inj e).2
  exact lt_asymm (hg' (ModelDisk.ofPlane 0)) (hg₃' (ModelDisk.ofPlane 0))

/-- The identity of the plane has no turn cell beside it. -/
theorem not_isPunctureTurnCell_id (c : Surface.plane.{u} false ⟶ Surface.plane.{u} false)
    (x : (Mfld2Op.{u} false).1 _⦋2⦌) :
    ¬ IsPunctureTurnCell (𝟙 (Surface.plane.{u} false)) (𝟙 _) c x := by
  rintro ⟨hc, γ, hγ, -⟩
  obtain ⟨c', hc', h, -⟩ := hγ 0
  refine not_isPlaneBesidePuncture_id c' ?_
  rwa [planeRot_eq_id (by simp) (by simp), Category.id_comp] at h

/-- With a first disc attached before, the turn is the loop of the nearer of two discs, up to
homotopy: that loop lifts to the punctured surface and the two are homotopic there. -/
theorem exists_homotopic_twoNearLoop {S S' : Surface.{u} false}
    {e : Surface.plane.{u} false ⟶ S} {j : S' ⟶ S} {c : Surface.plane.{u} false ⟶ S'}
    (h : IsPlaneBesidePuncture e j c) {hc : IsProperAtEnd c}
    {γ : Path (attachHom c hc) (attachHom c hc)} (hγ : IsPunctureTurn e j c hc γ) :
    ∃ ℓ : Path (discsHom S' ≫ attachLeftHom c hc ≫ attachHom c hc)
        (discsHom S' ≫ attachLeftHom c hc ≫ attachHom c hc),
      (∀ t, ℓ t ≫ singleHom j = twoNearLoop e t) ∧
        (γ.map (f := fun g => discsHom S' ≫ attachLeftHom c hc ≫ g)
          ((Fam.continuous_comp_hom _ _ _).comp (continuous_const.prodMk
            ((Fam.continuous_comp_hom _ _ _).comp
              (continuous_const.prodMk continuous_id))))).Homotopic ℓ := by
  obtain ⟨G, hG, hGj⟩ := exists_loop_lift h
  refine ⟨⟨⟨G, hG⟩, eq_of_comp_singleHom j ((hGj 0).trans (attach_twice_comp h hc).symm),
    eq_of_comp_singleHom j ((hGj 1).trans ((twoNearLoop_one e).trans
      (attach_twice_comp h hc).symm))⟩, hGj, ?_⟩
  exact homotopic_isPunctureTurn_twoNearLoop h hγ _ hGj

/-- Seen from the puncture the turned disc moves as two half-turns run forwards: at the time
`t / 2` it is as the first plane seen from the second in the half-turn that a disc algebra sends
to the braiding, at `(1 + t) / 2` as the second seen from the first. -/
theorem turn_eq_double_braidIsotopy {S' : Surface.{u} false}
    {j : S' ⟶ Surface.plane.{u} false} {c : Surface.plane.{u} false ⟶ S'} {hc : IsProperAtEnd c}
    {γ : Path (attachHom c hc) (attachHom c hc)} (hγ : IsPunctureTurn (𝟙 _) j c hc γ)
    (s t : unitInterval) :
    ∃ f : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
      (γ s ≫ singleHom j).1 (1 : Fin 2) = Sum.inr ⟨0, f⟩ ∧
        let v := ModelDisk.toPlane ((Surface.forget false).map f (ModelDisk.ofPlane 0))
        let d := (Disk2Op.braidIsotopy t).map 1 0 - (Disk2Op.braidIsotopy t).map 0 0
        ((s : ℝ) = t / 2 → ∃ r : ℝ, 0 < r ∧ v = r • -d) ∧
          ((s : ℝ) = (1 + t) / 2 → ∃ r : ℝ, 0 < r ∧ v = r • d) := by
  obtain ⟨f, e, hv⟩ := punctureTurn_centre hc hγ s
  refine ⟨f, e, fun hst => ⟨attachRadius / 2, half_pos attachRadius_pos, ?_⟩,
    fun hst => ⟨attachRadius / 2, half_pos attachRadius_pos, ?_⟩⟩
  · rw [hv, braidIsotopy_difference, hst, show 2 * Real.pi * ((t : ℝ) / 2) = Real.pi * t by ring,
      smul_neg, smul_neg, smul_smul]
    ring_nf
  · rw [hv, braidIsotopy_difference, hst,
      show 2 * Real.pi * ((1 + (t : ℝ)) / 2) = Real.pi * t + Real.pi by ring, Real.cos_add_pi,
      Real.sin_add_pi, smul_smul, show attachRadius / 2 * 2 = attachRadius by ring]
    ext i
    fin_cases i <;> simp

/-- **(3.1).**  A disc that is turned before a second one is attached goes round that one
counterclockwise as two braidings do: at the times `t / 2` and `(1 + t) / 2` the segment from the
vector between their centres to that of the half-turn at `t`, first from second and then second
from first, avoids zero, so the two loops of vectors are homotopic in the punctured plane. -/
theorem turn_attach_eq_double_braidIsotopy {S' : Surface.{u} false}
    {j : S' ⟶ Surface.plane.{u} false} {c : Surface.plane.{u} false ⟶ S'}
    (h : IsPlaneBesidePuncture (𝟙 _) j c) {hc : IsProperAtEnd c}
    {γ : Path (attachHom c hc) (attachHom c hc)} (hγ : IsPunctureTurn (𝟙 _) j c hc γ)
    (s t : unitInterval) :
    ∃ f g : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
      (γ s ≫ singleHom (Surface.push c hc IncreasingMap.squeeze
          IncreasingMap.fixesNonpos_squeeze) ≫ singleHom j).1 (1 : Fin 2) = Sum.inr ⟨0, f⟩ ∧
        (attachHom c hc ≫ singleHom j).1 (1 : Fin 2) = Sum.inr ⟨0, g⟩ ∧
          let v := ModelDisk.toPlane ((Surface.forget false).map f (ModelDisk.ofPlane 0)) -
            ModelDisk.toPlane ((Surface.forget false).map g (ModelDisk.ofPlane 0))
          let d := (Disk2Op.braidIsotopy t).map 1 0 - (Disk2Op.braidIsotopy t).map 0 0
          ((s : ℝ) = t / 2 → (0 : EuclideanSpace ℝ (Fin 2)) ∉ segment ℝ v (-d)) ∧
            ((s : ℝ) = (1 + t) / 2 → (0 : EuclideanSpace ℝ (Fin 2)) ∉ segment ℝ v d) := by
  obtain ⟨f, R, e, hR, hR₁, hv⟩ := pushedTurn_centre h hc hγ s
  obtain ⟨g, eg, hg⟩ := punctureTurn_centre hc hγ 0
  rw [γ.source] at eg
  have hg' : ModelDisk.toPlane ((Surface.forget false).map g (ModelDisk.ofPlane 0)) =
      attachRadius • -!₂[(1 : ℝ), 0] := hg.trans (by simp)
  refine ⟨f, g, e, eg, fun hst => ?_, fun hst => ?_⟩ <;> rw [hv, hg', braidIsotopy_difference]
  · convert zero_notMem_segment_turned hR hR₁ using 3
    rw [hst, show 2 * Real.pi * ((t : ℝ) / 2) = Real.pi * t by ring, smul_neg]
  · convert zero_notMem_segment_turned hR hR₁ using 3
    rw [hst, show 2 * Real.pi * ((1 + (t : ℝ)) / 2) = Real.pi * t + Real.pi by ring,
      Real.cos_add_pi, Real.sin_add_pi]
    ext i
    fin_cases i <;> simp

/-- The pushed disc of that loop starts as the first of two discs attached one after the other. -/
theorem turn_attach_start {S' : Surface.{u} false}
    {j : S' ⟶ Surface.plane.{u} false} {c : Surface.plane.{u} false ⟶ S'} {hc : IsProperAtEnd c}
    {γ : Path (attachHom c hc) (attachHom c hc)} :
    (γ 0 ≫ singleHom (Surface.push c hc IncreasingMap.squeeze
        IncreasingMap.fixesNonpos_squeeze) ≫ singleHom j).1 (1 : Fin 2) =
      ((discsHom S' ≫ attachLeftHom c hc ≫ attachHom c hc) ≫ singleHom j).1 (0 : Fin 2) := by
  rw [γ.source]
  exact congrArg (fun z : Surface.plane.{u} false ⟶ Surface.plane.{u} false =>
    (Sum.inr ⟨0, z⟩ : PUnit.{u + 1} ⊕ (Σ _ : Fin 1, _)))
      (show (planeProd IncreasingMap.beyond IncreasingMap.id ≫ c) ≫
          Surface.push c hc IncreasingMap.squeeze IncreasingMap.fixesNonpos_squeeze ≫ j =
        (𝟙 _ ≫ (planeProd IncreasingMap.beyond IncreasingMap.id ≫ c) ≫
          Surface.push c hc IncreasingMap.squeeze IncreasingMap.fixesNonpos_squeeze) ≫ j by
        simp only [Category.assoc, Category.id_comp])

section Monodromy

open PrTensor PrTensor.PrOp PrTensor.PrOp.Fam CategoryTheory.MonoidalCategory
  CategoryTheory.MonoidalCategory.MonoidalRightAction

variable {k : Type w} [CommRing k] {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrTensor.PrOp.{w} k}
  {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  {c : Surface.plane.{w + 1} false ⟶ S'} {A M : CategoryTheory.Pr.{w, w, w+1} k}
  [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  [MonoidalRightAction A.carrier M.carrier]
  {Γ : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a}

/-- Factorization homology with the module `M` at the collar has exactly one monodromy around
the puncture. -/
theorem existsUnique_isPunctureMonodromyOf {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    (hM : IsIntervalModuleOf 𝔽 c A θ M) (h : IsPlaneBesidePuncture e j c) :
    ∃! Γ, IsPunctureMonodromyOf 𝔽 e j c A M Γ := by
  obtain ⟨Γ, hΓ⟩ := exists_isPunctureMonodromyOf hM h
  exact ⟨Γ, hΓ, fun Γ' hΓ' => isPunctureMonodromyOf_unique hΓ' hΓ⟩

/-- A monodromy around a puncture is one of factorization homology with coefficients in a
balanced braided category, with the module category of the punctured surface at the collar. -/
theorem exists_isDiskAlgebraOf_of_isPunctureMonodromyOf
    (h : IsPunctureMonodromyOf 𝔽 e j c A M Γ) :
    ∃ θ, IsDiskAlgebraOf ((Disk2Op.{w + 1} false false).ι ≫ 𝔽) A θ ∧
      IsLeftKanExtendedFromDisk2.{w + 1, w} false false (PrTensor.PrOp.proj k) 𝔽 ∧
      SendsAttachmentsTo 𝔽 c A M := by
  obtain ⟨⟨θ, hI⟩, -⟩ := h
  exact ⟨θ, hI.1.1, hI.1.2.2, hI.2.1⟩

/-- The algebra whose value on the turn is the monodromy reads the half-turn of two discs, with
which the turn is compared above, as the braiding itself. -/
theorem braiding_of_isPunctureMonodromyOf (h : IsPunctureMonodromyOf 𝔽 e j c A M Γ) :
    ∃ tensor : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)),
      PrTensor.PrOp.IsCompositeCell
        (((Disk2Op.{w + 1} false false).ι ≫ 𝔽).app _ Disk2Op.swapMulCell)
        (((Disk2Op.{w + 1} false false).ι ≫ 𝔽).app _ Disk2Op.halfTurnCell)
        (Hom.swap A A) (Fam.tensorHom A tensor) (Fam.braidingCell A tensor) := by
  obtain ⟨θ, ⟨-, -, -, tensor, -, -, -, -, hb⟩, -⟩ :=
    exists_isDiskAlgebraOf_of_isPunctureMonodromyOf h
  exact ⟨tensor, hb⟩

/-- Whatever cell the algebra assigns to the turn, its component at `(m, a)` is `Γ m a`, not the
inverse. -/
theorem app_of_isPunctureMonodromyOf (h : IsPunctureMonodromyOf 𝔽 e j c A M Γ)
    {hc : IsProperAtEnd c} {γ : Path (attachHom c hc) (attachHom c hc)}
    (hγ : IsPunctureTurn e j c hc γ)
    {hM : IsCocontinuousMultilinear k
      (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip)}
    {p : Fam.actionHom A M hM ⟶ Fam.actionHom A M hM}
    (hp : 𝔽.app _ (OperadicNerve.homotopy γ) = PrTensor.PrOp.homotopy p)
    (m : M.carrier) (a : A.carrier) :
    (Hom.multiIso p).hom.app ((pairFunctor M A).obj (m, a)) = (Γ m a).hom := by
  obtain ⟨-, -, _, ⟨hc', γ', hγ', rfl⟩, hM', hΓ, e₁⟩ := h
  obtain rfl := isPunctureTurn_unique hγ hγ'
  obtain rfl := PrTensor.PrOp.homotopy_injective (hp.symm.trans e₁)
  rfl

/-- If an algebra takes the turn to an identity, the monodromy around the puncture is trivial. -/
theorem monodromy_trivial_of_identity (h : IsPunctureMonodromyOf 𝔽 e j c A M Γ)
    (hid : ∀ (hc : IsProperAtEnd c) (γ : Path (attachHom c hc) (attachHom c hc)),
      IsPunctureTurn e j c hc γ →
      ∃ f : pair M A ⟶ Fam.single M, 𝔽.app _ (OperadicNerve.homotopy γ) =
        PrTensor.PrOp.homotopy (𝟙 f))
    (m : M.carrier) (a : A.carrier) : (Γ m a).hom = 𝟙 _ := by
  obtain ⟨-, -, _, ⟨hc, γ, hγ, rfl⟩, hM, hΓ, e₁⟩ := h
  obtain ⟨f, hf⟩ := hid hc γ hγ
  obtain rfl : f = Fam.actionHom A M hM :=
    PrTensor.PrOp.edge_injective ((PrTensor.PrOp.δ_one_triangle _ _ _).symm.trans
      ((congrArg _ (hf.symm.trans e₁)).trans (PrTensor.PrOp.δ_one_triangle _ _ _)))
  exact congrArg (fun q => (Hom.multiIso q).hom.app ((pairFunctor M A).obj (m, a)))
    (PrTensor.PrOp.homotopy_injective (e₁.symm.trans hf))

/-- The ends of an edge go to the ends of its value. -/
theorem vertices_of_app_edge {X Y : InfinityCat.OperadicNerve.Fam (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false)} (f : X ⟶ Y) {X' Y' : PrTensor.PrOp.Fam.{w} k}
    {f' : X' ⟶ Y'} (hf : 𝔽.app _ (OperadicNerve.edge f) = PrTensor.PrOp.edge f') :
    𝔽.app _ (OperadicNerve.vertex X) = PrTensor.PrOp.vertex X' ∧
      𝔽.app _ (OperadicNerve.vertex Y) = PrTensor.PrOp.vertex Y' :=
  ⟨(congrArg (𝔽.app (op ⦋0⦌)) (OperadicNerve.δ_one_edge f).symm).trans
    ((SSet.δ_naturality_apply 𝔽 (1 : Fin 2) _).trans
      ((congrArg ((PrTensor.PrOp.{w} k).δ 1) hf).trans (PrTensor.PrOp.δ_one_edge _))),
  (congrArg (𝔽.app (op ⦋0⦌)) (OperadicNerve.δ_zero_edge f).symm).trans
    ((SSet.δ_naturality_apply 𝔽 (0 : Fin 2) _).trans
      ((congrArg ((PrTensor.PrOp.{w} k).δ 0) hf).trans (PrTensor.PrOp.δ_zero_edge _)))⟩

/-- An edge between families with given values is sent to a morphism between them. -/
theorem exists_app_edge_of_vertices
    {X Y : InfinityCat.OperadicNerve.Fam (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false)} (f : X ⟶ Y) {X' Y' : PrTensor.PrOp.Fam.{w} k}
    (hX : 𝔽.app _ (OperadicNerve.vertex X) = PrTensor.PrOp.vertex X')
    (hY : 𝔽.app _ (OperadicNerve.vertex Y) = PrTensor.PrOp.vertex Y') :
    ∃ f' : X' ⟶ Y', 𝔽.app _ (OperadicNerve.edge f) = PrTensor.PrOp.edge f' := by
  obtain ⟨X₁, Y₁, f', hf'⟩ : ∃ (X₁ Y₁ : PrTensor.PrOp.Fam.{w} k) (f' : X₁ ⟶ Y₁),
      𝔽.app _ (OperadicNerve.edge f) = PrTensor.PrOp.edge f' :=
    ⟨_, _, _, (PrTensor.PrOp.edge_hom _).symm⟩
  obtain rfl : X₁ = X' := PrTensor.PrOp.vertex_injective
    ((vertices_of_app_edge f hf').1.symm.trans hX)
  obtain rfl : Y₁ = Y' := PrTensor.PrOp.vertex_injective
    ((vertices_of_app_edge f hf').2.symm.trans hY)
  exact ⟨f', hf'⟩

omit [CommRing k] in
/-- Triangles with equal morphisms and pointwise equal paths are equal. -/
theorem triangle_congr {X Y Z : InfinityCat.OperadicNerve.Fam (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false)} {f f' : X ⟶ Y} {g g' : Y ⟶ Z} {h h' : X ⟶ Z}
    {γ : Path h (f ≫ g)} {γ' : Path h' (f' ≫ g')} (hf : f = f') (hg : g = g')
    (hγ : ∀ t, γ t = γ' t) :
    OperadicNerve.triangle f g γ = OperadicNerve.triangle f' g' γ' := by
  obtain rfl : h = h' := γ.source.symm.trans ((hγ 0).trans γ'.source)
  subst hf hg
  rw [Path.ext (funext hγ)]

/-- **Law.**  Filling in the puncture of the plane trivialises the monodromy of a disc attached
beside the empty surface: the functor `M ⥤ A` of the inclusion takes `Γ` at the values of that
disc to identities.  So the disc is not turned: with a frame that goes round with the collar
the value would be the twist. -/
theorem filled_monodromy_eq_id {S₀ : Surface.{w + 1} false}
    {j₀ : S₀ ⟶ Surface.plane.{w + 1} false} {c₀ : Surface.plane.{w + 1} false ⟶ S₀}
    (h : IsPunctureMonodromyOf 𝔽 (𝟙 _) j₀ c₀ A M Γ) :
    ∃ (hM : IsCocontinuousMultilinear k
        (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip))
      (hΓ : ∀ {m m' : M.carrier} {a a' : A.carrier} (f : m ⟶ m') (g : a ⟶ a'),
        (f ⊙ᵣₘ g) ≫ (Γ m' a').hom = (Γ m a).hom ≫ (f ⊙ᵣₘ g))
      (i' : Fam.single A ⟶ pair M A) (n' : Fam.single M ⟶ Fam.single A),
      𝔽.app _ (OperadicNerve.edge (OperadicNerve.Fam.memberIncl (withDisk S₀) 1)) =
          PrTensor.PrOp.edge i' ∧
        𝔽.app _ (OperadicNerve.edge (singleHom j₀)) = PrTensor.PrOp.edge n' ∧
          ∀ x, (Hom.functor n').map
            (cellApp (Fam.actionAutomorphism A M hM Γ hΓ) ((Hom.functor i').obj x)) = 𝟙 _ := by
  obtain ⟨θ, hD, -, -⟩ := exists_isDiskAlgebraOf_of_isPunctureMonodromyOf h
  obtain ⟨-, -, _, ⟨hc, γ, hγ, rfl⟩, hM, hΓ, e₁⟩ := h
  have hl : 𝔽.app _ (OperadicNerve.edge (attachHom c₀ hc)) =
      PrTensor.PrOp.edge (Fam.actionHom A M hM) :=
    (congrArg (𝔽.app (op ⦋1⦌)) (OperadicNerve.δ_one_homotopy γ).symm).trans
      ((SSet.δ_naturality_apply 𝔽 (1 : Fin 3) _).trans
        ((congrArg ((PrTensor.PrOp.{w} k).δ 1) e₁).trans (PrTensor.PrOp.δ_one_triangle _ _ _)))
  obtain ⟨hpair, hsurface⟩ := vertices_of_app_edge _ hl
  have hplane : 𝔽.app _ (OperadicNerve.vertex (single (Surface.plane.{w + 1} false))) =
      PrTensor.PrOp.vertex (Fam.single A) := by
    obtain ⟨-, -, -, -, hu, -⟩ := hD
    exact (vertices_of_app_edge Disk2Op.unitMap.toHom (f' := unitHom A) hu).2
  obtain ⟨i', hi⟩ := exists_app_edge_of_vertices
    (OperadicNerve.Fam.memberIncl (withDisk S₀) 1) hplane hpair
  obtain ⟨n', hn⟩ := exists_app_edge_of_vertices (singleHom j₀) hsurface hplane
  exact ⟨hM, hΓ, i', n', hi, hn, FactorizationHomology.Bridge.cellApp_map_eq_id_of_contractible γ
    hi hn e₁ (homotopic_refl_filledTurn hc hγ _ fun _ => rfl)⟩

/-- **Law.**  The punctured plane also maps to the plane by the inversion `z ↦ 1 / z`, which
turns a disc carried round counterclockwise into one that rotates twice clockwise.  So the functor
`M ⥤ A` of that map takes the monodromy at the values of a disc attached beside the empty surface
to the inverse of the twist applied twice, which on a product is, by the balancing, the inverse
of two braidings with the twists of the factors, twice. -/
theorem inverted_monodromy_eq_twist_inv_sq {S₀ : Surface.{w + 1} false}
    {j₀ : S₀ ⟶ Surface.plane.{w + 1} false} {c₀ : Surface.plane.{w + 1} false ⟶ S₀}
    (h : IsPunctureMonodromyOf 𝔽 (𝟙 _) j₀ c₀ A M Γ) :
    ∃ (j' : S₀ ⟶ Surface.plane.{w + 1} false) (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier)
      (hM : IsCocontinuousMultilinear k
        (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip))
      (hΓ : ∀ {m m' : M.carrier} {a a' : A.carrier} (f : m ⟶ m') (g : a ⟶ a'),
        (f ⊙ᵣₘ g) ≫ (Γ m' a').hom = (Γ m a).hom ≫ (f ⊙ᵣₘ g))
      (i' : Fam.single A ⟶ pair M A) (n' : Fam.single M ⟶ Fam.single A),
      TensorCat.IsTwist θ ∧
      (∀ x : S₀, ModelDisk.toPlane ((Surface.forget false).map j' x) =
        PlaneMap.inversion (ModelDisk.toPlane ((Surface.forget false).map j₀ x))) ∧
      𝔽.app _ (OperadicNerve.edge (OperadicNerve.Fam.memberIncl (withDisk S₀) 1)) =
          PrTensor.PrOp.edge i' ∧
        𝔽.app _ (OperadicNerve.edge (singleHom j')) = PrTensor.PrOp.edge n' ∧
          ∀ x, (singleVal A).map ((Hom.functor n').map
              (cellApp (Fam.actionAutomorphism A M hM Γ hΓ) ((Hom.functor i').obj x))) =
            θ.inv.app _ ≫ θ.inv.app _ := by
  obtain ⟨θ, hD, -, -⟩ := exists_isDiskAlgebraOf_of_isPunctureMonodromyOf h
  obtain ⟨-, hP, _, ⟨hc, γ, hγ, rfl⟩, hM, hΓ, e₁⟩ := h
  obtain ⟨j', hj'⟩ := Surface.exists_hom_inversion j₀ hP.1
  have hl : 𝔽.app _ (OperadicNerve.edge (attachHom c₀ hc)) =
      PrTensor.PrOp.edge (Fam.actionHom A M hM) :=
    (congrArg (𝔽.app (op ⦋1⦌)) (OperadicNerve.δ_one_homotopy γ).symm).trans
      ((SSet.δ_naturality_apply 𝔽 (1 : Fin 3) _).trans
        ((congrArg ((PrTensor.PrOp.{w} k).δ 1) e₁).trans (PrTensor.PrOp.δ_one_triangle _ _ _)))
  obtain ⟨-, htwist, hv, tensor, hu, -⟩ := hD
  have hturn : 𝔽.app _ (OperadicNerve.homotopy Mfld2Op.fullTurn) =
      PrTensor.PrOp.homotopy (twistCell A θ) := by
    refine Eq.trans (congrArg (fun z => 𝔽.app (op ⦋2⦌) z) ?_) hv
    refine (triangle_congr ?_ (Disk2Op.PlanesEmbedding.toHom_refl 1) fun t => ?_).symm
    · exact (congrArg Disk2Op.PlanesEmbedding.toHom (Disk2Op.PlanesEmbedding.ext'
        (f := Disk2Op.rotationIsotopy 1) (g := Disk2Op.PlanesEmbedding.refl 1) rfl
        (funext fun _ => by simp [Disk2Op.rotationIsotopy, Disk2Op.turn,
          PlaneMap.rot_two_pi, Disk2Op.PlanesEmbedding.refl]))).trans
            (Disk2Op.PlanesEmbedding.toHom_refl 1)
    · refine Subtype.ext (funext fun i => ?_)
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
      rfl
  obtain ⟨hpair, hsurface⟩ := vertices_of_app_edge _ hl
  have hplane := (vertices_of_app_edge Disk2Op.unitMap.toHom (f' := unitHom A) hu).2
  obtain ⟨i', hi⟩ := exists_app_edge_of_vertices
    (OperadicNerve.Fam.memberIncl (withDisk S₀) 1) hplane hpair
  obtain ⟨n', hn⟩ := exists_app_edge_of_vertices (singleHom j') hsurface hplane
  refine ⟨j', θ, hM, hΓ, i', n', htwist, hj', hi, hn, fun x => ?_⟩
  obtain ⟨α, hα⟩ := homotopic_invertedTurn hj' hc hγ
    (FactorizationHomology.Bridge.pathPostcomp OperadicNerve.Fam.continuous_comp_hom
      (FactorizationHomology.Bridge.pathPrecomp OperadicNerve.Fam.continuous_comp_hom
        (OperadicNerve.Fam.memberIncl (withDisk S₀) 1) γ rfl rfl) (singleHom j') rfl rfl)
    fun _ => rfl
  obtain ⟨v, hv⟩ := FactorizationHomology.Bridge.exists_cellApp_map_eq_conj γ Mfld2Op.fullTurn α
    hi hn e₁ hturn hα x
  have e := congrArg (singleVal A).map hv
  rw [Functor.map_comp, Functor.map_comp, cellApp_comp, Functor.map_comp] at e
  have hs : (singleVal A).map (cellApp (Groupoid.inv (twistCell A θ)) x) =
      θ.inv.app ((singleVal A).obj x) := rfl
  rw [hs] at e
  have hn₁ := θ.inv.naturality ((singleVal A).map v.hom)
  refine (cancel_epi ((singleVal A).map v.hom)).1 (e.trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hn₁.symm).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hn₁.symm).trans (Category.assoc _ _ _))))

/-- **Law.**  In the inversion, where the object of the disc is a product `a ⊗ b` the monodromy
cancels the double braiding of `a` and `b` with their twists, applied twice. -/
theorem inverted_monodromy_double_braiding {S₀ : Surface.{w + 1} false}
    {j₀ : S₀ ⟶ Surface.plane.{w + 1} false} {c₀ : Surface.plane.{w + 1} false ⟶ S₀}
    (h : IsPunctureMonodromyOf 𝔽 (𝟙 _) j₀ c₀ A M Γ) :
    ∃ (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier)
      (hM : IsCocontinuousMultilinear k
        (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip))
      (hΓ : ∀ {m m' : M.carrier} {a a' : A.carrier} (f : m ⟶ m') (g : a ⟶ a'),
        (f ⊙ᵣₘ g) ≫ (Γ m' a').hom = (Γ m a).hom ≫ (f ⊙ᵣₘ g))
      (i' : Fam.single A ⟶ pair M A) (n' : Fam.single M ⟶ Fam.single A),
      TensorCat.IsTwist θ ∧
        ∀ (x : (Fam.single A).total) (a b : A.carrier)
          (φ : (singleVal A).obj ((Hom.functor n').obj
            ((Hom.functor (Fam.actionHom A M hM)).obj ((Hom.functor i').obj x))) ≅ a ⊗ b),
          let B := (β_ a b).hom ≫ (β_ b a).hom ≫ (θ.hom.app a ⊗ₘ θ.hom.app b)
          φ.inv ≫ (singleVal A).map ((Hom.functor n').map
              (cellApp (Fam.actionAutomorphism A M hM Γ hΓ) ((Hom.functor i').obj x))) ≫
            φ.hom ≫ B ≫ B = 𝟙 _ := by
  obtain ⟨j', θ, hM, hΓ, i', n', htwist, -, -, -, hv⟩ := inverted_monodromy_eq_twist_inv_sq h
  refine ⟨θ, hM, hΓ, i', n', htwist, fun x a b φ => ?_⟩
  dsimp only
  rw [hv x, ← htwist a b]
  have key : ∀ {Y Z : A.carrier} (φ : Y ≅ Z), φ.inv ≫ (θ.inv.app Y ≫ θ.inv.app Y) ≫ φ.hom ≫
      θ.hom.app Z ≫ θ.hom.app Z = 𝟙 Z := fun {Y Z} φ => by
    have hn : θ.inv.app Y ≫ φ.hom = φ.hom ≫ θ.inv.app Z := (θ.inv.naturality φ.hom).symm
    simp only [Category.assoc, Functor.id_obj]
    rw [reassoc_of% hn, reassoc_of% hn]
    simp
  exact key φ

/-- Over a nontrivial ring the zero map is no algebra over surfaces, so it has no monodromy
around a puncture. -/
theorem not_isPunctureMonodromyOf_zeroAlgebra [Nontrivial k]
    (Γ₀ : ∀ (m : (PrTensor.PrCat.zero.{w} k).carrier) (a : (PrTensor.PrCat.zero.{w} k).carrier),
      m ⊙ᵣ a ≅ m ⊙ᵣ a) :
    ¬ IsPunctureMonodromyOf (zeroAlgebra k false) e j c (PrTensor.PrCat.zero.{w} k)
      (PrTensor.PrCat.zero k) Γ₀ :=
  fun h => h.1.elim fun _ hI => not_isSymMonFunctor_zeroAlgebra k false hI.1.2.1

/-- Over the zero ring, whose category of modules is equivalent to the zero category, the algebra
with that value everywhere has, around the puncture of every chart of a small surface, exactly one monodromy, the
identity. -/
theorem exists_isPunctureMonodromyOf_zeroRing [Subsingleton k] [Small.{w} S]
    (e : Surface.plane.{w + 1} false ⟶ S) :
    ∃ (S' : Surface.{w + 1} false) (j : S' ⟶ S) (c : Surface.plane.{w + 1} false ⟶ S'),
      IsPunctureMonodromyOf (zeroAlgebra k false) e j c (PrTensor.PrCat.zero.{w} k)
          (PrTensor.PrCat.zero k) (fun _ _ => Iso.refl _) ∧
        ∀ Γ, IsPunctureMonodromyOf (zeroAlgebra k false) e j c (PrTensor.PrCat.zero.{w} k)
          (PrTensor.PrCat.zero k) Γ → Γ = fun _ _ => Iso.refl _ := by
  obtain ⟨S', j, c, h⟩ := exists_isPlaneBesidePuncture e
  have hc := isProperAtEnd_of_isPlaneBesidePuncture h
  obtain ⟨γ, hγ⟩ := exists_isPunctureTurn h hc
  have : Small.{w} S' := Surface.small_of_hom j
  have hM : IsCocontinuousMultilinear k (uncurry₂ (MonoidalRightAction.curriedAction
      (PrCat.zero.{w} k).carrier (PrCat.zero.{w} k).carrier).flip) :=
    isCocontinuousMultilinear_uncurry₂ _
      (fun _ => PrCat.additive_linear_preservesColimits_zero k _)
      (fun _ => PrCat.additive_linear_preservesColimits_zero k _)
  have hΓ : IsPunctureMonodromyOf (zeroAlgebra k false) e j c (PrTensor.PrCat.zero.{w} k)
      (PrTensor.PrCat.zero k) (fun _ _ => Iso.refl _) := by
    refine ⟨⟨_, isIntervalModuleOf_zeroAlgebra k c hc⟩, h, _, ⟨hc, γ, hγ, rfl⟩, hM,
      fun _ _ => Subsingleton.elim _ _, ?_⟩
    refine zeroAlgebra_app_triangle _ _ _ ?_ ?_ ?_ _ _ _ ?_ ?_
    all_goals first
      | exact fun i => by fin_cases i <;> rfl
      | exact funext fun i => by fin_cases i <;> rfl
  exact ⟨S', j, c, hΓ, fun Γ hΓ' => isPunctureMonodromyOf_unique hΓ' hΓ⟩

/-- In particular the punctured plane has a monodromy over the zero ring. -/
theorem exists_isPunctureMonodromyOf_plane_zeroRing [Subsingleton k] :
    ∃ (S' : Surface.{w + 1} false) (j : S' ⟶ Surface.plane.{w + 1} false)
      (c : Surface.plane.{w + 1} false ⟶ S'),
      IsPunctureMonodromyOf (zeroAlgebra k false) (𝟙 _) j c (PrTensor.PrCat.zero.{w} k)
        (PrTensor.PrCat.zero k) (fun _ _ => Iso.refl _) := by
  obtain ⟨S', j, c, h, -⟩ := exists_isPunctureMonodromyOf_zeroRing (k := k) (𝟙 _)
  exact ⟨S', j, c, h⟩

/-- Where the centre is not removed there is no monodromy around a puncture. -/
theorem not_isPunctureMonodromyOf_id
    (c : Surface.plane.{w + 1} false ⟶ Surface.plane.{w + 1} false) :
    ¬ IsPunctureMonodromyOf 𝔽 (𝟙 (Surface.plane.{w + 1} false)) (𝟙 _) c A M Γ :=
  fun h => not_isPlaneBesidePuncture_id c h.2.1

end Monodromy

end

end PunctureLoopSanity
