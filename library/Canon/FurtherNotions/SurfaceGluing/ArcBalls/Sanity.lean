import Canon.Lemmas.FurtherNotions.SurfaceGluing.BallUnique
import Canon.Lemmas.FurtherNotions.SurfaceGluing.SphereFillings
import Canon.FurtherNotions.SurfaceGluing.ArcBalls
import Canon.FurtherNotions.SurfaceGluing.Copairing.Sanity

/-!
# Tests for the balls with one arc directed outwards

* Real examples: the unit ball with two bands that start at a coupon; balls for any finite number of
  spheres, with any colours.
* Uniqueness: two such fillings of a surface are diffeomorphic.
* Values: the marked points of the spheres are at the poles, the cores run out of the balls there,
  and the colours are those of the bands; each ball has its coupon, and no other.
* What fails: a weight other than `0`, no coupon, another morphism on the coupon than the one that is
  dual to the pairing.
-/

noncomputable section

universe w v u

namespace FurtherNotions.SurfaceGluing.ArcBallsTest

open CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set BordismB
open DefectTQFT DefectTQFT.FRS DefectTQFT.RoundSphere FurtherTheory.FRSGluing
open scoped Real

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {H : DecoratedSurface C} {ι : Type} {sphere : ι → S2 → H.surface.carrier} {U U' : ι → C}
  {e : ∀ i, U i ≅ (U' i)ᘁ} {B : DecoratedCobordism DecoratedSurface.empty H}

/-- The coupon is a sector about the centre of the ball. -/
theorem bentCoupon_eq_sector : bentCoupon = sector := by
  funext q
  rw [sector_eq]
  rfl

/-- Outside the inner quarter, the axis of the ball meets the coupon in two points of the top base
only. -/
theorem bentCoupon_eq_iff {q : unitSquare} {b : Bool} {r : ℝ} (hr : 1 / 4 ≤ r) :
    bentCoupon q = (0, 0, side b * r) ↔
      r = 1 / 4 ∧ (q : ℝ × ℝ) = (1 / 2 + side b / 3, 1) := by
  rw [bentCoupon_eq_sector, sector_eq_iff hr]

/-- The coupon lies in the ball. -/
theorem bentCoupon_mem_roundBall (q : unitSquare) : bentCoupon q ∈ roundBall :=
  bentCoupon_eq_sector ▸ sector_mem_roundBall q

/-- The coordinates of the balls. -/
theorem isOutwardArcBalls_iff_isBallReading :
    SurfaceGluing.IsOutwardArcBalls k θ sphere e B ↔ B.weight = 0 ∧
      ∃ Ψ, IsBallReading sphere U U' (fun i => Arrow.mk (copairing k θ (e i))) sector B Ψ := by
  rw [← bentCoupon_eq_sector]
  exact ⟨fun ⟨h0, Ψ, h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h0, Ψ, h1, h2, h3, h4, h5, h6, h7, h8⟩,
    fun ⟨h0, Ψ, h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h0, Ψ, h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- Real example: the unit ball with a band of the colour `U'` up to the north pole and one of the
colour `U` down to the south pole, which start at a coupon coloured by the morphism dual to `e`. -/
theorem isOutwardArcBalls_unitBall (M : CGP.UnitBall.Model) {U U' : C} (e : U ≅ U'ᘁ) :
    SurfaceGluing.IsOutwardArcBalls k θ (H := outwardSphere ![U', U]) (fun _ : Unit => backTurn)
      (U := fun _ => U) (U' := fun _ => U') (fun _ => e) (forkBall M (copairing k θ e)) :=
  isOutwardArcBalls_iff_isBallReading.2 ⟨rfl, _, isBallReading_forkBall M _⟩

/-- Real examples: such balls exist for every finite family of colours. -/
theorem exists_isOutwardArcBalls [Finite ι] (e : ∀ i, U i ≅ (U' i)ᘁ) :
    ∃ (H : DecoratedSurface C) (sphere : ι → S2 → H.surface.carrier)
      (B : DecoratedCobordism DecoratedSurface.empty H), IsSpheres sphere U U' ∧
        SurfaceGluing.IsOutwardArcBalls k θ sphere e B := by
  obtain ⟨H, sphere, B, h, hB⟩ := exists_isBallReading U U' fun i => copairing k θ (e i)
  exact ⟨H, sphere, B, h, isOutwardArcBalls_iff_isBallReading.2 hB⟩

/-- Real examples: such balls fill every surface that consists of the spheres. -/
theorem exists_isOutwardArcBalls_of_isSpheres [Finite ι] (h : IsSpheres sphere U U')
    (e : ∀ i, U i ≅ (U' i)ᘁ) : ∃ B, SurfaceGluing.IsOutwardArcBalls k θ sphere e B := by
  obtain ⟨B, hB⟩ := exists_isBallReading_of_isSpheres h fun i => copairing k θ (e i)
  exact ⟨B, isOutwardArcBalls_iff_isBallReading.2 hB⟩

/-- Uniqueness: two such fillings of the spheres are diffeomorphic. -/
theorem isDiffeomorphic_of_isOutwardArcBalls [Finite ι] (hs : ∀ y, ∃ i u, sphere i u = y)
    {B' : DecoratedCobordism DecoratedSurface.empty H}
    (h : SurfaceGluing.IsOutwardArcBalls k θ sphere e B)
    (h' : SurfaceGluing.IsOutwardArcBalls k θ sphere e B') : B'.IsDiffeomorphic B := by
  obtain ⟨h0, _, R⟩ := isOutwardArcBalls_iff_isBallReading.1 h
  obtain ⟨h0', _, R'⟩ := isOutwardArcBalls_iff_isBallReading.1 h'
  exact R.isDiffeomorphic R' hs (h0.trans h0'.symm)

/-- Values: there is a marked point at each pole of the spheres. -/
theorem exists_mark_isOutwardArcBalls (h : SurfaceGluing.IsOutwardArcBalls k θ sphere e B)
    (i : ι) (b : Bool) : ∃ m ∈ H.marks, m.pt = sphere i (ofSpace (pole b)) :=
  have ⟨_, _, R⟩ := isOutwardArcBalls_iff_isBallReading.1 h
  R.exists_mark i b

/-- Values: the marked points.  If the surface consists of the spheres `sphere i`, they have no
others than those at the poles, with the colours `U' i` in the north and `U i` in the south, all
positive and framed by the direction of `y`. -/
theorem isSpheres_of_isOutwardArcBalls (h : SurfaceGluing.IsOutwardArcBalls k θ sphere e B)
    (ho : ∀ i u, IsOrientedAt (M := ClosedOrientedManifold.sphere 2) (N := H.surface) (sphere i) u)
    (hs : ∀ y, ∃ i u, sphere i u = y) : IsSpheres sphere U U' :=
  have ⟨_, _, R⟩ := isOutwardArcBalls_iff_isBallReading.1 h
  R.isSpheres ho hs

/-- Values: the ball of each sphere has its coupon, coloured by the dual morphism.  The band of `U`
starts on the left of its top base and that of `U'` on the right, and it meets no band elsewhere. -/
theorem exists_coupon_isOutwardArcBalls
    (h : SurfaceGluing.IsOutwardArcBalls k θ sphere e B) (i : ι) (u : S2) :
    ∃ w ∈ B.graph.figure.2, w.2 = Arrow.mk (copairing k θ (e i)) ∧
      (∀ q, w.1 q ∈ connectedComponent (B.toBordismB.outEnd (sphere i u))) ∧
      ∀ (q : unitSquare) (X : C), (∃ z ∈ B.graph.figure.1, z.1 = w.1 q ∧ z.2.2.2 = X) ↔
        (q : ℝ × ℝ) = (1 / 6, 1) ∧ X = U i ∨ (q : ℝ × ℝ) = (5 / 6, 1) ∧ X = U' i :=
  have ⟨_, _, R⟩ := isOutwardArcBalls_iff_isBallReading.1 h
  R.exists_coupon i u

/-- Values: the morphisms on the coupons are determined. -/
theorem copairing_eq_of_isOutwardArcBalls {e' : ∀ i, U i ≅ (U' i)ᘁ}
    (h : SurfaceGluing.IsOutwardArcBalls k θ sphere e B)
    (h' : SurfaceGluing.IsOutwardArcBalls k θ sphere e' B) (i : ι) :
    copairing k θ (e i) = copairing k θ (e' i) := by
  let u : S2 := ofSpace (pole true)
  obtain ⟨w, hw, hwi, hq, -⟩ := exists_coupon_isOutwardArcBalls h i u
  obtain ⟨-, Ψ, hop, -, -, -, -, hout, -, hc⟩ := h'
  obtain ⟨j, hj, ρ, hρ, -⟩ := hc.subset hw
  let q : unitSquare := ⟨(0, 0), by simp [unitSquare]⟩
  obtain rfl : i = j := by
    have h1 : (Ψ (w.1 q)).1 = i := IsClopen.connectedComponent_subset
      ⟨isClosed_ball hop i, hop i⟩ (congrArg Prod.fst (hout i u)) (hq q)
    exact h1.symm.trans (congrArg Prod.fst (hρ q))
  exact (Arrow.mk_inj _ _).1 (hwi.symm.trans hj)

/-- What fails: a weight other than `0`. -/
theorem not_isOutwardArcBalls_weight (hw : B.weight ≠ 0) :
    ¬ SurfaceGluing.IsOutwardArcBalls k θ sphere e B := fun h => hw h.1

/-- What fails: fillings without coupons. -/
theorem not_isOutwardArcBalls_bare [Nonempty ι] (h0 : B.graph.figure.2 = ∅) :
    ¬ SurfaceGluing.IsOutwardArcBalls k θ sphere e B := fun h => by
  obtain ⟨w, hw, -⟩ := exists_coupon_isOutwardArcBalls h (Classical.arbitrary ι)
    (ofSpace (pole true))
  simp [h0] at hw

/-- What fails: the unit ball with any other morphism on its coupon. -/
theorem isOutwardArcBalls_forkBall_iff (M : CGP.UnitBall.Model) {U U' : C} {e : U ≅ U'ᘁ}
    {f : 𝟙_ C ⟶ U ⊗ U'} :
    SurfaceGluing.IsOutwardArcBalls k θ (H := outwardSphere ![U', U]) (fun _ : Unit => backTurn)
      (U := fun _ => U) (U' := fun _ => U') (fun _ => e) (forkBall M f) ↔ f = copairing k θ e := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨w, hw, hwi, -⟩ := exists_coupon_isOutwardArcBalls h () (ofSpace (pole true))
    obtain ⟨_, hf, -⟩ := (isBallReading_forkBall M f).figure_snd.subset hw
    exact (Arrow.mk_inj _ _).1 (hf.symm.trans hwi)
  · rintro rfl
    exact isOutwardArcBalls_unitBall M e

/-- The source's notion: for simple colours in a premodular category, a unit ball with a morphism `f`
on its coupon is an example exactly if `f` is dual to the pairing. -/
theorem isOutwardArcBalls_forkBall_iff_comp_pairing [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsAlgClosed k] (hθ : TensorCat.IsPremodular k θ) (M : CGP.UnitBall.Model) {U U' : C}
    [Simple U'] {e : U ≅ U'ᘁ} {f : 𝟙_ C ⟶ U ⊗ U'} :
    SurfaceGluing.IsOutwardArcBalls k θ (H := outwardSphere ![U', U]) (fun _ : Unit => backTurn)
      (U := fun _ => U) (U' := fun _ => U') (fun _ => e) (forkBall M f) ↔
        f ≫ e.hom ▷ U' ≫ ε_ U' (U'ᘁ : C) = 𝟙 (𝟙_ C) :=
  (isOutwardArcBalls_forkBall_iff M).trans (CopairingTest.comp_pairing_eq_one_iff hθ e f).symm

end FurtherNotions.SurfaceGluing.ArcBallsTest

end
