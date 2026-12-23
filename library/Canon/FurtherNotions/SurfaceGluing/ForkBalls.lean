/-
Balls with two bands that start at one base of a coupon.
-/
import Canon.FurtherNotions.SurfaceGluing.BallReading

/-!
# Families of balls with two bands from one base of a coupon

For every finite family of colours and coupons there is a disjoint union of round balls, each with
two bands that run out from one base of a bent coupon.

## Main definitions

* `FurtherNotions.SurfaceGluing.forkBall M e`: one ball.

## Main results

* `FurtherNotions.SurfaceGluing.exists_isBallReading`: the balls exist, for all morphisms.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set
open DefectTQFT.FRS DefectTQFT DefectTQFT.ArcBall DefectTQFT.RoundSphere
open DefectTQFT.RoundSheets (spacePoint)
open FurtherTheory.FRSGluing
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherNotions.SurfaceGluing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The ball with two bands. -/
def forkBall (M : CGP.UnitBall.Model) {U U' : C} (e : 𝟙_ C ⟶ U ⊗ U') :
    DecoratedCobordism DecoratedSurface.empty (outwardSphere ![U', U]) :=
  ⟨M.W, forkInBall M ![U', U] e, 0⟩

/-- The ball with two bands is read by its points of space. -/
theorem isBallReading_forkBall (M : CGP.UnitBall.Model) {U U' : C} (e : 𝟙_ C ⟶ U ⊗ U') :
    IsBallReading (ι := Unit) (H := outwardSphere ![U', U]) (fun _ => backTurn) (fun _ => U)
      (fun _ => U') (fun _ => Arrow.mk e) sector (forkBall M e)
      (fun x => ((), ballPoint M x)) where
  isOpen _ := by simp
  injective x y h := ballPoint_injective M (congrArg Prod.snd h)
  range_eq := by
    have hb := range_arcPoint M
    ext ⟨i, p⟩
    refine Iff.trans ⟨?_, ?_⟩ (Set.ext_iff.1 hb (0, p))
    · rintro ⟨x, hx⟩
      exact ⟨x, Prod.ext rfl (congrArg Prod.snd hx :)⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, Prod.ext rfl (congrArg Prod.snd hx :)⟩
  contMDiff := contMDiff_ballPoint M
  preserves := preserves_ballPoint M
  outEnd _ u := Prod.ext rfl ((congrArg ArcBall.rotation (M.ι_outEnd _)).trans
    (rotation_spacePoint_backTurn u))
  figure_fst := by
    refine (ribbons_forkInBall M (fun b => if b then U' else U) e).trans (Set.ext fun z => ?_)
    constructor
    · rintro ⟨b, r, hr, a, ha, d, hd, x, hp, h⟩
      exact ⟨(), b, r, hr, a, ha, d, hd, x, Prod.ext rfl hp, h⟩
    · rintro ⟨_, b, r, hr, a, ha, d, hd, x, hp, h⟩
      exact ⟨b, r, hr, a, ha, d, hd, x, congrArg Prod.snd hp, h⟩
  figure_snd := by
    refine (coupon_forkInBall M ![U', U] e).trans (Set.ext fun z => ?_)
    constructor
    · rintro ⟨hz, ρ, hρ, h⟩
      exact ⟨(), hz, ρ, fun q => Prod.ext rfl (hρ q), h⟩
    · rintro ⟨_, hz, ρ, hρ, h⟩
      exact ⟨hz, ρ, fun q => congrArg Prod.snd (hρ q), h⟩

/-- However the ball is read in space, its two bands start on the top base of the coupon, the one of
`U` on the left. -/
theorem exists_legs_forkBall (M : CGP.UnitBall.Model) {U U' : C} (e : 𝟙_ C ⟶ U ⊗ U')
    {ψ : M.W.carrier → ℝ × ℝ × ℝ} {colour : Bool → C} {shape : unitSquare → ℝ × ℝ × ℝ}
    (h1 : ∀ z ∈ (forkBall M e).graph.figure.1, ∃ b : Bool, ∃ r ∈ Ico (1 / 4 : ℝ) 1,
      ψ z.1 = (0, 0, side b * r) ∧ z.2.2.2 = colour b)
    (h2 : ∀ w ∈ (forkBall M e).graph.figure.2, IsSameCoupon shape (ψ ∘ w.1)) :
    ∃ p p' : unitSquare, (p : ℝ × ℝ).2 = 1 ∧ (p' : ℝ × ℝ).2 = 1 ∧ (p : ℝ × ℝ).1 ≤ (p' : ℝ × ℝ).1 ∧
      (∃ b : Bool, ∃ r ≥ (1 / 4 : ℝ), shape p = (0, 0, side b * r) ∧ colour b = U) ∧
      ∃ b : Bool, ∃ r ≥ (1 / 4 : ℝ), shape p' = (0, 0, side b * r) ∧ colour b = U' := by
  have R := isBallReading_forkBall M e
  have hw : ∀ q : unitSquare, ballPoint M (forkChart M (plate q)) = sector q := fun q =>
    congrArg ArcBall.rotation (ι_forkChart M (plate_mem_openCube q.2))
  have hmem : ((fun q : unitSquare => forkChart M (plate q), Arrow.mk e) :
      (unitSquare → M.W.carrier) × Arrow C) ∈ (forkBall M e).graph.figure.2 :=
    R.figure_snd.superset ⟨(), rfl, Homeomorph.refl _, fun q => Prod.ext rfl (hw q),
      fun _ => ⟨Iff.rfl, Iff.rfl⟩, fun _ _ _ _ h => h⟩
  obtain ⟨ρ, hρ, hedge, hmono⟩ := h2 _ hmem
  have key : ∀ (b : Bool) (q : unitSquare), (q : ℝ × ℝ) = (1 / 2 + side b / 3, 1) →
      ∃ b' : Bool, ∃ r ≥ (1 / 4 : ℝ), shape (ρ q) = (0, 0, side b' * r) ∧
        colour b' = if b then U' else U := fun b q hq => by
    let x : (forkBall M e).toBordismB.carrier := forkChart M (plate q)
    obtain ⟨L, hL, -⟩ := R.preserves x
    obtain ⟨b', r, hr, hp, hc⟩ := h1 ⟨x,
      L.symm ((0 : ℝ), (0 : ℝ), (1 : ℝ) * side b), L.symm ((0 : ℝ), (1 : ℝ), (0 : ℝ)),
        if b then U' else U⟩ (R.figure_fst.superset ⟨(), b, 1 / 4, ⟨le_rfl, by norm_num⟩, 1,
          one_pos, 1, one_pos, 0, Prod.ext rfl ((hw q).trans ((sector_eq_iff le_rfl).2 ⟨rfl, hq⟩)),
          rfl, (hL _).symm.trans (L.apply_symm_apply _), (hL _).symm.trans (L.apply_symm_apply _)⟩)
    exact ⟨b', r, hr.1, (hρ q).symm.trans hp, hc.symm⟩
  let q : unitSquare := ⟨(1 / 2 + side false / 3, 1), by norm_num [side, unitSquare]⟩
  let q' : unitSquare := ⟨(1 / 2 + side true / 3, 1), by norm_num [side, unitSquare]⟩
  exact ⟨ρ q, ρ q', (hedge q).2.2 rfl, (hedge q').2.2 rfl,
    hmono q q' rfl (Or.inr rfl) (by norm_num [q, q', side]), key false q rfl, key true q' rfl⟩

/-- **The balls exist**, for every finite family of colours and of morphisms on the coupons. -/
theorem exists_isBallReading {ι : Type} [Finite ι] (U U' : ι → C)
    (f : ∀ i, 𝟙_ C ⟶ U i ⊗ U' i) :
    ∃ (H : DecoratedSurface C) (sphere : ι → S2 → H.surface.carrier)
      (B : DecoratedCobordism DecoratedSurface.empty H), IsSpheres sphere U U' ∧ B.weight = 0 ∧
        ∃ Ψ, IsBallReading sphere U U' (fun i => Arrow.mk (f i)) sector B Ψ := by
  obtain ⟨M⟩ := CGP.UnitBall.nonempty_model
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨H, sphere, B, h, h0, Ψ, hΨ⟩ := ih (fun i => U (e i)) (fun i => U' (e i))
      fun i => f (e i)
    exact ⟨H, _, B, h.congr e, h0, _, IsBallReading.congr (label := fun i => Arrow.mk (f i)) e hΨ⟩
  | h_empty =>
    refine ⟨DecoratedSurface.empty, fun i => i.elim,
      DecoratedCobordism.ofIsEmpty DecoratedSurface.empty DecoratedSurface.empty 0, ?_, rfl,
      fun x => isEmptyElim x, ?_⟩
    · exact ⟨fun i => i.elim, fun i => i.elim, fun y => isEmptyElim y, fun i => i.elim,
        fun m hm => isEmptyElim m.pt⟩
    · exact
        { isOpen := fun i => i.elim
          injective := fun x => isEmptyElim x
          range_eq := Set.ext fun p => p.1.elim
          contMDiff := fun x => isEmptyElim x
          preserves := fun x => isEmptyElim x
          outEnd := fun i => i.elim
          figure_fst := Set.ext fun z => isEmptyElim z.1
          figure_snd := Set.ext fun w => isEmptyElim (w.1 ⟨(0, 0), by simp [unitSquare]⟩) }
  | @h_option α _ ih =>
    let e : α ⊕ Unit ≃ Option α := (Equiv.optionEquivSumPUnit α).symm
    obtain ⟨H, sphere, B, h, h0, Ψ, hΨ⟩ := ih (fun i => U (some i)) (fun i => U' (some i))
      fun i => f (some i)
    have h1 := IsSpheres.sum (U := fun i => U (e i)) (V := fun i => U' (e i)) h
      (isSpheres_outwardSphere (U none) (U' none))
    have h2 := IsBallReading.sum (U := fun i => U (e i)) (V := fun i => U' (e i))
      (label := fun i => Arrow.mk (f (e i))) hΨ (isBallReading_forkBall M (f none))
    exact ⟨_, _, unionFilling B (forkBall M (f none)), h1.congr e,
      (congrArg (· + (0 : ℤ)) h0).trans (add_zero 0), _,
      IsBallReading.congr (label := fun i => Arrow.mk (f i)) e h2⟩

end FurtherNotions.SurfaceGluing

end
