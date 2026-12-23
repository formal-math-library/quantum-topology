/-
The ball with an arc carries the arc network.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.TwoPointDisc.ArcNet
import Canon.DefectTQFT.Proofs.FRS.Factorisation.TwoPointDisc.Ball
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Basic

/-!
# The ball with an arc over a two-point disc

A ball with a straight arc whose end has the coordinates of the double of a two-point disc is the
connecting manifold, and carries the network of the arc.

## Main results

* `DefectTQFT.FRS.TwoPointDisc.curveVelocity_arcNet`: the velocities of the arc.
* `DefectTQFT.FRS.TwoPointDisc.exists_isCarried_arcNet`: the ball carries the arc.
-/

open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set DGGPR
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.TwoPointDisc

/-- Equality of framed coloured points. -/
theorem sigma_ext {Y : Type*} {E : Y → Type*} {F : Type*} {P : Type*}
    (G : ∀ y, F → E y) {x y : Y} {v v' n n' : F} {c c' : P} (hx : x = y) (hv : v = v')
    (hn : n = n') (hc : c = c') :
    (⟨x, G x v, G x n, c⟩ : Σ x : Y, E x × E x × P) = ⟨y, G y v', G y n', c'⟩ := by
  subst hx hv hn hc
  rfl

theorem lenSq_arcLeg_lt (r : Fin 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (arcLeg r s).1 ^ 2 + (arcLeg r s).2 ^ 2 < 1 ↔ 0 < s := by
  show (0 : ℝ) ^ 2 + (![1, -1] r * (1 - 3 / 4 * s)) ^ 2 < 1 ↔ 0 < s
  rcases arcLeg_sign r with h | h <;> rw [h] <;> constructor <;> intro _ <;>
    nlinarith [hs.1, hs.2]

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {M N : Mod C A} {U U' : C}
  {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  (T : TwoPointDisc A M N U U' ψ ψ')

omit [RightRigidCategory C] in
/-- The velocities of the arc, away from its free ends. -/
theorem curveVelocity_arcNet (r : Fin 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h0 : 0 < s) :
    curveVelocity (fun t => (T.pt (arcLeg r t), (0 : ℝ))) s =
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) T.pt (arcLeg r s) ((0 : ℝ), -(3 / 4 * ![1, -1] r)), 0) :
        EuclideanSpace ℝ (Fin 2) × ℝ) := by
  rw [curveVelocity_slice hs
    ((T.contMDiffOn_curve (contDiff_arcLeg r) (mapsTo_arcLeg r) _ hs).mdifferentiableWithinAt
      (by simp))]
  refine Prod.ext ?_ rfl
  refine T.eq_of_rate_eq (x := T.pt (arcLeg r s)) ?_
  exact (T.rate_curve (contDiff_arcLeg r) (mapsTo_arcLeg r) hs).trans ((deriv_arcLeg r s).trans
    (T.rate_mfderiv_pt ((lenSq_arcLeg_lt r hs).2 h0) _).symm)

omit [RightRigidCategory C] in
/-- The differential of the chart is linear, in coordinates. -/
theorem smul_mfderiv_pt (p : ℝ × ℝ) (a x y : ℝ) {x' y' : ℝ} (hx : a * x = x') (hy : a * y = y') :
    a • (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) T.pt p (x, y) : EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) T.pt p (x', y') := by
  subst hx hy
  exact ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) T.pt p).map_smul a ((x, y) : ℝ × ℝ)).symm

/-- A ball with a straight arc over a two-point disc carries the arc. -/
theorem exists_isCarried_arcNet {D : Double T.sheet}
    {coord : D.surface.surface.carrier → Fin 1 × (ℝ × ℝ × ℝ)} (hco : IsDiscDoubleCoord T D coord)
    {B : DecoratedCobordism DecoratedSurface.empty D.surface} {f : U ⟶ U'ᘁ}
    (hB : IsArcBalls coord (fun _ b => bif b then U else U') (fun _ => f) B) :
    ∃ (δ : ℝ) (hδ : δ ∈ Ioo (0 : ℝ) 1), IsCarried D (T.arcNet hδ f) B := by
  obtain ⟨hw, Ψ, -, hinj, hrange, hs, hor, hout, hfig1, δ, hδ, hfig2⟩ := hB
  obtain ⟨g, hg, hpos, hh⟩ := T.exists_ratio D
  have he := isConnectingManifold_spread hg hpos hh hco hinj hrange hs hor hout
  refine ⟨δ, hδ, hw, fun z => T.spread g (Ψ z).2, he, ?_, ?_⟩
  · have hin : ∀ r ∈ Ico (1 / 4 : ℝ) 1, ∀ b : Bool, (0 : ℝ) ^ 2 + (side b * r) ^ 2 < 1 :=
      fun r hr b => by
        have h : side b ^ 2 = 1 := by cases b <;> simp [side]
        rw [mul_pow, h, _root_.one_mul]
        nlinarith [hr.1, hr.2]
    have hdiff : ∀ z, ∀ b, ∀ r ∈ Ico (1 / 4 : ℝ) 1, (Ψ z).2 = (0, 0, side b * r) →
        ∀ v, (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun y => T.spread g (Ψ y).2) z v :
            EuclideanSpace ℝ (Fin 2) × ℝ) =
          (fun w : ℝ × ℝ × ℝ => ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) T.pt (0, side b * r) (w.1, w.2.2) :
              EuclideanSpace ℝ (Fin 2)), w.2.1 * g (T.pt (0, side b * r))))
            (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (Ψ y).2) z v) := by
      intro z b r hr hz v
      have hp : (Ψ z).2.1 ^ 2 + (Ψ z).2.2.2 ^ 2 < 1 := by rw [hz]; exact hin r hr b
      refine (mfderiv_comp_apply z (f := fun y => (Ψ y).2) (mdifferentiableAt_spread hg hp)
        (hs.mdifferentiable (by simp) z) v).trans ?_
      refine (mfderiv_spread_mid hg hp (by rw [hz]) _).trans ?_
      rw [hz]
    ext z
    constructor
    · rintro ⟨z0, hz0, rfl⟩
      rw [hfig1] at hz0
      obtain ⟨i, b, r, hr, a, ha, d, hd, c, hz, hcol, hv, hn⟩ := hz0
      have hz2 : (Ψ z0.1).2 = (0, 0, side b * r) := congrArg Prod.snd hz
      set rr : Fin 2 := bif b then 0 else 1 with hrr
      have hsgn : (![1, -1] rr : ℝ) = side b := by cases b <;> simp [hrr, side]
      have hsI : 4 / 3 * (1 - r) ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have hs0 : 0 < 4 / 3 * (1 - r) := by linarith [hr.2]
      have hleg : arcLeg rr (4 / 3 * (1 - r)) = (0, side b * r) := by
        rw [arcLeg, hsgn]
        congr 1
        ring
      refine ⟨rr, 4 / 3 * (1 - r), hsI, ?_, 4 / 3 * a, by positivity,
        d * g (T.pt (0, side b * r)), mul_pos hd (hpos _), -(4 / 3 * side b * c), ?_⟩
      · show (0 : ℝ) ^ 2 < D.height (T.pt (arcLeg rr _))
        rw [hh, discHeight, T.coord_pt (mapsTo_arcLeg rr hsI), hleg]
        simp only
        have := hin r hr b
        nlinarith [mul_pos (pow_pos (hpos (T.pt (0, side b * r))) 2) (show (0 : ℝ) <
          1 - (side b * r) ^ 2 by linarith)]
      · have hvel := T.curveVelocity_arcNet rr hsI hs0
        rw [hleg, hsgn] at hvel
        refine sigma_ext (E := fun x : T.sheet.carrier × ℝ =>
          TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x) (fun _ w => w) ?_ ?_ ?_ ?_
        · show T.spread g (Ψ z0.1).2 = (T.pt (arcLeg rr _), 0)
          rw [hz2, hleg]
          simp [spread]
        · refine (hdiff _ b r hr hz2 _).trans ?_
          rw [hv]
          refine Eq.trans ?_ (congrArg (fun w => (4 / 3 * a) • w) hvel).symm
          refine Prod.ext ?_ ((zero_mul _).trans (smul_zero _).symm)
          exact (T.smul_mfderiv_pt _ _ _ _ (by simp) (by cases b <;> simp [side] <;> ring)).symm
        · refine (hdiff _ b r hr hz2 _).trans ?_
          rw [hn]
          refine Eq.trans ?_ (congrArg (fun w => (d * g (T.pt (0, side b * r))) •
            ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) + (-(4 / 3 * side b * c)) • w) hvel).symm
          refine Prod.ext ?_ (by simp)
          simp only [Prod.fst_add, Prod.smul_fst, smul_zero, zero_add]
          exact (T.smul_mfderiv_pt _ _ _ _ (by simp) (by cases b <;> simp [side] <;> ring)).symm
        · refine hcol.trans ?_
          cases b <;> rfl
    · rintro ⟨rr, s, hsI, hlt, a, ha, bb, hb, c, rfl⟩
      have hs0 : 0 < s := by
        refine (lenSq_arcLeg_lt rr hsI).1 ?_
        have h : (0 : ℝ) ^ 2 < D.height (T.pt (arcLeg rr s)) := hlt
        rw [hh, discHeight, T.coord_pt (mapsTo_arcLeg rr hsI)] at h
        have := pow_pos (hpos (T.pt (arcLeg rr s))) 2
        nlinarith
      change Fin 2 at rr
      set b : Bool := decide (rr = 0) with hbdef
      have hsgn : (![1, -1] rr : ℝ) = side b := by fin_cases rr <;> simp [hbdef, side]
      have hr : 1 - 3 / 4 * s ∈ Ico (1 / 4 : ℝ) 1 := ⟨by linarith [hsI.2], by linarith⟩
      have hleg : arcLeg rr s = (0, side b * (1 - 3 / 4 * s)) := by rw [arcLeg, hsgn]
      have hball : ((0 : Fin 1), ((0 : ℝ), (0 : ℝ), side b * (1 - 3 / 4 * s))) ∈ range Ψ := by
        rw [hrange]
        exact ⟨trivial, by simpa [roundBall] using (hin _ hr b).le⟩
      obtain ⟨z1, hz1⟩ := hball
      have hz2 : (Ψ z1).2 = (0, 0, side b * (1 - 3 / 4 * s)) := congrArg Prod.snd hz1
      obtain ⟨L, hL, -⟩ := hor z1
      set gp := g (T.pt (0, side b * (1 - 3 / 4 * s)))
      refine ⟨⟨z1, L.symm ((0 : ℝ), (0 : ℝ), -(3 / 4 * a * side b)),
        L.symm ((0 : ℝ), bb / gp, -(3 / 4 * c * side b)), ![U, U'] rr⟩, ?_, ?_⟩
      · rw [hfig1]
        refine ⟨0, b, _, hr, 3 / 4 * a, by positivity, bb / gp, div_pos hb (hpos _),
          -(3 / 4 * c * side b), hz1, ?_, ?_, ?_⟩
        · fin_cases rr <;> simp [hbdef]
        · exact (hL _).symm.trans (L.apply_symm_apply _)
        · exact (hL _).symm.trans (L.apply_symm_apply _)
      · have hvel := T.curveVelocity_arcNet rr hsI hs0
        rw [hleg, hsgn] at hvel
        refine sigma_ext (E := fun x : T.sheet.carrier × ℝ =>
          TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x) (fun _ w => w) ?_ ?_ ?_ rfl
        · show T.spread g (Ψ z1).2 = (T.pt (arcLeg rr s), 0)
          rw [hz2, hleg]
          simp [spread]
        · refine (hdiff _ b _ hr hz2 _).trans ?_
          erw [← hL, L.apply_symm_apply]
          refine Eq.trans ?_ (congrArg (fun w => a • w) hvel).symm
          refine Prod.ext ?_ ((zero_mul _).trans (smul_zero _).symm)
          exact (T.smul_mfderiv_pt _ _ _ _ (by simp) (by cases b <;> simp [side] <;> ring)).symm
        · refine (hdiff _ b _ hr hz2 _).trans ?_
          erw [← hL, L.apply_symm_apply]
          refine Eq.trans ?_ (congrArg (fun w => bb •
            ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) + c • w) hvel).symm
          refine Prod.ext ?_ (by simp [gp, div_mul_cancel₀ _ (hpos _).ne'])
          simp only [Prod.fst_add, Prod.smul_fst, smul_zero, zero_add]
          exact (T.smul_mfderiv_pt _ _ _ _ (by simp) (by cases b <;> simp [side] <;> ring)).symm
  · ext w
    constructor
    · rintro ⟨w0, hw0, rfl⟩
      rw [hfig2] at hw0
      obtain ⟨i, hcol, ρ, hρ, h2⟩ := hw0
      refine ⟨(0 : Fin 1), hcol, ρ, fun q => ?_, h2⟩
      have h := congrArg Prod.snd (hρ q)
      show T.spread g (Ψ (w0.1 q)).2 = (T.pt (arcSquare δ (ρ q)), 0)
      rw [show (Ψ (w0.1 q)).2 = _ from h]
      simp [spread, arcSquare]
    · rintro ⟨i, hcol, ρ, hρ, h2⟩
      have hball : ∀ q : unitSquare, ((0 : Fin 1),
          ((arcSquare δ (ρ q)).1, (0 : ℝ), (arcSquare δ (ρ q)).2)) ∈ range Ψ := fun q => by
        rw [hrange]
        exact ⟨trivial, by simpa [roundBall] using (arcSquare_interior hδ (ρ q).2).le⟩
      choose z hz using hball
      refine ⟨(z, w.2), ?_, ?_⟩
      · rw [hfig2]
        exact ⟨0, hcol, ρ, hz, h2⟩
      · refine Prod.ext (funext fun q => ?_) rfl
        show T.spread g (Ψ (z q)).2 = w.1 q
        rw [hρ q, hz q]
        simp [spread, arcNet]

end DefectTQFT.FRS.TwoPointDisc

end
