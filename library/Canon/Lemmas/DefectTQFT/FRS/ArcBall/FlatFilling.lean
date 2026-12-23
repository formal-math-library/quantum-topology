/-
The double of the flat two-point disc as the boundary of the ball with an arc.
-/
import Canon.Lemmas.CGP.UnitBall.Model
import Canon.Lemmas.DefectTQFT.FRS.ArcBall.Example
import Canon.Lemmas.DefectTQFT.FRS.FlatDouble

/-!
# A double of the flat disc that bounds the ball with an arc

The sphere at the boundary of the ball with an arc has its marks on the first axis.  Turned by a
quarter turn it lies over the flat disc with its marks over the ends of the vertical diameter, and
is then a double of the disc with two insertions which this ball fills.

## Main definitions

* `DefectTQFT.FlatDisc.turnedDouble`: the double.

## Main results

* `DefectTQFT.FlatDisc.exists_isArcBalls_turnedDouble`: it is filled by a ball with an arc.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory MonObj BordismB DGGPR Set AlgebraicTopology
open DefectTQFT.FRS DefectTQFT.RoundSphere DefectTQFT.RoundSheets DefectTQFT.ArcBall

noncomputable section

universe w v u

namespace DefectTQFT.FlatDisc

/-- The quarter turn of the sphere which takes the first axis to the vertical one. -/
def turn (s : S2) : S2 :=
  ofSpace (ArcBall.rotation (spacePoint s))

theorem sqLength_rotation (p : ℝ × ℝ × ℝ) : sqLength (ArcBall.rotation p) = sqLength p := by
  simp only [sqLength, ArcBall.rotation_apply]
  ring

theorem spacePoint_turn (s : S2) : spacePoint (turn s) = ArcBall.rotation (spacePoint s) :=
  spacePoint_ofSpace ((sqLength_rotation _).trans (sqLength_spacePoint s))

theorem contMDiff_turn : ContMDiff (𝓡 2) (𝓡 2) ∞ turn := fun s =>
  (contMDiffAt_ofSpace (by rw [sqLength_rotation, sqLength_spacePoint]; exact one_pos)).comp s
    (ArcBall.rotation.contMDiff.comp contMDiff_spacePoint s)

theorem turn_injective : Function.Injective turn := fun s t h => by
  have h' := congrArg spacePoint h
  rw [spacePoint_turn, spacePoint_turn] at h'
  rw [← ofSpace_spacePoint s, ← ofSpace_spacePoint t, ArcBall.rotation_injective h']

theorem turn_surjective : Function.Surjective turn := fun s => by
  have hq := sqLength_spacePoint s
  refine ⟨ofSpace ((spacePoint s).2.2, (spacePoint s).2.1, -(spacePoint s).1), ?_⟩
  rw [turn, spacePoint_ofSpace (by simp only [sqLength] at hq ⊢; linarith), ArcBall.rotation_apply]
  simp [ofSpace_spacePoint]

theorem spaceRate_turn (s : S2) (v : TangentSpace (𝓡 2) s) :
    spaceRate (turn s) (mfderiv (𝓡 2) (𝓡 2) turn s v) = ArcBall.rotation (spaceRate s v) := by
  have h1 := mfderiv_comp_apply s (contMDiff_spacePoint.mdifferentiable (by simp) _)
    (contMDiff_turn.mdifferentiable (by simp) s) v
  have h2 := mfderiv_comp_apply s ArcBall.rotation.differentiableAt.mdifferentiableAt
    (contMDiff_spacePoint.mdifferentiable (by simp) s) v
  rw [mfderiv_eq_fderiv, ArcBall.rotation.fderiv] at h2
  rw [show spacePoint ∘ turn = ArcBall.rotation ∘ spacePoint from funext spacePoint_turn] at h1
  exact h1.symm.trans h2

theorem injective_mfderiv_turn (s : S2) :
    Function.Injective (mfderiv (𝓡 2) (𝓡 2) turn s) := fun v w h => by
  refine CGP.spaceVector_injective s ?_
  rw [← toE3_spaceRate, ← toE3_spaceRate]
  congr 1
  refine ArcBall.rotation_injective ?_
  rw [← spaceRate_turn, ← spaceRate_turn, h]

/-- The turned sphere over the disc. -/
def turnedIncl : C(S2, Carrier × ℝ) :=
  flatIncl.comp ⟨turn, contMDiff_turn.continuous⟩

theorem flatDeriv_turned (s : S2) (v : TangentSpace (𝓡 2) s) :
    flatDeriv (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (turnedIncl y).1) s v) =
      planeLin (ArcBall.rotation (spaceRate s v)) := by
  refine (congrArg flatDeriv (mfderiv_comp_apply s (contMDiff_flatProj.mdifferentiable (by simp) _)
    (contMDiff_turn.mdifferentiable (by simp) s) v)).trans ?_
  exact (flatDeriv_flatProj _ _).trans (congrArg planeLin (spaceRate_turn s v))

theorem rateAlong_turned (s : S2) (v : TangentSpace (𝓡 2) s) :
    rateAlong (fun y => (turnedIncl y).2) s v = sideLin (ArcBall.rotation (spaceRate s v)) := by
  rw [← spaceRate_turn, ← rateAlong_flatSide]
  exact mfderiv_comp_apply s (contMDiff_flatSide.mdifferentiable (by simp) _)
    (contMDiff_turn.mdifferentiable (by simp) s) v

theorem orientation_turned (s : S2) :
    (0 < (turnedIncl s).2 → (ClosedOrientedManifold.sphere 2).orientation.PreservesAt
      planarDisc.orientation (fun y => (turnedIncl y).1) s) ∧
    ((turnedIncl s).2 < 0 → (ClosedOrientedManifold.sphere 2).orientation.PreservesAt
      (-planarDisc.orientation) (fun y => (turnedIncl y).1) s) := by
  obtain ⟨⟨x, y, z⟩, hq, rfl⟩ : ∃ q, sqLength q = 1 ∧ ofSpace q = s :=
    ⟨_, sqLength_spacePoint s, ofSpace_spacePoint s⟩
  have hside : (turnedIncl (ofSpace (x, y, z))).2 = y := by
    show sideLin (spacePoint (turn _)) = y
    rw [spacePoint_turn, spacePoint_ofSpace hq]
    rfl
  have hsum : x ^ 2 + y ^ 2 + z ^ 2 = 1 := hq
  rw [hside]
  have hpair : y ≠ 0 → IsPositivePair planarDisc.orientation
      ((turnedIncl (ofSpace (x, y, z))).1)
      (mfderiv (𝓡 2) (𝓡∂ 2) (fun p => (turnedIncl p).1) (ofSpace (x, y, z))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace (x, y, z) (0, z / y, -1)))
      (mfderiv (𝓡 2) (𝓡∂ 2) (fun p => (turnedIncl p).1) (ofSpace (x, y, z))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace (x, y, z) (-1, x / y, 0))) := fun hy => by
    rw [isPositivePair_iff, flatDeriv_turned, flatDeriv_turned,
      spaceRate_ofSpace hq (by simp [mul_div_cancel₀ _ hy]),
      spaceRate_ofSpace hq (by simp [mul_div_cancel₀ _ hy])]
    simp [planeLin, ArcBall.rotation_apply]
  constructor <;> intro hy
  · have hdet : RibbonGraphB.det3 (x, y, z) (0, z / y, -1) (-1, x / y, 0) = 1 / y := by
      rw [show RibbonGraphB.det3 (x, y, z) (0, z / y, -1) (-1, x / y, 0) =
        (x ^ 2 + y ^ 2 + z ^ 2) / y by simp only [RibbonGraphB.det3]; field_simp; ring, hsum]
    obtain ⟨hn, b, hb, ho⟩ := positive_basis_ofSpace (hq.symm ▸ one_pos : 0 < sqLength (x, y, z))
      (hdet ▸ one_div_pos.2 hy)
    exact (preservesAt_of_pair (f := fun p => (turnedIncl p).1) b ho hb).1 (hpair hy.ne')
  · have hdet : RibbonGraphB.det3 (x, y, z) (-1, x / y, 0) (0, z / y, -1) = -(1 / y) := by
      rw [show RibbonGraphB.det3 (x, y, z) (-1, x / y, 0) (0, z / y, -1) =
        -((x ^ 2 + y ^ 2 + z ^ 2) / y) by simp only [RibbonGraphB.det3]; field_simp; ring, hsum]
    obtain ⟨hn, b, hb, ho⟩ := positive_basis_ofSpace (hq.symm ▸ one_pos : 0 < sqLength (x, y, z))
      (hdet ▸ neg_pos.2 (one_div_neg.2 hy))
    exact (preservesAt_of_pair (f := fun p => (turnedIncl p).1) b ho hb).2 (hpair hy.ne)

theorem injective_mfderiv_turnedIncl (s : S2) :
    Function.Injective (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) turnedIncl s) := by
  rw [show (turnedIncl : S2 → Carrier × ℝ) = flatIncl ∘ turn from rfl,
    mfderiv_comp s (contMDiff_flatIncl.mdifferentiable (by simp) _)
      (contMDiff_turn.mdifferentiable (by simp) s)]
  exact (injective_mfderiv_flatIncl _).comp (injective_mfderiv_turn s)

theorem mark_turned {C : Type u} (c : Fin 2 → C) (r : Fin 2) :
    turnedIncl (endMark c r).pt = (rimPath (endAngle (decide (r = 0))), 0) ∧
      mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (turnedIncl y).1) (endMark c r).pt (endMark c r).vec = 0 ∧
        0 < rateAlong (fun y => (turnedIncl y).2) (endMark c r).pt (endMark c r).vec := by
  have hp : spacePoint (turn (endPoint r)) = (0, 0, heightSign (decide (r = 0))) := by
    rw [spacePoint_turn, show spacePoint (endPoint r) = (ribbonSign r, 0, 0) from
      toE3_injective ((toE3_spacePoint _).trans ((coe_endPoint r).trans (by
        ext i; fin_cases i <;> simp [toE3_apply]))), ArcBall.rotation_apply]
    fin_cases r <;> simp [heightSign, ribbonSign]
  have hr : spaceRate (endMark c r).pt (endMark c r).vec = (0, 1, 0) := by
    refine toE3_injective (((toE3_spaceRate _ _).trans
      (CGP.spaceVector_sphereTangent (endPoint r) (EuclideanSpace.single 1 1)
        (CGP.inner_single_one (endPoint_one r)))).trans ?_)
    ext i
    fin_cases i <;> simp [toE3_apply]
  refine ⟨Prod.ext ?_ ?_, eq_zero_of_flatDeriv ?_, ?_⟩
  · show flatPt (planeLin (spacePoint (turn (endPoint r)))) = _
    rw [hp]
    exact flatPt_pole _
  · show sideLin (spacePoint (turn (endPoint r))) = 0
    rw [hp]
    rfl
  · rw [flatDeriv_turned, hr]
    simp [planeLin, ArcBall.rotation_apply]
  · rw [rateAlong_turned, hr]
    simp [sideLin, ArcBall.rotation_apply]

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] (ms : Bool → Mod C A) {c : Bool → C}
  (ψ : ∀ b, (ms b).X ⊗ c b ⟶ (ms (!b)).X)
  (hψ : ∀ b, ψ b ∈ boundaryFields k (ms b) (ms (!b)) (c b))

/-- The boundary sphere of the ball with an arc, turned over the disc, is a double of it. -/
def turnedDouble : Double (discPair ms ψ hψ) where
  height := flatHeight
  isBoundaryDefining := isBoundaryDefining_flatHeight
  surface := arcSphere ![c true, c false]
  incl := turnedIncl
  contMDiff_incl := contMDiff_flatIncl.comp contMDiff_turn
  injective_incl := injective_flatIncl.comp turn_injective
  injective_mfderiv_incl := injective_mfderiv_turnedIncl
  range_incl := (turn_surjective.range_comp flatIncl).trans range_flatIncl
  upper_orientation s h := (orientation_turned s).1 h
  lower_orientation s h := (orientation_turned s).2 h
  lagrangian_eq := by
    have h : Subsingleton (singularCohomologyB ℝ S2 ℝ 1) :=
      subsingleton_singularCohomology_one_sphere ℝ ℝ (le_refl 2)
    exact SetLike.ext fun a => iff_of_true ((h.elim a 0) ▸ zero_mem _) ((h.elim a 0) ▸ zero_mem _)
  marks_bulk b := b.elim
  marks_bulk_opposite b := b.elim
  marks_bdry b := by
    obtain ⟨r, hr⟩ : ∃ r : Fin 2, decide (r = 0) = b := by cases b <;> decide
    obtain ⟨h1, h2, h3⟩ := mark_turned ![c true, c false] r
    refine ⟨endMark ![c true, c false] r, mem_range_self r, h1.trans (by rw [hr]; rfl), rfl, ?_, h2,
      fun _ => h3, fun h => absurd (isBoundaryPositive_endVec b) h⟩
    fin_cases r <;> subst hr <;> rfl
  marks_over := by
    rintro _ ⟨r, rfl⟩
    exact Or.inr ⟨decide (r = 0), (congrArg Prod.fst (mark_turned _ r).1).symm⟩

/-- The turned double is filled by a ball with a straight arc, its coordinates being the points
of space over the disc. -/
theorem exists_isArcBalls_turnedDouble [RightRigidCategory C] (e : c true ⟶ (c false)ᘁ) :
    ∃ M : DecoratedCobordism DecoratedSurface.empty (turnedDouble ms ψ hψ).surface,
      IsArcBalls (fun s => ((0 : Fin 1), spacePoint (turn s))) (fun _ => c) (fun _ => e) M := by
  obtain ⟨B⟩ := CGP.UnitBall.nonempty_model
  refine ⟨⟨B.W, arcInBall B ![c true, c false] e, 0⟩, rfl, fun x => (0, ballPoint B x),
    fun i => ?_, fun x y h => ballPoint_injective B (congrArg Prod.snd h :), range_arcPoint B,
    contMDiff_ballPoint B, preserves_ballPoint B, fun s => Prod.ext rfl ?_,
    ribbon_figure B c e, 1 / 16, by norm_num, coupon_figure B ![c true, c false] e⟩
  · convert isOpen_univ
    exact eq_univ_of_forall fun x => Subsingleton.elim _ _
  · exact (congrArg ArcBall.rotation (B.ι_outEnd s)).trans (spacePoint_turn s).symm

end DefectTQFT.FlatDisc

end
