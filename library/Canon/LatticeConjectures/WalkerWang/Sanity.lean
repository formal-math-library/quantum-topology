/-
Tests for the Walker–Wang model on arbitrary cellulations.
-/
import Canon.FusionTheory.Nondegenerate.Sanity
import Canon.LatticeConjectures.WalkerWang
import Canon.Lemmas.FusionTheory.Spin
import Canon.Lemmas.FusionTheory.Tetrahedral
import Canon.Lemmas.FusionTheory.Vacuum
import Canon.Lemmas.FusionTheory.WalkerWang.SemionTheta
import Canon.Lemmas.FusionTheory.WalkerWang.VisitUnitary
import Canon.Lemmas.LatticeConjectures.PlaquetteCurvesExamples
import Canon.Lemmas.LatticeConjectures.PlaquetteCurvesTorus
import Canon.Lemmas.LatticeConjectures.WalkerWang.Restart
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.BareCurves
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.Circle
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.CubeVacuum
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.CurveSteps
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.FibonacciTwist
import Canon.Lemmas.LatticeConjectures.WalkerWang.Gauge.Existence
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.GroundState
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.LoopNorm
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetFusion
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetNone
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetSelection
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetStateSum
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.PassInverse
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.StartPoint
import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.Column
import Canon.Lemmas.LatticeConjectures.WalkerWang.PassRepresentation
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.Assembly
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.RegularSystems
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.ToricProjective
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VacuumLoop

/-!
# Tests for the Walker–Wang model on arbitrary cellulations

* On a regular system the operators are those of `FusionTheory.walkerWangPlaquette`.
* A plaquette operator kills a configuration without a state at one of the vertices of its curve.
* A small circle on the middle of an edge is a free loop: for Fibonacci anyons with any braiding,
  in either sheet and from either of its starts, `B^s` takes the vacuum to `d_s` times itself, so
  the plaquette operator keeps it.
* For semions a circle along one side of an edge, over it in the top sheet and under it in the
  bottom one, is a free loop as well, and so is the circle on the middle of an edge in the
  opposite orientation.
* For semions a finger along an edge costs no phase on the vacuum, in either direction of that
  edge: its boundary only adds the string to the loop.
* The curve twice round a loop has the sign `-1` on the vacuum for semions, not for the toric
  code. The semion ground space of that cellulation has dimension one, the toric code one two.
* A semion loop over one edge and under another gets the twist `i` rather than its conjugate.
* On the three-torus of one cube the ground state of semions is unique. So is that of every
  nondegenerate Fibonacci braiding there, on the sphere of the bridge and on the projective
  space.
* Without any plaquette the ground space is not everything and holds the admissible configurations.
* On the three-torus of one cube the squares keep the vacuum, so it is a ground state.
* For every braided theory the plaquette operators keep the admissible vectors and act on them as
  commuting orthogonal projections.
* For every braided theory a string with the vacuum as label does nothing, two strings along one
  curve fuse by the fusion rules and strings along different curves commute; a ground state absorbs
  a string with label `s` along any curve, at the price of the factor `d_s`.
* A passage against the branching of an edge undoes one along it, whatever the labels of the three
  segments of the edge, so the weights of the two passages are reciprocal.
* On an edge labelled by the vacuum a passage is the exchange of the two ends of the string, also
  where the new label occurs twice in the square of that of the string.
* For the tetrahedral group, whose F-symbols are not real, a passage from a character to the
  three-dimensional representation has the conjugate of a third root of unity as its phase.
* The point at which a curve is started is harmless for every braided theory, and for pointed
  theories so is the sense in which it runs: the plaquette operators on admissible vectors and
  the ground space do not depend on them.
-/

namespace LatticeConjectures.WalkerWangCurvesTest

set_option synthInstance.maxSize 2000

open CombinatorialMapB CombinatorialMapB.ThetaSphere FusionTheory

section AnyTheory

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (T : FusionTheory M) (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})
  (L : PlaquetteCurves Γ P) (p : P)

/-- Link with the regular model: when every curve runs along an edge once, the plaquette
operators and the ground space are those of the regular model. -/
theorem plaquetteOp_regular (S : Γ.PlaquetteSystem P) :
    (ofSystem S).plaquetteOp T B b p = T.walkerWangPlaquette B Γ b S p ∧
      (ofSystem S).groundSpace T B b = (⨅ v, LinearMap.ker ((T.vertexProj Γ b v).toLinearMap - 1)) ⊓
        ⨅ q, LinearMap.ker ((T.walkerWangPlaquette B Γ b S q).toLinearMap - 1) :=
  ⟨RegularModel.plaquetteOp_ofSystem S T B b p, RegularModel.groundSpace_ofSystem S T B b⟩

/-- A plaquette operator vanishes on a configuration without a state at a vertex of its curve. -/
theorem plaquetteOp_single_eq_zero (c : (x : E ⊕ V) → T.SiteBasis Γ x) {x} (hx : x ∈ L.loop p)
    {r : D} (hr : Γ.vert r = Γ.vert x.1) (hroot : Γ.IsRoot b.1 r)
    (h : ∀ X, ¬ T.IsStateAt Γ b.1 c r X) :
    L.plaquetteOp T B b p (EuclideanSpace.single c 1) = 0 := by
  have hv : Γ.vert r ∈ L.plaquetteVertices p :=
    List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, hr.symm⟩)
  have h0 : ∀ s, L.loopOp T B b p s (EuclideanSpace.single c 1) = 0 := by
    intro s
    refine PiLp.ext fun c' => ?_
    rw [PlaquetteCurves.loopOp, WalkerWangTest.toEuclideanCLM_single]
    simp only [Matrix.of_apply]
    split_ifs
    · exact Finset.sum_eq_zero fun X' _ => Finset.sum_eq_zero fun X _ =>
        if_neg fun hX => h _ (hX ⟨_, hv⟩ r rfl hroot).2
    · rfl
  simp [PlaquetteCurves.plaquetteOp, h0]

end AnyTheory

section Circle

open CircleExample

/-- The branching of the theta graph with the edges `0` and `1` leaving the vertex `0`. -/
abbrev circleBranching : {dir : Fin 3 → Fin 6 // thetaSphere.IsBranching dir} :=
  ⟨![0, 1, 5], by decide⟩

/-- The vacuum configuration of the Fibonacci theory. -/
def vacuum : (x : Fin 3 ⊕ Fin 2) → fibonacci.SiteBasis thetaSphere x
  | Sum.inl _ => ⟨fun _ => false, fun _ => rfl⟩
  | Sum.inr _ => none

/-- The F-symbols of the Fibonacci theory. -/
theorem fib_F (a b c u : Bool) (l r) :
    fibonacci.F a b c u l r = Anyon.fibF a b c u l.1 r.1 := rfl

/-- The amplitude of the exchange of the two ends, summed over the two channels of `τ × τ`. -/
noncomputable def channelSum (B : fibonacci.Braiding) (above : Bool) : ℂ :=
  ∑ e : Bool,
    star (Anyon.fibF true true true true e false) *
      (if above then B.R true true e ⟨Anyon.fibN_ττ _⟩ ⟨Anyon.fibN_ττ _⟩
        else star (B.R true true e ⟨Anyon.fibN_ττ _⟩ ⟨Anyon.fibN_ττ _⟩)) *
      Anyon.fibF true true true true e false

/-- The passage along the branching takes two caps to two side junctions. -/
theorem passMatrix_up (B : fibonacci.Braiding) (above : Bool) :
    passMatrix fibonacci B true false above (FibExample.side, FibExample.side)
        (FibExample.cap, FibExample.cap) = channelSum B above := by
  unfold passMatrix
  dsimp only
  rw [Matrix.sum_apply, Fintype.sum_eq_single false, Matrix.sum_apply, Fintype.sum_eq_single true,
    Matrix.sum_apply, Fintype.sum_eq_single false, Matrix.sum_apply, Fintype.sum_eq_single true]
  · iterate 4 rw [Matrix.sum_apply, FibExample.sum_V, dif_pos (by decide)]
    rw [if_neg Bool.false_ne_true]
    refine (Matrix.single_apply_same _ _ _).trans ?_
    simp +decide [channelSum, FibExample.sum_V, FibExample.card_V, fib_F]
  all_goals
    intro u hu
    repeat
      rw [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun _ _ => ?_
    rw [if_neg Bool.false_ne_true]
    refine Matrix.single_apply_of_ne _ _ _ _ _ fun h => hu ?_
    first
      | exact congrArg (fun z => z.1.2.2.1) h.2
      | exact congrArg (fun z => z.1.2.1) h.2
      | exact congrArg (fun z => z.2.2.2.1) h.2
      | exact congrArg (fun z => z.1.2.2.1) h.1

/-- The passage against the branching takes two side junctions to two caps. -/
theorem passMatrix_down (B : fibonacci.Braiding) (above : Bool) :
    passMatrix fibonacci B true true above (FibExample.cap, FibExample.cap)
        (FibExample.side, FibExample.side) =
      Real.goldenRatio * Real.goldenRatio * star (channelSum B above) := by
  unfold passMatrix
  dsimp only
  rw [Matrix.sum_apply, Fintype.sum_eq_single false, Matrix.sum_apply, Fintype.sum_eq_single true,
    Matrix.sum_apply, Fintype.sum_eq_single false, Matrix.sum_apply, Fintype.sum_eq_single true]
  · iterate 4 rw [Matrix.sum_apply, FibExample.sum_V, dif_pos (by decide)]
    rw [if_pos rfl]
    refine (Matrix.single_apply_same _ _ _).trans ?_
    simp +decide [channelSum, FibExample.sum_V, FibExample.card_V, fib_F, qdim_fibonacci]
  all_goals
    intro u hu
    repeat
      rw [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun _ _ => ?_
    rw [if_pos rfl]
    refine Matrix.single_apply_of_ne _ _ _ _ _ fun h => hu ?_
    first
      | exact congrArg (fun z => z.1.2.2.1) h.1
      | exact congrArg (fun z => z.1.2.1) h.1
      | exact congrArg (fun z => z.2.2.2.1) h.1
      | exact congrArg (fun z => z.1.2.2.1) h.2

/-- The steps round the circle: a turn at the head of the edge and the passage of the start. -/
theorem loopSteps_circle (top fromHead : Bool) :
    (circle top fromHead).loopSteps circleBranching 0 =
      bif fromHead then [Sum.inr (Sum.inl top), Sum.inr (Sum.inr (true, !top))]
      else [Sum.inr (Sum.inr (false, top)), Sum.inr (Sum.inl top)] := by
  rw [PlaquetteCurves.loopSteps, loop_circle]
  revert top fromHead
  decide +kernel

/-- The entry of a loop operator of the circle on the vacuum, when the string is cut by one pair
of junctions only. -/
theorem circle_loopOp (B : fibonacci.Braiding) (top fromHead s : Bool)
    (j j' : Σ a b c, fibonacci.V a b c) (k : ℂ)
    (hw : ∀ ψ ψ', PlaquetteCurves.endWeight fibonacci s false false (!fromHead) ψ ψ' =
      if ψ = j ∧ ψ' = j' then k else 0) :
    ((circle top fromHead).loopOp fibonacci B circleBranching 0 s
      (EuclideanSpace.single vacuum 1)).ofLp vacuum =
      k * (circle top fromHead).transferMatrix fibonacci B circleBranching 0 s
        (fun _ => FibExample.unit, (j', j')) (fun _ => FibExample.unit, (j, j)) := by
  have hX : ∀ (v : (circle top fromHead).plaquetteVertices 0) (r : Fin 6),
      thetaSphere.vert r = v → thetaSphere.IsRoot circleBranching.1 r → ∀ X,
      (fibonacci.IsStateAt thetaSphere circleBranching.1 vacuum r X ↔
        X = FibExample.unit) := by
    intro v r _ hr X
    have hl : fibonacci.stateLabels thetaSphere circleBranching.1 vacuum r =
        (false, false, false) := by
      unfold stateLabels
      split <;> rfl
    constructor
    · rintro ⟨h, -⟩
      obtain ⟨a, b, c, x⟩ := X
      rw [hl] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact congrArg _ (congrArg _ (congrArg _ (Subsingleton.elim x _)))
    · rintro rfl
      exact ⟨hl.symm, Fintype.card_eq_one_iff.2 ⟨⟨by decide⟩, fun _ => Subsingleton.elim _ _⟩⟩
  have hroot : ∀ v, ∃ r, thetaSphere.vert r = v ∧ thetaSphere.IsRoot circleBranching.1 r := by
    decide
  have hlab : ∀ d, fibonacci.dartLabel thetaSphere vacuum d = false := fun _ => rfl
  rw [PlaquetteCurves.loopOp, WalkerWangTest.toEuclideanCLM_single]
  simp only [Matrix.of_apply]
  refine (if_pos ⟨fun _ _ => trivial, fun _ _ => trivial⟩).trans ?_
  rw [Fintype.sum_eq_single (fun _ => FibExample.unit) fun X' hX' => ?_,
    Fintype.sum_eq_single (fun _ => FibExample.unit) fun X hX' => ?_,
    if_pos fun v r hr hr' => ⟨(hX v r hr hr' _).2 rfl, (hX v r hr hr' _).2 rfl⟩]
  rotate_left
  · refine if_neg fun h => hX' (funext fun v => ?_)
    obtain ⟨r, hr, hr'⟩ := hroot v
    exact (hX v r hr hr' _).1 (h v r hr hr').2
  · refine Finset.sum_eq_zero fun X _ => if_neg fun h => hX' (funext fun v => ?_)
    obtain ⟨r, hr, hr'⟩ := hroot v
    exact (hX v r hr hr' _).1 (h v r hr hr').1
  have hout : decide (circleBranching.1 (thetaSphere.edge ((circle top fromHead).start 0).1) =
      ((circle top fromHead).start 0).1) = !fromHead := by
    cases fromHead <;> cases top <;> decide +kernel
  simp only [hlab, hout, hw, ite_mul, zero_mul, ite_and, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- A free loop: round the circle, `B^s` has the coefficient `d_s` from the vacuum to itself. -/
theorem circle_loopOp_tau (B : fibonacci.Braiding) (top fromHead : Bool) :
    ((circle top fromHead).loopOp fibonacci B circleBranching 0 true
      (EuclideanSpace.single vacuum 1)).ofLp vacuum = Real.goldenRatio := by
  have hsteps := loopSteps_circle top fromHead
  have hθ := B.star_topologicalSpin_mul true
  have hw : ∀ ψ ψ', PlaquetteCurves.endWeight fibonacci true false false (!fromHead) ψ ψ' =
      if ψ = (bif fromHead then FibExample.side else FibExample.cap) ∧
          ψ' = (bif fromHead then FibExample.cap else FibExample.side) then
        (bif fromHead then 1 else (Real.goldenRatio : ℂ) * Real.goldenRatio) else 0 := by
    intro ψ ψ'
    simp only [FibExample.junction_ext ψ, FibExample.junction_ext ψ']
    obtain ⟨a, b, c, ⟨h⟩⟩ := ψ
    obtain ⟨a', b', c', ⟨h'⟩⟩ := ψ'
    cases fromHead <;> simp only [PlaquetteCurves.endWeight, FibExample.cap, FibExample.side,
      cond_true, cond_false, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false]
    · cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;>
        first
          | exact absurd h (by decide)
          | exact absurd h' (by decide)
          | simp [qdim_fibonacci]
    · cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;>
        first
          | exact absurd h (by decide)
          | exact absurd h' (by decide)
          | simp
  rw [circle_loopOp B top fromHead true _ _ _ hw]
  have hF0 : Anyon.fibF true true true true false false = (Real.goldenRatio : ℂ)⁻¹ :=
    Anyon.fibF_ττττ.1
  have hF1 : Anyon.fibF true true true true true false = ((√Real.goldenRatio : ℝ) : ℂ)⁻¹ :=
    Anyon.fibF_ττττ.2.2.1
  have hg : (Real.goldenRatio : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.goldenRatio_ne_zero
  have hs : ((√Real.goldenRatio : ℝ) : ℂ)⁻¹ * ((√Real.goldenRatio : ℝ) : ℂ)⁻¹ =
      (Real.goldenRatio : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt Real.goldenRatio_pos.le]
  -- the two channels add up to the twist
  have hsum : (Real.goldenRatio : ℂ) * channelSum B true = fibonacci.topologicalSpin B true := by
    have htr : ∀ c, (B.R true true c).trace =
        B.R true true c ⟨Anyon.fibN_ττ c⟩ ⟨Anyon.fibN_ττ c⟩ := fun c => by
      simp only [Matrix.trace, Matrix.diag_apply, FibExample.sum_V, dif_pos (Anyon.fibN_ττ c)]
    rw [channelSum, Fintype.sum_bool, hF0, hF1]
    simp only [topologicalSpin, Fintype.sum_bool, htr, qdim_fibonacci, if_true,
      if_neg Bool.false_ne_true, Complex.ofReal_one, one_mul, star_inv₀, Complex.star_def,
      Complex.conj_ofReal]
    linear_combination (Real.goldenRatio * B.R true true true ⟨Anyon.fibN_ττ _⟩
      ⟨Anyon.fibN_ττ _⟩) * hs +
      ((Real.goldenRatio : ℂ)⁻¹ * B.R true true false ⟨Anyon.fibN_ττ _⟩ ⟨Anyon.fibN_ττ _⟩) *
        (mul_inv_cancel₀ hg)
  have hsum' : (Real.goldenRatio : ℂ) * channelSum B false =
      star (fibonacci.topologicalSpin B true) := by
    rw [← hsum, star_mul', Complex.star_def, Complex.conj_ofReal]
    simp [channelSum, hF0, hF1, mul_comm, mul_left_comm]
  have hc : ∀ above, star ((Real.goldenRatio : ℂ) * channelSum B above) =
      (Real.goldenRatio : ℂ) * star (channelSum B above) := fun above => by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  have hθ' := (mul_comm _ _).trans hθ
  cases top <;> cases fromHead <;>
    simp only [PlaquetteCurves.transferMatrix, hsteps, cond_true, cond_false, Bool.not_true,
      Bool.not_false, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.prod_cons, List.prod_nil, mul_one,
      PlaquetteCurves.stepMatrix, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, if_true, if_neg Bool.false_ne_true,
      one_mul, passMatrix_up, passMatrix_down]
  · linear_combination (Real.goldenRatio * fibonacci.topologicalSpin B true) * hsum' +
      (Real.goldenRatio : ℂ) * hθ'
  · linear_combination (-(Real.goldenRatio * fibonacci.topologicalSpin B true)) * hc true +
      (Real.goldenRatio * fibonacci.topologicalSpin B true) * (congrArg star hsum) +
      (Real.goldenRatio : ℂ) * hθ'
  · linear_combination (Real.goldenRatio * star (fibonacci.topologicalSpin B true)) * hsum +
      (Real.goldenRatio : ℂ) * hθ
  · linear_combination (-(Real.goldenRatio * star (fibonacci.topologicalSpin B true))) * hc false +
      (Real.goldenRatio * star (fibonacci.topologicalSpin B true)) *
        ((congrArg star hsum').trans (star_star _)) +
      (Real.goldenRatio : ℂ) * hθ

/-- The exchange of the vacuum with itself is trivial. -/
theorem R_unit (B : fibonacci.Braiding) (h h' : fibonacci.V false false false) :
    B.R false false false h h' = 1 := by
  rw [Subsingleton.elim h (fibonacci.unitL false), Subsingleton.elim h' (fibonacci.unitR false)]
  exact B.R_vacuum_right false

/-- A string of the vacuum passes its start without a change. -/
theorem passMatrix_unit (B : fibonacci.Braiding) (down above : Bool) :
    passMatrix fibonacci B false down above (FibExample.unit, FibExample.unit)
        (FibExample.unit, FibExample.unit) = 1 := by
  unfold passMatrix
  dsimp only
  rw [Matrix.sum_apply, Fintype.sum_eq_single false, Matrix.sum_apply, Fintype.sum_eq_single false,
    Matrix.sum_apply, Fintype.sum_eq_single false, Matrix.sum_apply, Fintype.sum_eq_single false]
  · iterate 4 rw [Matrix.sum_apply, FibExample.sum_V, dif_pos (by decide)]
    cases down
    · rw [if_neg Bool.false_ne_true]
      refine (Matrix.single_apply_same _ _ _).trans ?_
      cases above <;> simp +decide [FibExample.sum_V, FibExample.card_V, fib_F, Anyon.fibF] <;>
        first | exact R_unit B _ _ | (erw [R_unit B]; exact map_one _)
    · rw [if_pos rfl]
      refine (Matrix.single_apply_same _ _ _).trans ?_
      cases above <;> simp +decide [FibExample.sum_V, FibExample.card_V, fib_F, Anyon.fibF,
        qdim_fibonacci] <;> first | exact R_unit B _ _ | (erw [R_unit B]; exact map_one _)
  all_goals
    intro u hu
    repeat
      rw [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun _ _ => ?_
    split_ifs <;> refine Matrix.single_apply_of_ne _ _ _ _ _ fun h => hu ?_ <;>
      first
        | exact congrArg (fun z => z.1.2.2.1) h.2
        | exact congrArg (fun z => z.1.2.1) h.2
        | exact congrArg (fun z => z.2.2.2.1) h.2
        | exact congrArg (fun z => z.1.2.2.1) h.1
        | exact congrArg (fun z => z.1.2.1) h.1

/-- A string of the vacuum has the coefficient one from the vacuum to itself. -/
theorem circle_loopOp_unit (B : fibonacci.Braiding) (top fromHead : Bool) :
    ((circle top fromHead).loopOp fibonacci B circleBranching 0 false
      (EuclideanSpace.single vacuum 1)).ofLp vacuum = 1 := by
  have hw : ∀ ψ ψ', PlaquetteCurves.endWeight fibonacci false false false (!fromHead) ψ ψ' =
      if ψ = FibExample.unit ∧ ψ' = FibExample.unit then 1 else 0 := by
    intro ψ ψ'
    simp only [FibExample.junction_ext ψ, FibExample.junction_ext ψ']
    obtain ⟨a, b, c, ⟨h⟩⟩ := ψ
    obtain ⟨a', b', c', ⟨h'⟩⟩ := ψ'
    cases fromHead <;> simp only [PlaquetteCurves.endWeight, FibExample.unit, Bool.not_false,
      Bool.not_true, Bool.false_eq_true, if_true, if_false] <;>
      cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;>
        first
          | exact absurd h (by decide)
          | exact absurd h' (by decide)
          | simp [qdim_fibonacci]
  have hθ : fibonacci.topologicalSpin B false = 1 := B.topologicalSpin_one
  rw [circle_loopOp B top fromHead false _ _ _ hw]
  cases top <;> cases fromHead <;>
    simp [PlaquetteCurves.transferMatrix, loopSteps_circle, PlaquetteCurves.stepMatrix,
      passMatrix_unit, hθ]

/-- On the vacuum configuration a free loop has the coefficient `d_s`, and the weights `d_s / D²`
then add up to one. -/
theorem circle_plaquetteOp_fibonacci (B : fibonacci.Braiding) (top fromHead : Bool) :
    ((circle top fromHead).loopOp fibonacci B circleBranching 0 true
      (EuclideanSpace.single vacuum 1)).ofLp vacuum = Real.goldenRatio ∧
    ((circle top fromHead).plaquetteOp fibonacci B circleBranching 0
      (EuclideanSpace.single vacuum 1)).ofLp vacuum = 1 := by
  refine ⟨circle_loopOp_tau B top fromHead, ?_⟩
  have h0 : (Real.goldenRatio : ℂ) * Real.goldenRatio + 1 ≠ 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    nlinarith [Real.goldenRatio_pos]
  simp only [PlaquetteCurves.plaquetteOp, Fintype.sum_bool, qdim_fibonacci, if_true,
    if_neg Bool.false_ne_true, smul_apply, add_apply, PiLp.smul_apply, PiLp.add_apply,
    smul_eq_mul, circle_loopOp_tau, circle_loopOp_unit, Complex.ofReal_one,
    Complex.ofReal_add, Complex.ofReal_mul, mul_one]
  exact inv_mul_cancel₀ h0

/-- A vector of norm at most `r` whose coefficient at `i` is `r` has no other coefficient. -/
theorem eq_single_of_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι] (y : EuclideanSpace ℂ ι)
    (i : ι) (r : ℝ) (h : y.ofLp i = r) (hn : ‖y‖ ≤ r) :
    y = (r : ℂ) • EuclideanSpace.single i 1 := by
  have hr : 0 ≤ r := (norm_nonneg y).trans hn
  have he := norm_sub_sq (𝕜 := ℂ) y ((r : ℂ) • EuclideanSpace.single i 1)
  rw [inner_smul_right, EuclideanSpace.inner_single_right, h, norm_smul, PiLp.norm_single,
    norm_one, Complex.norm_real, Real.norm_of_nonneg hr] at he
  simp [-Complex.coe_smul] at he
  refine sub_eq_zero.1 (norm_eq_zero.1 ?_)
  nlinarith [norm_nonneg y, norm_nonneg (y - (r : ℂ) • EuclideanSpace.single i (1 : ℂ))]

/-- A free loop takes the vacuum to `d_s` times itself and to nothing else, so the plaquette keeps
the vacuum. -/
theorem circle_plaquetteOp_free_loop (B : fibonacci.Braiding) (top fromHead : Bool) :
    (circle top fromHead).loopOp fibonacci B circleBranching 0 true
        (EuclideanSpace.single vacuum 1) =
      (Real.goldenRatio : ℂ) • EuclideanSpace.single vacuum 1 ∧
    (circle top fromHead).plaquetteOp fibonacci B circleBranching 0
        (EuclideanSpace.single vacuum 1) = EuclideanSpace.single vacuum 1 := by
  constructor
  · exact eq_single_of_norm_le _ _ _ (circle_loopOp_tau B top fromHead)
      (((circle top fromHead).norm_loopOp_apply_le B circleBranching 0 true _).trans
        (le_of_eq (by simp [qdim_fibonacci])))
  · refine (eq_single_of_norm_le _ vacuum 1
      ((circle_plaquetteOp_fibonacci B top fromHead).2.trans Complex.ofReal_one.symm)
      (((circle top fromHead).norm_plaquetteOp_apply_le B circleBranching 0 _).trans
        (le_of_eq (by simp)))).trans ?_
    simp

/-- Each point of the circle has one position from the right, from whichever end of the edge it
is seen. -/
theorem rankFromRight_circle :
    ∀ top fromHead : Bool, ∀ x : thetaSphere.SidePoint (circle top fromHead).mid
      (circle top fromHead).corner, (circle top fromHead).rankFromRight circleBranching
        (joinPoint x) = (circle top fromHead).rankFromRight circleBranching x := by
  decide +kernel

/-- In the top sheet the point further to the right is the higher one, in the bottom sheet the
point further to the left: where the circle returns to its first middle, the start is higher
exactly if it sets out along the edge in the top sheet or against it in the bottom one. -/
theorem isHigher_circle :
    ∀ top fromHead : Bool, (circle top fromHead).isHigher circleBranching
        ((circle top fromHead).start 0)
        ((circle top fromHead).next ((circle top fromHead).start 0)) =
      bif fromHead then !top else top := by
  decide +kernel

end Circle

section Signs

open SignModel DumbbellCurves CircleExample

/-- For the two theories of the group of order two the plaquette operator is the mean of the two
loop operators. -/
theorem plaquetteOp_signs {D V E F P : Type} [Fintype D] [DecidableEq D] [Fintype V]
    [DecidableEq V] [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}
    (L : PlaquetteCurves Γ P) (w : Bool) (b : {dir : E → D // Γ.IsBranching dir}) (p : P)
    (x : EuclideanSpace ℂ ((z : E ⊕ V) → (signTheory w).SiteBasis Γ z)) :
    L.plaquetteOp (signTheory w) (signBraiding w) b p x =
      (1 / 2 : ℂ) • (L.loopOp (signTheory w) (signBraiding w) b p 1 x +
        L.loopOp (signTheory w) (signBraiding w) b p (-1) x) := by
  simp [PlaquetteCurves.plaquetteOp, qdim_signTheory, UnitsInt.univ,
    show (1 : ℤˣ) ≠ -1 by decide, one_add_one_eq_two]

/-- A string round the circle along one side of an edge leaves the vacuum. -/
theorem side_loopOp_vacuum (top fromHead : Bool) (s : ℤˣ) :
    (side top fromHead).loopOp (signTheory true) (signBraiding true) circleBranching 0 s
        (EuclideanSpace.single (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) 1) =
      EuclideanSpace.single (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) 1 := by
  have hl := loop_side top fromHead
  have hv : ∀ v, v ∈ (side top fromHead).plaquetteVertices 0 := by
    simp only [PlaquetteCurves.plaquetteVertices, hl]
    clear hl
    revert top fromHead
    decide +kernel
  rw [loopOp_single (side top fromHead) circleBranching true s 0 _
    (by rw [PlaquetteCurves.loopSteps, hl]) ![2, 5] (by decide +kernel)
    (fun _ _ => hv _)
    (by simp only [PlaquetteCurves.plaquetteVertices, hl]; clear hv hl
        revert top fromHead; decide +kernel)
    (fun _ => 1) (fun _ => 1) (by decide) (by decide) (fun _ _ => rfl)
    (G' := fun _ => (1, 1)) (j := firstJunction s 1 fromHead) (n := 0)
    (by simp only [PlaquetteCurves.plaquetteVertices, hl]; clear hv hl
        revert s top fromHead; decide +kernel)]
  rw [iPow_values.1, one_smul]

/-- A semion circle along one side of an edge, changing its sheet at both ends, is a free loop:
it multiplies the vacuum by one, so that the plaquette keeps it. -/
theorem side_plaquetteOp_semion (top fromHead : Bool) :
    (side top fromHead).loopOp (signTheory true) (signBraiding true) circleBranching 0 (-1)
        (EuclideanSpace.single (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) 1) =
      EuclideanSpace.single (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) 1 ∧
    (side top fromHead).plaquetteOp (signTheory true) (signBraiding true) circleBranching 0
        (EuclideanSpace.single (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) 1) =
      EuclideanSpace.single (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) 1 := by
  refine ⟨side_loopOp_vacuum top fromHead (-1), ?_⟩
  rw [plaquetteOp_signs, side_loopOp_vacuum, side_loopOp_vacuum]
  module

/-- A string round the circle in the opposite orientation leaves the vacuum. -/
theorem reversedCircle_loopOp_vacuum (top fromHead : Bool) (s : ℤˣ) :
    (reversedCircle top fromHead).loopOp (signTheory true) (signBraiding true) circleBranching 0 s
        (EuclideanSpace.single (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) 1) =
      EuclideanSpace.single (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) 1 := by
  have hl := loop_reversedCircle top fromHead
  have hv : ∀ v, v ∈ (reversedCircle top fromHead).plaquetteVertices 0 := by
    simp only [PlaquetteCurves.plaquetteVertices, hl]
    clear hl
    revert top fromHead
    decide +kernel
  rw [loopOp_single (reversedCircle top fromHead) circleBranching true s 0 _
    (by rw [PlaquetteCurves.loopSteps, hl]) ![2, 5] (by decide +kernel)
    (fun _ _ => hv _)
    (by simp only [PlaquetteCurves.plaquetteVertices, hl]; clear hv hl
        revert top fromHead; decide +kernel)
    (fun _ => 1) (fun _ => 1) (by decide) (by decide) (fun _ _ => rfl)
    (G' := fun _ => (1, 1)) (j := firstJunction s 1 fromHead) (n := 0)
    (by simp only [PlaquetteCurves.plaquetteVertices, hl]; clear hv hl
        revert s top fromHead; decide +kernel)]
  rw [iPow_values.1, one_smul]

/-- A semion circle on the middle of an edge is a free loop in the opposite orientation too,
where the end goes round the vertices: it multiplies the vacuum by one, so that the plaquette
keeps it. -/
theorem reversedCircle_plaquetteOp_semion (top fromHead : Bool) :
    (reversedCircle top fromHead).loopOp (signTheory true) (signBraiding true) circleBranching
        0 (-1)
        (EuclideanSpace.single (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) 1) =
      EuclideanSpace.single (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) 1 ∧
    (reversedCircle top fromHead).plaquetteOp (signTheory true) (signBraiding true) circleBranching
        0
        (EuclideanSpace.single (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) 1) =
      EuclideanSpace.single (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) 1 := by
  refine ⟨reversedCircle_loopOp_vacuum top fromHead (-1), ?_⟩
  rw [plaquetteOp_signs, reversedCircle_loopOp_vacuum, reversedCircle_loopOp_vacuum]
  module

/-- The branchings of the dumbbell with the bridge leaving its first, or its second, vertex. -/
abbrev bridgeBranching (back : Bool) :
    {dir : Fin 3 → Fin 6 // Dumbbell.dumbbell.IsBranching dir} :=
  ⟨bif back then ![0, 3, 4] else ![0, 2, 4], by revert back; decide +kernel⟩

/-- The loop of the boundary with a finger along the bridge. -/
theorem loop_finger : finger.loop 1 = List.iterate finger.next (finger.start 1) 3 :=
  finger.loop_eq_iterate 1 3 (by decide) (by decide +kernel) (by decide +kernel)

/-- The boundary of a disc with a finger along the bridge adds a semion to its loop without a
phase, whether the finger turns at the head or at the tail of the bridge; the plaquette operator
takes the vacuum to the mean of the vacuum and that configuration. -/
theorem finger_plaquetteOp_semion :
    ∀ back : Bool,
      finger.loopOp (signTheory true) (signBraiding true) (bridgeBranching back) 1 (-1)
          (EuclideanSpace.single (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) 1) =
        EuclideanSpace.single (signConfig true (![1, 1, -1] : Fin 3 → ℤˣ)) 1 ∧
      finger.plaquetteOp (signTheory true) (signBraiding true) (bridgeBranching back) 1
          (EuclideanSpace.single (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) 1) =
        (1 / 2 : ℂ) • (EuclideanSpace.single (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) 1 +
          EuclideanSpace.single (signConfig true (![1, 1, -1] : Fin 3 → ℤˣ)) 1) := by
  have hv : ∀ v, v ∈ finger.plaquetteVertices 1 := by
    simp only [PlaquetteCurves.plaquetteVertices, loop_finger]; decide +kernel
  have hm : finger.loopOp (signTheory true) (signBraiding true) (bridgeBranching false) 1 (-1)
        (EuclideanSpace.single (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) 1) =
      EuclideanSpace.single (signConfig true (![1, 1, -1] : Fin 3 → ℤˣ)) 1 ∧
    finger.loopOp (signTheory true) (signBraiding true) (bridgeBranching true) 1 (-1)
        (EuclideanSpace.single (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) 1) =
      EuclideanSpace.single (signConfig true (![1, 1, -1] : Fin 3 → ℤˣ)) 1 := by
    constructor
    · rw [loopOp_single finger _ true (-1) 1 _
        (by rw [PlaquetteCurves.loopSteps, loop_finger]) ![1, 4] (by decide +kernel)
        (fun _ _ => hv _)
        (by simp only [PlaquetteCurves.plaquetteVertices, loop_finger]; decide +kernel)
        (fun _ => 1) ![1, 1, -1] (by decide +kernel) (by decide +kernel)
        (by simp only [loop_finger]; decide +kernel)
        (G' := stateAt (bridgeBranching false) ![1, 4] ![1, 1, -1])
        (j := firstJunction (-1) (-1) false) (n := 0)
        (by simp only [PlaquetteCurves.plaquetteVertices, loop_finger]; decide +kernel),
        iPow_values.1, one_smul]
    · rw [loopOp_single finger _ true (-1) 1 _
        (by rw [PlaquetteCurves.loopSteps, loop_finger]) ![0, 5] (by decide +kernel)
        (fun _ _ => hv _)
        (by simp only [PlaquetteCurves.plaquetteVertices, loop_finger]; decide +kernel)
        (fun _ => 1) ![1, 1, -1] (by decide +kernel) (by decide +kernel)
        (by simp only [loop_finger]; decide +kernel)
        (G' := stateAt (bridgeBranching true) ![0, 5] ![1, 1, -1])
        (j := firstJunction (-1) (-1) false) (n := 0)
        (by simp only [PlaquetteCurves.plaquetteVertices, loop_finger]; decide +kernel),
        iPow_values.1, one_smul]
  have h1 : ∀ back, finger.loopOp (signTheory true) (signBraiding true) (bridgeBranching back) 1 1
        (EuclideanSpace.single (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) 1) =
      EuclideanSpace.single (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) 1 := by
    intro back
    rw [loopOp_single finger _ true 1 1 _
      (by rw [PlaquetteCurves.loopSteps, loop_finger]) (bif back then ![0, 5] else ![1, 4])
      (by revert back; decide +kernel)
      (fun _ _ => hv _)
      (by simp only [PlaquetteCurves.plaquetteVertices, loop_finger]; revert back; decide +kernel)
      (fun _ => 1) (fun _ => 1) (by revert back; decide +kernel) (by revert back; decide +kernel)
      (fun _ _ => rfl)
      (G' := fun _ => (1, 1)) (j := firstJunction 1 1 false) (n := 0)
      (by simp only [PlaquetteCurves.plaquetteVertices, loop_finger]
          revert back; decide +kernel), iPow_values.1, one_smul]
  intro back
  rw [plaquetteOp_signs, h1]
  cases back
  · exact ⟨hm.1, by rw [hm.1]⟩
  · exact ⟨hm.2, by rw [hm.2]⟩

/-- The loop round one end of the dumbbell. -/
theorem loop_lollipop : lollipop.loop 0 = List.iterate lollipop.next (lollipop.start 0) 1 :=
  lollipop.loop_eq_iterate 0 1 (by decide) (by decide +kernel) (by decide +kernel)

/-- A semion loop round one end of the dumbbell flips that loop and changes no other edge: neither
the bridge nor the loop at the other end, whose vertex it does not pass. So the plaquette takes
the vacuum to the mean of the vacuum and that configuration. -/
theorem lollipop_plaquetteOp_semion :
    lollipop.loopOp (signTheory true) (signBraiding true) (bridgeBranching false) 0 (-1)
        (EuclideanSpace.single (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) 1) =
      EuclideanSpace.single (signConfig true (![-1, 1, 1] : Fin 3 → ℤˣ)) 1 ∧
    lollipop.plaquetteOp (signTheory true) (signBraiding true) (bridgeBranching false) 0
        (EuclideanSpace.single (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) 1) =
      (1 / 2 : ℂ) • (EuclideanSpace.single (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) 1 +
        EuclideanSpace.single (signConfig true (![-1, 1, 1] : Fin 3 → ℤˣ)) 1) := by
  have hd : ∀ d, Sum.inl (Sum.inl d) ∈ [(Sum.inl (Sum.inl 0) : LoopStep (Fin 6))] →
      Dumbbell.dumbbell.vert d ∈ lollipop.plaquetteVertices 0 := fun d hd => by
    obtain rfl : d = 0 := by simpa using hd
    simp only [PlaquetteCurves.plaquetteVertices, loop_lollipop]; decide +kernel
  have h₁ : lollipop.loopOp (signTheory true) (signBraiding true) (bridgeBranching false) 0 (-1)
        (EuclideanSpace.single (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) 1) =
      EuclideanSpace.single (signConfig true (![-1, 1, 1] : Fin 3 → ℤˣ)) 1 := by
    rw [loopOp_single lollipop _ true (-1) 0 [Sum.inl (Sum.inl 0)]
      (by rw [PlaquetteCurves.loopSteps, loop_lollipop]; decide +kernel) ![1, 4]
      (by decide +kernel) hd
      (by simp only [PlaquetteCurves.plaquetteVertices, loop_lollipop]; decide +kernel)
      (fun _ => 1) ![-1, 1, 1] (by decide +kernel) (by decide +kernel)
      (by simp only [loop_lollipop]; decide +kernel)
      (G' := stateAt (bridgeBranching false) ![1, 4] ![-1, 1, 1])
      (j := firstJunction (-1) (-1) false) (n := 0)
      (by simp only [PlaquetteCurves.plaquetteVertices, loop_lollipop]; decide +kernel),
      iPow_values.1, one_smul]
  refine ⟨h₁, ?_⟩
  rw [plaquetteOp_signs, h₁, loopOp_single lollipop _ true 1 0 [Sum.inl (Sum.inl 0)]
    (by rw [PlaquetteCurves.loopSteps, loop_lollipop]; decide +kernel) ![1, 4]
    (by decide +kernel) hd
    (by simp only [PlaquetteCurves.plaquetteVertices, loop_lollipop]; decide +kernel)
    (fun _ => 1) (fun _ => 1) (by decide +kernel) (by decide +kernel) (fun _ _ => rfl)
    (G' := fun _ => (1, 1)) (j := firstJunction 1 1 false) (n := 0)
    (by simp only [PlaquetteCurves.plaquetteVertices, loop_lollipop]; decide +kernel),
    iPow_values.1, one_smul]

/-- Over and under: a semion loop over one edge of the theta graph and under another is created
from the vacuum with the phase `i`, the twist of the semion; with the two exchanged it would be
`-i`. -/
theorem linked_plaquetteOp_semion :
    (ofSystem linkedSystem).plaquetteOp (signTheory true) (signBraiding true) circleBranching 0
        (EuclideanSpace.single (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) 1) =
      (1 / 2 : ℂ) • (EuclideanSpace.single (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) 1 +
        Complex.I • EuclideanSpace.single (signConfig true (![-1, -1, 1] : Fin 3 → ℤˣ)) 1) := by
  have hl : (ofSystem linkedSystem).loop 0 =
      List.iterate (ofSystem linkedSystem).next ((ofSystem linkedSystem).start 0) 4 :=
    (ofSystem linkedSystem).loop_eq_iterate 0 4 (by decide) (by decide +kernel) (by decide +kernel)
  have hv : ∀ v, v ∈ (ofSystem linkedSystem).plaquetteVertices 0 := by
    simp only [PlaquetteCurves.plaquetteVertices, hl]; decide +kernel
  have key : ∀ (s : ℤˣ) (l' : Fin 3 → ℤˣ) (n : ZMod 4), l' = ![s, s, 1] →
      n = (if s = 1 then 0 else 1) →
      (ofSystem linkedSystem).loopOp (signTheory true) (signBraiding true) circleBranching 0 s
        (EuclideanSpace.single (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) 1) =
      iPow n • EuclideanSpace.single (signConfig true l') 1 := by
    rintro s _ _ rfl rfl
    rw [loopOp_single (ofSystem linkedSystem) circleBranching true s 0 _
      (by rw [PlaquetteCurves.loopSteps, hl]) ![2, 5] (by decide +kernel)
      (fun _ _ => hv _)
      (by simp only [PlaquetteCurves.plaquetteVertices, hl]; decide +kernel)
      (fun _ => 1) ![s, s, 1] (by decide +kernel) (by revert s; decide +kernel)
      (by simp only [hl]; revert s; decide +kernel)
      (G' := stateAt circleBranching ![2, 5] ![s, s, 1])
      (j := firstJunction s s false) (n := if s = 1 then 0 else 1)
      (by simp only [PlaquetteCurves.plaquetteVertices, hl]; revert s; decide +kernel)]
  rw [plaquetteOp_signs, key 1 _ _ rfl rfl, key (-1) _ _ rfl rfl]
  simp [iPow_values, show ![(1 : ℤˣ), 1, 1] = fun _ => 1 by decide]

/-- The loop of the curve that runs twice round the second loop of the dumbbell. -/
theorem loop_projective :
    projective.loop 1 = List.iterate projective.next (projective.start 1) 7 :=
  projective.loop_eq_iterate 1 7 (by decide) (by decide +kernel) (by decide +kernel)

/-- The curve that runs twice round a loop flips the other loop. For semions the sign is `-1`
without a string on the loop run round twice and `1` with one, so that only one sector survives;
for the toric code there is no sign. -/
theorem projective_loopOp :
    projective.loopOp (signTheory true) (signBraiding true) (bridgeBranching true) 1 (-1)
        (EuclideanSpace.single (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) 1) =
      -EuclideanSpace.single (signConfig true (![-1, 1, 1] : Fin 3 → ℤˣ)) 1 ∧
    projective.loopOp (signTheory true) (signBraiding true) (bridgeBranching true) 1 (-1)
        (EuclideanSpace.single (signConfig true (![1, 1, -1] : Fin 3 → ℤˣ)) 1) =
      EuclideanSpace.single (signConfig true (![-1, 1, -1] : Fin 3 → ℤˣ)) 1 ∧
    projective.loopOp (signTheory false) (signBraiding false) (bridgeBranching true) 1 (-1)
        (EuclideanSpace.single (signConfig false fun _ : Fin 3 => (1 : ℤˣ)) 1) =
      EuclideanSpace.single (signConfig false (![-1, 1, 1] : Fin 3 → ℤˣ)) 1 := by
  have hv : ∀ v, v ∈ projective.plaquetteVertices 1 := by
    simp only [PlaquetteCurves.plaquetteVertices, loop_projective]; decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · rw [loopOp_single projective _ true (-1) 1 _
      (by rw [PlaquetteCurves.loopSteps, loop_projective]) ![0, 5] (by decide +kernel)
      (fun _ _ => hv _)
      (by simp only [PlaquetteCurves.plaquetteVertices, loop_projective]; decide +kernel)
      (fun _ => 1) ![-1, 1, 1] (by decide +kernel) (by decide +kernel)
      (by simp only [loop_projective]; decide +kernel)
      (G' := stateAt (bridgeBranching true) ![0, 5] ![-1, 1, 1])
      (j := firstJunction (-1) (![-1, 1, 1] 2) false) (n := 2)
      (by simp only [PlaquetteCurves.plaquetteVertices, loop_projective]; decide +kernel),
      iPow_values.2.2, neg_one_smul]
  · rw [loopOp_single projective _ true (-1) 1 _
      (by rw [PlaquetteCurves.loopSteps, loop_projective]) ![0, 5] (by decide +kernel)
      (fun _ _ => hv _)
      (by simp only [PlaquetteCurves.plaquetteVertices, loop_projective]; decide +kernel)
      ![1, 1, -1] ![-1, 1, -1] (by decide +kernel) (by decide +kernel)
      (by simp only [loop_projective]; decide +kernel)
      (G' := stateAt (bridgeBranching true) ![0, 5] ![-1, 1, -1])
      (j := firstJunction (-1) (![-1, 1, -1] 2) false) (n := 0)
      (by simp only [PlaquetteCurves.plaquetteVertices, loop_projective]; decide +kernel),
      iPow_values.1, one_smul]
  · rw [loopOp_single projective _ false (-1) 1 _
      (by rw [PlaquetteCurves.loopSteps, loop_projective]) ![0, 5] (by decide +kernel)
      (fun _ _ => hv _)
      (by simp only [PlaquetteCurves.plaquetteVertices, loop_projective]; decide +kernel)
      (fun _ => 1) ![-1, 1, 1] (by decide +kernel) (by decide +kernel)
      (by simp only [loop_projective]; decide +kernel)
      (G' := stateAt (bridgeBranching true) ![0, 5] ![-1, 1, 1])
      (j := firstJunction (-1) (![-1, 1, 1] 2) false) (n := 0)
      (by simp only [PlaquetteCurves.plaquetteVertices, loop_projective]; decide +kernel),
      iPow_values.1, one_smul]

/-- The plaquette operator of semions on the curve that runs twice round a loop is half of the
difference of the vacuum and the flipped configuration, and it fixes that vector. -/
theorem projective_plaquetteOp_semion :
    let u := EuclideanSpace.single (𝕜 := ℂ) (signConfig (V := Fin 2) (Γ := Dumbbell.dumbbell) true
      fun _ : Fin 3 => (1 : ℤˣ)) 1
    let u' := EuclideanSpace.single (𝕜 := ℂ) (signConfig (V := Fin 2) (Γ := Dumbbell.dumbbell) true
      (![-1, 1, 1] : Fin 3 → ℤˣ)) 1
    let B := projective.plaquetteOp (signTheory true) (signBraiding true) (bridgeBranching true) 1
    B u = (1 / 2 : ℂ) • (u - u') ∧ B (u - u') = u - u' := by
  intro u u' B
  have hv : ∀ v, v ∈ projective.plaquetteVertices 1 := by
    simp only [PlaquetteCurves.plaquetteVertices, loop_projective]; decide +kernel
  let op := fun s => projective.loopOp (signTheory true) (signBraiding true)
    (bridgeBranching true) 1 s
  have h₁ : op 1 u = u := by
    rw [loopOp_single projective _ true (1) 1 _
      (by rw [PlaquetteCurves.loopSteps, loop_projective]) ![0, 5] (by decide +kernel)
      (fun _ _ => hv _)
      (by simp only [PlaquetteCurves.plaquetteVertices, loop_projective]; decide +kernel)
      (fun _ => 1) (fun _ => 1) (by decide +kernel) (by decide +kernel)
      (by simp only [loop_projective]; decide +kernel)
      (G' := stateAt (bridgeBranching true) ![0, 5] (fun _ => 1))
      (j := firstJunction (1) (((fun _ => 1) : Fin 3 → ℤˣ) 2) false) (n := 0)
      (by simp only [PlaquetteCurves.plaquetteVertices, loop_projective]; decide +kernel)]
    rw [iPow_values.1, one_smul]
  have h₂ : op 1 u' = u' := by
    rw [loopOp_single projective _ true (1) 1 _
      (by rw [PlaquetteCurves.loopSteps, loop_projective]) ![0, 5] (by decide +kernel)
      (fun _ _ => hv _)
      (by simp only [PlaquetteCurves.plaquetteVertices, loop_projective]; decide +kernel)
      ![-1, 1, 1] ![-1, 1, 1] (by decide +kernel) (by decide +kernel)
      (by simp only [loop_projective]; decide +kernel)
      (G' := stateAt (bridgeBranching true) ![0, 5] ![-1, 1, 1])
      (j := firstJunction (1) ((![-1, 1, 1] : Fin 3 → ℤˣ) 2) false) (n := 0)
      (by simp only [PlaquetteCurves.plaquetteVertices, loop_projective]; decide +kernel)]
    rw [iPow_values.1, one_smul]
  have h₃ : op (-1) u = -u' := projective_loopOp.1
  have h₄ : op (-1) u' = -u := by
    rw [loopOp_single projective _ true (-1) 1 _
      (by rw [PlaquetteCurves.loopSteps, loop_projective]) ![0, 5] (by decide +kernel)
      (fun _ _ => hv _)
      (by simp only [PlaquetteCurves.plaquetteVertices, loop_projective]; decide +kernel)
      ![-1, 1, 1] (fun _ => 1) (by decide +kernel) (by decide +kernel)
      (by simp only [loop_projective]; decide +kernel)
      (G' := stateAt (bridgeBranching true) ![0, 5] (fun _ => 1))
      (j := firstJunction (-1) (((fun _ => 1) : Fin 3 → ℤˣ) 2) false) (n := 2)
      (by simp only [PlaquetteCurves.plaquetteVertices, loop_projective]; decide +kernel)]
    rw [iPow_values.2.2, neg_one_smul]
  have hB : ∀ x, B x = (1 / 2 : ℂ) • (op 1 x + op (-1) x) := fun x => plaquetteOp_signs _ _ _ _ x
  simp only [hB, map_sub, h₁, h₂, h₃, h₄]
  exact ⟨by module, by module⟩

/-- For the toric code the plaquette operator on that curve adds the two configurations. -/
theorem projective_plaquetteOp_toric :
    projective.plaquetteOp (signTheory false) (signBraiding false) (bridgeBranching true) 1
        (EuclideanSpace.single (signConfig false fun _ : Fin 3 => (1 : ℤˣ)) 1) =
      (1 / 2 : ℂ) • (EuclideanSpace.single (signConfig false fun _ : Fin 3 => (1 : ℤˣ)) 1 +
        EuclideanSpace.single (signConfig false (![-1, 1, 1] : Fin 3 → ℤˣ)) 1) := by
  rw [plaquetteOp_signs, projective_loopOp.2.2, loopOp_single projective _ false 1 1 _
    (by rw [PlaquetteCurves.loopSteps, loop_projective]) ![0, 5] (by decide +kernel)
    (fun _ _ => by simp only [PlaquetteCurves.plaquetteVertices, loop_projective]
                   generalize Dumbbell.dumbbell.vert _ = v; revert v; decide +kernel)
    (by simp only [PlaquetteCurves.plaquetteVertices, loop_projective]; decide +kernel)
    (fun _ => 1) (fun _ => 1) (by decide +kernel) (by decide +kernel) (fun _ _ => rfl)
    (G' := fun _ => (1, 1)) (j := firstJunction 1 1 false) (n := 0)
    (by simp only [PlaquetteCurves.plaquetteVertices, loop_projective]; decide +kernel),
    iPow_values.1, one_smul]

/-- The plaquettes cut the ground space down further than the vertices: the vacuum is admissible
everywhere, but it is no ground state of semions on the projective space. -/
theorem projective_vacuum_not_mem_groundSpace :
    EuclideanSpace.single (signConfig (V := Fin 2) (Γ := Dumbbell.dumbbell) true
        fun _ : Fin 3 => (1 : ℤˣ)) (1 : ℂ) ∉
      projective.groundSpace (signTheory true) (signBraiding true) (bridgeBranching true) := by
  intro h
  simp only [PlaquetteCurves.groundSpace, Submodule.mem_inf, Submodule.mem_iInf,
    LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at h
  have h1 := congrArg (fun z => z.ofLp (signConfig (V := Fin 2) (Γ := Dumbbell.dumbbell) true
    fun _ : Fin 3 => (1 : ℤˣ))) (projective_plaquetteOp_semion.1.symm.trans (h.2 1))
  have hne : signConfig (V := Fin 2) (Γ := Dumbbell.dumbbell) true (fun _ : Fin 3 => (1 : ℤˣ)) ≠
      signConfig true (![-1, 1, 1] : Fin 3 → ℤˣ) := fun e => by
    have := congrArg (fun c => (signTheory true).dartLabel Dumbbell.dumbbell c 0) e
    exact absurd this (by decide)
  simp [hne] at h1

end Signs

section CubeTorus

open SignModel

/-- A branching of the resolved cube of the three-torus. -/
abbrev cubeBranching : {dir : Fin 6 → Fin 12 // CubeTorus.tree.IsBranching dir} :=
  CubeTorus.branching

/-- On the cubic lattice with one cube a square runs along each of its two lattice edges forth
and back, so its strings fix the vacuum, for semions and for the toric code, and so does its
plaquette operator. -/
theorem cubeTorus_plaquetteOp (w : Bool) (p : Fin 3) :
    CubeTorus.squares.plaquetteOp (signTheory w) (signBraiding w) cubeBranching p
        (EuclideanSpace.single (signConfig w fun _ : Fin 6 => (1 : ℤˣ)) 1) =
      EuclideanSpace.single (signConfig w fun _ : Fin 6 => (1 : ℤˣ)) 1 :=
  CubeTorus.plaquetteOp_vacuum w p

/-- The vacuum of the cubic lattice with one cube is a ground state, for semions and for the
toric code: it is admissible and every square fixes it. -/
theorem cubeTorus_vacuum_mem_groundSpace (w : Bool) :
    EuclideanSpace.single (signConfig (V := Fin 4) (Γ := CubeTorus.tree) w
        fun _ : Fin 6 => (1 : ℤˣ)) (1 : ℂ) ∈
      CubeTorus.squares.groundSpace (signTheory w) (signBraiding w) cubeBranching :=
  CubeTorus.vacuum_mem_groundSpace w

end CubeTorus

section Ground

open SignModel DumbbellCurves

/-- The two cellulations on the dumbbell used below satisfy the conditions of a cellulation. -/
theorem isCellulation_dumbbell : bridge.IsCellulation ∧ projective.IsCellulation := by
  refine ⟨⟨fun d => ⟨⟨d, false, true, ⟨0, by revert d; decide +kernel⟩⟩, 0, rfl, rfl,
      fun k hk => absurd hk (Nat.not_lt_zero k), by revert d; decide +kernel⟩, ?_⟩,
    fun d => ⟨⟨d, false, true, ⟨0, by revert d; decide +kernel⟩⟩, 0, rfl, rfl,
      fun k hk => absurd hk (Nat.not_lt_zero k), by revert d; decide +kernel⟩, ?_⟩
  · rw [natCard_pieces_bridge]
    simp
  · rw [natCard_pieces_projective]
    simp

/-- Every sign is its own dual. -/
theorem signs_dual (a : ℤˣ) : ∃ a', ∀ c, Fintype.card ((signTheory true).V a a' c) =
      (if c = (signTheory true).one then 1 else 0) ∧
      Fintype.card ((signTheory true).V a' a c) =
        (if c = (signTheory true).one then 1 else 0) :=
  ⟨a, fun c => by
    have h : (if a * a = c then (1 : ℕ) else 0) = if c = (signTheory true).one then 1 else 0 :=
      if_congr (by rw [Int.units_mul_self]; exact eq_comm) rfl rfl
    exact ⟨(card_V_sign true a a c).trans h, (card_V_sign true a a c).trans h⟩⟩

/-- The semion braiding is nondegenerate. -/
theorem isNondegenerate_semion : (signBraiding true).IsNondegenerate := by
  intro x hx
  obtain rfl : x = -1 := (Int.units_eq_one_or x).resolve_left hx
  refine ⟨-1, 1, fun h => ?_⟩
  have e := congrFun (congrFun h ⟨by decide⟩) ⟨by decide⟩
  erw [Matrix.mul_apply, SignModel.sum_V_sign, dif_pos (by decide), Matrix.one_apply_eq] at e
  change signPhase true (-1) (-1) * signPhase true (-1) (-1) = 1 at e
  rw [signPhase_eq, ← iPow_add, show (phaseExp true (-1) (-1)) + phaseExp true (-1)
      (-1) = 2 by decide, iPow_values.2.2] at e
  norm_num at e

/-- A cellulation that is not regular, with one ball: the ground state of semions is unique,
while the toric code charges, whose braiding is trivial, have two ground states. -/
theorem finrank_groundSpace_projective
    (b : {dir : Fin 3 → Fin 6 // Dumbbell.dumbbell.IsBranching dir}) :
    Module.finrank ℂ (projective.groundSpace (signTheory true) (signBraiding true) b) = 1 ∧
      Module.finrank ℂ (projective.groundSpace (signTheory false) (signBraiding false) b) = 2 := by
  refine ⟨?_, finrank_groundSpace_toric_projective b⟩
  classical
  obtain ⟨K⟩ := nonempty_pointedLift (signBraiding true) signs_dual
  choose r hr hroot using fun v =>
    (CombinatorialMapB.IsBranching.existsUnique_isRoot b.2 projective.trivalent v).exists
  exact K.finrank_groundSpace_eq_one projective b isNondegenerate_semion
    isCellulation_dumbbell.2 hr hroot
    (K.loopOp_column projective b hr hroot)

/-- On the three-torus, cut into one cube, the ground state of semions is unique. -/
theorem finrank_groundSpace_cubeTorus
    (b : {dir : Fin 6 → Fin 12 // CubeTorus.tree.IsBranching dir}) :
    Module.finrank ℂ
      (CubeTorus.squares.groundSpace (signTheory true) (signBraiding true) b) = 1 := by
  classical
  obtain ⟨K⟩ := nonempty_pointedLift (signBraiding true) signs_dual
  choose r hr hroot using fun v =>
    (CombinatorialMapB.IsBranching.existsUnique_isRoot b.2 CubeTorus.squares.trivalent v).exists
  exact K.finrank_groundSpace_eq_one CubeTorus.squares b isNondegenerate_semion
    CubeTorus.isCellulation_squares hr hroot (K.loopOp_column CubeTorus.squares b hr hroot)

/-- A modular theory that is not pointed: with any nondegenerate Fibonacci braiding, and there is
one, the three-torus cut into one cube, the sphere cellulated by the bridge and the projective
space have one ground state each. -/
theorem finrank_groundSpace_fibonacci :
    (∃ B : fibonacci.Braiding, B.IsNondegenerate) ∧
      ∀ B : fibonacci.Braiding, B.IsNondegenerate →
        (∀ b : {dir : Fin 6 → Fin 12 // CubeTorus.tree.IsBranching dir},
          Module.finrank ℂ (CubeTorus.squares.groundSpace fibonacci B b) = 1) ∧
        ∀ b : {dir : Fin 3 → Fin 6 // Dumbbell.dumbbell.IsBranching dir},
          Module.finrank ℂ (bridge.groundSpace fibonacci B b) = 1 ∧
            Module.finrank ℂ (projective.groundSpace fibonacci B b) = 1 := by
  classical
  obtain ⟨B₀, -, hB₀⟩ := FusionTheory.NondegenerateTest.exists_isNondegenerate_fibonacci
  have key : ∀ {D V E F P : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
      [Fintype E] [DecidableEq E] [Fintype P] {Γ : CombinatorialMapB D V E F}
      (L : PlaquetteCurves Γ P), L.IsCellulation → ∀ B : fibonacci.Braiding, B.IsNondegenerate →
        ∀ b : {dir : E → D // Γ.IsBranching dir},
          Module.finrank ℂ (L.groundSpace fibonacci B b) = 1 :=
    fun L hL B hB b => Modular.finrank_groundSpace_eq_one_of_nets
      (fun p s => Modular.loopOp_mul_admissibleProjection_eq (L := L) (b := b) (B := B)
        L.trivalent p s)
      (fun lab _ _ hd => Modular.netOperator_mul_netOperator L lab B L.trivalent b hd)
      (fun lab => Modular.netOperator_none L lab B L.trivalent b)
      (fun p s t => Modular.netOperator_mul_eq_sum B (p₀ := p) fun _ => decide_eq_true_iff)
      (Modular.sum_trace_netOperator_all_eq hB hL)
  exact ⟨⟨B₀, hB₀⟩, fun B hB => ⟨key _ CubeTorus.isCellulation_squares B hB,
    fun b => ⟨key _ isCellulation_dumbbell.1 B hB b,
      key _ isCellulation_dumbbell.2 B hB b⟩⟩⟩

end Ground

section Bare

open CombinatorialMapB.Dumbbell SignModel

/-- With no plaquette the ground space is not everything: a bridge labelled by a charge between
two vacuum loops is no ground state. -/
theorem groundSpace_bare_ne_top :
    bareDumbbell.groundSpace (signTheory false) (signBraiding false) dumbbellBranching ≠ ⊤ := by
  intro h
  have hl : ∀ x, ((signTheory false).vertexProj dumbbell dumbbellBranching 0) x = x := fun x => by
    have hx : x ∈ bareDumbbell.groundSpace (signTheory false) (signBraiding false)
        dumbbellBranching := h ▸ Submodule.mem_top
    simp only [PlaquetteCurves.groundSpace, Submodule.mem_inf, Submodule.mem_iInf,
      LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hx
    exact hx.1 0
  let c := signConfig (V := Fin 2) (Γ := dumbbell) false ![1, -1, 1]
  have h0 : ¬ (signTheory false).IsAdmissibleAt dumbbell dumbbellBranching.1 c 0 := by
    intro ha
    obtain ⟨z, hz⟩ := ha 1 (by decide) (Or.inl (by decide))
    rw [isStateAt_signConfig dumbbellBranching false _ (by decide)] at hz
    exact absurd hz.2 (by decide)
  have h1 := congrArg (fun x => x.ofLp c) (hl (EuclideanSpace.single c 1))
  simp [vertexProj, Matrix.mulVec_diagonal, h0] at h1

/-- With no plaquette every configuration that both vertices admit is a ground state, so the
ground space there is no smaller than their span. -/
theorem single_mem_groundSpace_bare
    (c : (x : Fin 3 ⊕ Fin 2) → (signTheory false).SiteBasis dumbbell x)
    (hc : ∀ v, (signTheory false).IsAdmissibleAt dumbbell dumbbellBranching.1 c v) :
    EuclideanSpace.single c 1 ∈
      bareDumbbell.groundSpace (signTheory false) (signBraiding false) dumbbellBranching := by
  simp only [PlaquetteCurves.groundSpace, Submodule.mem_inf, Submodule.mem_iInf,
    LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
  refine ⟨fun v => ?_, fun p => p.elim⟩
  ext c'
  rcases eq_or_ne c' c with rfl | h
  · simp [vertexProj, Matrix.mulVec_diagonal, hc v]
  · simp [vertexProj, Matrix.mulVec_diagonal, h]

/-- All edges of the dumbbell at the vacuum is such a configuration. -/
theorem vacuum_isAdmissibleAt_bare (v : Fin 2) :
    (signTheory false).IsAdmissibleAt dumbbell dumbbellBranching.1
      (signConfig (V := Fin 2) (Γ := dumbbell) false ![1, 1, 1]) v := by
  intro r _ h
  have hr : dumbbell.IsRoot dumbbellBranching.1 r := by
    rcases h with h | h
    · exact h
    · revert v r
      decide +kernel
  refine ⟨_, (isStateAt_signConfig dumbbellBranching false _ hr _).2 ⟨rfl, ?_⟩⟩
  have h1 : ∀ i : Fin 3, (![1, 1, 1] : Fin 3 → ℤˣ) i = 1 := by decide
  simp only [h1, one_mul]

end Bare

section Starts

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}
  {P : Type*} [Fintype P] (L : PlaquetteCurves Γ P) {T : FusionTheory M} (B : T.Braiding)
  (hT : IsPointed T) (b : {dir : E → D // Γ.IsBranching dir})
  {start' : P → Γ.SidePoint L.mid L.corner} (hmid : ∀ p, (start' p).2.1 = false)
  (hon : ∀ p, ∃ n, L.next^[n] (L.start p) = start' p ∨ L.next^[n] (L.start p) = L.chord (start' p))

include hT

/-- The start of a curve and the sense in which it runs from there are harmless: from any middle
points of the same curves, a pointed theory gets the same plaquette operators on admissible
vectors and the same ground space. -/
theorem plaquetteOp_start_eq :
    (∀ p w, (∀ v, T.vertexProj Γ b v w = w) →
        (L.restart start' hmid hon).plaquetteOp T B b p w = L.plaquetteOp T B b p w) ∧
      (L.restart start' hmid hon).groundSpace T B b = L.groundSpace T B b :=
  ⟨fun p _ hw => L.plaquetteOp_restart hmid hon B hT b p hw,
    L.groundSpace_restart hmid hon B hT b⟩

omit hT [Fintype P] in
/-- For every braided theory a start may be moved along its curve: the plaquette operators on
admissible vectors and the ground space stay the same. -/
theorem plaquetteOp_start_forward (hfwd : ∀ p, ∃ n, L.next^[n] (L.start p) = start' p) :
    (∀ p w, (∀ v, T.vertexProj Γ b v w = w) →
        (L.restart start' hmid fun p => (hfwd p).imp fun _ => Or.inl).plaquetteOp T B b p w =
          L.plaquetteOp T B b p w) ∧
      (L.restart start' hmid fun p => (hfwd p).imp fun _ => Or.inl).groundSpace T B b =
        L.groundSpace T B b :=
  (Modular.plaquetteOp_restart_forward L B b hmid hfwd).2

end Starts

section Projections

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P) {T : FusionTheory M} (B : T.Braiding)
  (b : {dir : E → D // Γ.IsBranching dir})

/-- For every braided theory, degenerate or not, on the vectors that every vertex admits the
plaquette operators are commuting orthogonal projections onto admissible vectors, on any system
of curves. -/
theorem plaquetteOp_commuting_projections
    {x y : EuclideanSpace ℂ ((z : E ⊕ V) → T.SiteBasis Γ z)}
    (hx : ∀ v, T.vertexProj Γ b v x = x) (hy : ∀ v, T.vertexProj Γ b v y = y) (p : P) :
    (∀ v, T.vertexProj Γ b v (L.plaquetteOp T B b p x) = L.plaquetteOp T B b p x) ∧
      inner ℂ (L.plaquetteOp T B b p x) y = inner ℂ x (L.plaquetteOp T B b p y) ∧
      L.plaquetteOp T B b p (L.plaquetteOp T B b p x) = L.plaquetteOp T B b p x ∧
      ∀ q, L.plaquetteOp T B b p (L.plaquetteOp T B b q x) =
        L.plaquetteOp T B b q (L.plaquetteOp T B b p x) := by
  classical
  obtain ⟨-, -, hAB, h⟩ := Modular.commuting_projections_of_nets
    (fun p s => Modular.loopOp_mul_admissibleProjection_eq (L := L) (b := b) (B := B)
      L.trivalent p s)
    (fun lab _ _ hd => Modular.netOperator_mul_netOperator L lab B L.trivalent b hd)
    (fun p s t => Modular.netOperator_mul_eq_sum (L := L) (b := b) (s := s) (t := t)
      B (p₀ := p) (act := fun q => decide (q = p)) fun _ => decide_eq_true_iff)
    (fun p x => L.norm_plaquetteOp_apply_le B b p x)
  exact ⟨fun v => (congrArg (fun f => f x) (hAB v p).eq).trans
    (congrArg (L.plaquetteOp T B b p) (hx v)), h x y hx hy p⟩

/-- The empty string: for every braided theory a string with the vacuum as label, along any curve,
changes no vector that every vertex admits. -/
theorem loopOp_vacuum {x : EuclideanSpace ℂ ((z : E ⊕ V) → T.SiteBasis Γ z)}
    (hx : ∀ v, T.vertexProj Γ b v x = x) (p : P) : L.loopOp T B b p T.one x = x :=
  Modular.loopOp_one_apply B b L p hx

/-- Strings fuse: on the vectors that every vertex admits, two strings along one curve are the sum
of the strings with the labels in the product of the two, each as often as it occurs there, and
strings along the curves of two plaquettes commute. -/
theorem loopOp_fusion {x : EuclideanSpace ℂ ((z : E ⊕ V) → T.SiteBasis Γ z)}
    (hx : ∀ v, T.vertexProj Γ b v x = x) (p : P) (s t : M) :
    L.loopOp T B b p s (L.loopOp T B b p t x) =
        ∑ u, (Fintype.card (T.V s t u) : ℂ) • L.loopOp T B b p u x ∧
      ∀ q, q ≠ p → L.loopOp T B b p s (L.loopOp T B b q t x) =
        L.loopOp T B b q t (L.loopOp T B b p s x) := by
  classical
  have hb := fun p s => Modular.loopOp_mul_admissibleProjection_eq (L := L) (b := b) (B := B)
    L.trivalent p s
  have hx' := (Modular.admissibleProjection_apply_eq_iff T b x).2 hx
  constructor
  · have h := LinearMap.congr_fun (Modular.loopOp_mul_loopOp_eq_sum L.trivalent hb
      (fun p s t => Modular.netOperator_mul_eq_sum (L := L) (b := b) (s := s) (t := t)
        B (p₀ := p) (act := fun q => decide (q = p)) fun _ => decide_eq_true_iff) p s t) x
    simpa [Module.End.mul_apply, hx'] using h
  · intro q hq
    have h := LinearMap.congr_fun (Modular.loopOp_mul_loopOp_comm L.trivalent hb
      (fun lab _ _ hd => Modular.netOperator_mul_netOperator L lab B L.trivalent b hd)
      hq.symm s t) x
    simpa [Module.End.mul_apply, hx'] using h

/-- A ground state absorbs the boundary of a plaquette: a string with label `s` along it multiplies
the state by the quantum dimension of `s`, the value of a free loop. -/
theorem loopOp_of_mem_groundSpace {w : EuclideanSpace ℂ ((z : E ⊕ V) → T.SiteBasis Γ z)}
    (hw : w ∈ L.groundSpace T B b) (p : P) (s : M) :
    L.loopOp T B b p s w = (T.qdim s : ℂ) • w := by
  simp only [PlaquetteCurves.groundSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero, ContinuousLinearMap.coe_coe] at hw
  conv_lhs => rw [← hw.2 p]
  conv_rhs => rw [← hw.2 p]
  simp only [PlaquetteCurves.plaquetteOp, smul_apply, _root_.sum_apply, map_smul, map_sum,
    (loopOp_fusion L B b hw.1 p s _).1]
  rw [smul_comm]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_smul]
  have h : ((∑ t, (Fintype.card (T.V s t u) : ℝ) * T.qdim t : ℝ) : ℂ) = T.qdim s * T.qdim u := by
    rw [T.sum_card_V_middle_mul_qdim, Complex.ofReal_mul]
  rw [← Finset.mul_sum, ← h]
  push_cast
  simp only [mul_comm]

/-- A passage against the branching of an edge undoes a passage along it on the junctions of
each pair of labels of the segments behind and ahead of the crossing. -/
theorem passMatrix_inverse (above : Bool) {s U W : M} (l₁ l : Σ X, T.V s X U × T.V s X W) :
    (passMatrix T B s true above * passMatrix T B s false above)
        (⟨s, l₁.1, U, l₁.2.1⟩, ⟨s, l₁.1, W, l₁.2.2⟩) (⟨s, l.1, U, l.2.1⟩, ⟨s, l.1, W, l.2.2⟩) =
      if l₁ = l then 1 else 0 :=
  passMatrix_down_mul_up T B above l₁ l

/-- On an edge labelled by the vacuum a passage along the branching is the exchange of the two ends
of the string, in the bases of the splittings of the new label. -/
theorem passMatrix_vacuum (above : Bool) {s X : M} (ψ ψ' : T.V s s X) :
    passMatrix T B s false above (⟨s, s, X, ψ'⟩, ⟨s, s, X, ψ⟩)
        (⟨s, T.one, s, T.unitL s⟩, ⟨s, T.one, s, T.unitL s⟩) =
      if above then B.R s s X ψ ψ' else star (B.R s s X ψ' ψ) := by
  refine (Modular.passMatrix_forward (B := B) above (T.unitL s) (T.unitL s) ψ' ψ).trans ?_
  have h (ξ ξ' : T.V s s X) : ∑ η : T.V X T.one X,
      star (T.F s s T.one X ⟨X, ξ, η⟩ ⟨s, ψ, T.unitL s⟩) * crossingCoeff B above s s X ξ ξ' *
        T.F s s T.one X ⟨X, ξ', η⟩ ⟨s, ψ', T.unitL s⟩ =
      if ξ = ψ then if ξ' = ψ' then crossingCoeff B above s s X ξ ξ' else 0 else 0 := by
    rw [Fintype.sum_eq_single (T.unitL X) fun η hη => absurd (T.unitL_unique X η) hη,
      F_vacuum_right, F_vacuum_right]
    split_ifs <;> simp
  rw [passCoeff, Fintype.sum_eq_single X]
  · simp only [h, Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mem_univ,
      if_true]
    cases above <;> simp [crossingCoeff]
  · intro e he
    have : IsEmpty (T.V e T.one X) := ⟨fun η => he (T.vacuum_right e X η)⟩
    simp

/-- The three-dimensional representation of the tetrahedral group occurs twice in its square. The
exchange takes the first splitting to `-i` times the second one, the second one to `i` times the
first. -/
theorem passMatrix_tetrahedral :
    passMatrix Tetrahedral.family.theory Tetrahedral.family.braiding none false true
      (⟨none, none, none, false⟩, ⟨none, none, none, true⟩)
      (⟨none, some 0, none, ()⟩, ⟨none, some 0, none, ()⟩) = -Complex.I :=
  (passMatrix_vacuum Tetrahedral.family.braiding true (s := none) (X := none) true false).trans
    Tetrahedral.R_true_false

/-- F-symbols that are not real. The end of a string with the three-dimensional representation of
the tetrahedral group passes an edge, and the label of the segment it passes changes from a
character to the three-dimensional representation: the phase is the conjugate of a third root of
unity. -/
theorem passMatrix_tetrahedral_character :
    passMatrix Tetrahedral.family.theory Tetrahedral.family.braiding none false true
        (⟨none, none, none, true⟩, ⟨none, some 1, none, ()⟩)
        (⟨none, none, some 1, ()⟩, ⟨none, none, none, true⟩) =
      (ZMod.toCircle (-1 : ZMod 3) : ℂ) / √3 :=
  Tetrahedral.passMatrix_character

end Projections

end LatticeConjectures.WalkerWangCurvesTest
