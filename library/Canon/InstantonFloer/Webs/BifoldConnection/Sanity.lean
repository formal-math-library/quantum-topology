/-
Tests for bifold bundles, connections, spin lifts and markings.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic
import Canon.InstantonFloer.Webs.Bifold.Sanity
import Canon.InstantonFloer.Webs.BifoldConnection
import Canon.InstantonFloer.Webs.BifoldConnection.Witnesses.Arc
import Canon.InstantonFloer.Webs.BifoldConnection.Witnesses.Lifts
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Compatible
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Kink
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Marking
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.VertexAction
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Refinement
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.SmallCharts
import Canon.Lemmas.GaugeAnalysis.EmptyWebFlat
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.FlatClass
import Canon.Lemmas.GaugeAnalysis.MarkedExamples.Compatible
import Canon.Lemmas.GaugeAnalysis.MarkedExamples.Pairs
import Canon.Lemmas.GaugeAnalysis.Marking.DualMarking
import Canon.Lemmas.GaugeAnalysis.Marking.FrameLift
import Canon.Lemmas.GaugeAnalysis.Marking.LinePairs
import Canon.Lemmas.GaugeAnalysis.Marking.Meridian
import Canon.Lemmas.GaugeAnalysis.Marking.NoLift
import Canon.Lemmas.GaugeAnalysis.Marking.PlaneFrame
import Canon.Lemmas.GaugeAnalysis.Marking.Transport
import Canon.Lemmas.GaugeAnalysis.StrongMarking.Vertex
import Canon.Lemmas.GaugeAnalysis.WebConnection
import Canon.Lemmas.GaugeAnalysis.WebsExamples.FoldMarking
import Canon.Lemmas.GaugeAnalysis.WebsExamples.OnceDifferentiable
import Canon.Lemmas.GaugeAnalysis.WebsExamples.ShearModel
import Canon.Lemmas.GaugeAnalysis.WebsExamples.ShearTwoForm
import Canon.Lemmas.GaugeAnalysis.WebsProbes.KinkGauge
import Canon.Lemmas.GaugeAnalysis.WebsProbes.SharpValues
import Canon.Lemmas.InstantonFloer.Webs.Marking.Groupoid
import Canon.Lemmas.InstantonFloer.Webs.VertexModel
import Canon.Lemmas.Supplements.StrongMarking.Hopf

/-!
# Tests for bifold connections with marking

Quaternions lie over rotations two to one, and `spinValue` inverts the differential of this map.
Space has the trivial bundle; along a singular line the fibre must turn by a half turn, and that
bundle has the product connection and the invariant forms of that turn.  At a vertex the Klein
four-group acts on the fibre by its three half turns, with the product connection.

The trivial bundle has one lift over space and two off a line, one of them with monodromy `-1`,
which is a marking by the line.  The bundle of odd degree on the circle times the sphere has no
lift and is marked by a circle.  Lifts are over open sets, a set that marks is a submanifold of
codimension two off the singular set, where it may end, and the monodromy is asked round each part
of it.  Two markings can differ on one connection, and an isomorphism of marked connections has an
inverse and a direction.

Marked connections are bifold connections with an isomorphism from a given marking bundle, and every
bundle over an open region is given by such a submanifold.  Marking data that cover a vertex, or a
Hopf link joined by an arc, are strong: the automorphisms of the product connection at a vertex are
the four-group, and once it is marked there is only the identity.  The Hopf link has one flat marked
connection.

Connections, forms, changes of frames and isomorphisms are smooth, not just continuous, the law
of change of charts takes the Jacobian and not its transpose, and a quaternion lies over a rotation
by conjugation from the left.  Connections and forms are determined by their components on the
charts.
-/

noncomputable section

namespace InstantonWeb

open scoped Manifold ContDiff Matrix Quaternion Topology
open Set Filter

namespace BifoldConnectionSanity

open FlatModel BifoldSanity

attribute [local simp] unitI_re unitI_imI unitI_imJ unitI_imK im_re im_imI im_imJ im_imK spin_re
  spin_imI spin_imJ spin_imK

/-- The half turn about the axis `0`. -/
def halfTurn : End3 := ofMatrix (Matrix.diagonal ![1, -1, -1])

/-- The generator of the rotations about the axis `1`. -/
def generator' : End3 := ofMatrix !![0, 0, 1; 0, 0, 0; -1, 0, 0]

theorem halfTurn_mul_self : halfTurn * halfTurn = 1 := by
  rw [halfTurn, ofMatrix, ← map_mul, Matrix.diagonal_mul_diagonal,
    show (fun i => ![(1 : ℝ), -1, -1] i * ![1, -1, -1] i) = fun _ => 1 from
      funext fun i => by fin_cases i <;> simp, Matrix.diagonal_one, map_one]

theorem halfTurn_ne_one : halfTurn ≠ 1 := fun h => by
  have := congrArg (fun a : End3 => a (EuclideanSpace.single 1 1) 1) h
  simp [halfTurn, ofMatrix_apply, Fin.sum_univ_three] at this
  linarith

theorem isRotation_halfTurn : IsRotation halfTurn := by
  refine ⟨?_, ?_⟩
  · rw [halfTurn, ofMatrix, ← map_star, ← map_mul, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    rw [show (fun i => star ![(1 : ℝ), -1, -1] i * ![1, -1, -1] i) = fun _ => 1 from
      funext fun i => by fin_cases i <;> simp, Matrix.diagonal_one, map_one]
  · rw [ContinuousLinearMap.det, halfTurn, ofMatrix, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      Matrix.toEuclideanLin_eq_toLin, LinearMap.det_toLin, Matrix.det_diagonal]
    simp [Fin.prod_univ_three]

/-- A reflection is no rotation. -/
theorem not_isRotation_reflection :
    ¬ IsRotation (ofMatrix (Matrix.diagonal ![-1, 1, 1])) := by
  rintro ⟨-, h⟩
  rw [ContinuousLinearMap.det, ofMatrix, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      Matrix.toEuclideanLin_eq_toLin, LinearMap.det_toLin, Matrix.det_diagonal] at h
  simp [Fin.prod_univ_three] at h
  norm_num [Matrix.cons_val] at h

theorem star_generator' : star generator' = -generator' := by
  rw [generator', ofMatrix, ← map_star, ← map_neg]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.star_eq_conjTranspose]

theorem neg_mul_end (a b : End3) : -a * b = -(a * b) := neg_mul a b

theorem generator_commute : generator * halfTurn = halfTurn * generator := by
  rw [generator, halfTurn, ofMatrix, ofMatrix, ← map_mul, ← map_mul]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

theorem generator'_not_commute : generator' * halfTurn ≠ halfTurn * generator' := fun h => by
  have := congrArg (fun a : End3 => a (EuclideanSpace.single 2 1) 0) h
  simp [generator', halfTurn, ofMatrix_apply, Fin.sum_univ_three] at this
  linarith

/-! ### Quaternions over rotations -/

/-- The imaginary unit lies over the half turn about the axis `0`, and so does its opposite. -/
theorem liftsRotation_halfTurn :
    LiftsRotation unitI halfTurn ∧ LiftsRotation (-unitI) halfTurn ∧
      ¬ LiftsRotation 1 halfTurn := by
  have hn : ‖unitI‖ = 1 := by
    have h := Quaternion.normSq_eq_norm_mul_self unitI
    rw [Quaternion.normSq_def'] at h
    simp at h
    nlinarith [norm_nonneg unitI]
  have key : ∀ v, imQuaternion (halfTurn v) = unitI * imQuaternion v * star unitI := fun v => by
    ext <;> simp [halfTurn, ofMatrix_apply, Fin.sum_univ_three,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  refine ⟨⟨hn, key⟩, ⟨by rw [norm_neg]; exact hn, fun v => by rw [key v]; simp⟩, fun h => ?_⟩
  have := congrArg (fun q : ℍ[ℝ] => q.imJ) (h.2 (EuclideanSpace.single 1 1))
  simp only [star_one, one_mul, mul_one] at this
  simp [halfTurn, ofMatrix_apply] at this
  linarith

/-- Only `1` and `-1` lie over the identity. -/
theorem eq_or_neg_of_liftsRotation_one {q : ℍ[ℝ]} (h : LiftsRotation q 1) : q = 1 ∨ q = -1 := by
  obtain ⟨hn, hv⟩ := h
  have hs : star q * q = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hn]
    simp
  have comm : ∀ v, q * imQuaternion v = imQuaternion v * q := fun v => by
    have := congrArg (fun a : ℍ[ℝ] => a * q) (hv v)
    simp only [mul_assoc, hs, mul_one, one_apply_eq_self] at this
    exact this.symm
  have e1 := comm (EuclideanSpace.single 0 1)
  have e2 := comm (EuclideanSpace.single 1 1)
  have a1 := congrArg (fun a : ℍ[ℝ] => a.imJ) e1
  have a2 := congrArg (fun a : ℍ[ℝ] => a.imK) e1
  have a3 := congrArg (fun a : ℍ[ℝ] => a.imK) e2
  simp [Quaternion.imJ_mul, Quaternion.imK_mul] at a1 a2 a3
  have hsq := Quaternion.normSq_eq_norm_mul_self q
  rw [hn, Quaternion.normSq_def'] at hsq
  have hI : q.imI = 0 := by linarith
  have hJ : q.imJ = 0 := by linarith
  have hK : q.imK = 0 := by linarith
  rw [hI, hJ, hK] at hsq
  have hre : (q.re - 1) * (q.re + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.1 hre with h' | h'
  · exact Or.inl (by ext <;> simp [hI, hJ, hK]; linarith)
  · exact Or.inr (by ext <;> simp [hI, hJ, hK]; linarith)

/-- The element of `so(3)` of the cross product with `(a, b, c)`. -/
def cross (a b c : ℝ) : End3 := ofMatrix !![0, -c, b; c, 0, -a; -b, a, 0]

/-- Half the vector of an element of `so(3)` acts on imaginary quaternions by the commutator. -/
theorem spinValue_commutator (a b c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    imQuaternion (cross a b c v) =
      spinValue (cross a b c) * imQuaternion v - imQuaternion v * spinValue (cross a b c) := by
  ext <;> simp [cross, ofMatrix_apply, Fin.sum_univ_three, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

/-- The generators of the rotations about two axes are orthonormal. -/
theorem innerEnd_generator :
    innerEnd generator generator = 1 ∧ innerEnd generator generator' = 0 := by
  simp [innerEnd, generator, generator', PiLp.inner_apply, ofMatrix_apply, Fin.sum_univ_three,
    EuclideanSpace.norm_sq_eq]

/-! ### The trivial bundle of space -/

theorem jacobian_of_eventuallyEq_id {ψ : Coord 3 → Coord 3} {r : Coord 3} (e : ψ =ᶠ[𝓝 r] id) :
    jacobian ψ r = 1 := by
  rw [← jacobian_id r]
  ext a b
  simp [jacobian, e.fderiv_eq]

/-- A field of elements of `so(3)` along the coordinate `0`, smooth, is a connection of the trivial
bundle. -/
theorem isConnection_trivialBundle {f : Coord 3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    trivialBundle.IsConnection fun _ x μ => if μ = 0 then f x • generator else 0 := by
  refine ⟨fun i μ => ?_, fun i x hx => absurd (mem_univ _) hx, fun i x μ => ?_, ?_⟩
  · by_cases h : μ = 0
    · simp only [h, if_true]
      exact (hf.smul contDiff_const).contDiffOn
    · simp only [h, if_false]
      exact contDiffOn_const
  · dsimp only
    split_ifs
    · rw [star_smul, star_generator, star_trivial, smul_neg]
    · rw [star_zero_end, neg_zero]
  · intro i j U ψ hl r hr _ μ
    obtain ⟨e, he⟩ := smoothAtlas_lift hl hr
    fin_cases μ <;>
      simp [jacobian_of_eventuallyEq_id e, he, trivialBundle, pderiv, Matrix.one_apply,
        zero_smul_end]

/-- Components outside `so(3)` are no connection. -/
theorem not_isConnection_symmetric :
    ¬ trivialBundle.IsConnection fun _ _ _ => 1 := fun h => by
  have := congrArg (fun a : End3 => a (EuclideanSpace.single 0 1) 0) (h.2.2.1 () 0 0)
  simp at this
  linarith

/-- The rotation by `x 0` about the axis `0` carries the product connection to the connection
`-J dx₀`. -/
theorem carries_rotation :
    Carries (A := smoothAtlas 3) (fun _ x => rotation (x 0)) (fun _ _ _ => 0)
      fun _ _ μ => if μ = 0 then -generator else 0 := by
  intro i x _ μ
  have hd : pderiv μ (fun y : Coord 3 => rotation (y 0)) x =
      (EuclideanSpace.single μ (1 : ℝ) : Coord 3) 0 • (generator * rotation (x 0)) := by
    have h := (hasDerivAt_rotation (x 0)).hasFDerivAt.comp x
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
    rw [pderiv, show (fun y : Coord 3 => rotation (y 0)) = _ from rfl]
    erw [h.fderiv]
    simp [ite_smul, zero_smul_end]
  rw [hd]
  fin_cases μ <;> simp [neg_mul_end, zero_smul_end]

/-- Two quaternions over one rotation differ by a sign. -/
theorem eq_or_neg_of_liftsRotation {q q' : ℍ[ℝ]} {h : End3} (hq : LiftsRotation q h)
    (hq' : LiftsRotation q' h) : q = q' ∨ q = -q' := by
  have hs : star q' * q' = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hq'.1]
    simp
  have hs' : q' * star q' = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hq'.1]
    simp
  have hn : LiftsRotation (star q' * q) 1 := by
    refine ⟨by rw [norm_mul, norm_star, hq'.1, hq.1, one_mul], fun v => ?_⟩
    rw [star_mul, star_star, show star q' * q * imQuaternion v * (star q * q') =
      star q' * (q * imQuaternion v * star q) * q' by simp only [mul_assoc], ← hq.2 v, hq'.2 v]
    simp [← mul_assoc, hs]
    simp [mul_assoc, hs]
  rcases eq_or_neg_of_liftsRotation_one hn with e | e <;>
    [left; right] <;>
    · have := congrArg (q' * ·) e
      simpa [← mul_assoc, hs'] using this

/-- In any lift the change from a point of a piece to itself is `1`. -/
theorem lift_self_of_mem {S : Set (Coord 3)} {A : BifoldAtlas 3 𝓘(ℝ, Coord 3) (Coord 3) S}
    {P : BifoldBundle A}
    {R : Set (Coord 3)} (L : SpinLift P R) :
    ∀ p ∈ L.pieces, ∀ x ∈ p.2, L.lift p p x x = 1 := fun p hp x hx => by
  have hne : L.lift p p x x ≠ 0 := fun h0 => by
    have := (L.liftsRotation p hp p hp x hx x hx rfl).1
    simp [h0] at this
  exact mul_right_cancel₀ hne
    (by rw [L.lift_comp p hp p hp p hp x hx x hx x hx rfl rfl, one_mul])

/-- The complement of the line is connected. -/
theorem isPreconnected_offAxis :
    IsPreconnected {x : Coord 3 | ¬ (x 1 = 0 ∧ x 2 = 0)} := by
  have e : {x : Coord 3 | ¬ (x 1 = 0 ∧ x 2 = 0)} = toPlane.symm '' (univ ×ˢ {0}ᶜ) := by
    rw [Homeomorph.image_symm]
    ext x
    simp [toPlane, Complex.ext_iff, Complex.equivRealProdCLM_symm_apply]
  rw [e]
  exact (isPreconnected_univ.prod (isConnected_compl_singleton_of_one_lt_rank
    (by simp [Complex.rank_real_complex]) 0).isPreconnected).image _
      toPlane.symm.continuous.continuousOn

/-! ### Two charts -/

/-- Minus the identity of three-space reverses orientation. -/
theorem det_neg_one : (-1 : End3).det = -1 := by
  show LinearMap.det ((-1 : End3) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = -1
  rw [show ((-1 : End3) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      (-1 : ℝ) • LinearMap.id from LinearMap.ext fun v => by simp, LinearMap.det_smul,
    LinearMap.det_id, finrank_euclideanSpace_fin]
  norm_num

/-- No change of frames is minus the identity: the fibres are oriented, and in dimension three
that map reverses orientation. -/
theorem transition_ne_neg_one (P : BifoldBundle doubleAtlas) :
    P.transition false true 0 0 ≠ -1 := fun e => by
  have h := (P.isRotation false true 0 0 ⟨mem_univ _, isFree_empty _⟩
    ⟨mem_univ _, isFree_empty _⟩ rfl).2
  rw [e, det_neg_one] at h
  norm_num at h

/-- A change of frames by `g` turns the components `B` into `g B g⁻¹ - (dg) g⁻¹`. -/
theorem isConnection_change : changeBundle.IsConnection changeForm := by
  refine ⟨fun i μ => contDiffOn_const, fun i x hx => absurd (mem_univ _) hx, fun i x μ => ?_, ?_⟩
  · unfold changeForm
    split_ifs
    · rw [star_smul, star_generator, star_trivial, smul_neg]
    · rw [star_zero_end, neg_zero]
  intro i j U ψ hl r hr _ μ
  have hψ : ψ =ᶠ[𝓝 r] id := by
    filter_upwards [hl.1.mem_nhds hr] with q hq
    exact hl.2.2.2.2 q hq
  have hd : pderiv μ (fun t : Coord 3 => changeBundle.transition i j t (ψ t)) r =
      ((weight j - weight i) * (EuclideanSpace.single μ (1 : ℝ) : Coord 3) 0) •
        (generator * rotation ((weight j - weight i) * r 0)) := by
    have h := (hasDerivAt_rotation ((weight j - weight i) * r 0)).hasFDerivAt.comp r
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.const_mul (weight j - weight i))
    rw [pderiv]
    erw [h.fderiv]
    simp [zero_smul_end]
  rw [hd, jacobian_of_eventuallyEq_id hψ]
  refine ContinuousLinearMap.ext fun v => ?_
  have hc := DFunLike.congr_fun (generator_rotation ((weight j - weight i) * r 0)) v
  simp only [mul_apply_eq_comp] at hc
  fin_cases μ <;>
    simp [changeBundle, changeForm, Matrix.one_apply, hc, Fin.sum_univ_three, zero_smul_end,
      smul_zero_end] <;> module

/-- Frames that turn against each other see no common connection with components zero: `-dg` must
be made up. -/
theorem not_isConnection_change_zero : ¬ changeBundle.IsConnection fun _ _ _ => 0 := by
  intro h
  have hl : doubleAtlas.IsLift false true univ id :=
    ⟨isOpen_univ, subset_rfl, fun _ _ => mem_univ _, contDiffOn_id, fun _ _ => rfl⟩
  have e := h.2.2.2 false true univ id hl 0 (mem_univ _) (isFree_empty _) 0
  have hd : pderiv (0 : Fin 3) (fun t : Coord 3 => changeBundle.transition false true t (id t)) 0 =
      generator := by
    have hh := (hasDerivAt_rotation
      ((weight true - weight false) * (0 : Coord 3) 0)).hasFDerivAt.comp
      (0 : Coord 3) ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.const_mul
        (weight true - weight false))
    rw [pderiv]
    erw [hh.fderiv]
    simp [weight, rotation_zero]
  rw [hd] at e
  simp [smul_zero_end] at e
  have := congrArg (fun a : End3 => a (EuclideanSpace.single 1 1) 2) e
  simp [generator, ofMatrix_apply, Fin.sum_univ_three] at this

/-! ### The bundle along a singular line -/

open Classical in
/-- The bundle along the singular line: the frames at the two points over a regular point differ
by the half turn. -/
def lineBundle : BifoldBundle lineAtlas where
  transition _ _ x y := if y = x then 1 else halfTurn
  isRotation _ _ _ _ _ _ _ := by
    split_ifs
    · exact isRotation_one
    · exact isRotation_halfTurn
  transition_self _ _ _ := if_pos rfl
  transition_comp i j l x y z hx hy hz h1 h2 := by
    by_cases e1 : y = x
    · subst e1
      simp
    · by_cases e2 : z = y
      · subst e2
        simp
      · have a := ((square_eq_iff x y).1 h1).resolve_left e1
        have b := ((square_eq_iff y z).1 h2).resolve_left e2
        have : z = x := by
          rw [b, a]
          exact coord_ext fun k => by fin_cases k <;> simp [turn]
        simp [e1, e2, this, Ne.symm e1, halfTurn_mul_self]
  exists_extension i j U ψ hl := by
    refine ⟨fun r => ofMatrix (jacobian ψ r), ?_, fun r hr hf => ?_⟩
    · have hj : ∀ a b, ContDiffOn ℝ ∞ (fun r => jacobian ψ r a b) U := fun a b =>
        (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp_contDiffOn
          ((hl.2.2.2.1.fderiv_of_isOpen hl.1 le_rfl).clm_apply contDiffOn_const)
      have e : (fun r => ofMatrix (jacobian ψ r)) = fun r =>
          ∑ a, ∑ b, jacobian ψ r a b • ofMatrix (Matrix.single a b 1) := funext fun r => by
        conv_lhs => rw [Matrix.matrix_eq_sum_single (jacobian ψ r)]
        simp only [ofMatrix, map_sum, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
      rw [e]
      exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => (hj a b).smul contDiffOn_const
    · have hf' := (isFree_edge_iff r).1 hf
      have hne : signAct turn r ≠ r := fun e => hf'
        ⟨by have := congrArg (fun y : Coord 3 => y 1) e; simp [turn] at this; linarith,
          by have := congrArg (fun y : Coord 3 => y 2) e; simp [turn] at this; linarith⟩
      have hl' : lineAtlas.IsLift () () U ψ := hl
      rcases lineAtlas_lift_eventually hl' hr hf' with e | e
      · have he : ψ r = r := e.eq_of_nhds
        simp only [he, if_true, jacobian_of_eventuallyEq_id e, ofMatrix, map_one]
      · have he : ψ r = signAct turn r := e.eq_of_nhds
        have hj : jacobian ψ r = Matrix.diagonal ![1, -1, -1] := by
          rw [← jacobian_turn r]
          ext a b
          simp [jacobian, e.fderiv_eq]
        simp only [he, hne, if_false, hj, halfTurn]
  nontrivial_action i x hx s hs h1 hsx _ U h hU hxU hc hr := by
    have : s = turn := (mem_signGroup_edge.1 hs).resolve_left h1
    subst this
    have e : EqOn h (fun _ => halfTurn) U := by
      refine Set.EqOn.of_subset_closure (s := U ∩ {r : Coord 3 | ¬ (r 1 = 0 ∧ r 2 = 0)})
        (fun q hq => ?_) hc continuousOn_const inter_subset_left
        (hU.inter_closure.trans' (by rw [dense_offAxis.closure_eq]; simp))
      rw [hr q hq.1 ((lineAtlas_isRegularPoint q).2 hq.2), if_neg fun e => hq.2 ?_]
      exact ⟨by have := congrArg (fun y : Coord 3 => y 1) e; simp [turn] at this; linarith,
        by have := congrArg (fun y : Coord 3 => y 2) e; simp [turn] at this; linarith⟩
    rw [e hxU]
    exact halfTurn_ne_one

theorem isLift_turn : lineAtlas.IsLift () () univ (signAct turn) :=
  ⟨isOpen_univ, subset_rfl, fun _ _ => mem_univ _,
    contDiffOn_euclidean.2 fun k => contDiffOn_const.mul
      ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := k)).contDiffOn),
    fun r _ => ((square_eq_iff r _).2 (Or.inr rfl)).symm⟩

/-- The frames of a bundle along the singular line cannot all agree. -/
theorem not_transition_eq_one (P : BifoldBundle lineAtlas) :
    ¬ ∀ x y, P.transition () () x y = 1 := by
  intro h
  have hx0 : signAct turn (0 : Coord 3) = 0 := coord_ext fun k => by simp
  refine P.nontrivial_action () 0 (mem_univ _) turn (mem_signGroup_edge.2 (Or.inr rfl)) turn_ne_one
    hx0 (fun s hs _ => mem_signGroup_edge.1 hs) univ (fun _ => 1) isOpen_univ (mem_univ _)
    continuousOn_const (fun r _ _ => (h r _).symm) rfl

theorem jacobian_eventually {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (hl : lineAtlas.IsLift () () U ψ) {r : Coord 3} (hr : r ∈ U)
    (hf : IsFree (lineAtlas.axes ()) r) :
    (jacobian ψ r = 1 ∧ lineBundle.transition () () r (ψ r) = 1) ∨
      (jacobian ψ r = Matrix.diagonal ![1, -1, -1] ∧
        lineBundle.transition () () r (ψ r) = halfTurn) := by
  have hf' := (isFree_edge_iff r).1 hf
  have hne : signAct turn r ≠ r := fun e => hf'
    ⟨by have := congrArg (fun y : Coord 3 => y 1) e; simp [turn] at this; linarith,
      by have := congrArg (fun y : Coord 3 => y 2) e; simp [turn] at this; linarith⟩
  rcases lineAtlas_lift_eventually hl hr hf' with e | e
  · exact Or.inl ⟨jacobian_of_eventuallyEq_id e, if_pos e.eq_of_nhds⟩
  · refine Or.inr ⟨?_, if_neg fun h => hne ((e.eq_of_nhds : ψ r = signAct turn r).symm.trans h)⟩
    rw [← jacobian_turn r]
    ext a b
    simp [jacobian, e.fderiv_eq]

/-- The form `J dx₀` is invariant: a 1-form of the bundle along the line. -/
theorem isOneForm_lineBundle :
    lineBundle.IsOneForm fun _ _ μ => if μ = 0 then generator else 0 := by
  refine ⟨fun i μ => contDiffOn_const, fun i x hx => absurd (mem_univ _) hx, fun i x μ => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact star_generator
    · rw [star_zero_end, neg_zero]
  · intro i j U ψ hl r hr hf μ
    obtain ⟨⟩ := i
    obtain ⟨⟩ := j
    rcases jacobian_eventually hl hr hf with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;>
      fin_cases μ <;>
      simp [Matrix.one_apply, generator_commute, zero_smul_end, smul_zero_end]

/-- The form `J dx₁` changes sign under the half turn: it is no 1-form of the bundle. -/
theorem not_isOneForm_lineBundle :
    ¬ lineBundle.IsOneForm fun _ _ μ => if μ = 1 then generator else 0 := by
  intro h
  have hf : IsFree (lineAtlas.axes ()) (pt 0 1 0) := (isFree_edge_iff _).2 (by simp)
  have e := h.2.2.2 () () univ _ isLift_turn (pt 0 1 0) (mem_univ _) hf 1
  have ht : lineBundle.transition () () (pt 0 1 0) (signAct turn (pt 0 1 0)) = halfTurn :=
    if_neg fun e => by
      have := congrArg (fun y : Coord 3 => y 1) e
      simp [turn] at this
      norm_num at this
  rw [ht, jacobian_turn] at e
  simp [Fin.sum_univ_three, zero_smul_end, smul_zero_end, neg_mul_end] at e
  rw [← generator_commute] at e
  have := congrArg (fun a : End3 => a (EuclideanSpace.single 1 1) 2) e
  simp [generator, halfTurn, ofMatrix_apply, Fin.sum_univ_three] at this
  norm_num at this

/-- An invariant element of `so(3)` is a section of the adjoint bundle, and another is none. -/
theorem isZeroForm_lineBundle :
    lineBundle.IsZeroForm (fun _ _ => generator) ∧
      ¬ lineBundle.IsZeroForm fun _ _ => generator' := by
  refine ⟨⟨fun i => contDiffOn_const, fun i x hx => absurd (mem_univ _) hx,
    fun _ _ => star_generator, fun i j U ψ hl r hr hf => ?_⟩, fun h => ?_⟩
  · obtain ⟨⟩ := i
    obtain ⟨⟩ := j
    rcases jacobian_eventually hl hr hf with ⟨-, h'⟩ | ⟨-, h'⟩ <;> rw [h']
    · simp
    · exact generator_commute
  · have hf : IsFree (lineAtlas.axes ()) (pt 0 1 0) := (isFree_edge_iff _).2 (by simp)
    have ht : lineBundle.transition () () (pt 0 1 0) (signAct turn (pt 0 1 0)) = halfTurn :=
      if_neg fun e => by
        have := congrArg (fun y : Coord 3 => y 1) e
        simp [turn] at this
        norm_num at this
    have e := h.2.2.2 () () univ _ isLift_turn (pt 0 1 0) (mem_univ _) hf
    rw [ht] at e
    exact generator'_not_commute e

/-- The product connection on the bundle along the line. -/
theorem isConnection_lineBundle : lineBundle.IsConnection fun _ _ _ => 0 := by
  refine ⟨fun i μ => contDiffOn_const, fun _ _ _ => rfl,
    fun _ _ _ => by rw [star_zero_end, neg_zero], ?_⟩
  intro i j U ψ hl r hr hf μ
  have hl' : lineAtlas.IsLift () () U ψ := hl
  have hfr := (isFree_edge_iff r).1 hf
  have e : (fun t => lineBundle.transition i j t (ψ t)) =ᶠ[𝓝 r]
      fun _ => lineBundle.transition i j r (ψ r) := by
    have ho : IsOpen {q : Coord 3 | ¬ (q 1 = 0 ∧ q 2 = 0)} :=
      ((isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const).inter
        (isClosed_eq (PiLp.continuous_apply 2 _ 2) continuous_const)).isOpen_compl
    rcases lineAtlas_lift_eventually hl' hr hfr with e | e
    · filter_upwards [e] with q hq
      show (if ψ q = q then _ else _) = (if ψ r = r then _ else _)
      rw [if_pos (show ψ q = q from hq), if_pos (show ψ r = r from e.eq_of_nhds)]
    · filter_upwards [e, ho.mem_nhds hfr] with q hq hqf
      have hne : ∀ p : Coord 3, ¬ (p 1 = 0 ∧ p 2 = 0) → signAct turn p ≠ p := fun p hp e' => hp
        ⟨by have := congrArg (fun y : Coord 3 => y 1) e'; simp [turn] at this; linarith,
          by have := congrArg (fun y : Coord 3 => y 2) e'; simp [turn] at this; linarith⟩
      show (if ψ q = q then _ else _) = (if ψ r = r then _ else _)
      rw [if_neg fun h => hne q hqf (hq.symm.trans h),
        if_neg fun h => hne r hfr ((e.eq_of_nhds : ψ r = signAct turn r).symm.trans h)]
  simp [pderiv, e.fderiv_eq, smul_zero_end]

/-- The generator of the rotations about the axis `1` changes sign under the half turn. -/
theorem generator'_anticommute : generator' * halfTurn = -(halfTurn * generator') := by
  rw [generator', halfTurn, ofMatrix, ofMatrix, ← map_mul, ← map_mul, ← map_neg]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- The form `J' dx₁`, two sign changes, is invariant: the pull back uses the Jacobian. -/
theorem isOneForm_lineBundle' :
    lineBundle.IsOneForm fun _ _ μ => if μ = 1 then generator' else 0 := by
  refine ⟨fun i μ => contDiffOn_const, fun i x hx => absurd (mem_univ _) hx, fun i x μ => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact star_generator'
    · rw [star_zero_end, neg_zero]
  · intro i j U ψ hl r hr hf μ
    obtain ⟨⟩ := i
    obtain ⟨⟩ := j
    rcases jacobian_eventually hl hr hf with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;>
      fin_cases μ <;>
      simp [Matrix.one_apply, zero_smul_end, smul_zero_end, Fin.sum_univ_three]
    erw [neg_one_smul ℝ generator', neg_mul_end, generator'_anticommute, neg_neg]

/-- So `d + J' dx₁` is a connection along the line. -/
theorem isConnection_invariant :
    lineBundle.IsConnection fun _ _ μ => if μ = 1 then generator' else 0 := by
  have h := GaugeAnalysis.isConnection_add isConnection_lineBundle isOneForm_lineBundle'
  convert h using 1
  funext i x μ
  simp

/-- The components of `d + J dx₁` are smooth with values in `so(3)`, and only the change of
frames under the half turn fails: they are no connection along the line. -/
theorem not_isConnection_moved :
    ¬ lineBundle.IsConnection fun _ _ μ => if μ = 1 then generator else 0 := fun h =>
  not_isOneForm_lineBundle ((GaugeAnalysis.isConnection_add_iff isConnection_lineBundle).1 <| by
    convert h using 1
    funext i x μ
    simp)

/-- The constant half turn is an automorphism of the bundle along the line. -/
theorem isBundleIso_halfTurn :
    BifoldBundle.IsBundleIso lineBundle lineBundle fun _ _ => halfTurn := by
  refine ⟨fun _ => contDiffOn_const, fun _ _ _ => isRotation_halfTurn, fun i j x y _ _ _ => ?_⟩
  show (if y = x then (1 : End3) else halfTurn) * halfTurn =
    halfTurn * if y = x then (1 : End3) else halfTurn
  split_ifs <;> simp

/-! ### The bundle at a vertex -/

open Classical in
/-- A sign change that carries `x` to `y`, the only one when `x` is free. -/
def signTo (x y : Coord 3) : Fin 3 → ℤˣ :=
  if h : ∃ s ∈ signGroup (Finset.univ : Finset (Fin 3)), y = signAct s x then h.choose else 1

open VertexModel in
/-- The free points at a vertex form an open set. -/
theorem isOpen_isFree : IsOpen {r : Coord 3 | IsFree (Finset.univ : Finset (Fin 3)) r} := by
  have e : {r : Coord 3 | IsFree (Finset.univ : Finset (Fin 3)) r} = invariants ⁻¹' tripodᶜ :=
    Set.ext fun r => by simp [invariants_mem_tripod r]
  rw [e]
  refine (isOpen_compl_iff.2 ?_).preimage contDiff_invariants.continuous
  have c : ∀ k : Fin 3, Continuous fun p : Coord 3 => p k := fun k => PiLp.continuous_apply 2 _ k
  exact (isClosed_eq (c 2) continuous_const).inter
    ((((isClosed_eq (c 1) continuous_const).inter (isClosed_le continuous_const (c 0)))).union
      (((isClosed_eq (c 0) continuous_const).inter (isClosed_le (c 1) continuous_const)).union
        ((isClosed_eq ((c 0).add (c 1)) continuous_const).inter
          (isClosed_le continuous_const (c 1)))))

/-- A sign change as an endomorphism of the fibre. -/
def signMatrix (s : Fin 3 → ℤˣ) : End3 :=
  ofMatrix (Matrix.diagonal fun k => ((s k : ℤ) : ℝ))

theorem signMatrix_mul (s t : Fin 3 → ℤˣ) :
    signMatrix s * signMatrix t = signMatrix (s * t) := by
  simp only [signMatrix, ofMatrix, ← map_mul, Matrix.diagonal_mul_diagonal, Pi.mul_apply,
    Units.val_mul, Int.cast_mul]

theorem signMatrix_one : signMatrix 1 = 1 := by
  simp [signMatrix, ofMatrix]

open VertexModel in
theorem mul_mem_vertexGroup {s t : Fin 3 → ℤˣ}
    (hs : s ∈ signGroup (Finset.univ : Finset (Fin 3)))
    (ht : t ∈ signGroup (Finset.univ : Finset (Fin 3))) :
    s * t ∈ signGroup (Finset.univ : Finset (Fin 3)) :=
  mem_signGroup_iff.2 (by simp [Finset.prod_mul_distrib, hs.2, ht.2])

theorem signTo_signAct {x : Coord 3} {s : Fin 3 → ℤˣ}
    (hx : IsFree (Finset.univ : Finset (Fin 3)) x)
    (hs : s ∈ signGroup (Finset.univ : Finset (Fin 3))) : signTo x (signAct s x) = s := by
  have h : ∃ t ∈ signGroup (Finset.univ : Finset (Fin 3)), signAct s x = signAct t x := ⟨s, hs, rfl⟩
  rw [signTo, dif_pos h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  have hfix := hx _ (mul_mem_vertexGroup hs h1) (coord_ext fun k => ?_)
  · funext k
    have := congrFun hfix k
    simp only [Pi.mul_apply, Pi.one_apply] at this
    rw [← mul_one (h.choose k), ← Int.units_mul_self (s k), ← mul_assoc, mul_comm (h.choose k),
      this,
      one_mul]
  · have := congrArg (fun y : Coord 3 => y k) h2
    simp only [signAct_apply] at this
    simp only [signAct_apply, Pi.mul_apply, Units.val_mul, Int.cast_mul, mul_assoc, ← this]
    rw [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp

open VertexModel in
/-- Near a free point a change of charts at the vertex is one sign change. -/
theorem vertexAtlas_lift_eventually {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (hl : vertexAtlas.IsLift () () U ψ) {r : Coord 3} (hr : r ∈ U)
    (hf : IsFree (Finset.univ : Finset (Fin 3)) r) :
    ∃ s ∈ signGroup (Finset.univ : Finset (Fin 3)), ψ =ᶠ[𝓝 r] signAct s := by
  obtain ⟨s, hs, e⟩ := (invariants_eq_iff r (ψ r)).1 (hl.2.2.2.2 r hr).symm
  refine ⟨s, hs, ?_⟩
  have hψ : ContinuousAt ψ r := hl.2.2.2.1.continuousOn.continuousAt (hl.1.mem_nhds hr)
  have hd : ∀ t : Fin 3 → ℤˣ, ∀ᶠ q in 𝓝 r, t ∈ signGroup (Finset.univ : Finset (Fin 3)) →
      t ≠ s → ψ q ≠ signAct t q := fun t => by
    by_cases ht : t ∈ signGroup (Finset.univ : Finset (Fin 3)) ∧ t ≠ s
    · have hne : ψ r ≠ signAct t r := fun h => ht.2 <| by
        rw [← signTo_signAct hf ht.1, ← h, e, signTo_signAct hf hs]
      have hc : Continuous (signAct t : Coord 3 → Coord 3) := (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun k => continuous_const.mul (PiLp.continuous_apply 2 _ k))
      filter_upwards [(hψ.prodMk hc.continuousAt).eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne)] with q hq _ _
      exact hq
    · exact Eventually.of_forall fun q h1 h2 => absurd ⟨h1, h2⟩ ht
  filter_upwards [eventually_all.2 hd, hl.1.mem_nhds hr] with q hq hqU
  obtain ⟨t, ht, et⟩ := (invariants_eq_iff q (ψ q)).1 (hl.2.2.2.2 q hqU).symm
  by_cases hts : t = s
  · exact hts ▸ et
  · exact absurd et (hq t ht hts)

theorem jacobian_signAct (s : Fin 3 → ℤˣ) (r : Coord 3) :
    jacobian (signAct s) r = Matrix.diagonal fun k => ((s k : ℤ) : ℝ) := by
  ext a b
  have hs : DifferentiableAt ℝ (signAct s) r := differentiableAt_euclidean.2 fun k =>
    ((EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt).const_mul _
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp r hs.hasFDerivAt).unique
    ((EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.const_mul ((s a : ℤ) : ℝ))
  have h' := DFunLike.congr_fun h (EuclideanSpace.single b 1)
  simp at h'
  rw [jacobian, Matrix.of_apply, h', Matrix.diagonal_apply]

open VertexModel in
/-- The bundle at a vertex: frames at two points of an orbit differ by the sign change between
them, a half turn or the identity. -/
def vertexBundle : BifoldBundle vertexAtlas where
  transition _ _ x y := signMatrix (signTo x y)
  isRotation i j x y hx hy h := by
    obtain ⟨s, hs, rfl⟩ := (invariants_eq_iff x y).1 h
    rw [signTo_signAct hx.2 hs]
    refine ⟨?_, ?_⟩
    · rw [signMatrix, ofMatrix, ← map_star, ← map_mul, Matrix.star_eq_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      simp [← Int.cast_mul, ← Units.val_mul]
    · rw [signMatrix, ofMatrix, ContinuousLinearMap.det,
        Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin,
        LinearMap.det_toLin, Matrix.det_diagonal, ← Int.cast_prod, ← Units.coe_prod, hs.2]
      simp
  transition_self i x hx := by
    have h := signTo_signAct hx.2 (one_mem_signGroup _)
    rw [signAct_one] at h
    rw [h, signMatrix_one]
  transition_comp i j l x y z hx hy hz h1 h2 := by
    obtain ⟨s, hs, rfl⟩ := (invariants_eq_iff x y).1 h1
    obtain ⟨t, ht, rfl⟩ := (invariants_eq_iff _ z).1 h2
    have e : signAct t (signAct s x) = signAct (t * s) x :=
      coord_ext fun k => by simp [mul_assoc]
    rw [signTo_signAct hx.2 hs, signTo_signAct hy.2 ht, signMatrix_mul, e,
      signTo_signAct hx.2 (mul_mem_vertexGroup ht hs)]
  exists_extension i j U ψ hl := by
    refine ⟨fun r => ofMatrix (jacobian ψ r), ?_, fun r hr hf => ?_⟩
    · have hj : ∀ a b, ContDiffOn ℝ ∞ (fun r => jacobian ψ r a b) U := fun a b =>
        (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp_contDiffOn
          ((hl.2.2.2.1.fderiv_of_isOpen hl.1 le_rfl).clm_apply contDiffOn_const)
      have e : (fun r => ofMatrix (jacobian ψ r)) = fun r =>
          ∑ a, ∑ b, jacobian ψ r a b • ofMatrix (Matrix.single a b 1) := funext fun r => by
        conv_lhs => rw [Matrix.matrix_eq_sum_single (jacobian ψ r)]
        simp only [ofMatrix, map_sum, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
      rw [e]
      exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => (hj a b).smul contDiffOn_const
    · obtain ⟨s, hs, e⟩ := vertexAtlas_lift_eventually hl hr hf
      have hj : jacobian ψ r = Matrix.diagonal fun k => ((s k : ℤ) : ℝ) := by
        rw [← jacobian_signAct s r]
        ext a b
        simp [jacobian, e.fderiv_eq]
      show ofMatrix (jacobian ψ r) = signMatrix (signTo r (ψ r))
      rw [hj, e.eq_of_nhds, signTo_signAct hf hs]
      rfl
  nontrivial_action i x _ s hs h1 _ _ U h hU hxU hc hr := by
    have e : EqOn h (fun _ => signMatrix s) (U ∩ {r | IsFree (Finset.univ : Finset (Fin 3)) r}) :=
      fun q hq => by rw [hr q hq.1 ⟨mem_univ _, hq.2⟩, signTo_signAct hq.2 hs]
    have hd : Dense {r : Coord 3 | IsFree (Finset.univ : Finset (Fin 3)) r} :=
      dense_iff_inter_open.2 fun V hV ⟨v, hv⟩ =>
        (exists_isFree _ hV hv).elim fun q hq => ⟨q, hq.1, hq.2⟩
    have e' : EqOn h (fun _ => signMatrix s) U :=
      e.of_subset_closure hc continuousOn_const inter_subset_left
        (hU.inter_closure.trans' (by rw [hd.closure_eq]; simp))
    rw [e' hxU]
    intro heq
    refine h1 (funext fun k => ?_)
    have := congrArg (fun a : End3 => a (EuclideanSpace.single k 1) k) heq
    simp [signMatrix, ofMatrix_apply, Matrix.diagonal_apply] at this
    exact Units.ext (by exact_mod_cast this)

open VertexModel in
/-- Around a vertex the three half turns of the Klein four-group act on the fibre as the half
turns about the three coordinate axes. -/
theorem transition_vertexBundle (k : Fin 3) :
    vertexBundle.transition () () (pt 1 1 1) (signAct (halfTurnAt k) (pt 1 1 1)) =
      signMatrix (halfTurnAt k) ∧ signMatrix (halfTurnAt k) ≠ 1 := by
  refine ⟨congrArg signMatrix (signTo_signAct ((isFree_iff _).2 (by simp)) (halfTurnAt_mem k)), ?_⟩
  intro heq
  have := congrArg (fun a : End3 => a (EuclideanSpace.single (k + 1) 1) (k + 1)) heq
  have hk : k + 1 ≠ k := (by decide : ∀ l : Fin 3, l + 1 ≠ l) k
  simp [signMatrix, ofMatrix_apply, Matrix.diagonal_apply, halfTurnAt, hk] at this
  norm_num at this

open VertexModel in
/-- In every bifold bundle at a vertex the four-group acts on the fibre as its standard
representation by diagonal signs, up to one rotation of the frames. -/
theorem exists_frame_vertexAtlas (P : BifoldBundle vertexAtlas) :
    ∃ Q : End3, IsRotation Q ∧ ∀ s ∈ signGroup (Finset.univ : Finset (Fin 3)),
      ∀ h : Coord 3 → End3, Continuous h →
        (∀ r, IsFree (Finset.univ : Finset (Fin 3)) r →
          h r = P.transition () () r (signAct s r)) → h 0 * Q = Q * signMatrix s := by
  obtain ⟨Q, hQ, h⟩ :=
    GaugeAnalysis.BifoldConnection.exists_frame_vertex P (i := ()) rfl (mem_univ _)
  exact ⟨Q, hQ, fun s hs f hf hr => h s hs f hf.continuousOn fun r hr' => hr r hr'.2⟩

/-- The product connection is a connection on the bundle at a vertex. -/
theorem isConnection_vertexBundle : vertexBundle.IsConnection fun _ _ _ => 0 := by
  refine ⟨fun _ _ => contDiffOn_const, fun _ _ _ => rfl,
    fun _ _ _ => by rw [star_zero_end, neg_zero], fun i j U ψ hl r hr hf μ => ?_⟩
  obtain ⟨s, hs, e⟩ := vertexAtlas_lift_eventually hl hr hf
  have he : (fun t => vertexBundle.transition i j t (ψ t)) =ᶠ[𝓝 r] fun _ => signMatrix s := by
    filter_upwards [e, (hl.1.inter isOpen_isFree).mem_nhds ⟨hr, hf⟩] with q hq hqf
    show signMatrix (signTo q (ψ q)) = _
    rw [hq, signTo_signAct hqf.2 hs]
  simp [pderiv, he.fderiv_eq, smul_zero_end]

open VertexModel in
/-- On each of the three edges at a vertex the component of a connection along the edge commutes
with the half turn of that edge. -/
theorem commute_vertexEdge {B : FrameOneForm vertexAtlas} (hB : vertexBundle.IsConnection B)
    (k : Fin 3) :
    B () (EuclideanSpace.single k 1) k * signMatrix (halfTurnAt k) =
      signMatrix (halfTurnAt k) * B () (EuclideanSpace.single k 1) k :=
  (GaugeAnalysis.BifoldConnection.commute_of_fixed hB (halfTurnAt_mem k) (mem_univ _)
    (coord_ext fun l => by by_cases h : l = k <;> simp [halfTurnAt, h])
    (fun r hr => congrArg signMatrix (signTo_signAct hr.2 (halfTurnAt_mem k))) k).1 (if_pos rfl)

/-! ### Markings on space less a line -/

/-- The axis is a submanifold of codimension two. -/
theorem isCodimTwoAt_axis {V : Set (Coord 3)} {m : Coord 3} (hm : m ∈ axis) (hV : V ∈ 𝓝 m) :
    IsCodimTwoAt 3 V axis m :=
  GaugeAnalysis.Marking.isCodimTwoAt_of_coordinates (.refl _) (mem_univ _) (i := 1) (j := 2)
    (by decide) (.of_forall fun z => by simp [axis, hm.1, hm.2]) hV

/-- The monodromy around the axis is `-1`: the lift is a marking by the axis. -/
theorem isMarking_twistedLift : twistedLift.IsMarking univ axis := by
  refine ⟨rfl, fun m hm => ⟨isCodimTwoAt_axis hm.1.1 (by simp), fun N _ hmN _ L' => ?_⟩⟩
  have h0 : pt (m 0) 0 0 = m := coord_ext fun k => by fin_cases k <;> simp [hm.1.1.1, hm.1.1.2]
  refine GaugeAnalysis.Marking.not_isCompatible_of_slitDisc (p := piece 1) (p' := piece (-1)) (.inl rfl)
    (.inr rfl) (κ := fun z => pt (m 0) z.re z.im)
    (GaugeAnalysis.Marking.continuous_pt (by fun_prop) (by fun_prop) (by fun_prop))
    (by simpa [h0] using hmN) (fun x hx => ⟨hx.1, fun h => hx.2.2 (.inr h)⟩)
    (fun z hz => ?_) (fun z hz => ?_) fun z _ => if_neg slit_ne.symm
  · simpa [piece, slit, or_comm, Complex.mem_slitPlane_iff] using hz
  · simpa [piece, slit, or_comm, Complex.mem_slitPlane_iff] using hz

/-- The marked connection on space less a line with monodromy `-1`. -/
def lineMarked : MarkedConnection (smoothAtlas 3) univ axis where
  bundle := trivialBundle
  form _ x μ := if μ = 0 then (0 : ℝ) • generator else 0
  isConnection := isConnection_trivialBundle contDiff_const
  spin := twistedLift
  isMarking := isMarking_twistedLift

/-- The lift without monodromy is no marking by the line, and is one by the empty set. -/
theorem isMarking_flatLift (h : IsOpen offLine) :
    ¬ (flatLift h).IsMarking univ axis ∧
      (flatLift (isOpen_univ (X := Coord 3))).IsMarking univ ∅ := by
  refine ⟨fun hm => ?_, by simp, fun m hm => hm.1.1.elim⟩
  have h0 : (0 : Coord 3) ∈ (axis ∩ univ) \ ∅ := ⟨⟨⟨rfl, rfl⟩, mem_univ _⟩, id⟩
  refine (hm.2 0 h0).2 univ isOpen_univ (mem_univ _) (fun x hx => ⟨hx, id⟩)
    (flatLift isOpen_univ) ?_
  refine ⟨fun _ _ _ _ => 1, fun p _ q _ x _ y _ _ _ => ?_,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => continuousOn_const⟩
  simpa [trivialBundle] using liftsRotation_one

/-- Along the singular line, inside the marked region, the product connection of the turning bundle
is a marked connection: the marking is a lift to `SU(2)` over the whole regular part. -/
theorem exists_markedConnection_lineBundle :
    (axis ∩ univ : Set (Coord 3)).Nonempty ∧
      ∃ c : MarkedConnection lineAtlas univ ∅, c.bundle = lineBundle ∧ c.form = fun _ _ _ => 0 := by
  refine ⟨⟨0, ⟨rfl, rfl⟩, mem_univ _⟩, GaugeAnalysis.WebsExamples.exists_markedConnection_fold
    isConnection_lineBundle () (fun _ => rfl) (fun x hx => (lineAtlas_isRegularPoint x).1 hx)
    (fun x y _ _ h hne => ?_) (fun x y _ _ _ hne => ?_)⟩
  · rw [((square_eq_iff x y).1 h).resolve_left hne]
    simp [turn]
  · rw [show lineBundle.transition () () x y = halfTurn from if_neg hne]
    exact liftsRotation_halfTurn.1

/-- A marked connection by the line has monodromy there: the changes of frames of its lift are not
all `1`, whatever its bundle. -/
theorem markedConnection_lift_ne_one (c : MarkedConnection (smoothAtlas 3) univ axis) :
    ¬ ∀ p ∈ c.spin.pieces, ∀ q ∈ c.spin.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2, x = y →
      c.spin.lift p q x y = 1 := by
  intro h
  let across : SpinLift c.bundle univ :=
    { pieces := {((), univ)}
      isOpen_piece := by
        rintro p rfl
        exact ⟨isOpen_univ, fun x _ => ⟨⟨mem_univ _, isFree_empty x⟩, mem_univ _⟩⟩
      exists_piece := fun m _ => ⟨_, rfl, m, mem_univ _, rfl⟩
      lift := fun _ _ _ _ => 1
      liftsRotation := by
        rintro p rfl q rfl x - y - (rfl : x = y)
        rw [c.bundle.transition_self () x ⟨mem_univ _, isFree_empty x⟩]
        exact liftsRotation_one
      lift_comp := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => one_mul 1
      continuousOn_lift := fun _ _ _ _ _ _ _ => continuousOn_const }
  refine (c.isMarking.2 0 ⟨⟨⟨rfl, rfl⟩, mem_univ _⟩, id⟩).2 univ isOpen_univ (mem_univ _)
    (fun x hx => ⟨hx, id⟩) across
    ⟨fun _ _ _ _ => 1, ?_, ?_, fun _ _ _ _ _ _ _ => continuousOn_const⟩
  · intro p _ q _ x _ y _ (hxy : x = y) _
    subst hxy
    show LiftsRotation 1 (c.bundle.transition () () x x * 1)
    rw [c.bundle.transition_self () x ⟨mem_univ _, isFree_empty x⟩, one_mul]
    exact liftsRotation_one
  · intro p hp p' hp' q _ q' _ x hx x' hx' y _ y' _ hxx _ _ _
    rw [h p hp p' hp' x hx x' hx' hxx]

/-- The complement of the axis, marked without a set `w`. -/
def twistedMarking : SpinLift trivialBundle (offLine \ (∅ ∪ ∅)) where
  pieces := twistedLift.pieces
  isOpen_piece p hp := ⟨(twistedLift.isOpen_piece p hp).1, fun x hx =>
    ⟨((twistedLift.isOpen_piece p hp).2 x hx).1, ((twistedLift.isOpen_piece p hp).2 x hx).2,
      by simp⟩⟩
  exists_piece m hm := twistedLift.exists_piece m hm.1
  lift := twistedLift.lift
  liftsRotation := twistedLift.liftsRotation
  lift_comp := twistedLift.lift_comp
  continuousOn_lift := twistedLift.continuousOn_lift

/-- A half plane of coordinates is connected. -/
theorem isPreconnected_half (k : Fin 3) (σ : ℝ) :
    IsPreconnected {x : Coord 3 | 0 < σ * x k} := by
  have : {x : Coord 3 | 0 < σ * x k} = (σ • (EuclideanSpace.proj (𝕜 := ℝ) k)) ⁻¹' Ioi 0 := rfl
  rw [this]
  exact ((convex_Ioi _).linear_preimage
    (σ • (EuclideanSpace.proj (𝕜 := ℝ) k)).toLinearMap).isPreconnected

/-- Space less a half plane is connected. -/
theorem isPreconnected_slit {τ : ℝ} (hτ : τ ≠ 0) : IsPreconnected (slit τ) := by
  have e : slit τ = ({x : Coord 3 | 0 < (1 : ℝ) * x 2} ∪ {x | 0 < τ * x 1}) ∪
      {x | 0 < (-1 : ℝ) * x 2} := by
    ext x
    have h : x 2 ≠ 0 ↔ x 2 < 0 ∨ 0 < x 2 := ne_iff_lt_or_gt
    simp only [slit, mem_union, mem_ofPred_eq, one_mul, neg_one_mul, neg_pos, h]
    tauto
  have ht : 0 < τ * τ := mul_self_pos.2 hτ
  rw [e]
  refine ((isPreconnected_half 2 1).union (pt 0 τ 1) ?_ ?_ (isPreconnected_half 1 τ)).union
    (pt 0 τ (-1)) ?_ ?_ (isPreconnected_half 2 (-1))
  · simp
  · simpa using ht
  · exact Or.inr (by simpa using ht)
  · simp

/-- The lift with monodromy `-1` and the lift without are two markings of one bundle by the
complement of the axis: no gauge of determinant one carries one to the other. -/
theorem not_isCompatible_twistedMarking :
    ¬ SpinLift.IsCompatible twistedMarking (flatLift (R := offLine \ (∅ ∪ ∅)) (by
        simpa using GaugeAnalysis.Marking.isOpen_offLine)) (offLine \ (∅ ∪ ∅)) fun _ _ => 1 := by
  rintro ⟨u, hu1, hu2, hu3⟩
  let q : Unit × Set (Coord 3) := ((), offLine \ (∅ ∪ ∅))
  have hT : ∀ {τ x}, x ∈ slit τ → x ∈ offLine \ (∅ ∪ ∅) := fun h => ⟨slit_subset h, by simp⟩
  have hmem : ∀ τ : ℝ, τ = 1 ∨ τ = -1 → piece τ ∈ twistedMarking.pieces := by
    rintro τ (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
  let f : ℝ → Coord 3 → ℍ[ℝ] := fun τ x => u (piece τ) q x x
  have hval : ∀ τ, (τ = 1 ∨ τ = -1) → ∀ x ∈ slit τ, f τ x = 1 ∨ f τ x = -1 := fun τ hτ x hs => by
    refine eq_or_neg_of_liftsRotation_one ?_
    have := hu1 (piece τ) (hmem τ hτ) q rfl x hs x (hT hs) rfl (hT hs)
    simpa [trivialBundle] using this
  have hconst : ∀ τ, (τ = 1 ∨ τ = -1) → ∀ a ∈ slit τ, ∀ b ∈ slit τ, f τ a = f τ b :=
    fun τ hτ a ha b hb => by
      refine (isPreconnected_slit (by rcases hτ with rfl | rfl <;> norm_num)).constant_of_mapsTo
        (Set.toFinite ({1, -1} : Set ℍ[ℝ])).isDiscrete ?_ (fun x hx => hval τ hτ x hx) ha hb
      exact (hu3 (piece τ) (hmem τ hτ) q rfl univ id
        ⟨isOpen_univ, subset_rfl, fun _ _ => mem_univ _, contDiffOn_id, fun _ _ => rfl⟩).mono
          fun x hx => ⟨⟨mem_univ _, hx⟩, hT hx, hT hx⟩
  have glue : ∀ b : ℝ, b ≠ 0 →
      f (-1) (pt 0 0 b) * heightSign (pt 0 0 b) = f 1 (pt 0 0 b) := fun b hb => by
    have hs : ∀ τ, pt 0 0 b ∈ slit τ := fun τ => Or.inl (by simpa using hb)
    have h1 := hu2 (piece 1) (Or.inl rfl) (piece (-1)) (Or.inr rfl) q rfl q rfl _ (hs 1) _ (hs _)
      _ (hT (hs 1)) _ (hT (hs 1)) rfl rfl rfl (hT (hs 1))
    simpa [twistedMarking, twistedLift, flatLift, slit_ne, f] using h1
  have g1 := glue 1 one_ne_zero
  have g2 := glue (-1) (by norm_num)
  have hp : ∀ (τ b : ℝ), b ≠ 0 → pt 0 0 b ∈ slit τ := fun τ b hb => Or.inl (by simpa using hb)
  have e1 := hconst 1 (Or.inl rfl) _ (hp 1 1 one_ne_zero) _ (hp 1 (-1) (by norm_num))
  have e2 := hconst (-1) (Or.inr rfl) _ (hp _ 1 one_ne_zero) _ (hp _ (-1) (by norm_num))
  have hh : heightSign (pt 0 0 1) = 1 := if_pos (by simp)
  have hh' : heightSign (pt 0 0 (-1)) = -1 := if_neg (by simp)
  simp only [hh, hh', mul_one, mul_neg] at g1 g2
  rw [← g1, ← g2, e2] at e1
  rcases hval (-1) (Or.inr rfl) _ (hp _ (-1) (by norm_num)) with h | h <;>
    · rw [h] at e1
      have := congrArg (fun a : ℍ[ℝ] => a.re) e1
      simp at this
      linarith

/-- The product connection off the axis with the marking of monodromy `-1`. -/
def twistedMarked : MarkedConnection (smoothAtlas 3) offLine ∅ where
  bundle := trivialBundle
  form _ x μ := if μ = 0 then (0 : ℝ) • generator else 0
  isConnection := isConnection_trivialBundle contDiff_const
  spin := twistedMarking
  isMarking := ⟨rfl, fun m hm => hm.1.1.elim⟩

/-- The product connection off the axis with the trivial marking. -/
def untwistedMarked : MarkedConnection (smoothAtlas 3) offLine ∅ where
  bundle := trivialBundle
  form _ x μ := if μ = 0 then (0 : ℝ) • generator else 0
  isConnection := isConnection_trivialBundle contDiff_const
  spin := flatLift (R := offLine \ (∅ ∪ ∅)) (by simpa using GaugeAnalysis.Marking.isOpen_offLine)
  isMarking := ⟨rfl, fun m hm => hm.1.1.elim⟩

/-- One connection with two markings: the identity preserves the connection and is no isomorphism
of marked connections. -/
theorem not_isIso_twistedMarked :
    trivialBundle.IsBundleIso trivialBundle (fun _ _ => 1) ∧
      ¬ twistedMarked.IsIso untwistedMarked fun _ _ => 1 :=
  ⟨⟨fun _ => contDiffOn_const, fun _ _ _ => isRotation_one, fun _ _ _ _ _ _ _ => rfl⟩,
    fun h => not_isCompatible_twistedMarking h.2.2⟩

/-- The connection of a marked connection has values in `so(3)`. -/
theorem star_form (c : MarkedConnection (smoothAtlas 3) univ ∅) :
    star (c.form () 0 0) = -c.form () 0 0 :=
  c.isConnection.2.2.1 () 0 0

/-- By the cocycle law the lift of no change of frames is `1`, not `-1`. -/
theorem lift_self {R : Set (Coord 3)} (L : SpinLift trivialBundle R) :
    ∀ p ∈ L.pieces, ∀ x ∈ p.2, L.lift p p x x = 1 :=
  lift_self_of_mem L

/-- The half turn lifts only to quaternions of square `-1`, so no lift of the bundle along the
line is trivialised on the whole of the regular part: around the line its sign would change. -/
theorem not_trivialised_lineBundle {R : Set (Coord 3)} (L : SpinLift lineBundle R) :
    (((), {x | ¬ (x 1 = 0 ∧ x 2 = 0)}) : Unit × Set (Coord 3)) ∉ L.pieces := fun hp => by
  set p : Unit × Set (Coord 3) := ((), {x | ¬ (x 1 = 0 ∧ x 2 = 0)}) with hdef
  have hmaps : ∀ x ∈ p.2, signAct turn x ∈ p.2 := fun x hx h => hx ⟨by
    have := h.1; simp [turn] at this; linarith, by have := h.2; simp [turn] at this; linarith⟩
  have hchart : ∀ x : Coord 3, lineAtlas.chart () x = lineAtlas.chart () (signAct turn x) :=
    fun x => (square_eq_iff x _).2 (Or.inr rfl)
  have hval : ∀ x ∈ p.2, L.lift p p x (signAct turn x) ∈ ({unitI, -unitI} : Set ℍ[ℝ]) := by
    intro x hx
    have h := L.liftsRotation p hp p hp x hx _ (hmaps x hx) (hchart x)
    have hne : signAct turn x ≠ x := fun e => hx
      ⟨by have := congrArg (fun y : Coord 3 => y 1) e; simp [turn] at this; linarith,
        by have := congrArg (fun y : Coord 3 => y 2) e; simp [turn] at this; linarith⟩
    exact eq_or_neg_of_liftsRotation (by simpa [lineBundle, hdef, hne] using h)
      liftsRotation_halfTurn.1
  have hc : ContinuousOn (fun x => L.lift p p x (signAct turn x)) p.2 :=
    (L.continuousOn_lift p hp p hp univ _ isLift_turn).mono
      fun x hx => ⟨⟨mem_univ _, hx⟩, hmaps x hx⟩
  have h0 : pt 0 1 0 ∈ p.2 := by simp [hdef]
  have h1 := hmaps _ h0
  have hconst : L.lift p p (pt 0 1 0) (signAct turn (pt 0 1 0)) =
      L.lift p p (signAct turn (pt 0 1 0)) (signAct turn (signAct turn (pt 0 1 0))) :=
    isPreconnected_offAxis.constant_of_mapsTo (Set.toFinite _).isDiscrete hc hval h0 h1
  have hinv : signAct turn (signAct turn (pt 0 1 0)) = pt 0 1 0 :=
    coord_ext fun k => by fin_cases k <;> simp [turn]
  have h := L.lift_comp p hp p hp p hp _ h0 _ h1 _ h0 (hchart _) (hchart _).symm
  rw [hinv] at hconst
  rw [← hconst, lift_self_of_mem L p hp _ h0] at h
  rcases hval _ h0 with e | e <;>
    · rw [e] at h
      have := congrArg (fun q : ℍ[ℝ] => q.re) h
      simp [Quaternion.re_mul] at this
      linarith

/-- A marked connection is isomorphic to itself by the identity. -/
theorem isIso_self : lineMarked.IsIso lineMarked fun _ _ => 1 := by
  refine ⟨⟨fun _ => contDiffOn_const, fun _ _ _ => isRotation_one, fun _ _ _ _ _ _ _ => rfl⟩,
    fun i x _ μ => by simp [pderiv], fun p q x y => twistedLift.lift p q x y, ?_, ?_, ?_⟩
  · intro p hp q hq x hx y hy hxy _
    simpa [lineMarked, trivialBundle] using twistedLift.liftsRotation p hp q hq x hx y hy hxy
  · intro p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' h1 h2 h3 _
    show twistedLift.lift p' q' x' y' * twistedLift.lift p p' x x' =
      twistedLift.lift q q' y y' * twistedLift.lift p q x y
    rw [twistedLift.lift_comp p hp p' hp' q' hq' x hx x' hx' y' hy' h1 (h1.symm.trans h3),
      twistedLift.lift_comp p hp q hq q' hq' x hx y hy y' hy' h2 (h2.symm.trans h3)]
  · intro p hp q hq U ψ hl
    exact (twistedLift.continuousOn_lift p hp q hq U ψ hl).mono fun r hr => ⟨hr.1, hr.2.1⟩

section Inverse

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S}

/-- An isomorphism of marked connections has an inverse. -/
theorem isIso_inverse {c c' : MarkedConnection A U w} {τ : FrameZeroForm A}
    (h : c.IsIso c' τ) : c'.IsIso c fun i x => star (τ i x) :=
  GaugeAnalysis.BifoldConnection.isIso_symm h

/-- Isomorphisms compose: marked connections fall into isomorphism classes. -/
theorem isIso_composite {c c' c'' : MarkedConnection A U w} {τ τ' : FrameZeroForm A}
    (h : c.IsIso c' τ) (h' : c'.IsIso c'' τ') : c.IsIso c'' fun i x => τ' i x * τ i x :=
  GaugeAnalysis.BifoldConnection.isIso_trans h h'

/-- At a point whose stabiliser has order two that stabiliser turns the fibre by an element of
order two. -/
theorem exists_order_two (P : BifoldBundle A) {i : A.Index} {s : Fin n → ℤˣ} {x : Coord n}
    (hs : s ∈ signGroup (A.axes i)) (h1 : s ≠ 1) (hx : x ∈ A.domain i) (hsx : signAct s x = x)
    (hst : ∀ s' ∈ signGroup (A.axes i), signAct s' x = x → s' = 1 ∨ s' = s) :
    ∃ h : Coord n → End3, ContDiffOn ℝ ∞ h (A.domain i) ∧
      (∀ r, A.IsRegularPoint i r → h r = P.transition i i r (signAct s r)) ∧
      IsRotation (h x) ∧ h x * h x = 1 ∧ h x ≠ 1 :=
  GaugeAnalysis.BifoldConnection.exists_stabiliserRotation P hs h1 hx hsx hst

end Inverse

/-- The connection `J dx₀` with the trivial marking. -/
def flatMarked (c : ℝ) : MarkedConnection (smoothAtlas 3) univ ∅ where
  bundle := trivialBundle
  form := fun _ _ μ => if μ = 0 then c • generator else 0
  isConnection := isConnection_trivialBundle contDiff_const
  spin := flatLift (R := univ \ (∅ ∪ ∅)) (by simp)
  isMarking := ⟨rfl, fun m hm => hm.1.1.elim⟩

/-- The identity is no isomorphism between different connections. -/
theorem not_isIso_flatMarked :
    ¬ (flatMarked 0).IsIso (flatMarked 1) fun _ _ => 1 := fun h => by
  have e := h.2.1 () 0 (mem_univ _) 0
  simp [flatMarked, pderiv] at e
  have := congrArg (fun a : End3 => a (EuclideanSpace.single 1 1) 2) e
  simp [generator, ofMatrix_apply, Fin.sum_univ_three] at this

/-- The product connection and `-J dx₀` are different and isomorphic: the rotation of the frames
by `x₀` goes from the first to the second, not back. -/
theorem isIso_rotated :
    (flatMarked 0).IsIso (flatMarked (-1)) (fun _ x => rotation (x 0)) ∧
      ¬ (flatMarked (-1)).IsIso (flatMarked 0) fun _ x => rotation (x 0) := by
  refine ⟨GaugeAnalysis.MarkedExamples.isIso_rotation (L := (flatMarked 0).spin)
    (hL := (flatMarked 0).isMarking) (h₀ := (flatMarked 0).isConnection)
    (h₁ := (flatMarked (-1)).isConnection) rfl rfl, fun h => ?_⟩
  have e := h.2.1 () 0 (mem_univ _) 0
  have e' := carries_rotation () 0 (mem_univ _) 0
  simp [flatMarked, rotation_zero] at e e'
  rw [← e'] at e
  have := congrArg (fun a : End3 => a (EuclideanSpace.single 1 1) 2) e
  simp [generator, ofMatrix_apply] at this
  linarith

/-- The product connection with the shear `x₁ J dx₀`. -/
def shearMarked : MarkedConnection (smoothAtlas 3) univ ∅ where
  bundle := trivialBundle
  form _ x μ := if μ = 0 then x 1 • generator else 0
  isConnection := isConnection_trivialBundle
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  spin := (flatMarked 0).spin
  isMarking := (flatMarked 0).isMarking

/-- It is not isomorphic to the product connection, whatever the rotations. -/
theorem not_isIso_sheared (τ : FrameZeroForm (smoothAtlas 3)) :
    ¬ (flatMarked 0).IsIso shearMarked τ :=
  GaugeAnalysis.MarkedExamples.not_isIso_shear rfl rfl τ

/-! ### Smoothness, charts and the side of conjugation -/

/-- Connections and 1-forms are smooth: the continuous components `|x₀| J dx₀` are neither. -/
theorem not_isConnection_kink :
    (∀ μ, Continuous fun x => GaugeAnalysis.kinkForm () x μ) ∧
      ¬ trivialBundle.IsConnection GaugeAnalysis.kinkForm ∧
      ¬ trivialBundle.IsOneForm GaugeAnalysis.kinkForm :=
  ⟨GaugeAnalysis.continuous_kinkForm, GaugeAnalysis.not_isConnection_kinkForm,
    GaugeAnalysis.not_isOneForm_kinkForm⟩

/-- The frames of two charts with one coordinate differ by a differentiable change. -/
theorem differentiableAt_transition (P : BifoldBundle doubleAtlas) (r : Coord 3) :
    DifferentiableAt ℝ (fun t => P.transition false true t t) r := by
  obtain ⟨h, hc, he⟩ := P.exists_extension false true univ id
    ⟨isOpen_univ, subset_rfl, fun _ _ => mem_univ _, contDiffOn_id, fun _ _ => rfl⟩
  exact ((hc.differentiableOn (by simp)).differentiableAt univ_mem).congr_of_eventuallyEq
    (Eventually.of_forall fun t => (he t (mem_univ _) (isFree_empty t)).symm)

/-- In the charts `x` and `(x₀ + x₁, x₁, x₂)` the components `(1, 0, 0)` and `(1, 1, 0)` of `dx₀`
are a 1-form and a connection. -/
theorem isOneForm_sheared :
    GaugeAnalysis.WebsExamples.shearBundle.IsOneForm GaugeAnalysis.WebsExamples.shearForm ∧
      GaugeAnalysis.WebsExamples.shearBundle.IsConnection GaugeAnalysis.WebsExamples.shearForm :=
  ⟨GaugeAnalysis.WebsExamples.isOneForm_shearForm, GaugeAnalysis.WebsExamples.isConnection_shearForm⟩

/-- A rotation of frames with a kink is no isomorphism of the trivial bundle with itself. -/
theorem not_isBundleIso_kink :
    ¬ trivialBundle.IsBundleIso trivialBundle GaugeAnalysis.WebsProbes.kinkRotation :=
  GaugeAnalysis.WebsProbes.not_isBundleIso_kinkRotation

/-- `cos (t / 2) + i sin (t / 2)` lies over the rotation by `t`, and its inverse lies over it for no
quarter turn. -/
theorem liftsRotation_turn :
    (∀ t, LiftsRotation (GaugeAnalysis.WebsProbes.turnLift t) (rotation t)) ∧
      ¬ LiftsRotation (star (GaugeAnalysis.WebsProbes.turnLift (Real.pi / 2)))
          (rotation (Real.pi / 2)) :=
  ⟨GaugeAnalysis.WebsProbes.liftsRotation_rotation, GaugeAnalysis.WebsProbes.not_liftsRotation_quarter⟩

/-! ### Smoothness is asked to every order, and forms change between charts -/

/-- Some continuously differentiable components are neither a connection nor a form on the trivial
bundle: connections and forms are smooth. -/
theorem exists_once_differentiable_not_isConnection :
    ∃ B : FrameOneForm (smoothAtlas 3), (∀ μ, ContDiff ℝ 1 fun x => B () x μ) ∧
      ¬ trivialBundle.IsOneForm B ∧ ¬ trivialBundle.IsConnection B :=
  have h := GaugeAnalysis.WebsExamples.not_isConnection_onceForm
  ⟨_, GaugeAnalysis.WebsExamples.contDiff_one_onceForm, h.2, h.1⟩

/-- Some continuously differentiable rotations of the frames are no automorphism of the trivial
bundle, and are the change of frames between two charts of space in no bifold bundle. -/
theorem exists_once_differentiable_not_isBundleIso :
    ∃ τ : FrameZeroForm (smoothAtlas 3), ContDiff ℝ 1 (τ ()) ∧
      ¬ trivialBundle.IsBundleIso trivialBundle τ ∧
      ∀ P : BifoldBundle doubleAtlas, ∃ x, P.transition false true x x ≠ τ () x :=
  ⟨_, GaugeAnalysis.WebsExamples.contDiff_one_onceRotation,
    GaugeAnalysis.WebsExamples.not_isBundleIso_onceRotation,
    fun P => not_forall.1 fun h => GaugeAnalysis.WebsExamples.not_bifoldBundle_onceRotation ⟨P, h⟩⟩

/-- The components of `dx₀ ∧ dx₂` in the two sheared charts are a two-form; multiplied by zero in
one chart and by one in the other they are none. -/
theorem isTwoForm_between_charts :
    GaugeAnalysis.WebsExamples.shearBundle.IsTwoForm GaugeAnalysis.WebsExamples.shearTwoForm ∧
      ¬ GaugeAnalysis.WebsExamples.shearBundle.IsTwoForm fun i x μ ν =>
        GaugeAnalysis.WebsExamples.amount i • GaugeAnalysis.WebsExamples.shearTwoForm i x μ ν :=
  ⟨GaugeAnalysis.WebsExamples.isTwoForm_shearTwoForm,
    GaugeAnalysis.WebsExamples.not_isTwoForm_oneChart⟩

/-! ### Frames that change by a constant rotation -/

/-- Two charts of space whose frames differ by the quarter turn about the axis `0`. -/
def quarterBundle : BifoldBundle doubleAtlas where
  transition i j _ _ := rotation ((weight j - weight i) * (Real.pi / 2))
  isRotation _ _ _ _ _ _ _ := isRotation_rotation _
  transition_self i x _ := by simp [rotation_zero]
  transition_comp i j l x y z _ _ _ _ _ := by
    rw [← rotation_add]
    congr 1
    ring
  exists_extension i j U ψ _ := ⟨_, contDiffOn_const, fun _ _ _ => rfl⟩
  nontrivial_action _ x _ s hs h1 := absurd (mem_signGroup_empty.1 hs) h1

/-- Constant components along the coordinate `0`: the rotations about the axis `1` in the first
chart, so those about the axis `2` in the second. -/
def quarterForm : FrameOneForm doubleAtlas :=
  fun i _ μ => if μ = 0 then cond (i : Bool) (cross 0 0 1) (cross 0 1 0) else 0

/-- A constant change of frames `g` carries the components `B` to `g B g⁻¹`, and not to
`g⁻¹ B g`: the quarter turn takes the axis `1` to the axis `2`. -/
theorem isConnection_quarter : quarterBundle.IsConnection quarterForm := by
  refine ⟨fun i μ => contDiffOn_const, fun i x hx => absurd (mem_univ _) hx, fun i x μ => ?_, ?_⟩
  · have hs : ∀ a b c, star (cross a b c) = -cross a b c := fun a b c => by
      rw [cross, ofMatrix, ← map_star, ← map_neg]
      congr 1
      ext k l
      fin_cases k <;> fin_cases l <;> simp
    unfold quarterForm
    split_ifs
    · cases i <;> exact hs _ _ _
    · rw [star_zero_end, neg_zero]
  intro i j U ψ hl r hr _ μ
  have hψ : ψ =ᶠ[𝓝 r] id := by
    filter_upwards [hl.1.mem_nhds hr] with q hq
    exact hl.2.2.2.2 q hq
  simp only [jacobian_of_eventuallyEq_id hψ, quarterBundle, pderiv, fderiv_fun_const]
  refine ContinuousLinearMap.ext fun v => ?_
  ext k
  fin_cases μ <;> fin_cases k <;> cases i <;> cases j <;>
    simp [quarterForm, cross, FlatModel.rotation, weight, ofMatrix_apply, Matrix.one_apply,
      mul_apply_eq_comp, Fin.sum_univ_three, zero_smul_end]

/-! ### Frames that do not commute -/

/-- Space in charts indexed by `ι`, all the identity. -/
def copiesAtlas (ι : Type) [Nonempty ι] : BifoldAtlas 3 𝓘(ℝ, Coord 3) (Coord 3) ∅ where
  Index := ι
  axes _ := ∅
  card_axes _ := by simp
  domain _ := univ
  isOpen_domain _ := isOpen_univ
  stable_domain _ _ _ _ _ := mem_univ _
  chart _ := id
  continuousOn_chart _ := continuousOn_id
  isOpen_image _ U hU _ := by simpa using hU
  chart_eq_iff _ x _ y _ := by
    constructor
    · exact fun h => ⟨1, one_mem_signGroup _, by simpa using h.symm⟩
    · rintro ⟨s, hs, rfl⟩
      simp [mem_signGroup_empty.1 hs]
  chart_mem_iff _ x _ := by simp [isFree_empty]
  exists_chart p := ⟨Classical.arbitrary ι, p, mem_univ _, rfl⟩
  contMDiffAt_chart _ _ _ _ := contMDiffAt_id
  bijective_mfderiv _ x _ _ := by
    rw [mfderiv_id]
    exact Function.bijective_id
  exists_lift _ _ x _ y _ h := ⟨univ, id, isOpen_univ, mem_univ _, subset_rfl, h,
    fun _ _ => mem_univ _, contDiffOn_id, fun _ _ => rfl⟩

open FarTopology.Excision.ParallelFrame (conjTurn eq_of_lifts liftsRotation_conjTurn lifts_mul
  unit_mul_star) in
open FurtherProofs.InstantonKnot.Official (isRotation_of_lifts) in
/-- In the chart `i` a unit quaternion `u i` turns the frame.  These turns need not commute, and the
bundle with the turned frames has a lift over space whose changes of frames are `u j (u i)⁻¹`. -/
theorem exists_spinLift_frames {ι : Type} [Nonempty ι] (u : ι → ℍ[ℝ]) (hu : ∀ i, ‖u i‖ = 1) :
    ∃ (P : BifoldBundle (copiesAtlas ι)) (L : SpinLift P univ),
      L.pieces = range (fun i => (i, univ)) ∧
        ∀ i j x, L.lift (i, univ) (j, univ) x x = u j * star (u i) := by
  have hl : ∀ i j, LiftsRotation (u j * star (u i)) (conjTurn (u j * star (u i))) := fun i j =>
    liftsRotation_conjTurn (by rw [norm_mul, norm_star, hu, hu, one_mul])
  have hc : ∀ i j l, u l * star (u j) * (u j * star (u i)) = u l * star (u i) := fun i j l => by
    rw [mul_assoc, ← mul_assoc (star (u j)), (unit_mul_star (hu j)).2, one_mul]
  let P : BifoldBundle (copiesAtlas ι) :=
    { transition := fun i j _ _ => conjTurn (u j * star (u i))
      isRotation := fun i j _ _ _ _ _ => isRotation_of_lifts (hl i j)
      transition_self := fun i _ _ => eq_of_lifts (hl i i) (by
        rw [(unit_mul_star (hu i)).1]
        exact liftsRotation_one)
      transition_comp := fun i j l _ _ _ _ _ _ _ _ =>
        eq_of_lifts (lifts_mul (hl j l) (hl i j)) (hc i j l ▸ hl i l)
      exists_extension := fun _ _ _ _ _ => ⟨fun _ => _, contDiffOn_const, fun _ _ _ => rfl⟩
      nontrivial_action := fun _ _ _ _ hs h1 => absurd (mem_signGroup_empty.1 hs) h1 }
  refine ⟨P, ⟨range fun i => (i, univ), ?_, fun m _ => ?_, fun p q _ _ => u q.1 * star (u p.1),
    fun p _ q _ _ _ _ _ _ => hl p.1 q.1, fun p _ q _ o _ _ _ _ _ _ _ _ _ => hc p.1 q.1 o.1,
    fun _ _ _ _ _ _ _ => continuousOn_const⟩, rfl, fun _ _ _ => rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨isOpen_univ, fun x _ => ⟨⟨mem_univ _, isFree_empty x⟩, mem_univ _⟩⟩
  · exact ⟨_, ⟨Classical.arbitrary ι, rfl⟩, m, mem_univ _, rfl⟩

/-- An isomorphism of bifold bundles carries each connection of the first to a connection of the
second that corresponds to it. -/
theorem exists_isConnection_carried {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P Q : BifoldBundle A}
    {τ : FrameZeroForm A} {B : FrameOneForm A} (hτ : P.IsBundleIso Q τ) (hB : P.IsConnection B) :
    ∃ B', Q.IsConnection B' ∧ Carries τ B B' :=
  ⟨_, GaugeAnalysis.Marking.isConnection_carriedForm hτ hB,
    GaugeAnalysis.Marking.carries_carriedForm hτ⟩

/-! ### Components off the charts -/

section Components

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {S : Set M} {A : BifoldAtlas n (𝓡 n) M S} {P : BifoldBundle A}

/-- A connection is determined by its components on the charts. -/
theorem isConnection_ext {B B' : FrameOneForm A} (h : P.IsConnection B) (h' : P.IsConnection B')
    (e : ∀ i, EqOn (B i) (B' i) (A.domain i)) : B = B' :=
  funext fun i => funext fun x => (em (x ∈ A.domain i)).elim (e i ·) fun hx => by
    rw [h.2.1 i x hx, h'.2.1 i x hx]

/-- So are the sections, the 1-forms and the 2-forms of the adjoint bundle. -/
theorem isForm_ext :
    (∀ a a', P.IsZeroForm a → P.IsZeroForm a' → (∀ i, EqOn (a i) (a' i) (A.domain i)) → a = a') ∧
    (∀ a a', P.IsOneForm a → P.IsOneForm a' → (∀ i, EqOn (a i) (a' i) (A.domain i)) → a = a') ∧
    ∀ a a', P.IsTwoForm a → P.IsTwoForm a' → (∀ i, EqOn (a i) (a' i) (A.domain i)) → a = a' := by
  refine ⟨fun a a' h h' e => ?_, fun a a' h h' e => ?_, fun a a' h h' e => ?_⟩ <;>
    exact funext fun i => funext fun x => (em (x ∈ A.domain i)).elim (e i ·) fun hx => by
      rw [h.2.1 i x hx, h'.2.1 i x hx]

end Components

/-! ### The lifts of a bundle -/

/-- **The values of lifts**: where the frames of two charts differ by the rotation by `x₀` about the
axis `0`, a lift has, up to sign, the quaternion of half that angle, so that its square is
`cos x₀ + i sin x₀`.  There is such a lift over the whole of space. -/
theorem lift_mul_self {R : Set (Coord 3)} (L : SpinLift changeBundle R) :
    ∀ p ∈ L.pieces, ∀ q ∈ L.pieces, p.1 = false → q.1 = true → ∀ x ∈ p.2 ∩ q.2,
      L.lift p q x x * L.lift p q x x = ⟨Real.cos (x 0), Real.sin (x 0), 0, 0⟩ :=
  fun _ hp _ hq h0 h1 _ hx => GaugeAnalysis.Lifts.lift_mul_self_changeBundle L hp hq h0 h1 hx.1 hx.2

/-- **A full turn of the frames changes the sign of a lift**, and there is a lift with both charts
as its pieces. -/
theorem lift_full_turn :
    (∃ L : SpinLift changeBundle univ, L.pieces = {(false, univ), (true, univ)}) ∧
    ∀ L : SpinLift changeBundle univ, L.pieces = {(false, univ), (true, univ)} →
      L.lift (false, univ) (true, univ) (pt (2 * Real.pi) 0 0) (pt (2 * Real.pi) 0 0) =
        -L.lift (false, univ) (true, univ) (pt 0 0 0) (pt 0 0 0) :=
  ⟨⟨GaugeAnalysis.Lifts.halfLift, rfl⟩, fun L hL => GaugeAnalysis.Lifts.lift_changeBundle_turn L
    (hL ▸ Or.inl rfl) (hL ▸ Or.inr rfl) rfl rfl fun _ => ⟨mem_univ _, mem_univ _⟩⟩

/-- **One lift**: over the whole of space any two lifts of the trivial bundle are isomorphic to the
lift in one piece. -/
theorem isCompatible_flatLift_univ (L : SpinLift trivialBundle (univ : Set (Coord 3))) :
    L.IsCompatible (flatLift isOpen_univ) univ fun _ _ => 1 :=
  GaugeAnalysis.Lifts.isCompatible_flatLift_univ L

/-- **Two lifts**: off a line the lifts of the trivial bundle fall into two classes, that of the
lift in one piece and that of the lift with monodromy `-1` around the line. -/
theorem isCompatible_twistedLift_iff (L : SpinLift trivialBundle offLine) :
    (L.IsCompatible twistedLift offLine fun _ _ => 1) ↔
      ¬ L.IsCompatible (flatLift GaugeAnalysis.Marking.isOpen_offLine) offLine fun _ _ => 1 :=
  GaugeAnalysis.Marking.isCompatible_twistedLift_iff L

open FarTopology.Excision in
/-- **No lift**: the bundle of odd degree on the circle times the sphere has a nonzero second
Stiefel-Whitney class, and it has no lift; off the circle over a pole it has one. -/
theorem isEmpty_spinLift_odd :
    IsEmpty (SpinLift GaugeAnalysis.SphereMarking.lineBundle univ) ∧
      Nonempty (SpinLift GaugeAnalysis.SphereMarking.lineBundle (univ \ (∅ ∪ SphereCircle.curve))) :=
  ⟨GaugeAnalysis.SphereMarking.isEmpty_spinLift_lineBundle, ⟨GaugeAnalysis.SphereMarking.rootLift⟩⟩

/-! ### Which sets mark -/

/-- The marked region is open and `w` is closed in it. -/
theorem isOpen_of_isMarking {U w R : Set (Coord 3)} {L : SpinLift trivialBundle R}
    (h : L.IsMarking U w) : IsOpen U ∧ IsOpen (U \ w) := by
  have hR : IsOpen (U \ w) :=
    (h.1.trans (by rw [empty_union])) ▸ GaugeAnalysis.MarkedExamples.isOpen_range L
  refine ⟨isOpen_iff_mem_nhds.2 fun m hm => ?_, hR⟩
  by_cases hw : m ∈ w
  · simpa using (h.2 m ⟨⟨hw, hm⟩, id⟩).1.1
  · exact Filter.mem_of_superset (hR.mem_nhds ⟨hm, hw⟩) sdiff_subset

/-- Monodromy is asked round each part of `w`: a lift off two parallel lines with monodromy `-1`
around one of them only is no marking by the two. -/
theorem not_isMarking_parallel :
    (∀ m ∈ axis ∪ GaugeAnalysis.Marking.upperLine,
      IsCodimTwoAt 3 univ (axis ∪ GaugeAnalysis.Marking.upperLine) m) ∧
    ¬ GaugeAnalysis.Marking.parallelLift.IsMarking univ (axis ∪ GaugeAnalysis.Marking.upperLine) :=
  ⟨fun _ => GaugeAnalysis.Marking.isCodimTwoAt_parallel, GaugeAnalysis.Marking.not_isMarking_parallelLift⟩

/-- The set `w` is a submanifold: off two lines that cross there is a lift that extends across no
point of them, and it is no marking by the two lines. -/
theorem not_isMarking_crossing :
    (∀ N : Set (Coord 3), IsOpen N → (N ∩ GaugeAnalysis.Marking.crossing).Nonempty →
      ∀ L : SpinLift trivialBundle N, ¬ GaugeAnalysis.Marking.crossingLift.IsCompatible L
        (N \ GaugeAnalysis.Marking.crossing) fun _ _ => 1) ∧
    ¬ GaugeAnalysis.Marking.crossingLift.IsMarking univ GaugeAnalysis.Marking.crossing :=
  ⟨fun _ hN ⟨_, hm⟩ => GaugeAnalysis.Marking.not_isCompatible_crossingLift hN hm,
    GaugeAnalysis.Marking.not_isMarking_crossing (mem_univ _) _⟩

/-- The trivial bundle is marked by a line exactly with the lifts isomorphic to that of monodromy
`-1`. -/
theorem isMarking_axis_iff (L : SpinLift trivialBundle offLine) :
    L.IsMarking univ axis ↔ L.IsCompatible twistedLift offLine fun _ _ => 1 := by
  refine ⟨fun h => (isCompatible_twistedLift_iff L).2 fun h' => (isMarking_flatLift _).1
    (GaugeAnalysis.BifoldConnection.isMarking_of_isCompatible rfl h' h), fun h => ?_⟩
  have h' := GaugeAnalysis.BifoldConnection.isCompatible_symm
    (GaugeAnalysis.BifoldConnection.isBundleIso_refl _) h
  exact GaugeAnalysis.BifoldConnection.isMarking_of_isCompatible rfl (by simpa using h')
    isMarking_twistedLift

/-- **Monodromy `-1`**: off a submanifold of codimension two a lift is a marking exactly if its
frames, carried once round a small circle about the submanifold, come back with the opposite
sign. -/
theorem isMarking_iff_changesSignAt {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {A : BifoldAtlas n I M (∅ : Set M)} {P : BifoldBundle A} {R U w : Set M} (L : SpinLift P R) :
    L.IsMarking U w ↔ R = U \ w ∧
      ∀ m ∈ w ∩ U, IsCodimTwoAt n U w m ∧ GaugeAnalysis.Marking.ChangesSignAt L w m :=
  GaugeAnalysis.Marking.isMarking_iff_changesSignAt L

open FarTopology.Excision in
/-- **A closed example**: on the circle times the sphere the bundle of odd degree has a connection
marked by the circle over a pole. -/
theorem exists_markedConnection_odd :
    ∃ c : MarkedConnection SphereCircle.sphereAtlas univ SphereCircle.curve,
      c.bundle = GaugeAnalysis.SphereMarking.lineBundle :=
  ⟨GaugeAnalysis.SphereMarking.markedConnection, rfl⟩

/-- Whether a lift is a marking depends on what lies off the singular set alone. -/
theorem isMarking_congr {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S U U' w w' R : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A}
    (L : SpinLift P R) (hU : U \ S = U' \ S) (hw : (w ∩ U) \ S = (w' ∩ U') \ S) :
    L.IsMarking U w ↔ L.IsMarking U' w' :=
  ⟨ArcMarking.isMarking_of_eq hU hw, ArcMarking.isMarking_of_eq hU.symm hw.symm⟩

/-- **An arc may end on the singular set**: the product connection of the turning bundle is marked
by a half-line that begins on the singular line at right angles to it. -/
theorem exists_markedConnection_ray :
    ∃ c : MarkedConnection lineAtlas univ ArcMarking.ray, c.form = fun _ _ _ => 0 :=
  have ⟨c, _, hc⟩ := ArcMarking.exists_markedConnection_ray lineBundle
    (fun x y _ hne => (show lineBundle.transition () () x y = halfTurn from if_neg hne) ▸
      liftsRotation_halfTurn.1) isConnection_lineBundle
  ⟨c, hc⟩

/-! ### Bundles over convex charts -/

section Convex

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A B : BifoldAtlas n I M S}

/-- Over convex charts no bundle is missing: one that has frames on smaller charts alone is
isomorphic to the restriction of a bundle with frames on the convex charts. -/
theorem exists_bundle_of_smaller_charts {f : B.Index → A.Index}
    (hf : ∀ j, B.domain j ⊆ A.domain (f j) ∧ EqOn (B.chart j) (A.chart (f j)) (B.domain j))
    (hA : ∀ i, Convex ℝ (A.domain i)) (Q : BifoldBundle B) :
    ∃ (P : BifoldBundle A) (τ : FrameZeroForm B), (∀ j, ContDiffOn ℝ ∞ (τ j) (B.domain j)) ∧
      (∀ j, ∀ x ∈ B.domain j, IsRotation (τ j x)) ∧
        ∀ i j x y, B.IsRegularPoint i x → B.IsRegularPoint j y → B.chart i x = B.chart j y →
          Q.transition i j x y * τ i x = τ j y * P.transition (f i) (f j) x y :=
  BifoldAtlas.IsRestriction.exists_isBundleIso hf hA Q

/-- Every bifold has an atlas with convex charts: restrict the charts of any atlas to balls. -/
theorem exists_convex_charts (A : BifoldAtlas n I M S) :
    ∃ (B : BifoldAtlas n I M S) (f : B.Index → A.Index),
      (∀ j, B.domain j ⊆ A.domain (f j) ∧ EqOn (B.chart j) (A.chart (f j)) (B.domain j)) ∧
        ∀ j, Convex ℝ (B.domain j) :=
  A.exists_isRestriction_convex

end Convex

/-! ### Connections marked by a bundle -/

/-- **Marked connections are triples `(E, A, σ)`.**  Let the marking bundle `P` over the region `U`
of a bifold have a lift with monodromy `-1` around `w`.  Let the dimension be three, or four
if no part of `U \ S` but the empty one is compact and open.  Then the bifold connections with an
isomorphism `σ` from `P` are the marked connections by `(U, w)`, up to isomorphisms over the
identity, and `τ` is an isomorphism of these exactly if it carries one connection to the other and
`σ⁻¹ τ σ'` lifts to the gauge group of determinant one. -/
theorem exists_markedConnection_of_marking {n : ℕ} {M : Type} [TopologicalSpace M]
    [SigmaCompactSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] {S U w : Set M} {A : BifoldAtlas n (𝓡 n) M S} {P : BifoldBundle A}
    (hn : n = 3 ∨ n = 4 ∧ ∀ K ⊆ U \ S, IsCompact K → IsOpen K → K = ∅)
    {L : SpinLift P (U \ (S ∪ w))} (hL : L.IsMarking U w) :
    ∃ F : BundleMarking.Connection P U → MarkedConnection A U w,
      (∀ c, (F c).bundle = c.bundle ∧ (F c).form = c.form) ∧
        (∀ c' c τ, (F c').IsIso (F c) τ ↔ c'.IsIso c τ) ∧ ∀ c, ∃ s, (F s).IsIso c fun _ _ => 1 :=
  BundleMarking.exists_markedConnection_surjective
    (by simpa using hn.imp (fun h => h ▸ Nat.lt_succ_self 3) id) hL

section Groupoid

open CategoryTheory

variable {n : ℕ} {M : Type} [TopologicalSpace M] [SigmaCompactSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {S U w : Set M}
  {A : BifoldAtlas n (𝓡 n) M S} {P : BifoldBundle A} {L : SpinLift P (U \ (S ∪ w))}

/-- The groupoid of marked connections is equivalent to that of the triples `(E, A, σ)`. -/
theorem nonempty_equivalence (hL : L.IsMarking U w)
    (hn : n = 3 ∨ n = 4 ∧ ∀ K ⊆ U \ S, IsCompact K → IsOpen K → K = ∅) :
    Nonempty (BundleMarking.Connection P U ≌ MarkedConnection A U w) :=
  BundleMarking.nonempty_equivalence
    (by simpa using hn.imp (fun h => h ▸ Nat.lt_succ_self 3) id) hL

end Groupoid

/-- **The gauge group of determinant one**: an automorphism of a bundle extends to a lift to `SU(2)`
exactly if it lifts to a section of the associated bundle with fibre `SU(2)`. -/
theorem isCompatible_iff_section {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {S R : Set M} {A : BifoldAtlas n (𝓡 n) M S}
    {P : BifoldBundle A} {τ : FrameZeroForm A} (hτ : P.IsBundleIso P τ) (L : SpinLift P R) :
    L.IsCompatible L R τ ↔ ∃ g, BundleMarking.IsSpinSection P R τ g :=
  BundleMarking.isCompatible_iff_exists_isSpinSection (.of_isBundleIso hτ) L subset_rfl

/-- **Every marking bundle is given by a submanifold.**  On a closed bifold each bundle has, over
each region that is open off the singular set, a lift to `SU(2)` off a submanifold `w` of
codimension two, with monodromy `-1` around it. -/
theorem exists_isMarking_of_isOpen {n : ℕ} (hn : n < 6) {M : Type} [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] {S U : Set M} {A : BifoldAtlas n (𝓡 n) M S} (P : BifoldBundle A)
    (hU : IsOpen (U \ S)) : ∃ (w : Set M) (L : SpinLift P (U \ (S ∪ w))), L.IsMarking U w :=
  GaugeAnalysis.Marking.exists_isMarking P hn hU

end BifoldConnectionSanity

end InstantonWeb

namespace Supplements.BifoldConnectionSanity

open InstantonWeb InstantonWeb.BifoldConnectionSanity InstantonWeb.BifoldSanity
  InstantonWeb.FlatModel InstantonWeb.VertexModel GaugeAnalysis.Marking
open scoped Manifold ContDiff Topology
open Set

/-! ### The models by their formulas -/

/-- Space has one chart, the identity, without axes, and the frames of its bundle never change. -/
theorem trivialBundle_eq :
    (∀ i, (smoothAtlas 3).axes i = ∅ ∧ (smoothAtlas 3).domain i = univ ∧
      (smoothAtlas 3).chart i = id) ∧ trivialBundle.transition = fun _ _ _ _ => 1 :=
  ⟨fun _ => ⟨rfl, rfl, rfl⟩, rfl⟩

/-- Space has two charts, both the identity, and the frames over them differ by the rotation by
`x 0` about the axis `0`.  The components of a connection differ by its generator. -/
theorem changeBundle_eq (x y : Coord 3) :
    (∀ i, doubleAtlas.axes i = ∅ ∧ doubleAtlas.domain i = univ ∧ doubleAtlas.chart i = id) ∧
      changeBundle.transition false true x y = Matrix.toEuclideanCLM (𝕜 := ℝ)
        !![1, 0, 0; 0, Real.cos (x 0), -Real.sin (x 0); 0, Real.sin (x 0), Real.cos (x 0)] ∧
      changeForm false x = 0 ∧ changeForm true x = fun μ => if μ = 0 then
        -Matrix.toEuclideanCLM (𝕜 := ℝ) !![0, 0, 0; 0, 0, -1; 0, 1, 0] else 0 := by
  refine ⟨fun _ => ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · simp [changeBundle, weight, FlatModel.rotation, ofMatrix]
  · funext μ
    simp [changeForm, weight, zero_smul_end]
  · funext μ
    simp only [changeForm, weight, if_true, generator, ofMatrix]
    split_ifs
    · exact ContinuousLinearMap.ext fun v => neg_one_smul ℝ _
    · rfl

/-- **The lifts off a line**: one has a single piece.  The other has two, the complements of two
half planes that end on the line, and its change between them is the sign of the height. -/
theorem twistedLift_eq {R : Set (Coord 3)} (hR : IsOpen R) :
    axis = {x | x 1 = 0 ∧ x 2 = 0} ∧ offLine = univ \ (∅ ∪ axis) ∧
      ((flatLift hR).pieces = {((), R)} ∧ (flatLift hR).lift = fun _ _ _ _ => 1) ∧
      twistedLift.pieces = {((), {x | x 2 ≠ 0 ∨ 0 < x 1}), ((), {x | x 2 ≠ 0 ∨ x 1 < 0})} ∧
      ∀ p q x y, (p = q → twistedLift.lift p q x y = 1) ∧
        (p ≠ q → twistedLift.lift p q x y = if 0 < x 2 then 1 else -1) := by
  refine ⟨rfl, rfl, ⟨rfl, rfl⟩, ?_, fun p q x y => ⟨fun h => if_pos h, fun h => if_neg h⟩⟩
  exact congrArg₂ (fun a b => ({((), a), ((), b)} : Set (Unit × Set (Coord 3))))
    (by simp [FlatModel.slit]) (by simp [FlatModel.slit])

/-- Space round three coplanar rays has one chart, the quotient map by the sign changes of product
one, and frames at two points of an orbit differ by the sign change between them. -/
theorem vertexBundle_eq (i j : vertexAtlas.Index) (x : Coord 3) :
    tripod = {p | p 2 = 0 ∧ (p 1 = 0 ∧ 0 ≤ p 0 ∨ p 0 = 0 ∧ p 1 ≤ 0 ∨ p 0 + p 1 = 0 ∧ 0 ≤ p 1)} ∧
      vertexAtlas.axes i = Finset.univ ∧ vertexAtlas.domain i = univ ∧
      vertexAtlas.chart i x = !₂[x 0 ^ 2 - x 1 ^ 2, x 1 ^ 2 - x 2 ^ 2, x 0 * x 1 * x 2] ∧
      (IsFree Finset.univ x → ∀ s ∈ signGroup Finset.univ,
        vertexBundle.transition i j x (signAct s x) =
          Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun k => ((s k : ℤ) : ℝ))) :=
  ⟨rfl, rfl, rfl, rfl, fun hx _ hs => congrArg signMatrix (signTo_signAct hx hs)⟩

open GaugeAnalysis.WebsExamples in
/-- Space has two charts that differ by a shear, the bundle is trivial in both, and `dx₀` has the
components `(1, 0, 0)` in one and `(1, 1, 0)` in the other. -/
theorem shearBundle_eq (x : Coord 3) (μ : Fin 3) :
    (∀ i, shearAtlas.axes i = ∅ ∧ shearAtlas.domain i = univ) ∧
      shearAtlas.chart false x = x ∧ shearAtlas.chart true x = !₂[x 0 + x 1, x 1, x 2] ∧
      shearBundle.transition = (fun _ _ _ _ => 1) ∧
      shearForm false x μ = (![1, 0, 0] μ : ℝ) • generator ∧
      shearForm true x μ = (![1, 1, 0] μ : ℝ) • generator := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, ?_, ?_, rfl, rfl, rfl⟩
  · ext k
    fin_cases k <;> simp [shearAtlas, amount, shear_apply]
  · ext k
    fin_cases k <;> simp [shearAtlas, amount, shear_apply]

/-! ### Markings by curves -/

/-- No lift of any bundle is a marking by two lines that cross. -/
theorem not_isMarking_lines {P : BifoldBundle (smoothAtlas 3)} {R : Set (Coord 3)}
    (L : SpinLift P R) : ¬ L.IsMarking univ {x | x 0 * x 1 = 0 ∧ x 2 = 0} :=
  GaugeAnalysis.Marking.not_isMarking_crossing (mem_univ _) L

open FarTopology.Excision in
/-- **The circle times the sphere** has a connection marked by the circle over a point, and no lift
of its bundle. -/
theorem exists_markedConnection_circle :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (e : (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        ≃ₘ^∞⟮(𝓡 1).prod (𝓡 2), 𝓡 3⟯ M) (A : BifoldAtlas 3 (𝓡 3) M ∅) (p : _)
      (c : MarkedConnection A univ (e '' (univ ×ˢ {p}))), IsEmpty (SpinLift c.bundle univ) := by
  have key (w) (h : SphereCircle.curve = w) :
      ∃ c : MarkedConnection SphereCircle.sphereAtlas univ w, IsEmpty (SpinLift c.bundle univ) := by
    subst h
    exact ⟨GaugeAnalysis.SphereMarking.markedConnection,
      GaugeAnalysis.SphereMarking.isEmpty_spinLift_lineBundle⟩
  refine ⟨_, _, _, Knot.UnknotSurgery.toCarrier, SphereCircle.sphereAtlas, -SphereCircle.north,
    key _ (Set.ext fun y => ⟨fun h => ⟨SphereCircle.parts y, ⟨mem_univ _, h⟩,
      SphereCircle.point_parts y⟩, ?_⟩)⟩
  rintro ⟨q, hq, rfl⟩
  exact (congrArg Prod.snd (SphereCircle.parts_point q)).trans hq.2

/-! ### Strong marking -/

/-- **Marking data that cover a vertex are strong.**  On a connected bifold let the marked region
contain a neighbourhood of a vertex, the centre of a chart with the Klein four-group.  Then the
identity is the only automorphism of a marked connection. -/
theorem eq_one_of_vertex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [PreconnectedSpace M] {S U w : Set M} {A : BifoldAtlas 3 I M S}
    {c : MarkedConnection A U w} {τ : FrameZeroForm A} (hτ : c.IsIso c τ) {i j : A.Index}
    (hi : A.axes i = Finset.univ) (h0 : 0 ∈ A.domain i) (hU : U \ w ∈ 𝓝 (A.chart i 0))
    {x : Coord 3} (hx : x ∈ A.domain j) : τ j x = 1 :=
  GaugeAnalysis.StrongMarking.eq_one_of_vertex hτ hi h0 hU hx

open scoped ComplexOrder in
/-- **An arc that starts on a singular circle makes marking data strong.**  On a connected bifold
let the marked region contain a solid torus with the singular set as its core, no vertex on it, and
let `w` be one radius in this torus.  Then the identity is the only automorphism of a marked
connection. -/
theorem eq_one_of_circle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [PreconnectedSpace M] {S U w : Set M}
    {A : BifoldAtlas 3 I M S} {Φ : OpenPartialHomeomorph M (Circle × ℂ)} {δ : ℝ} (hδ : 0 < δ)
    (hΦ : Φ.target = univ ×ˢ Metric.ball 0 δ) (hU : Φ.source ⊆ U)
    (hS : ∀ m ∈ Φ.source, m ∈ S ↔ (Φ m).2 = 0)
    (hw : ∀ m ∈ Φ.source \ S, m ∈ w ↔ (Φ m).1 = 1 ∧ (Φ m).2 = ‖(Φ m).2‖)
    (h2 : ∀ i, ∀ x ∈ A.domain i, A.chart i x ∈ Φ.source ∩ S → {k ∈ A.axes i | x k = 0}.card = 2)
    {c : MarkedConnection A U w} {τ : FrameZeroForm A} (hτ : c.IsIso c τ) {i : A.Index}
    {x : Coord 3} (hx : x ∈ A.domain i) : τ i x = 1 := by
  refine StrongMarking.eq_one_of_circle ⟨hδ, hΦ, hS _, fun {m} hm hm' => ?_⟩ hU h2 hτ hx
  rw [hw m ⟨hm, hm'⟩, Complex.mem_slitPlane_iff_not_le_zero, not_not, neg_nonpos]
  exact and_congr_right'
    ⟨fun h => h ▸ mod_cast norm_nonneg _, fun h => (RCLike.norm_of_nonneg' h).symm⟩

/-- **A ball with a Hopf link and an arc is strong marking data.**  Beside a web in the three-sphere
let the singular set contain a Hopf link in the marked ball, and let `w` be an arc that joins its
two circles.  Then the identity is the only automorphism of a marked connection. -/
theorem eq_one_of_hopf {K : Web} {r : ℝ} (hr : IsBallRadius K r)
    {A : BifoldAtlas 3 (𝓡 3) ThreeSphere (sharpSet K r)}
    {c : MarkedConnection A (markedBall r) (hopfArc r)} {τ : FrameZeroForm A} (hτ : c.IsIso c τ)
    {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) : τ i x = 1 :=
  StrongMarking.eq_one_of_hopf hr hτ hx

/-- The curvature `dB + B ∧ B` is zero on the charts. -/
def IsFlat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
    {A : BifoldAtlas 3 I M S} (B : FrameOneForm A) : Prop :=
  ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, pderiv μ (fun y => B i y ν) x - pderiv ν (fun y => B i y μ) x +
    (B i x μ * B i x ν - B i x ν * B i x μ) = 0

/-- **The Hopf link, marked by a ball with an arc** that joins its circles, has one flat marked
connection up to isomorphism. -/
theorem exists_flat_hopf {r : ℝ} (hr : 0 < r) :
    ∃ A : BifoldAtlas 3 (𝓡 3) ThreeSphere (sharpSet Web.empty r),
      (∃ c : MarkedConnection A (markedBall r) (hopfArc r), IsFlat c.form) ∧
        ∀ c c' : MarkedConnection A (markedBall r) (hopfArc r), IsFlat c.form → IsFlat c'.form →
          ∃ τ, c.IsIso c' τ := by
  refine ⟨GaugeAnalysis.EmptyWebFlat.flatAtlas hr, ⟨⟨GaugeAnalysis.EmptyWebFlat.flatBundle hr, 0,
    GaugeAnalysis.EmptyWebFlat.isConnection_zero hr, GaugeAnalysis.EmptyWebFlat.arcLift hr,
    GaugeAnalysis.EmptyWebFlat.isMarking_arcLift hr⟩, fun i x _ μ ν => ?_⟩,
    fun c c' hc hc' => GaugeAnalysis.EmptyWebValue.exists_isIso c c' hc hc'⟩
  simp [pderiv]

/-- Two vector fields that turn with the four-group. -/
def vertexFields (x : Coord 3) : Coord 3 × Coord 3 :=
  (pt (x 1 * x 2) (x 0 * x 2) (-(x 0 * x 1)), x)

/-- They are independent at the free points. -/
theorem linearIndependent_vertexFields {x : Coord 3}
    (hx : IsFree (Finset.univ : Finset (Fin 3)) x) :
    LinearIndependent ℝ ![(vertexFields x).1, (vertexFields x).2] := by
  rw [LinearIndependent.pair_iff]
  intro a b h
  have h0 := congrArg (fun y : Coord 3 => y 0) h
  have h1 := congrArg (fun y : Coord 3 => y 1) h
  have h2 := congrArg (fun y : Coord 3 => y 2) h
  simp [vertexFields] at h0 h1 h2
  have hf := (isFree_iff x).1 hx
  push Not at hf
  have hb : b = 0 := by
    have h02 : b * (x 0 ^ 2 + x 2 ^ 2) = 0 := by linear_combination x 0 * h0 + x 2 * h2
    refine (mul_eq_zero.1 h02).resolve_right fun h => hf.2.1 ?_ ?_ <;> nlinarith
  subst hb
  refine ⟨by_contra fun ha => ?_, rfl⟩
  simp [ha] at h0 h1 h2
  tauto

theorem signMatrix_apply (s : Fin 3 → ℤˣ) (x : Coord 3) : signMatrix s x = signAct s x :=
  coord_ext fun k => by simp [signMatrix, ofMatrix_apply, Matrix.diagonal_apply]

theorem vertexFields_signAct {s : Fin 3 → ℤˣ} (hs : s ∈ signGroup (Finset.univ : Finset (Fin 3)))
    (x : Coord 3) : vertexFields (signAct s x) =
      (signMatrix s (vertexFields x).1, signMatrix s (vertexFields x).2) := by
  rw [signMatrix_apply, signMatrix_apply]
  refine Prod.ext (coord_ext fun k => ?_) rfl
  rcases mem_signGroup_cases hs with rfl | ⟨l, rfl⟩
  · simp
  · fin_cases l <;> fin_cases k <;> simp [vertexFields, halfTurnAt]

/-- So they give a frame of the bundle at a vertex, off the singular set. -/
theorem isFrameOver_vertexBundle :
    IsFrameOver vertexBundle (univ \ (tripod ∪ ∅)) fun _ x => pairFrame (vertexFields x) where
  continuousOn _ := continuousOn_pairFrame.comp (by unfold vertexFields pt; fun_prop) fun _ hx =>
    linearIndependent_vertexFields hx.1.2
  isRotation _ _ hx _ := isRotation_pairFrame (linearIndependent_vertexFields hx.2)
  transition_mul _ _ x y hx _ h _ := by
    obtain ⟨s, hs, rfl⟩ := (invariants_eq_iff x y).1 h
    have hT : IsRotation (signMatrix s) := signTo_signAct hx.2 hs ▸
      vertexBundle.isRotation () () x _ hx ‹_› h
    rw [vertexFields_signAct hs, pairFrame_rotate hT (linearIndependent_vertexFields hx.2)]
    exact congrArg (signMatrix · * _) (signTo_signAct hx.2 hs)

theorem isOpen_compl_tripod : IsOpen (univ \ (tripod ∪ ∅) : Set (Coord 3)) := by
  have h : (univ \ (tripod ∪ ∅) : Set (Coord 3)) = invariants '' {x | IsFree Finset.univ x} := by
    refine Set.ext fun m => ⟨fun hm => ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := invariants_surjective m
      exact ⟨x, by_contra fun hx => hm.2 (.inl ((invariants_mem_tripod x).2 hx)), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨trivial, fun h => (invariants_mem_tripod x).1 (by simpa using h) hx⟩
  exact h ▸ isOpen_image_invariants isOpen_isFree

/-- The product connection at a vertex, marked on all of space. -/
def markedVertex : MarkedConnection vertexAtlas univ ∅ where
  bundle := vertexBundle
  form := fun _ _ _ => 0
  isConnection := isConnection_vertexBundle
  spin := frameLift isFrameOver_vertexBundle isOpen_compl_tripod fun _ h h' => h.2 (.inl h')
  isMarking := ⟨rfl, by simp⟩

/-- The product connection at a vertex, marked nowhere. -/
def unmarkedVertex : MarkedConnection vertexAtlas ∅ ∅ where
  bundle := vertexBundle
  form := fun _ _ _ => 0
  isConnection := isConnection_vertexBundle
  spin :=
    { pieces := ∅
      isOpen_piece := by simp
      exists_piece := by simp
      lift := fun _ _ _ _ => 1
      liftsRotation := by simp
      lift_comp := by simp
      continuousOn_lift := by simp }
  isMarking := ⟨rfl, by simp⟩

/-- The rotations that commute with the half turns of the four-group are its elements. -/
theorem exists_eq_signMatrix {h : End3} (hr : IsRotation h)
    (hc : ∀ k, signMatrix (halfTurnAt k) * h = h * signMatrix (halfTurnAt k)) :
    ∃ s ∈ signGroup (Finset.univ : Finset (Fin 3)), h = signMatrix s := by
  obtain ⟨M, rfl⟩ : ∃ M, h = ofMatrix M :=
    ⟨(Matrix.toEuclideanCLM (𝕜 := ℝ)).symm h,
      ((Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply h).symm⟩
  have h0 : ∀ a b, a ≠ b → M a b = 0 := fun a b hab => by
    have := congrArg (fun f : End3 => f (EuclideanSpace.single b 1) a) (hc a)
    simp [signMatrix, ofMatrix_apply, Matrix.diagonal_apply, halfTurnAt, hab.symm] at this
    linarith
  obtain ⟨d, rfl⟩ : ∃ d, M = Matrix.diagonal d := ⟨fun a => M a a, Matrix.ext fun a b => by
    by_cases hab : a = b
    · simp [hab]
    · rw [h0 a b hab, Matrix.diagonal_apply_ne _ hab]⟩
  have h1 : ∀ a, d a = 1 ∨ d a = -1 := fun a => by
    have := congrArg (fun f : End3 => f (EuclideanSpace.single a 1) a) hr.1
    rw [ofMatrix, ← map_star, ← map_mul, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal] at this
    exact mul_self_eq_one_iff.1 (by simpa using this)
  have h2 : ∏ a, d a = 1 := by
    have := hr.2
    rwa [ContinuousLinearMap.det, ofMatrix, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      Matrix.toEuclideanLin_eq_toLin, LinearMap.det_toLin, Matrix.det_diagonal] at this
  choose s hs using fun a => (h1 a).elim (fun h => (⟨1, by simp [h]⟩ : ∃ u : ℤˣ, d a = (u : ℤ)))
    fun h => ⟨-1, by simp [h]⟩
  obtain rfl : d = fun a => ((s a : ℤ) : ℝ) := funext hs
  beta_reduce at h2
  have h3 : ((∏ a, s a : ℤˣ) : ℤ) = 1 := by exact_mod_cast h2
  exact ⟨s, mem_signGroup_iff.2 (Units.ext h3), rfl⟩

/-- **The marking removes automorphisms.**  Those of the product connection at a vertex are the
elements of the four-group.  Once it is marked on all of space, the identity is the only one. -/
theorem automorphisms_at_vertex :
    (∀ τ, unmarkedVertex.IsIso unmarkedVertex τ ↔
      ∃ s ∈ signGroup (Finset.univ : Finset (Fin 3)), τ = fun _ _ => signMatrix s) ∧
        ∀ τ, markedVertex.IsIso markedVertex τ → ∀ x, τ () x = 1 := by
  have hx : vertexAtlas.IsRegularPoint () (pt 1 1 1) := ⟨mem_univ _, (isFree_iff _).2 (by simp)⟩
  refine ⟨fun τ => ⟨fun h => ?_, ?_⟩,
    fun τ hτ x => eq_one_of_vertex hτ (i := ()) rfl trivial (by simp) trivial⟩
  · have hd : Differentiable ℝ (τ ()) :=
      (contDiffOn_univ.1 (h.1.1 ())).differentiable (by simp)
    have hf : ∀ y, fderiv ℝ (τ ()) y = 0 := fun y => by
      refine ContinuousLinearMap.coe_injective
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun μ => ?_)
      have := h.2.1 () y trivial μ
      simpa [unmarkedVertex, pderiv] using this
    have hτ : ∀ x, τ () x = τ () 0 := fun x => is_const_of_fderiv_eq_zero hd hf x 0
    obtain ⟨s, hs, e⟩ := exists_eq_signMatrix (h.1.2.1 () 0 trivial) fun k => by
      have := h.1.2.2 () () _ _ hx ⟨mem_univ _, (isFree_iff _).2 (by simp)⟩
        ((invariants_eq_iff (pt 1 1 1) _).2 ⟨_, halfTurnAt_mem k, rfl⟩)
      rw [hτ (pt 1 1 1), hτ (signAct _ _)] at this
      exact (transition_vertexBundle k).1 ▸ this
    exact ⟨s, hs, funext fun _ => funext fun x => (hτ x).trans e⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨⟨fun _ => contDiffOn_const, fun _ _ _ => ?_, fun i j x y _ _ _ => ?_⟩,
      fun i x _ μ => ?_, fun _ _ _ _ => 1, by simp [unmarkedVertex], by simp [unmarkedVertex],
      by simp [unmarkedVertex]⟩
    · exact signTo_signAct hx.2 hs ▸ vertexBundle.isRotation () () _ _ hx
        ⟨mem_univ _, (isFree_iff _).2 (by simp)⟩ ((invariants_eq_iff (pt 1 1 1) _).2 ⟨s, hs, rfl⟩)
    · show signMatrix _ * signMatrix _ = signMatrix _ * signMatrix _
      rw [signMatrix_mul, signMatrix_mul, mul_comm]
    · simp [unmarkedVertex, pderiv]

/-- Forms have values in `so(3)`, and 2-forms alternate.  The identity of the fibres, which no
change of frames moves, is no section of the adjoint bundle and no component of a form. -/
theorem not_isForm_identity :
    ¬ trivialBundle.IsZeroForm (fun _ _ => 1) ∧
      ¬ trivialBundle.IsOneForm (fun _ _ μ => if μ = 0 then 1 else 0) ∧
      ¬ trivialBundle.IsTwoForm (fun _ _ μ ν =>
        if μ = 0 ∧ ν = 1 then 1 else if μ = 1 ∧ ν = 0 then -1 else 0) ∧
      ¬ trivialBundle.IsTwoForm fun _ _ μ ν => if μ = 0 ∧ ν = 0 then generator else 0 := by
  have h1 : ¬ star (1 : End3) = -1 := fun h => by
    have := congrArg (fun a : End3 => a (EuclideanSpace.single 0 1) 0) h
    norm_num at this
  refine ⟨fun h => h1 (h.2.2.1 () 0), fun h => h1 (by simpa using h.2.2.1 () 0 0),
    fun h => h1 (by simpa using h.2.2.1 () 0 0 1), fun h => ?_⟩
  have := congrArg (fun a : End3 => a (EuclideanSpace.single 1 1) 2) (h.2.2.2.1 () 0 0 0)
  simp [generator, ofMatrix_apply] at this
  norm_num at this

end Supplements.BifoldConnectionSanity

end
