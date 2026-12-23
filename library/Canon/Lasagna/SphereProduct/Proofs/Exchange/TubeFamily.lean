/-
Families of curves in the tubes of a link, cut out by equations.
-/
import Canon.Lasagna.SphereProduct.Proofs.Exchange.TubeMovie

/-!
# Families of equations in a tube

A function of a parameter and of the coordinates of each tube of a link of space, whose zeros are
regular and stay in compact sets of discs, cuts out a family of levels over the parameters.

## Main definitions

* `Knot.IsTubeFamily D F`: the functions, for the parameters in `D`.
* `Knot.IsTubeFamily.family`: the family of levels.

## Main results

* `Knot.IsTubeFamily.isLevelLink`: links along the zeros are level links.
* `Knot.IsTubeFamily.isRegular`, `Knot.IsTubeFamily.isTransversal`: regular parameters and
  transversal paths.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function
open Lasagna.GlTwo

noncomputable section

namespace Knot

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- **A family of equations** over the open set `D` of parameters: smooth functions of the parameter
and of the coordinates of the tubes, whose zeros are regular and stay in compact sets of discs. -/
structure IsTubeFamily {n : ℕ} (D : Set Q) (F : Fin n → Q × ℝ × ℂ → ℂ) : Prop where
  /-- The parameters form an open set. -/
  isOpen : IsOpen D
  /-- The functions are smooth. -/
  contDiff : ∀ j, ContDiff ℝ ∞ (F j)
  /-- They are periodic in the circle coordinate. -/
  periodic : ∀ j q θ z, F j (q, θ + 2 * Real.pi, z) = F j (q, θ, z)
  /-- The zeros over a compact set of parameters stay in a compact set of the discs. -/
  bounded : ∀ K ⊆ D, IsCompact K → ∃ R : ℝ, ∀ j, ∀ q ∈ K, ∀ θ z, F j (q, θ, z) = 0 → ‖z‖ ≤ R
  /-- The zeros are regular. -/
  regular : ∀ j p, p.1 ∈ D → F j p = 0 → Surjective (fderiv ℝ (F j) p)

namespace IsTubeFamily

variable {n m : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {D : Set Q}
  {F : Fin n → Q × ℝ × ℂ → ℂ}

/-- The equation on the image of a tube, oriented like space. -/
def equation (T : Tube L) (F : Fin n → Q × ℝ × ℂ → ℂ) (j : Fin n) (y : Q × R3) : ℝ × ℝ :=
  ((T.onImage j (F j) y).re, T.jacobian j 0 * (T.onImage j (F j) y).im)

/-- The equation in the coordinates. -/
theorem equation_apply (hF : IsTubeFamily D F) (T : Tube L) (j : Fin n) (q : Q) (p : ℝ × ℂ) :
    equation T F j (q, T j p) = ((F j (q, p)).re, T.jacobian j 0 * (F j (q, p)).im) := by
  rw [equation, Tube.onImage_apply (hF.periodic j)]

/-- The differential of the equation in the coordinates. -/
theorem fderiv_equation (hF : IsTubeFamily D F) (T : Tube L) (j : Fin n) (q u : Q) (p v : ℝ × ℂ) :
    ContDiffAt ℝ ∞ (equation T F j) (q, T j p) ∧
      fderiv ℝ (equation T F j) (q, T j p) (u, fderiv ℝ (T j) p v) =
        ((fderiv ℝ (F j) (q, p) (u, v)).re,
          T.jacobian j 0 * (fderiv ℝ (F j) (q, p) (u, v)).im) := by
  have h := Tube.contDiffAt_onImage (T := T) (j := j) (hF.periodic j)
    ((hF.contDiff j).contDiffAt (x := (q, p)))
  have h1 := (h.differentiableAt (by simp)).hasFDerivAt
  have h2 := (Complex.reCLM.hasFDerivAt.comp (q, T j p) h1).prodMk
    ((Complex.imCLM.hasFDerivAt.comp (q, T j p) h1).const_mul (T.jacobian j 0))
  refine ⟨(Complex.reCLM.contDiff.contDiffAt.comp _ h).prodMk
    (contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp _ h)), ?_⟩
  have h3 := Tube.fderiv_onImage (T := T) (j := j) (hF.periodic j)
    ((hF.contDiff j).contDiffAt (x := (q, p))) u v
  refine (DFunLike.congr_fun h2.fderiv _).trans ?_
  simp [h3]

/-- The orientation of a tube is not zero. -/
theorem _root_.Knot.Tube.jacobian_zero_ne_zero (T : Tube L) (j : Fin n) : T.jacobian j 0 ≠ 0 :=
  right_ne_zero_of_mul (T.jacobian_mul_pos j 0).ne'

/-- Two coordinates of one point belong to one tube. -/
theorem _root_.Knot.Tube.eq_of_apply_eq (T : Tube L) {j j' : Fin n} {p p' : ℝ × ℂ}
    (h : T j p = T j' p') : j = j' :=
  (T.injective (show T j (p.1, p.2) = T j' (p'.1, p'.2) from h)).1

/-- **The family of levels** cut out by equations. -/
def family (hF : IsTubeFamily D F) (T : Tube L) : LevelFamily Q where
  dom := D
  isOpen_dom' := hF.isOpen
  carrier := {y | y.2 ∈ T.zeroSet fun j p => F j (y.1, p)}
  proper' K hKD hK := by
    obtain ⟨R, hR⟩ := hF.bounded K hKD hK
    have hC : ∀ j, IsCompact ((fun y : Q × ℝ × ℂ => (y.1, T j y.2)) ''
        (K ×ˢ Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall (0 : ℂ) R ∩ {y | F j y = 0})) := fun j =>
      ((hK.prod (isCompact_Icc.prod (isCompact_closedBall _ _))).inter_right
        (isClosed_eq (hF.contDiff j).continuous continuous_const)).image
        (continuous_fst.prodMk ((T.contDiff_apply j).continuous.comp continuous_snd))
    convert isCompact_iUnion hC using 1
    ext ⟨q, x⟩
    simp only [mem_inter_iff, mem_ofPred_eq, mem_prod, mem_univ, and_true, mem_iUnion, mem_image]
    constructor
    · rintro ⟨⟨j, ⟨θ, z⟩, h0, rfl⟩, hq⟩
      obtain ⟨θ', hθ', e⟩ := (show Periodic (fun θ => T j (θ, z)) (2 * Real.pi) from
        fun θ => T.periodic j θ z).exists_mem_Ico₀ Real.two_pi_pos θ
      refine ⟨j, (q, θ', z), ⟨⟨hq, ⟨hθ'.1, hθ'.2.le⟩, ?_⟩, ?_⟩, ?_⟩
      · exact mem_closedBall_zero_iff.2 (hR j q hq θ z h0)
      · exact (T.apply_eq_of_apply_eq (f := fun p => F j (q, p)) (hF.periodic j q) e).symm.trans h0
      · exact congrArg (fun x => (q, x)) e.symm
    · rintro ⟨j, ⟨q', p⟩, ⟨⟨hq, -⟩, h0⟩, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨⟨j, p, h0, rfl⟩, hq⟩
  IsEquation U g := ∃ j, U = {y | y.1 ∈ D ∧ y.2 ∈ range (T j)} ∧ g = equation T F j
  isEquation' := by
    rintro _ _ ⟨j, rfl, rfl⟩
    refine ⟨(hF.isOpen.preimage continuous_fst).inter ((T.isOpen_range j).preimage continuous_snd),
      ?_, ?_, ?_⟩
    · rintro ⟨q, _⟩ ⟨-, p, rfl⟩
      exact (hF.fderiv_equation T j q 0 p 0).1.contDiffWithinAt
    · rintro ⟨q, _⟩ ⟨-, p, rfl⟩
      rw [hF.equation_apply]
      constructor
      · rintro ⟨j', p', h0, e⟩
        obtain rfl := T.eq_of_apply_eq e
        have h := (T.apply_eq_of_apply_eq (f := fun p => F j' (q, p)) (hF.periodic j' q)
          e).symm.trans h0
        simp [h]
      · intro h
        have h' := Prod.mk.inj h
        exact ⟨j, p, Complex.ext h'.1
          ((mul_eq_zero.1 h'.2).resolve_left (T.jacobian_zero_ne_zero j)), rfl⟩
    · rintro ⟨q, _⟩ ⟨⟨hq, p, rfl⟩, j', p', h0, e⟩ ⟨a, b⟩
      obtain rfl := T.eq_of_apply_eq e
      have h := (T.apply_eq_of_apply_eq (f := fun p => F j' (q, p)) (hF.periodic j' q)
        e).symm.trans h0
      obtain ⟨⟨u, v⟩, huv⟩ := hF.regular j' (q, p) hq h ⟨a, b / T.jacobian j' 0⟩
      refine ⟨(u, fderiv ℝ (T j') p v), ?_⟩
      rw [(hF.fderiv_equation T j' q u p v).2, huv]
      exact Prod.ext rfl (mul_div_cancel₀ b (T.jacobian_zero_ne_zero j'))
  exists_equation' := by
    rintro ⟨q, _⟩ ⟨j, p, -, rfl⟩ hq
    exact ⟨_, _, ⟨j, rfl, rfl⟩, hq, p, rfl⟩
  compatible' := by
    rintro _ _ _ _ ⟨j, rfl, rfl⟩ ⟨j', rfl, rfl⟩ ⟨q, _⟩ - ⟨-, p, rfl⟩ ⟨-, p', e⟩ a b ha hb
    obtain rfl := T.eq_of_apply_eq e
    rw [ha, hb]
    simp [pairDet]

variable (hF : IsTubeFamily D F) (T : Tube L)
include hF

/-- A parameter is regular if the zeros over it are. -/
theorem isRegular {q : Q} (hq : q ∈ D)
    (h : ∀ j p, F j (q, p) = 0 → Surjective fun v => fderiv ℝ (F j) (q, p) (0, v)) :
    (hF.family T).IsRegular q := by
  refine ⟨hq, ?_⟩
  rintro _ _ ⟨j, rfl, rfl⟩ _ ⟨⟨-, p, rfl⟩, j', p', h0, e⟩ ⟨a, b⟩
  obtain rfl := T.eq_of_apply_eq e
  have h0' := (T.apply_eq_of_apply_eq (f := fun p => F j' (q, p)) (hF.periodic j' q)
    e).symm.trans h0
  obtain ⟨v, hv⟩ := h j' p h0' ⟨a, b / T.jacobian j' 0⟩
  refine ⟨fderiv ℝ (T j') p v, ?_⟩
  refine (hF.fderiv_equation T j' q 0 p v).2.trans ?_
  rw [show fderiv ℝ (F j') (q, p) (0, v) = _ from hv]
  exact Prod.ext rfl (mul_div_cancel₀ b (T.jacobian_zero_ne_zero j'))

/-- A path is transversal if the zeros along it are regular. -/
theorem isTransversal {γ : ℝ → Q} (hγ : ContDiff ℝ ∞ γ)
    (hrest : ∃ ε > 0, (∀ t < ε, γ t = γ 0) ∧ ∀ t > 1 - ε, γ t = γ 1) (hD : ∀ t, γ t ∈ D)
    (h : ∀ j t p, F j (γ t, p) = 0 →
      Surjective fun v : ℝ × ℝ × ℂ => fderiv ℝ (F j) (γ t, p) (v.1 • deriv γ t, v.2)) :
    (hF.family T).IsTransversal γ := by
  refine ⟨hγ, hrest, hD, ?_⟩
  rintro _ _ ⟨j, rfl, rfl⟩ ⟨x, t⟩ ⟨⟨-, p, hp⟩, j', p', h0, e⟩ ⟨a, b⟩
  obtain rfl : T j p = x := hp
  obtain rfl := T.eq_of_apply_eq (show T j' p' = T j p from e)
  have h0' : F j' (γ t, p) = 0 := (T.apply_eq_of_apply_eq (f := fun p => F j' (γ t, p))
    (hF.periodic j' (γ t)) (show T j' p' = T j' p from e)).symm.trans h0
  obtain ⟨v, hv⟩ := h j' t p h0' ⟨a, b / T.jacobian j' 0⟩
  refine ⟨(fderiv ℝ (T j') p v.2, v.1), ?_⟩
  have hU : pathPoint γ (T j' p, t) ∈ {y : Q × R3 | y.1 ∈ D ∧ y.2 ∈ range (T j')} :=
    ⟨hD t, p, rfl⟩
  rw [LevelFamily.fderiv_comp_pathPoint (W := hF.family T) hγ ⟨j', rfl, rfl⟩ hU]
  refine (hF.fderiv_equation T j' (γ t) _ p v.2).2.trans ?_
  rw [show fderiv ℝ (F j') (γ t, p) (v.1 • deriv γ t, v.2) = _ from hv]
  exact Prod.ext rfl (mul_div_cancel₀ b (T.jacobian_zero_ne_zero j'))

/-- **Links along the zeros** are level links. -/
theorem isLevelLink {q : Q} {X : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hX : T.IsZeroLink (fun j p => F j (q, p)) X) : (hF.family T).IsLevelLink q ⟨m, X⟩ := by
  refine ⟨hX.1, ?_⟩
  rintro _ _ ⟨j, rfl, rfl⟩ i s ⟨-, p, hp⟩ a b ha hb
  obtain ⟨v, hv⟩ := (T.bijective_fderiv j p).2 (deriv (X i) s)
  obtain ⟨a, rfl⟩ := (T.bijective_fderiv j p).2 a
  obtain ⟨b, rfl⟩ := (T.bijective_fderiv j p).2 b
  have hf : ∀ u, fderiv ℝ (fun p => F j (q, p)) p u = fderiv ℝ (F j) (q, p) (0, u) := fun u => by
    have h := (((hF.contDiff j).differentiable (by simp) (q, p)).hasFDerivAt).comp p
      ((hasFDerivAt_const q p).prodMk (hasFDerivAt_id p))
    exact DFunLike.congr_fun h.fderiv u
  have hJ := T.jacobian_mul_pos j p
  have hJ0 := T.jacobian_zero_ne_zero j
  dsimp only at hp ha hb ⊢
  rw [← hp, (hF.fderiv_equation T j q 0 p a).2] at ha
  rw [← hp, (hF.fderiv_equation T j q 0 p b).2] at hb
  have ha' := Prod.mk.inj ha
  have hb' := Prod.mk.inj hb
  have h := hX.2 i s j p hp v a (T.jacobian j 0 • b) hv
    (by rw [hf]; exact Complex.ext ha'.1 ((mul_eq_zero.1 ha'.2).resolve_left hJ0))
    (by
      rw [map_smul, hf]
      exact Complex.ext (by simp [hb'.1]) (by simpa using hb'.2))
  have e : discDet v a (T.jacobian j 0 • b) = T.jacobian j 0 * discDet v a b := by
    simp only [discDet, Prod.smul_fst, Prod.smul_snd, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [← hv, planeDet_map]
  change 0 < T.jacobian j p * discDet v a b
  rw [e] at h
  have h2 : 0 < T.jacobian j 0 * T.jacobian j 0 := mul_self_pos.2 hJ0
  have h3 : 0 < (T.jacobian j 0 * T.jacobian j 0) * (T.jacobian j p * discDet v a b) := by
    have := mul_pos hJ h
    linarith
  exact (mul_pos_iff_of_pos_left h2).1 h3

end IsTubeFamily

end Knot

end
