import Canon.Lemmas.Bordism.Higher.CircleLoops

/-!
# Three circles carried round

Three copies of the unit circle have a framed diffeomorphism for each permutation of the copies, and
different permutations are not isotopic.  Three small circles in `ℝ² × ℝ` about the corners of a
triangle that turns by a third of a turn are a closed path of framed circles: each circle comes to
the place of the next one.

## Main definitions

* `HigherBord.CircleTrio`: three copies of the unit circle, with the inclusions `trioIncl k`.
* `HigherBord.trioPerm σ`: the framed diffeomorphism that permutes the copies by `σ`.
* `HigherBord.trioMap t`, `HigherBord.trioEdge`: the three circles at time `t`, and their edge.
-/

open scoped ContDiff Manifold Simplicial
open CategoryTheory Opposite Bundle

noncomputable section

namespace HigherBord

/-- Three copies of the unit circle. -/
abbrev CircleTrio : Type := CirclePair ⊕ UnitCircle

/-- The inclusion of a copy of the unit circle. -/
def trioIncl : Fin 3 → UnitCircle → CircleTrio
  | 0, y => .inl (.inl y)
  | 1, y => .inl (.inr y)
  | 2, y => .inr y

/-- The number of the copy that a point lies in. -/
def trioPlace : CircleTrio → Fin 3 := Sum.elim (Sum.elim (fun _ => 0) fun _ => 1) fun _ => 2

/-- The point of the unit circle under a point of any copy. -/
def trioPoint : CircleTrio → UnitCircle := Sum.elim circlePairPoint id

/-- A point is the point with its number and its place on the circle. -/
theorem trioIncl_trioPlace (x : CircleTrio) : trioIncl (trioPlace x) (trioPoint x) = x := by
  rcases x with (x | x) | x <;> rfl

/-- The number of a point of a copy. -/
theorem trioPlace_trioIncl (k : Fin 3) (y : UnitCircle) : trioPlace (trioIncl k y) = k := by
  fin_cases k <;> rfl

/-- The place of a point of a copy. -/
theorem trioPoint_trioIncl (k : Fin 3) (y : UnitCircle) : trioPoint (trioIncl k y) = y := by
  fin_cases k <;> rfl

/-- The inclusions are smooth. -/
theorem contMDiff_trioIncl (k : Fin 3) : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (trioIncl k) := by
  fin_cases k
  · exact ContMDiff.inl.comp ContMDiff.inl
  · exact ContMDiff.inl.comp ContMDiff.inr
  · exact ContMDiff.inr

/-- The differentials of the inclusions are identities. -/
theorem mfderiv_trioIncl (k : Fin 3) (y : UnitCircle) (v : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓡∂ 1) (𝓡∂ 1) (trioIncl k) y v = v := by
  have hl : ∀ z : CirclePair, HasMFDerivAt (𝓡∂ 1) (𝓡∂ 1) (Sum.inl : CirclePair → CircleTrio) z
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) := fun z =>
    hasMFDerivAt_inl (p := (Sum.inl z : CircleTrio))
  fin_cases k
  · exact congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) => L v)
      ((hl _).comp y (hasMFDerivAt_inl (p := (Sum.inl y : CirclePair)))).mfderiv
  · exact congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) => L v)
      ((hl _).comp y (hasMFDerivAt_inr (p := (Sum.inr y : CirclePair)))).mfderiv
  · exact congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) => L v)
      (hasMFDerivAt_inr (p := (Sum.inr y : CircleTrio))).mfderiv

/-- The differential of a map of three circles is that of its restriction to a copy. -/
theorem mfderiv_comp_trioIncl {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    {f : CircleTrio → N} {k : Fin 3} {y : UnitCircle}
    (hf : MDifferentiableAt (𝓡∂ 1) I f (trioIncl k y)) (v : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓡∂ 1) I f (trioIncl k y) v = mfderiv (𝓡∂ 1) I (f ∘ trioIncl k) y v := by
  rw [mfderiv_comp y hf ((contMDiff_trioIncl k).mdifferentiableAt (by simp))]
  exact congrArg (mfderiv (𝓡∂ 1) I f (trioIncl k y)) (mfderiv_trioIncl k y v).symm

/-- The number of a point depends continuously on it. -/
theorem continuous_trioPlace : Continuous trioPlace :=
  (continuous_const.sumElim continuous_const).sumElim continuous_const

/-- The framing of three circles by the rotation velocities. -/
def trioFraming : (x : CircleTrio) → EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] TangentSpace (𝓡∂ 1) x
  | .inl x => circlePairFraming CircleWeight.one x
  | .inr y => circleWeightFraming CircleWeight.one y

/-- The framing in terms of the point of the unit circle. -/
theorem trioFraming_apply (x : CircleTrio) (v : EuclideanSpace ℝ (Fin 1)) :
    trioFraming x v = circleWeightFraming CircleWeight.one (trioPoint x) v := by
  rcases x with (x | x) | x <;> rfl

/-- The framing of three circles is a framing. -/
theorem isTangentFraming_trioFraming : Manifold.IsTangentFraming trioFraming := by
  have h : trioFraming = Manifold.sumFraming (circlePairFraming CircleWeight.one)
      (circleWeightFraming CircleWeight.one) := by
    funext x
    cases x <;> rfl
  rw [h]
  exact Manifold.isTangentFraming_sumFraming (isTangentFraming_circlePairFraming CircleWeight.one)
    (isTangentFraming_circleWeightFraming CircleWeight.one)

/-! ### Permutations of the circles -/

/-- The map that permutes the copies. -/
def trioPermMap (σ : Equiv.Perm (Fin 3)) (x : CircleTrio) : CircleTrio :=
  trioIncl (σ (trioPlace x)) (trioPoint x)

/-- The maps that permute the copies are smooth. -/
theorem contMDiff_trioPermMap (σ : Equiv.Perm (Fin 3)) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (trioPermMap σ) := by
  have h : trioPermMap σ = Sum.elim (Sum.elim (trioIncl (σ 0)) (trioIncl (σ 1)))
      (trioIncl (σ 2)) := by
    funext x
    rcases x with (x | x) | x <;> rfl
  rw [h]
  exact ((contMDiff_trioIncl _).sumElim (contMDiff_trioIncl _)).sumElim (contMDiff_trioIncl _)

/-- The differential of a permutation of the copies is the identity. -/
theorem mfderiv_trioPermMap (σ : Equiv.Perm (Fin 3)) (x : CircleTrio)
    (v : EuclideanSpace ℝ (Fin 1)) : mfderiv (𝓡∂ 1) (𝓡∂ 1) (trioPermMap σ) x v = v := by
  obtain ⟨k, y, rfl⟩ : ∃ k y, trioIncl k y = x := ⟨_, _, trioIncl_trioPlace x⟩
  have e : trioPermMap σ ∘ trioIncl k = trioIncl (σ k) := funext fun y => by
    rw [Function.comp_apply, trioPermMap, trioPlace_trioIncl, trioPoint_trioIncl]
  rw [mfderiv_comp_trioIncl ((contMDiff_trioPermMap σ).mdifferentiableAt (by simp)), e]
  exact mfderiv_trioIncl _ _ _

/-- A permutation and its inverse cancel. -/
theorem trioPermMap_symm (σ : Equiv.Perm (Fin 3)) (x : CircleTrio) :
    trioPermMap σ.symm (trioPermMap σ x) = x := by
  rw [trioPermMap, trioPermMap, trioPlace_trioIncl, trioPoint_trioIncl, Equiv.symm_apply_apply,
    trioIncl_trioPlace]

/-- The framed diffeomorphism that permutes the three circles, with the constant homotopy. -/
def trioPerm (σ : Equiv.Perm (Fin 3)) : Manifold.FramedDiffeo isTangentFraming_trioFraming where
  toHomeomorph :=
    { toFun := trioPermMap σ
      invFun := trioPermMap σ.symm
      left_inv := trioPermMap_symm σ
      right_inv := trioPermMap_symm σ.symm
      continuous_toFun := (contMDiff_trioPermMap σ).continuous
      continuous_invFun := (contMDiff_trioPermMap σ.symm).continuous }
  homotopy := ContinuousMap.const _ 1
  smooth := contMDiff_trioPermMap σ
  smooth_symm := contMDiff_trioPermMap σ.symm
  homotopy_zero x v := by
    refine (mfderiv_trioPermMap σ x _).trans ?_
    change trioFraming x v = trioFraming (trioPermMap σ x) v
    rw [trioFraming_apply, trioFraming_apply, trioPermMap, trioPoint_trioIncl]
  homotopy_one _ := rfl

/-- Different permutations of three circles are not isotopic. -/
theorem mk_trioPerm_injective : Function.Injective fun σ : Equiv.Perm (Fin 3) =>
    (QuotientGroup.mk (trioPerm σ) : Manifold.FramedMCG isTangentFraming_trioFraming) := by
  intro σ τ h
  obtain ⟨Φ, hs, -, h0, h1⟩ := QuotientGroup.eq.1 h
  refine Equiv.ext fun k => ?_
  let x : CircleTrio := trioIncl k (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1)
  have hc : Continuous fun t : ℝ => trioPlace ((Φ t).toHomeomorph x) :=
    continuous_trioPlace.comp (hs.continuous.comp (continuous_id.prodMk continuous_const))
  have h2 : trioPlace ((Φ 0).toHomeomorph x) = trioPlace ((Φ 1).toHomeomorph x) :=
    PreconnectedSpace.constant inferInstance hc
  rw [h0, h1] at h2
  have h3 : k = σ.symm (τ k) := by
    refine (trioPlace_trioIncl k _).symm.trans ((show trioPlace x = _ from h2.symm).trans ?_)
    change trioPlace (trioPermMap σ.symm (trioPermMap τ x)) = _
    simp only [trioPermMap, trioPlace_trioIncl, x]
  rw [h3, Equiv.apply_symm_apply, ← h3]

/-! ### The circles carried round -/

/-- The angle at which the centre with the number `k` stands at time `t`. -/
def trioAngle (k t : ℝ) : ℝ := 2 * Real.pi * (k + t) / 3

/-- The path of the centre with the number `k`. -/
def trioPath (k : Fin 3) : CirclePath where
  fst t := Real.cos (trioAngle (k : ℕ) t) / 4
  snd t := Real.sin (trioAngle (k : ℕ) t) / 4
  contDiff_fst := (Real.contDiff_cos.comp ((contDiff_const.mul (contDiff_const.add
    contDiff_id)).div_const 3)).div_const 4
  contDiff_snd := (Real.contDiff_sin.comp ((contDiff_const.mul (contDiff_const.add
    contDiff_id)).div_const 3)).div_const 4
  abs_fst_le t := by
    have := abs_le.1 (Real.abs_cos_le_one (trioAngle (k : ℕ) t))
    rw [abs_le]
    constructor <;> linarith
  abs_snd_le t := by
    have := abs_le.1 (Real.abs_sin_le_one (trioAngle (k : ℕ) t))
    rw [abs_le]
    constructor <;> linarith

/-- The angle between two of the centres has cosine `-1/2`. -/
theorem cos_trioAngle_sub {k l : Fin 3} (h : k ≠ l) (t : ℝ) :
    Real.cos (trioAngle (k : ℕ) t - trioAngle (l : ℕ) t) = -(1 / 2) := by
  have h1 : Real.cos (2 * Real.pi * 1 / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi * 1 / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have h2 : Real.cos (2 * Real.pi * 2 / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]
  have key : ∀ d : ℝ, |d| = 1 ∨ |d| = 2 → Real.cos (2 * Real.pi * d / 3) = -(1 / 2) := by
    intro d hd
    have e : 2 * Real.pi * |d| / 3 = |2 * Real.pi * d / 3| := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos),
        abs_of_pos (three_pos : (0 : ℝ) < 3)]
    rw [← Real.cos_abs, ← e]
    rcases hd with hd | hd <;> rw [hd]
    exacts [h1, h2]
  have e : trioAngle (k : ℕ) t - trioAngle (l : ℕ) t =
      2 * Real.pi * (((k : ℕ) : ℝ) - (l : ℕ)) / 3 := by
    rw [trioAngle, trioAngle]
    ring
  rw [e]
  refine key _ ?_
  fin_cases k <;> fin_cases l <;> first | exact absurd rfl h | norm_num

/-- The three paths stay apart. -/
theorem circlesApart_trioPath : CirclesApart trioPath := by
  intro k l h t ht
  have h1 := cos_trioAngle_sub h t
  rw [Real.cos_sub] at h1
  have h2 := Real.sin_sq_add_cos_sq (trioAngle (k : ℕ) t)
  have h3 := Real.sin_sq_add_cos_sq (trioAngle (l : ℕ) t)
  have h4 : Real.sin (trioAngle (k : ℕ) t) = Real.sin (trioAngle (l : ℕ) t) := by
    have h5 : Real.sin (trioAngle (k : ℕ) t) / 4 = Real.sin (trioAngle (l : ℕ) t) / 4 := ht
    linarith
  show 1 / 4 < |Real.cos (trioAngle (k : ℕ) t) / 4 - Real.cos (trioAngle (l : ℕ) t) / 4|
  rw [h4] at h1 h2
  refine lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) ?_
  rw [sq_abs]
  nlinarith

/-- The edge of the three circles carried round, with the framings by the rotation velocities and
resting intervals. -/
def trioEdge :=
  circlesEdge trioPath CircleWeight.one restIntervals restIntervals_b_zero restIntervals_a_one
    circlesApart_trioPath

/-- At time `1` a centre has come to the place of the next one. -/
theorem trioPath_one (k : Fin 3) : (trioPath k).fst 1 = (trioPath (finRotate 3 k)).fst 0 ∧
    (trioPath k).snd 1 = (trioPath (finRotate 3 k)).snd 0 := by
  have key : ∀ a b : ℝ, (∃ m : ℤ, a = b + m * (2 * Real.pi)) →
      Real.cos a / 4 = Real.cos b / 4 ∧ Real.sin a / 4 = Real.sin b / 4 := by
    rintro a b ⟨m, rfl⟩
    rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    exact ⟨rfl, rfl⟩
  refine key _ _ ?_
  match k with
  | 0 => exact ⟨0, by simp [trioAngle]⟩
  | 1 => exact ⟨0, by simp [trioAngle]; norm_num⟩
  | 2 => exact ⟨1, by simp [trioAngle]; ring⟩

/-- The edge of the three circles has equal faces. -/
theorem trioEdge_δ_eq :
    (((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op fun _ : Fin 1 => SimplexCategory.mk 1)).δ 1
        trioEdge =
      (((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op fun _ : Fin 1 => SimplexCategory.mk 1)).δ 0
        trioEdge :=
  circlesEdge_δ_eq (fun _ => ⟨rfl, rfl⟩) (finRotate 3) trioPath_one

/-- The embedding of the three circles at a time. -/
def trioMap (t : ℝ) (x : CircleTrio) : (Fin 2 → ℝ) × (Fin 1 → ℝ) :=
  circleAt ((trioPath (trioPlace x)).fst t) ((trioPath (trioPlace x)).snd t) (trioPoint x)

/-- The embedding on one of the copies. -/
theorem trioMap_comp_trioIncl (t : ℝ) (k : Fin 3) :
    trioMap t ∘ trioIncl k = circleAt ((trioPath k).fst t) ((trioPath k).snd t) :=
  funext fun y => by rw [Function.comp_apply, trioMap, trioPlace_trioIncl, trioPoint_trioIncl]

/-- The embeddings are smooth in time and point together. -/
theorem contMDiff_trioMap :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ)) ∞
      (fun q : ℝ × CircleTrio => trioMap q.1 q.2) := by
  have hk : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ fun x : CircleTrio => ((trioPlace x : ℕ) : ℝ) := by
    have h : (fun x : CircleTrio => ((trioPlace x : ℕ) : ℝ)) =
        Sum.elim (Sum.elim (fun _ => 0) fun _ => 1) fun _ => 2 := by
      funext x
      rcases x with (x | x) | x <;> simp [trioPlace]
    rw [h]
    exact (contMDiff_const.sumElim contMDiff_const).sumElim contMDiff_const
  have hp : ContMDiff (𝓡∂ 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) ∞ (circleEmbedding ∘ trioPoint) :=
    contMDiff_circleEmbedding.comp ((contMDiff_id.sumElim contMDiff_id).sumElim contMDiff_id)
  have ha : ContDiff ℝ ∞ fun q : ℝ × ℝ × ((Fin 1 → ℝ) × (Fin 1 → ℝ)) => trioAngle q.2.1 q.1 :=
    (contDiff_const.mul ((contDiff_fst.comp contDiff_snd).add contDiff_fst)).div_const 3
  have hF : ContDiff ℝ ∞ fun q : ℝ × ℝ × ((Fin 1 → ℝ) × (Fin 1 → ℝ)) =>
      ((![Real.cos (trioAngle q.2.1 q.1) / 4, Real.sin (trioAngle q.2.1 q.1) / 4], 0) +
        planeIncl q.2.2 : (Fin 2 → ℝ) × (Fin 1 → ℝ)) := by
    refine (ContDiff.prodMk ?_ contDiff_const).add
      (planeIncl.contDiff.comp (contDiff_snd.comp contDiff_snd))
    rw [contDiff_pi]
    intro i
    match i with
    | 0 => exact (Real.contDiff_cos.comp ha).div_const 4
    | 1 => exact (Real.contDiff_sin.comp ha).div_const 4
  have h := hF.contMDiff.comp (contMDiff_fst.prodMk_space
    ((hk.comp contMDiff_snd).prodMk_space (hp.comp contMDiff_snd)))
  refine h.congr fun q => ?_
  rw [trioMap, circleAt]
  rfl

/-- The embeddings are injective. -/
theorem injective_trioMap (t : ℝ) : Function.Injective (trioMap t) := by
  intro x y e
  have e1 : circleAt ((trioPath (trioPlace x)).fst t) ((trioPath (trioPlace x)).snd t)
      (trioPoint x) = circleAt ((trioPath (trioPlace y)).fst t) ((trioPath (trioPlace y)).snd t)
      (trioPoint y) := e
  have h : trioPlace x = trioPlace y := by
    by_contra hne
    rw [circleAt_apply, circleAt_apply] at e1
    have e2 : (trioPath (trioPlace x)).fst t + (circleEmbedding (trioPoint x)).1 0 =
        (trioPath (trioPlace y)).fst t + (circleEmbedding (trioPoint y)).1 0 :=
      congrFun (congrArg Prod.fst e1) 0
    have e3 : (trioPath (trioPlace x)).snd t = (trioPath (trioPlace y)).snd t :=
      congrFun (congrArg Prod.fst e1) 1
    have hx : |(circleEmbedding (trioPoint x)).1 0| ≤ 1 / 8 := abs_circleRel_fst_le _
    have hy : |(circleEmbedding (trioPoint y)).1 0| ≤ 1 / 8 := abs_circleRel_fst_le _
    refine absurd (circlesApart_trioPath _ _ hne t e3) (not_lt.2 (abs_le.2 ?_))
    constructor <;> linarith [abs_le.1 hx, abs_le.1 hy]
  rw [h] at e1
  rw [← trioIncl_trioPlace x, ← trioIncl_trioPlace y, h, injective_circleAt _ _ e1]

/-- The differential of the embedding is that of the circle through the point. -/
theorem mfderiv_trioMap (t : ℝ) (x : CircleTrio) (v : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ)) (trioMap t) x v =
      mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ))
        (circleAt ((trioPath (trioPlace x)).fst t) ((trioPath (trioPlace x)).snd t))
        (trioPoint x) v := by
  obtain ⟨k, y, rfl⟩ : ∃ k y, trioIncl k y = x := ⟨_, _, trioIncl_trioPlace x⟩
  have hd : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ)) (trioMap t)
      (trioIncl k y) :=
    ((contMDiff_trioMap.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp) :)
  rw [mfderiv_comp_trioIncl hd, trioMap_comp_trioIncl, trioPlace_trioIncl, trioPoint_trioIncl]

/-- The embeddings have injective differentials. -/
theorem injective_mfderiv_trioMap (t : ℝ) (x : CircleTrio) :
    Function.Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ)) (trioMap t) x) :=
  fun v v' e => injective_mfderiv_circleAt _ _ _ (((mfderiv_trioMap t x v).symm.trans e).trans
    (mfderiv_trioMap t x v'))

/-- The manifold of the edge at each time is the image of the embedding of that time. -/
theorem support_trioEdge :
    GraphInf.support (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) (trioEdge.1.2 0) =
      Set.range (fun q : ExtSimplex 1 × CircleTrio =>
        Total.toInf ((trioMap (q.1.1 1) q.2).1, (trioMap (q.1.1 1) q.2).2, q.1)) := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨k, hc, hb, hp, -⟩ := (mem_circlesEdge_iff z).1 hz
    obtain ⟨y, e1, e2⟩ := exists_circleAt_eq hc hb hp
    have e := congrFun (trioMap_comp_trioIncl (z.1.1.2.2.1 1) k) y
    refine ⟨(z.1.1.2.2, trioIncl k y), ?_⟩
    show Total.toInf (((trioMap (z.1.1.2.2.1 1) ∘ trioIncl k) y).1,
      ((trioMap (z.1.1.2.2.1 1) ∘ trioIncl k) y).2, z.1.1.2.2) = z.1.1
    rw [e]
    exact Prod.ext e1 (Prod.ext (funext fun i => by rw [Fin.fin_one_eq_zero i]; exact e2) rfl)
  · rintro ⟨⟨s, x⟩, rfl⟩
    exact ⟨((Total.toInf ((trioMap (s.1 1) x).1, (trioMap (s.1 1) x).2, s),
        ((0 : ℕ → ℝ), (0 : Fin 1 → ℝ))), ⟨PUnit.unit, (0 : EuclideanSpace ℝ (Fin 1))⟩),
      (mem_circlesEdge_iff _).2 ⟨trioPlace x, circleTriple_zero _ _ _ (trioPoint x) s⟩, rfl⟩

/-- The circles lie strictly between the intervals. -/
theorem trioEdge_gap (s : ExtSimplex 1) (t : ℝ) (x : CircleTrio) (i : Fin 1) :
    (trioEdge.1.1 i).b 0 s < (trioMap t x).2 i ∧
      (trioMap t x).2 i < (trioEdge.1.1 i).a (Fin.last _) s := by
  obtain ⟨e1, e2⟩ := circleAt_height ((trioPath (trioPlace x)).fst t)
    ((trioPath (trioPlace x)).snd t) (trioPoint x)
  rw [Fin.fin_one_eq_zero i]
  exact ⟨lt_of_lt_of_le (restIntervals_b_zero s) e1, lt_of_le_of_lt e2 (restIntervals_a_one s)⟩

/-- The edge frames the embedded circles by their rotation velocities. -/
theorem mem_trioEdge (s : ExtSimplex 1) (x : CircleTrio) (v : EuclideanSpace ℝ (Fin 1)) :
    ((Total.toInf ((trioMap (s.1 1) x).1, (trioMap (s.1 1) x).2, s),
        (extendZero 2 (mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ)) (trioMap (s.1 1)) x
            (trioFraming x v)).1,
          (mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ)) (trioMap (s.1 1)) x
            (trioFraming x v)).2)),
        (⟨PUnit.unit, v⟩ : TotalSpace (EuclideanSpace ℝ (Fin 1))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))))) ∈ trioEdge.1.2 0 := by
  refine (mem_circlesEdge_iff _).2 ⟨trioPlace x, ?_⟩
  rw [show mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ)) (trioMap (s.1 1)) x
      (trioFraming x v) = _ from mfderiv_trioMap (s.1 1) x _]
  rw [trioFraming_apply]
  exact circleTriple_circleAt CircleWeight.one _ _ _ v s

/-- The three circles at time `1` are those at time `0`, each carried to the next. -/
theorem trioMap_one (x : CircleTrio) :
    trioMap 1 x = trioMap 0 (trioPermMap (finRotate 3) x) := by
  obtain ⟨h1, h2⟩ := trioPath_one (trioPlace x)
  rw [trioMap, trioMap, trioPermMap, trioPlace_trioIncl, trioPoint_trioIncl, h1, h2]

end HigherBord
