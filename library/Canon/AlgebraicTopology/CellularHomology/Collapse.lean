import Canon.Topology.CWComplex.Classical.Basic
import Canon.AlgebraicTopology.CellularHomology.Axiomatic

open Set Metric unitInterval

universe u

noncomputable section

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

namespace Topology

variable (Y : Type u) [TopologicalSpace Y]

/-- The *unreduced suspension* `ΣY`: `Y × I` and two poles, `(y, 0)` glued to the pole `false` and
`(y, 1)` to the pole `true`, with the quotient topology; May's `y ∧ t`. For `Y` nonempty it is
`CY/Y`, the cone `Y × I/Y × {1}` with its base `Y × {0}` collapsed; `Σ∅ = S⁰` (two poles).
See more: May, A Concise Course in Algebraic Topology, §2, unnumbered, prose (pp. 97-98).
Catalogue: ht-con-compatible-homeomorphisms-between-the-three-models-of-s. -/
def UnreducedSuspension : Type u :=
  Quot fun a b : (Y × I) ⊕ Bool ↦
    ∃ y, (a = .inl (y, 0) ∧ b = .inr false) ∨ (a = .inl (y, 1) ∧ b = .inr true)

/-- The quotient topology on `ΣY`.
See more: May, A Concise Course in Algebraic Topology, §2, unnumbered, prose (pp. 97-98).
Catalogue: ht-con-compatible-homeomorphisms-between-the-three-models-of-s. -/
instance UnreducedSuspension.instTopologicalSpace : TopologicalSpace (UnreducedSuspension Y) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- `ΣY` is compact when `Y` is (a quotient of the compact `(Y × I) ⊔ {two poles}`).
See more: May, A Concise Course in Algebraic Topology, §2, unnumbered, prose (pp. 97-98).
Catalogue: ht-con-compatible-homeomorphisms-between-the-three-models-of-s. -/
instance UnreducedSuspension.instCompactSpace [CompactSpace Y] :
    CompactSpace (UnreducedSuspension Y) :=
  inferInstanceAs (CompactSpace (Quot _))

variable {Y} in
/-- The pole `b` of `ΣY`: `false` is the image of `Y × {0}` (the collapsed base of the cone),
`true` the image of `Y × {1}` (the cone point).
See more: May, A Concise Course in Algebraic Topology, §2, unnumbered, prose (pp. 97-98).
Catalogue: ht-con-compatible-homeomorphisms-between-the-three-models-of-s. -/
def UnreducedSuspension.pole (b : Bool) : UnreducedSuspension Y := Quot.mk _ (.inr b)

variable {Y} in
/-- The point `y ∧ t` of `ΣY`, the image of `(y, t) ∈ Y × I`.
See more: May, A Concise Course in Algebraic Topology, §2, unnumbered, prose (pp. 97-98).
Catalogue: ht-con-compatible-homeomorphisms-between-the-three-models-of-s. -/
def UnreducedSuspension.mk (y : Y) (t : I) : UnreducedSuspension Y := Quot.mk _ (.inl (y, t))

/-- The *sign map* `−1 : ΣY → ΣY`, `y ∧ t ↦ y ∧ (1 − t)`, exchanging the two poles.
See more: May, A Concise Course in Algebraic Topology, §2, unnumbered, prose (pp. 97-98).
Catalogue: ht-con-compatible-homeomorphisms-between-the-three-models-of-s. -/
def UnreducedSuspension.flip : C(UnreducedSuspension Y, UnreducedSuspension Y) where
  toFun := Quot.lift (Sum.elim (fun p ↦ mk p.1 (σ p.2)) fun e ↦ pole !e) <| by
    rintro _ _ ⟨y, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact Quot.sound ⟨y, by
      simp only [symm_zero, symm_one, Bool.not_false, Bool.not_true, Sum.inl.injEq, Sum.inr.injEq,
        Prod.mk.injEq, one_ne_zero, zero_ne_one, Bool.true_eq_false, Bool.false_eq_true, and_self,
        and_false, or_true, or_false]⟩
  continuous_toFun := continuous_quot_lift _ (Continuous.sumElim
    (continuous_quot_mk.comp
      (continuous_inl.comp (continuous_fst.prodMk (continuous_symm.comp continuous_snd))))
    continuous_of_discreteTopology)

end Topology

open Topology

namespace EuclideanSpace

/-- `νₙ : Dⁿ/Sⁿ⁻¹ → Sⁿ`, `tx ↦ (ux, 2t − 1)` (`0 ≤ t ≤ 1`, `x ∈ Sⁿ⁻¹`,
`u = (1 − (2t − 1)²)^{1/2}`): the ray from `0` through `x` is sent onto the arc from the south
pole through `(x, 0)` to the north pole, the image of the basepoint. For `n = 0`: the centre goes
to `−1`, the basepoint to `1`.
See more: May, A Concise Course in Algebraic Topology, §2, unnumbered, prose (pp. 97-98).
Catalogue: ht-con-compatible-homeomorphisms-between-the-three-models-of-s. -/
def diskToSphere (n : ℕ) :
    C(PointedQuotient (closedBall (0 : 𝔼 n) 1) {y | ‖(y : 𝔼 n)‖ = 1},
      sphere (0 : 𝔼 (n + 1)) 1) :=
  have hn (v : 𝔼 n) (s : ℝ) :
      ‖(WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) v.ofLp s) : 𝔼 (n + 1))‖ ^ 2 =
        ‖v‖ ^ 2 + s ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  let g (y : 𝔼 n) : 𝔼 (n + 1) := WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
    (√(1 - (2 * ‖y‖ - 1) ^ 2) • ‖y‖⁻¹ • y).ofLp (2 * ‖y‖ - 1))
  have hg (y : closedBall (0 : 𝔼 n) 1) : g y ∈ sphere (0 : 𝔼 (n + 1)) 1 := by
    have h0 : 0 ≤ 1 - (2 * ‖(y : 𝔼 n)‖ - 1) ^ 2 := by
      nlinarith [norm_nonneg (y : 𝔼 n), mem_closedBall_zero_iff.1 y.2]
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, hn,
      norm_smul, norm_smul, norm_inv, norm_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt h0]
    rcases eq_or_ne ‖(y : 𝔼 n)‖ 0 with h | h
    · rw [h]; norm_num
    · rw [inv_mul_cancel₀ h]; ring
  have hc : Continuous g := by
    refine (PiLp.continuous_toLp 2 _).comp
      (Continuous.finSnoc ((PiLp.continuous_ofLp 2 _).comp ?_) (by fun_prop))
    have hu : Continuous fun y : 𝔼 n ↦ √(1 - (2 * ‖y‖ - 1) ^ 2) := by fun_prop
    refine continuous_iff_continuousAt.2 fun y ↦ ?_
    rcases eq_or_ne y 0 with rfl | hy
    · rw [ContinuousAt]; simp only [smul_zero]
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun y : 𝔼 n ↦ √(1 - (2 * ‖y‖ - 1) ^ 2))
        (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) (by
          simpa only [norm_zero, mul_zero, zero_sub, even_two, Even.neg_pow, one_pow, sub_self,
            Real.sqrt_zero] using hu.tendsto 0)
      rw [norm_smul, norm_smul, norm_inv, norm_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
        (inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _))
    · exact hu.continuousAt.smul
        ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hy)).smul continuousAt_id)
  let N : sphere (0 : 𝔼 (n + 1)) 1 :=
    ⟨WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (0 : 𝔼 n).ofLp 1), by
      rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, hn]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow,
        zero_add]⟩
  let F : closedBall (0 : 𝔼 n) 1 ⊕ Unit → sphere (0 : 𝔼 (n + 1)) 1 :=
    Sum.elim (fun y ↦ ⟨g y, hg y⟩) fun _ ↦ N
  have key (p)
      (hp : Sum.elim (fun y : closedBall (0 : 𝔼 n) 1 ↦ ‖(y : 𝔼 n)‖ = 1)
        (fun _ ↦ True) p) :
      F p = N := by
    rcases p with y | _
    · have hp : ‖(y : 𝔼 n)‖ = 1 := hp
      exact Subtype.ext (by norm_num [F, g, N, hp])
    · rfl
  { toFun := Quot.lift F fun p q h ↦ (key p h.1).trans (key q h.2).symm
    continuous_toFun := continuous_quot_lift _
      (((hc.comp continuous_subtype_val).subtype_mk _).sumElim continuous_const) }

/-- The inverse `ΣSⁿ⁻¹ → Sⁿ` of `ιₙ`: `x ∧ s ↦ (ux, 2s − 1)` with
`u = (1 − (2s − 1)²)^{1/2}`; the pole `false` (`s = 0`) goes to the south pole, the pole `true`
(`s = 1`) to the north pole.
See more: May, A Concise Course in Algebraic Topology, §2, unnumbered, prose (pp. 97-98).
Catalogue: ht-con-compatible-homeomorphisms-between-the-three-models-of-s. -/
def suspensionToSphere (n : ℕ) :
    C(UnreducedSuspension (sphere (0 : 𝔼 n) 1), sphere (0 : 𝔼 (n + 1)) 1) :=
  have hn (v : 𝔼 n) (s : ℝ) :
      ‖(WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) v.ofLp s) : 𝔼 (n + 1))‖ ^ 2 =
        ‖v‖ ^ 2 + s ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  { toFun := Quot.lift (Sum.elim (fun p ↦ ⟨WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
        (√(1 - (2 * (p.2 : ℝ) - 1) ^ 2) • (p.1 : 𝔼 n)).ofLp (2 * (p.2 : ℝ) - 1)), by
          have h0 : 0 ≤ 1 - (2 * (p.2 : ℝ) - 1) ^ 2 := by nlinarith [p.2.2.1, p.2.2.2]
          rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
            hn, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            mem_sphere_zero_iff_norm.1 p.1.2, mul_one, Real.sq_sqrt h0]
          ring⟩)
        fun e ↦ ⟨WithLp.toLp 2
          (Fin.snoc (α := fun _ ↦ ℝ) (0 : 𝔼 n).ofLp (if e then 1 else -1)), by
          rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
            hn]
          cases e <;> norm_num⟩)
      (by rintro _ _ ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact Subtype.ext (by norm_num))
    continuous_toFun := continuous_quot_lift _ (Continuous.sumElim
      (((PiLp.continuous_toLp 2 _).comp (Continuous.finSnoc
        ((PiLp.continuous_ofLp 2 _).comp (by fun_prop)) (by fun_prop))).subtype_mk _)
      continuous_of_discreteTopology) }

/-- `ιₙ : Sⁿ ≅ ΣSⁿ⁻¹`, `x ↦ (vx₁, …, vxₙ) ∧ (xₙ₊₁ + 1)/2` with
`v = (Σ_{i ≤ n} xᵢ²)^{-1/2}`, the last coordinate becoming the suspension coordinate; the
north (south) pole goes to the pole `true` (`false`). A homeomorphism, with inverse
`suspensionToSphere`.
See more: May, A Concise Course in Algebraic Topology, §2, unnumbered, prose (pp. 97-98).
Catalogue: ht-con-compatible-homeomorphisms-between-the-three-models-of-s. -/
def sphereHomeomorphSuspension (n : ℕ) :
    sphere (0 : 𝔼 (n + 1)) 1 ≃ₜ UnreducedSuspension (sphere (0 : 𝔼 n) 1) :=
  have hn (v : 𝔼 n) (s : ℝ) :
      ‖(WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) v.ofLp s) : 𝔼 (n + 1))‖ ^ 2 =
        ‖v‖ ^ 2 + s ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hsplit (p : sphere (0 : 𝔼 (n + 1)) 1) :
      ‖(WithLp.toLp 2 (Fin.init (p : 𝔼 (n + 1)).ofLp) : 𝔼 n)‖ ^ 2 +
        (p : 𝔼 (n + 1)).ofLp (Fin.last n) ^ 2 = 1 := by
    rw [← hn, WithLp.ofLp_toLp, Fin.snoc_init_self, WithLp.toLp_ofLp,
      mem_sphere_zero_iff_norm.1 p.2, one_pow]
  have hσ (x : sphere (0 : 𝔼 n) 1) (s : I) :
      (suspensionToSphere n (UnreducedSuspension.mk x s) : 𝔼 (n + 1)) =
        WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
          (√(1 - (2 * (s : ℝ) - 1) ^ 2) • (x : 𝔼 n)).ofLp (2 * (s : ℝ) - 1)) := rfl
  have hσe (e : Bool) : (suspensionToSphere n (UnreducedSuspension.pole e) : 𝔼 (n + 1)) =
      WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (0 : 𝔼 n).ofLp (if e then 1 else -1)) := rfl
  (Continuous.homeoOfEquivCompactToT2 (f := {
    toFun := suspensionToSphere n
    invFun := fun p ↦
      let x' : 𝔼 n := WithLp.toLp 2 (Fin.init (p : 𝔼 (n + 1)).ofLp)
      if hx : x' = 0 then
        UnreducedSuspension.pole (decide (0 < (p : 𝔼 (n + 1)).ofLp (Fin.last n)))
      else
        UnreducedSuspension.mk ⟨‖x'‖⁻¹ • x', by
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]⟩
          ⟨((p : 𝔼 (n + 1)).ofLp (Fin.last n) + 1) / 2, by nlinarith [hsplit p],
            by nlinarith [hsplit p]⟩
    left_inv := by
      rintro ⟨(⟨x, s⟩ | e)⟩
      · rw [show Quot.mk _ (Sum.inl (x, s)) = UnreducedSuspension.mk x s from rfl]
        have hx1 := mem_sphere_zero_iff_norm.1 x.2
        dsimp only
        simp only [hσ, Fin.init_snoc, Fin.snoc_last, WithLp.toLp_ofLp]
        split_ifs with hu
        · have hu' : √(1 - (2 * (s : ℝ) - 1) ^ 2) = 0 := by
            rcases smul_eq_zero.1 hu with h | h
            · exact h
            · simp only [h, norm_zero, zero_ne_one] at hx1
          have hs : (s : ℝ) * (s - 1) = 0 := by
            have := Real.sqrt_eq_zero'.1 hu'; nlinarith [s.2.1, s.2.2]
          rcases mul_eq_zero.1 hs with h | h
          · obtain rfl : s = 0 := Subtype.ext h
            norm_num
            exact (Quot.sound ⟨x, .inl ⟨rfl, rfl⟩⟩).symm
          · obtain rfl : s = 1 := Subtype.ext (by
              simpa only [Icc.coe_one, Icc.coe_eq_one, sub_eq_zero] using h)
            norm_num
            exact (Quot.sound ⟨x, .inr ⟨rfl, rfl⟩⟩).symm
        · have hu0 : 0 < √(1 - (2 * (s : ℝ) - 1) ^ 2) :=
            (Real.sqrt_nonneg _).lt_of_ne' fun h ↦ hu (by rw [h, zero_smul])
          refine congrArg₂ UnreducedSuspension.mk (Subtype.ext ?_) (Subtype.ext ?_)
          · show ‖_‖⁻¹ • _ = (x : 𝔼 n)
            rw [norm_smul, Real.norm_of_nonneg hu0.le, hx1, mul_one, inv_smul_smul₀ hu0.ne']
          · show (2 * (s : ℝ) - 1 + 1) / 2 = s
            ring
      · rw [show Quot.mk _ (Sum.inr e) = UnreducedSuspension.pole (Y := sphere (0 : 𝔼 n) 1) e
          from rfl]
        dsimp only
        cases e <;> norm_num [hσe]
    right_inv := by
      intro p
      have hp := hsplit p
      dsimp only
      apply Subtype.ext
      split_ifs with hx
      · rw [hx, norm_zero] at hp
        have hB : (if decide (0 < (p : 𝔼 (n + 1)).ofLp (Fin.last n)) = true then (1 : ℝ)
            else -1) = (p : 𝔼 (n + 1)).ofLp (Fin.last n) := by
          split_ifs with h <;> simp only [decide_eq_true_eq, not_lt] at h <;> nlinarith
        rw [hσe, hB, show (0 : 𝔼 n).ofLp = Fin.init (p : 𝔼 (n + 1)).ofLp from
          (congrArg WithLp.ofLp hx).symm, Fin.snoc_init_self, WithLp.toLp_ofLp]
      · rw [hσ]
        dsimp only
        rw [show 2 * (((p : 𝔼 (n + 1)).ofLp (Fin.last n) + 1) / 2) - 1 =
            (p : 𝔼 (n + 1)).ofLp (Fin.last n) by ring,
          show 1 - (p : 𝔼 (n + 1)).ofLp (Fin.last n) ^ 2 =
            ‖(WithLp.toLp 2 (Fin.init (p : 𝔼 (n + 1)).ofLp) : 𝔼 n)‖ ^ 2 by linarith,
          Real.sqrt_sq (norm_nonneg _), smul_inv_smul₀ (norm_ne_zero_iff.2 hx)]
        simp only [Fin.snoc_init_self, WithLp.toLp_ofLp] })
    (suspensionToSphere n).continuous).symm

/-- `ξₙ : Dⁿ/Sⁿ⁻¹ ≅ CSⁿ⁻¹/Sⁿ⁻¹ = ΣSⁿ⁻¹`, `tx ↦ x ∧ (1 − t)`: the
centre goes to the cone point (the pole `true`), the boundary `Sⁿ⁻¹` and the basepoint to the
collapsed base (the pole `false`).
See more: May, A Concise Course in Algebraic Topology, §2, unnumbered, prose (pp. 97-98).
Catalogue: ht-con-compatible-homeomorphisms-between-the-three-models-of-s. -/
def diskToSuspension (n : ℕ) :
    C(PointedQuotient (closedBall (0 : 𝔼 n) 1) {y | ‖(y : 𝔼 n)‖ = 1},
      UnreducedSuspension (sphere (0 : 𝔼 n) 1)) :=
  let F (y : closedBall (0 : 𝔼 n) 1) : UnreducedSuspension (sphere (0 : 𝔼 n) 1) :=
    if hy : (y : 𝔼 n) = 0 then UnreducedSuspension.pole true else
      UnreducedSuspension.mk ⟨‖(y : 𝔼 n)‖⁻¹ • (y : 𝔼 n), by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]⟩
        ⟨1 - ‖(y : 𝔼 n)‖, by simpa only [sub_nonneg] using mem_closedBall_zero_iff.1 y.2,
          by simp only [tsub_le_iff_right, le_add_iff_nonneg_right, norm_nonneg]⟩
  have key (p)
      (hp : Sum.elim (fun y : closedBall (0 : 𝔼 n) 1 ↦ ‖(y : 𝔼 n)‖ = 1)
        (fun _ ↦ True) p) :
      Sum.elim F (fun _ ↦ UnreducedSuspension.pole false) p =
        UnreducedSuspension.pole false := by
    rcases p with y | _
    · have hp : ‖(y : 𝔼 n)‖ = 1 := hp
      simp only [Sum.elim_inl, F, dif_neg (fun h ↦ by
        simp only [h, norm_zero, zero_ne_one] at hp : (y : 𝔼 n) ≠ 0)]
      exact Quot.sound ⟨_, .inl ⟨congrArg Sum.inl (Prod.ext rfl (Subtype.ext (by
        simp only [hp, sub_self, Icc.coe_zero]))), rfl⟩⟩
    · rfl
  have hσ (x : sphere (0 : 𝔼 n) 1) (s : I) :
      ((sphereHomeomorphSuspension n).symm (UnreducedSuspension.mk x s) : 𝔼 (n + 1)) =
        WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
          (√(1 - (2 * (s : ℝ) - 1) ^ 2) • (x : 𝔼 n)).ofLp (2 * (s : ℝ) - 1)) := rfl
  have hσe (e : Bool) :
      ((sphereHomeomorphSuspension n).symm (UnreducedSuspension.pole e) : 𝔼 (n + 1)) =
        WithLp.toLp 2
          (Fin.snoc (α := fun _ ↦ ℝ) (0 : 𝔼 n).ofLp (if e then 1 else -1)) := rfl
  { toFun := Quot.lift (Sum.elim F fun _ ↦ UnreducedSuspension.pole false)
      fun p q h ↦ (key p h.1).trans (key q h.2).symm
    continuous_toFun := by
      refine (sphereHomeomorphSuspension n).symm.comp_continuous_iff.1
        (continuous_induced_rng.2 ?_)
      have hu : Continuous fun y : 𝔼 n ↦ √(1 - (2 * ‖y‖ - 1) ^ 2) := by fun_prop
      have hv :
          Continuous fun y : 𝔼 n ↦ √(1 - (2 * ‖y‖ - 1) ^ 2) • ‖y‖⁻¹ • y := by
        refine continuous_iff_continuousAt.2 fun y ↦ ?_
        rcases eq_or_ne y 0 with rfl | hy
        · rw [ContinuousAt]; simp only [smul_zero]
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (g := fun y : 𝔼 n ↦ √(1 - (2 * ‖y‖ - 1) ^ 2))
            (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) (by
              simpa only [norm_zero, mul_zero, zero_sub, even_two, Even.neg_pow, one_pow,
                sub_self, Real.sqrt_zero] using hu.tendsto 0)
          rw [norm_smul, norm_smul, norm_inv, norm_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
            (inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _))
        · exact hu.continuousAt.smul
            ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hy)).smul continuousAt_id)
      let k (y : closedBall (0 : 𝔼 n) 1) : 𝔼 (n + 1) :=
        WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
          (√(1 - (2 * ‖(y : 𝔼 n)‖ - 1) ^ 2) • ‖(y : 𝔼 n)‖⁻¹ •
            (y : 𝔼 n)).ofLp (-(2 * ‖(y : 𝔼 n)‖ - 1)))
      let S : 𝔼 (n + 1) := WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (0 : 𝔼 n).ofLp (-1))
      have hk : Continuous k := (PiLp.continuous_toLp 2 _).comp (Continuous.finSnoc
        ((PiLp.continuous_ofLp 2 _).comp (hv.comp continuous_subtype_val)) (by fun_prop))
      have keyk (p : closedBall (0 : 𝔼 n) 1 ⊕ Unit)
          (hp : Sum.elim (fun y : closedBall (0 : 𝔼 n) 1 ↦ ‖(y : 𝔼 n)‖ = 1)
            (fun _ ↦ True) p) :
          Sum.elim k (fun _ ↦ S) p = S := by
        rcases p with y | _
        · have hp : ‖(y : 𝔼 n)‖ = 1 := hp
          norm_num [k, S, hp]
        · rfl
      refine (continuous_quot_lift (f := Sum.elim k fun _ ↦ S)
        (fun p q h ↦ (keyk p h.1).trans (keyk q h.2).symm) (hk.sumElim continuous_const)).congr
        fun q ↦ ?_
      induction q using Quot.ind with | mk a => ?_
      rcases a with y | _
      · by_cases hy : (y : 𝔼 n) = 0
        · simp only [Function.comp_apply, Sum.elim_inl, F, dif_pos hy, hσe, k]
          rw [hy]; norm_num
        · simp only [Function.comp_apply, Sum.elim_inl, F, dif_neg hy, hσ, k]
          rw [show 2 * (1 - ‖(y : 𝔼 n)‖) - 1 = -(2 * ‖(y : 𝔼 n)‖ - 1) by ring, neg_sq]
      · simp only [Function.comp_apply, Sum.elim_inr, hσe, S]
        norm_num }

end EuclideanSpace

namespace Topology.CWSpace

variable (X : Type u) [TopologicalSpace X] [CWSpace X]

/-- The *collapse map* `πⱼ : Xⁿ/Xⁿ⁻¹ → Sⁿ` of an `n`-cell `j` of a CW complex
(`X⁻¹ = ∅`, so `X⁰/X⁻¹ = X⁰₊`): the composite of
`α⁻¹ : Xⁿ/Xⁿ⁻¹ ≅ ⋁ Dⁿ/Sⁿ⁻¹` with `νₙ` on the `j`th summand and the
basepoint elsewhere, recorded by its laws: `πⱼ[j(y)] = νₙ[y]` on the closed cell (Mathlib's
cube `[-1, 1]ⁿ` reparametrised onto `Dⁿ` by `cubeToBall`), and `πⱼ` is the north pole
`νₙ(∗)` off the open cell and at the basepoint. The laws determine `πⱼ`; its existence is a
result.
See more: May, A Concise Course in Algebraic Topology, §2, unnumbered, prose (p. 98).
Catalogue: ht-con-collapse-map-j-x-x-s-of-an-n-cell. -/
structure CellCollapse (n : ℕ) (j : RelCWComplex.cell (univ : Set X) n) where
  /-- The map `πⱼ : Xⁿ/Xⁿ⁻¹ → Sⁿ`. -/
  toContinuousMap : C(PointedQuotient (RelCWComplex.skeletonLT (univ : Set X) (n + 1))
      {x | (x : X) ∈ RelCWComplex.skeletonLT (univ : Set X) n}, sphere (0 : 𝔼 (n + 1)) 1)
  /-- On the closed cell, `πⱼ` is `νₙ` through the characteristic map of `j`. -/
  map_cell (y : Fin n → ℝ) (hy : y ∈ closedBall 0 1) :
    toContinuousMap (PointedQuotient.mk _ ⟨RelCWComplex.map n j y,
      RelCWComplex.closedCell_subset_skeletonLT n j
        (mem_image_of_mem (RelCWComplex.map n j) hy)⟩) =
      EuclideanSpace.diskToSphere n (PointedQuotient.mk _ (EuclideanSpace.cubeToBall n y))
  /-- Off the open cell `j`, `πⱼ` is the basepoint (the north pole). -/
  map_of_notMem (x : RelCWComplex.skeletonLT (univ : Set X) (n + 1))
    (hx : (x : X) ∉ RelCWComplex.openCell n j) :
    toContinuousMap (PointedQuotient.mk _ x) =
      EuclideanSpace.diskToSphere n (PointedQuotient.base _ _)
  /-- `πⱼ` is based. -/
  map_base : toContinuousMap (PointedQuotient.base _ _) =
    EuclideanSpace.diskToSphere n (PointedQuotient.base _ _)

end Topology.CWSpace
