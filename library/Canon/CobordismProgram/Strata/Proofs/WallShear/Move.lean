import Canon.CobordismLow.Structured.Proofs.Generic.MoveFamily
import Canon.CobordismProgram.Strata.Proofs.WallShear.Positive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Shears of the last time along the wall

A shear of the last time fixes all positions and the wall, is the identity to first order over the
intervals, and on the wall adds to the last time of a vector a multiple, not negative, of its first
coordinate.  Such a shear keeps a family transverse to the wall and keeps the last time positive
where it is.

## Main definitions

* `CobordismProgram.Strata.IsWallShear F σ`: the property of a move.

## Main results

* `CobordismProgram.Strata.IsWallShear.isWallTransverse`, `IsWallShear.isWallPositive`: what
  shears keep.
* `CobordismProgram.Strata.exists_wallShear`: shears by any slope along the wall exist, over the
  parameters and an amount, and fit the family.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow.Generic (Move IsChartBound)
open CobordismLow.DimensionOne (pullFamily gapBump)
open scoped Topology ContDiff

noncomputable section

namespace CobordismProgram.Strata

variable {n m N : ℕ} {k : Fin (n + 1) → ℕ} {a b : SimplexCategory}

/-- A move which shears the last time of a family along its wall. -/
structure IsWallShear (F : Move (n + 1) N (TopologicalSimplex a.len))
    (σ : BordismFamily (n + 1) m k a.len) : Prop where
  /-- The positions are kept. -/
  change_fst : ∀ q, (F.change q).1 = 0
  /-- The points of the wall are fixed. -/
  apply_eq : ∀ p : Point (n + 1) a.len, p.1.1 0 = 0 → F.apply p = p
  /-- On the wall the last time of a vector grows by a multiple, not negative, of its first
  coordinate, and the other times are kept. -/
  exists_slope : ∀ p : Point (n + 1) a.len, p.1.1 0 = 0 → ∃ r : ℝ, 0 ≤ r ∧ ∀ v,
    (F.tangentMap p v).2 = v.2 + Pi.single (Fin.last n) (r * v.1 0)
  /-- Over an interval, before or after the move, the derivative is the identity. -/
  tangentMap_eq : ∀ p : Point (n + 1) a.len, ∀ i j,
    (F.apply p).1.2 i ∈ Icc ((σ.intervals i).lo j p.2) ((σ.intervals i).hi j p.2) →
      F.apply p = p ∧ ∀ v, F.tangentMap p v = v

section Keeps

variable {σ : BordismFamily (n + 1) m k a.len} {F : Move (n + 1) N (TopologicalSimplex a.len)}
  (h : IsWallShear F σ)
include h

/-- The positions of moved points are kept. -/
theorem IsWallShear.apply_fst (p : Point (n + 1) a.len) : (F.apply p).1.1 = p.1.1 := by
  funext j
  by_cases hj : j < N <;>
    simp [Move.apply, inclLinear, hj, h.change_fst]

/-- The positions of moved vectors are kept. -/
theorem IsWallShear.tangentMap_fst (p : Point (n + 1) a.len) (v : Ambient (n + 1)) :
    (F.tangentMap p v).1 = v.1 := by
  have hz : (fibreDeriv F.change (projLinear (n + 1) N p.1, p.2)
      (projLinear (n + 1) N v)).1 = 0 := by
    have hd : HasFDerivAt (fun e ↦ F.change (e, p.2))
        (fibreDeriv F.change (projLinear (n + 1) N p.1, p.2)) (projLinear (n + 1) N p.1) :=
      ((F.isSmoothAlongFibres.1 (_, p.2) trivial).differentiableAt (by simp)).hasFDerivAt
    have h₂ : HasFDerivAt (fun e ↦ (F.change (e, p.2)).1) (0 : _ →L[ℝ] Fin N → ℝ)
        (projLinear (n + 1) N p.1) :=
      (hasFDerivAt_const (0 : Fin N → ℝ) _).congr_of_eventuallyEq
        (Eventually.of_forall fun e ↦ h.change_fst _)
    exact congrArg (fun A : ((Fin N → ℝ) × (Fin (n + 1) → ℝ)) →L[ℝ] (Fin N → ℝ) ↦
      A (projLinear (n + 1) N v)) (hd.fst.unique h₂)
  funext j
  by_cases hj : j < N <;> simp [Move.tangentMap, inclLinear, hj, hz]

variable (hfit : F.Fits σ)
include hfit

/-- The points of the wall of the sheared family are those of the family, and sheared vectors are
tangent there. -/
theorem IsWallShear.of_mem_wall {p : Point (n + 1) a.len} (hp : p ∈ hfit.moveFamily.total)
    (h0 : p.1.1 0 = 0) : p ∈ σ.total ∧ ∀ v ∈ verticalTangent σ.total p,
      F.tangentMap p v ∈ verticalTangent hfit.moveFamily.total p := by
  rw [hfit.total_moveFamily] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  rw [h.apply_fst] at h0
  rw [h.apply_eq q h0]
  refine ⟨hq, fun v hv ↦ ?_⟩
  have hv' : F.tangentMap q v ∈
      (verticalTangent σ.total q).map (F.tangentMap q).toLinearMap := Submodule.mem_map_of_mem hv
  rw [F.map_verticalTangent hfit.chart.zero hfit.chart.total hq, h.apply_eq q h0] at hv'
  rwa [hfit.total_moveFamily]

/-- A shear keeps transversality to the wall. -/
theorem IsWallShear.isWallTransverse (hσ : IsWallTransverse σ) :
    IsWallTransverse hfit.moveFamily where
  exists_ne p hp h0 := by
    obtain ⟨hpσ, hT⟩ := h.of_mem_wall hfit hp h0
    obtain ⟨v, hv, hv0⟩ := hσ.exists_ne p hpσ h0
    exact ⟨_, hT v hv, by rwa [h.tangentMap_fst]⟩
  exists_ne_of_mem p hp h0 i j hij := by
    obtain ⟨hpσ, hT⟩ := h.of_mem_wall hfit hp h0
    obtain ⟨v, hv, hv0, hvt⟩ := hσ.exists_ne_of_mem p hpσ h0 i j hij
    refine ⟨_, hT v hv, by rwa [h.tangentMap_fst], fun i' hi' ↦ ?_⟩
    rw [(h.tangentMap_eq p i j (by rw [h.apply_eq p h0]; exact hij)).2]
    exact hvt i' hi'

/-- A shear keeps the last time positive along the wall. -/
theorem IsWallShear.isWallPositive (hσ : IsWallPositive σ) : IsWallPositive hfit.moveFamily := by
  intro p hp h0
  obtain ⟨hpσ, hT⟩ := h.of_mem_wall hfit hp h0
  obtain ⟨v, hv, hv0, hv1⟩ := hσ p hpσ h0
  obtain ⟨r, hr, hrv⟩ := h.exists_slope p h0
  refine ⟨_, hT v hv, by rwa [h.tangentMap_fst], ?_⟩
  simp only [zero_mul, add_zero] at hv1 ⊢
  rw [hrv v]
  simp only [Pi.add_apply, Pi.single_eq_same]
  exact add_pos_of_pos_of_nonneg hv1 (mul_nonneg hr hv0.le)

end Keeps

/-- The value of the product of the gap bumps and its derivative along the times are bounded. -/
theorem exists_gapProduct_bound {l : ℕ} (I : IntervalGrid k l) :
    IsSmoothAlongFibres (gapProduct I) univ ∧ ∃ C, 0 < C ∧
      ∀ q, gapProduct I q ≤ C ∧ ‖fibreDeriv (gapProduct I) q‖ ≤ C := by
  have hs : IsSmoothAlongFibres (gapProduct I) univ := by
    refine IsSmoothAlongFibres.of_contDiff_param
      (g := fun z : (Fin (n + 1) → ℝ) ×
          ((i : Fin (n + 1)) → (Fin (k i + 1) → ℝ) × (Fin (k i + 1) → ℝ)) ↦
        ∏ i, CobordismLow.DimensionOne.gapProfile (k i) (z.1 i, z.2 i))
      (contDiff_prod fun i _ ↦ (CobordismLow.DimensionOne.contDiff_gapProfile (k i)).comp
        (((contDiff_apply ℝ ℝ i).comp contDiff_fst).prodMk
          ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun i ↦ (Fin (k i + 1) → ℝ) × (Fin (k i + 1) → ℝ)) i).contDiff.comp
              contDiff_snd)))
      (continuous_pi fun i ↦ CobordismLow.DimensionOne.continuous_ends (I i)) univ
  refine ⟨hs, ?_⟩
  obtain ⟨K, hK, -, hKmem⟩ := exists_isCompact_gaps I
  obtain ⟨C, hC⟩ := (hK.image ((continuous_gapProduct I).add
    (continuousOn_univ.1 (hs.fibreDeriv isOpen_univ).continuousOn).norm)).bddAbove
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun q ↦ ?_⟩
  by_cases hq : gapProduct I q = 0
  · have hd : fibreDeriv (gapProduct I) q = 0 :=
      IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun t ↦
        hq.trans_le (gapProduct_nonneg I (t, q.2)))
    rw [hq, hd, norm_zero]
    exact ⟨le_max_of_le_right zero_le_one, le_max_of_le_right zero_le_one⟩
  · have := hC (mem_image_of_mem _ (hKmem q hq))
    simp only [Pi.add_apply] at this
    exact ⟨le_max_of_le_left (le_trans (le_add_of_nonneg_right (norm_nonneg _)) this),
      le_max_of_le_left (le_trans (le_add_of_nonneg_left (gapProduct_nonneg I q)) this)⟩

/-- The first coordinates of the position and the times, on which a shear acts. -/
abbrev ShearSpace (n N : ℕ) : Type := (Fin (N + 1) → ℝ) × (Fin (n + 1) → ℝ)

/-- **Shears exist.** For a family and a slope `M` there is a move over the parameters and an
amount: no change at the amount zero; at every amount its pullbacks fit the family and shear it;
at the amount one the slope along the wall is `M` times the product of the gap bumps. -/
theorem exists_wallShear (σ : BordismFamily (n + 1) m k b.len) (hN : IsChartBound σ (N + 1))
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ F : Move (n + 1) (N + 1) (TopologicalSimplex b.len × ℝ),
      (∀ x s, F.change (x, (s, 0)) = 0) ∧
      (∀ (a : SimplexCategory) (w : C(TopologicalSimplex a.len, TopologicalSimplex b.len × ℝ)),
        (F.pull w).Fits (pullFamily ((ContinuousMap.mk Prod.fst continuous_fst).comp w) σ) ∧
          IsWallShear (F.pull w)
            (pullFamily ((ContinuousMap.mk Prod.fst continuous_fst).comp w) σ)) ∧
      ∀ (e : Ambient (n + 1)) (s : TopologicalSimplex b.len), e.1 0 = 0 → ∀ v,
        (F.tangentMap (e, (s, 1)) v).2 (Fin.last n) =
          v.2 (Fin.last n) + M * gapProduct σ.intervals (e.2, s) * v.1 0 := by
  obtain ⟨hs, C, hC0, hC⟩ := exists_gapProduct_bound σ.intervals
  set c : ℝ := (4 * C)⁻¹ with hcd
  have hc : 0 < c := by positivity
  set L : ℝ := M / c with hLd
  have hL : 0 ≤ L := div_nonneg hM hc.le
  let P := TopologicalSimplex b.len × ℝ
  let φ := gapProduct σ.intervals
  let A : P → ℝ := fun p ↦ c * (projIcc 0 1 zero_le_one p.2 : ℝ)
  have hA : Continuous A :=
    continuous_const.mul (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
  have hA₀ : ∀ p, 0 ≤ A p ∧ A p ≤ c := fun p ↦
    ⟨mul_nonneg hc.le (projIcc _ _ _ p.2).2.1, mul_le_of_le_one_right hc.le
      (projIcc _ _ _ p.2).2.2⟩
  let g : ShearSpace n N × P → ShearSpace n N := fun q ↦
    (0, Pi.single (Fin.last n) (A q.2 * Real.arctan (L * q.1.1 0) * φ (q.1.2, q.2.1)))
  let x₀ : ShearSpace n N →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)
  let ι : ℝ →L[ℝ] ShearSpace n N :=
    (ContinuousLinearMap.inr ℝ (Fin (N + 1) → ℝ) (Fin (n + 1) → ℝ)).comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n))
  have harc : ∀ r, |Real.arctan r| ≤ 2 := fun r ↦ abs_le.2
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan r, Real.pi_le_four],
      by linarith [Real.arctan_lt_pi_div_two r, Real.pi_le_four]⟩
  have hcoef : ∀ (p : P) r, |A p * Real.arctan r| * C ≤ 1 / 2 := fun p r ↦ by
    rw [abs_mul, abs_of_nonneg (hA₀ p).1]
    calc A p * |Real.arctan r| * C ≤ c * 2 * C :=
          mul_le_mul_of_nonneg_right (mul_le_mul (hA₀ p).2 (harc r) (abs_nonneg _) hc.le) hC0.le
      _ = 1 / 2 := by rw [hcd]; field_simp; norm_num
  -- smoothness and the derivative
  have hg : IsSmoothAlongFibres g univ := by
    let Q := ℝ × ((i : Fin (n + 1)) → (Fin (k i + 1) → ℝ) × (Fin (k i + 1) → ℝ))
    let G : ShearSpace n N × Q → ShearSpace n N := fun z ↦ ι (z.2.1 * Real.arctan (L * z.1.1 0) *
      ∏ i, CobordismLow.DimensionOne.gapProfile (k i) (z.1.2 i, z.2.2 i))
    have hG : ContDiff ℝ ∞ G := ι.contDiff.comp (((contDiff_fst.comp contDiff_snd).mul
      (Real.contDiff_arctan.comp (contDiff_const.mul
        ((contDiff_apply ℝ ℝ 0).comp (contDiff_fst.comp contDiff_fst))))).mul
      (contDiff_prod fun i _ ↦ (CobordismLow.DimensionOne.contDiff_gapProfile (k i)).comp
        (((contDiff_apply ℝ ℝ i).comp (contDiff_snd.comp contDiff_fst)).prodMk
          ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun i ↦ (Fin (k i + 1) → ℝ) × (Fin (k i + 1) → ℝ)) i).contDiff.comp
              (contDiff_snd.comp contDiff_snd)))))
    have hends : Continuous fun p : P ↦ ((A p, fun i ↦
        ((fun j ↦ (σ.intervals i).lo j p.1, fun j ↦ (σ.intervals i).hi j p.1) :
          (Fin (k i + 1) → ℝ) × (Fin (k i + 1) → ℝ))) : Q) :=
      hA.prodMk (continuous_pi fun i ↦
        (CobordismLow.DimensionOne.continuous_ends (σ.intervals i)).comp continuous_fst)
    exact IsSmoothAlongFibres.of_contDiff_param hG hends univ
  have hd : ∀ q : ShearSpace n N × P, ∀ v : ShearSpace n N, fibreDeriv g q v =
      (0, Pi.single (Fin.last n)
        (A q.2 * (1 / (1 + (L * q.1.1 0) ^ 2) * (L * v.1 0)) * φ (q.1.2, q.2.1) +
          A q.2 * Real.arctan (L * q.1.1 0) * fibreDeriv φ (q.1.2, q.2.1) v.2)) := by
    intro q v
    have h₁ : HasFDerivAt (fun e : ShearSpace n N ↦ L * e.1 0) (L • x₀) q.1 :=
      x₀.hasFDerivAt.const_mul L
    have h₂ := ((Real.hasDerivAt_arctan (L * q.1.1 0)).comp_hasFDerivAt q.1 h₁).const_mul (A q.2)
    have h₃ : HasFDerivAt (fun e : ShearSpace n N ↦ φ (e.2, q.2.1))
        ((fibreDeriv φ (q.1.2, q.2.1)).comp (ContinuousLinearMap.snd ℝ _ _)) q.1 :=
      ((hs.1 (q.1.2, q.2.1) trivial).differentiableAt (by simp)).hasFDerivAt.comp
        (f := fun e : ShearSpace n N ↦ e.2) q.1 hasFDerivAt_snd
    have h := ι.hasFDerivAt.comp q.1 (h₂.mul h₃)
    change fderiv ℝ (fun e ↦ g (e, q.2)) q.1 v = _
    have hge : (fun e ↦ g (e, q.2)) =
        ι ∘ fun e : ShearSpace n N ↦ A q.2 * Real.arctan (L * e.1 0) * φ (e.2, q.2.1) := rfl
    have hfd : fderiv ℝ (ι ∘ fun e : ShearSpace n N ↦
        A q.2 * Real.arctan (L * e.1 0) * φ (e.2, q.2.1)) q.1 = _ := h.fderiv
    rw [hge, hfd]
    refine Prod.ext rfl ?_
    funext j
    rcases eq_or_ne j (Fin.last n) with rfl | hj
    · simp [ι, x₀]
      ring
    · simp [ι, x₀, Pi.single_eq_of_ne hj]
  -- the shear as a move
  have hinj : ∀ (p : P) (x x' : ShearSpace n N), x + g (x, p) = x' + g (x', p) → x = x' := by
    intro p x x' hxx
    have h₁ : x.1 = x'.1 := by simpa [g] using congrArg Prod.fst hxx
    have h₂ : ∀ i, x.2 i + (g (x, p)).2 i = x'.2 i + (g (x', p)).2 i := fun i ↦
      congrFun (congrArg Prod.snd hxx) i
    refine Prod.ext h₁ (funext fun i ↦ ?_)
    rcases eq_or_ne i (Fin.last n) with rfl | hi
    swap
    · simpa [g, Pi.single_eq_of_ne hi] using h₂ i
    have hline : x.2 - x'.2 = Pi.single (Fin.last n) (x.2 (Fin.last n) - x'.2 (Fin.last n)) := by
      funext i
      rcases eq_or_ne i (Fin.last n) with rfl | hi
      · simp
      · have := h₂ i
        simp [g, Pi.single_eq_of_ne hi] at this
        simp [Pi.single_eq_of_ne hi, this]
    have hφ : |φ (x.2, p.1) - φ (x'.2, p.1)| ≤ C * |x.2 (Fin.last n) - x'.2 (Fin.last n)| := by
      have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (f := fun t ↦ φ (t, p.1)) (C := C)
        (fun t _ ↦ (hs.1 (t, p.1) trivial).differentiableAt (by simp))
        (fun t _ ↦ (hC (t, p.1)).2) convex_univ (mem_univ x'.2) (mem_univ x.2)
      rwa [hline, Pi.norm_single, Real.norm_eq_abs, Real.norm_eq_abs] at this
    have h₃ := h₂ (Fin.last n)
    simp only [g, Pi.single_eq_same, h₁] at h₃
    have h₄ : |x.2 (Fin.last n) - x'.2 (Fin.last n)| ≤
        1 / 2 * |x.2 (Fin.last n) - x'.2 (Fin.last n)| := by
      have e : x.2 (Fin.last n) - x'.2 (Fin.last n) =
          -(A p * Real.arctan (L * x'.1 0) * (φ (x.2, p.1) - φ (x'.2, p.1))) := by linarith
      calc |x.2 (Fin.last n) - x'.2 (Fin.last n)|
          = |A p * Real.arctan (L * x'.1 0)| * |φ (x.2, p.1) - φ (x'.2, p.1)| := by
            rw [e, abs_neg, abs_mul]
        _ ≤ |A p * Real.arctan (L * x'.1 0)| * (C * |x.2 (Fin.last n) - x'.2 (Fin.last n)|) :=
            mul_le_mul_of_nonneg_left hφ (abs_nonneg _)
        _ ≤ _ := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hcoef p _) (abs_nonneg _)
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _)))
  have hinjd : ∀ q : ShearSpace n N × P,
      Function.Injective fun v : ShearSpace n N ↦ v + fibreDeriv g q v := by
    intro q
    refine (injective_iff_map_eq_zero
      (ContinuousLinearMap.id ℝ (ShearSpace n N) + fibreDeriv g q)).2 ?_
    intro v hv
    replace hv : v + fibreDeriv g q v = 0 := hv
    rw [hd] at hv
    have hv₁ : v.1 = 0 := by simpa using congrArg Prod.fst hv
    have hv₂ := congrArg Prod.snd hv
    have hline : v.2 = Pi.single (Fin.last n) (v.2 (Fin.last n)) := by
      funext i
      rcases eq_or_ne i (Fin.last n) with rfl | hi
      · simp
      · simpa [Pi.single_eq_of_ne hi] using congrFun hv₂ i
    have h₃ := congrFun hv₂ (Fin.last n)
    simp [hv₁] at h₃
    have hD : |fibreDeriv φ (q.1.2, q.2.1) v.2| ≤ C * |v.2 (Fin.last n)| := by
      refine ((fibreDeriv φ (q.1.2, q.2.1)).le_of_opNorm_le (hC _).2 v.2).trans_eq ?_
      conv_lhs => rw [hline, Pi.norm_single, Real.norm_eq_abs]
    have h₄ : |v.2 (Fin.last n)| ≤ 1 / 2 * |v.2 (Fin.last n)| := by
      calc |v.2 (Fin.last n)|
          = |A q.2 * Real.arctan (L * q.1.1 0)| * |fibreDeriv φ (q.1.2, q.2.1) v.2| := by
            rw [eq_neg_of_add_eq_zero_left h₃, abs_neg, abs_mul]
        _ ≤ |A q.2 * Real.arctan (L * q.1.1 0)| * (C * |v.2 (Fin.last n)|) :=
            mul_le_mul_of_nonneg_left hD (abs_nonneg _)
        _ ≤ _ := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hcoef _ _) (abs_nonneg _)
    refine Prod.ext hv₁ ?_
    have h₅ : v.2 (Fin.last n) = 0 :=
      abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))
    rw [hline, h₅, Pi.single_zero]
    rfl
  let F : Move (n + 1) (N + 1) P :=
    { change := g
      isSmoothAlongFibres := hg
      injective := fun p x x' h ↦ hinj p x x' h
      injective_fibreDeriv := hinjd
      bounded := ⟨1, fun q ↦ by
        refine max_le (by simp [g]) ?_
        show ‖Pi.single (M := fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n) _‖ ≤ 1
        rw [Pi.norm_single, Real.norm_eq_abs, abs_mul]
        calc |A q.2 * Real.arctan (L * q.1.1 0)| * |φ (q.1.2, q.2.1)|
            ≤ |A q.2 * Real.arctan (L * q.1.1 0)| * C := mul_le_mul_of_nonneg_left
              (by rw [abs_of_nonneg (gapProduct_nonneg _ _)]; exact (hC _).1) (abs_nonneg _)
          _ ≤ 1 := (hcoef _ _).trans (by norm_num)⟩ }
  -- where the product vanishes nothing happens
  have hzero : ∀ q : ShearSpace n N × P, φ (q.1.2, q.2.1) = 0 →
      g q = 0 ∧ ∀ v, fibreDeriv g q v = 0 := by
    intro q hq
    have hdφ : fibreDeriv φ (q.1.2, q.2.1) = 0 :=
      IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun t ↦
        hq.trans_le (gapProduct_nonneg σ.intervals (t, q.2.1)))
    refine ⟨by simp [g, hq], fun v ↦ ?_⟩
    rw [hd]
    simp [hq, hdφ]
  obtain ⟨K, hK, hKbox, hKmem⟩ := exists_isCompact_gaps σ.intervals
  refine ⟨F, fun x s ↦ ?_, fun a w ↦ ?_, fun e s he v ↦ ?_⟩
  · show g (x, (s, 0)) = 0
    simp [g, A]
  · let u := (ContinuousMap.mk Prod.fst continuous_fst).comp w
    have hover : ∀ (p : Point (n + 1) a.len) (i : Fin (n + 1)) (j),
        ((F.pull w).apply p).1.2 i ∈ Icc ((σ.intervals i).lo j (u p.2))
          ((σ.intervals i).hi j (u p.2)) →
        (F.pull w).apply p = p ∧ ∀ v, (F.pull w).tangentMap p v = v := by
      intro p i j hij
      rw [Move.time_apply] at hij
      set x : ShearSpace n N := projLinear (n + 1) (N + 1) p.1
      have hx' : φ ((x + g (x, w p.2)).2, u p.2) = 0 := gapProduct_eq_zero _ hij
      have h' : g (x + g (x, w p.2), w p.2) = 0 := (hzero (_, w p.2) hx').1
      have hfix : g (x, w p.2) = 0 := by
        have := hinj (w p.2) (x + g (x, w p.2)) x (by rw [h', add_zero])
        simpa using this
      rw [hfix, add_zero] at hx'
      refine ⟨Prod.ext ?_ rfl, fun v ↦ ?_⟩
      · show p.1 + inclLinear (n + 1) (N + 1) (g (x, w p.2)) = p.1
        rw [hfix, map_zero, add_zero]
      · show v + inclLinear (n + 1) (N + 1) (fibreDeriv g (x, w p.2)
          (projLinear (n + 1) (N + 1) v)) = v
        rw [(hzero (x, w p.2) hx').2, map_zero, add_zero]
    refine ⟨⟨?_, fun β p hp i j hij ↦ ?_, hN.pull u⟩, ?_⟩
    · refine ⟨((Prod.fst '' K) ×ˢ univ) ∩ Prod.map id u ⁻¹' K,
        ((hK.image continuous_fst).prod isCompact_univ).inter_right
          (hK.isClosed.preimage (continuous_id.prodMap u.continuous)),
        fun q hq i ↦ hKbox hq.2 i, Move.SupportedIn.keepsTimes _ (fun q hq ↦ ?_) _⟩
      refine (hzero (q.1, w q.2) (by_contra fun h ↦ hq ?_)).1
      exact ⟨⟨⟨_, hKmem _ h, rfl⟩, trivial⟩, hKmem _ h⟩
    · obtain ⟨hfix, hid⟩ := hover p i j hij
      rw [show ((F.pull w).tangentMap p).toLinearMap = LinearMap.id from LinearMap.ext hid,
        Submodule.map_id]
      exact ((pullFamily u σ).isBordismFamily β).submersive p hp i j (by rwa [hfix] at hij)
    · refine ⟨fun q ↦ rfl, fun p h0 ↦ ?_, fun p h0 ↦ ?_, hover⟩
      · refine Prod.ext ?_ rfl
        show p.1 + inclLinear (n + 1) (N + 1) (g (projLinear (n + 1) (N + 1) p.1, w p.2)) = p.1
        simp [g, projLinear, h0]
        exact map_zero (inclLinear (n + 1) (N + 1))
      · refine ⟨A (w p.2) * L * φ (p.1.2, (w p.2).1),
          mul_nonneg (mul_nonneg (hA₀ _).1 hL) (gapProduct_nonneg _ _), fun v ↦ ?_⟩
        show (v + inclLinear (n + 1) (N + 1) (fibreDeriv g (projLinear (n + 1) (N + 1) p.1, w p.2)
          (projLinear (n + 1) (N + 1) v))).2 = _
        rw [hd]
        simp [inclLinear, projLinear, h0]
        ring_nf
  · show (v + inclLinear (n + 1) (N + 1) (fibreDeriv g (projLinear (n + 1) (N + 1) e, (s, 1))
      (projLinear (n + 1) (N + 1) v))).2 (Fin.last n) = _
    rw [hd]
    have hA1 : A (s, 1) * L = M := by simp [A, hLd, hc.ne', mul_div_cancel₀]
    simp [inclLinear, projLinear, he]
    linear_combination (φ (e.2, s) * v.1 0) * hA1

end CobordismProgram.Strata
