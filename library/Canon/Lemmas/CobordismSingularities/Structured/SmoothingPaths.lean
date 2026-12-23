import Canon.Lemmas.CobordismSingularities.Structured.PointFibre
import Canon.Lemmas.CobordismSingularities.Structured.SmoothingCollar
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.Tangle.Higher.Moving
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The smoothings of a point are connected by paths

A smoothing of the end of the half-interval over a parameter is a point of `ℝ^∞` off the slots of a
multiplied bordism.  Any smooth bounded path of such points is a smoothing over an edge, and any
two points are joined by one, so forgetting the smoothing has connected fibres there.

## Main results

* `CobordismSingularities.SimpleData.isSmoothing_pointPath`: a path of points is a smoothing.
* `CobordismSingularities.SimpleData.exists_eq_pointPath`: over a vertex every smoothing is a point.
* `CobordismSingularities.SimpleData.exists_edge_smoothFrames`: any two are joined by an edge.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Bundle HigherBord HigherCat

open scoped ContDiff

namespace CobordismSingularities.SimpleData

variable {r l : ℕ}

/-- The point moved to `γ s` over the parameter `s`. -/
def pointPath (γ : (Fin (l + 1) → ℝ) → Fin r → ℝ) : SmoothingGraph 0 l :=
  fun _ => {w | w.1.2 = 0 ∧ w.2 = (extendZero r (γ w.1.1.1), 0)}

/-- Extension by zero of nothing is nothing. -/
theorem extendZero_of_fin_zero (v : Fin 0 → ℝ) : extendZero 0 v = 0 :=
  funext fun i => by simp [extendZero]

/-- The simplex of embedded boxes moved along a path has all vectors of the box, and no others,
as vertical tangent vectors. -/
theorem exists_moved_box (γ : (Fin (l + 1) → ℝ) → Fin r → ℝ) (hγ : ContDiff ℝ ∞ γ)
    (hb : ∃ C, ∀ s : ExtSimplex l, ‖γ s.1‖ ≤ C) {K : Fin 1 → ℕ}
    (I : ∀ i : Fin 1, IntSimplex (K i) l) :
    ∃ τ : PBordSimplex r 1 1 K l, τ.I = I ∧
      τ.M = {x | x.1 = γ x.2.2.1 ∧ x.2 ∈ boxFamily I} ∧
      ∀ x ∈ τ.M, ∀ v, v ∈ verticalSpace τ.M x ↔ v.1 = 0 := by
  -- the box, put at the origin of `ℝ^r` by shifts, then translated
  have h : ∀ q : ℕ, ∃ τ : PBordSimplex q 1 1 K l, τ.I = I ∧
      τ.M = {x | x.1 = 0 ∧ x.2 ∈ boxFamily I} := by
    intro q
    induction q with
    | zero => exact ⟨PBordSimplex.box I, rfl, Set.ext fun x =>
        ⟨fun hx => ⟨Subsingleton.elim _ _, hx⟩, fun hx => hx.2⟩⟩
    | succ q ih =>
      obtain ⟨τ, hI, hM⟩ := ih
      refine ⟨τ.shift 0, hI, Set.ext fun x => ?_⟩
      show x.tail ∈ τ.M ∧ x.1 0 = 0 ↔ _
      rw [hM]
      exact ⟨fun ⟨⟨h1, h2⟩, h0⟩ => ⟨funext (Fin.cases h0 (congrFun h1)), h2⟩,
        fun ⟨h1, h2⟩ => ⟨⟨funext fun i => congrFun h1 i.succ, h2⟩, congrFun h1 0⟩⟩
  obtain ⟨τ, hI, hM⟩ := h r
  refine ⟨τ.translateAlong γ hγ hb, hI, Set.ext fun x => ?_, fun x hx v => ?_⟩
  · show (x.1 - γ x.2.2.1, x.2) ∈ τ.M ↔ _
    rw [hM]
    exact and_congr_left' sub_eq_zero
  · have hx' : x.1 - γ x.2.2.1 = 0 ∧ x.2 ∈ boxFamily I := by
      have h0 : (x.1 - γ x.2.2.1, x.2) ∈ τ.M := hx
      rwa [hM] at h0
    -- the vectors of the box are vertical, and there are no more
    have hle : LinearMap.ker (LinearMap.fst ℝ (Fin r → ℝ) (Fin 1 → ℝ)) ≤
        verticalSpace (τ.translateAlong γ hγ hb).M x := by
      intro v (hv : v.1 = 0)
      let c : ℝ → Ambient r 1 l := fun u => (x.1, x.2.1 + u • v.2, x.2.2.1)
      refine mem_tangentSpace_of_hasDerivAt (γ := c) ?_ (by simp [c, Total.toAmbient]) ?_
      · have h1 : HasDerivAt c ((0 : Fin r → ℝ), v.2, (0 : Fin (l + 1) → ℝ)) 0 := by
          refine (hasDerivAt_const _ _).prodMk (HasDerivAt.prodMk ?_ (hasDerivAt_const _ _))
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.2).const_add x.2.1
        simpa [hv] using h1
      · have hcont : ∀ i : Fin 1, Continuous fun u : ℝ => x.2.1 i + u * v.2 i := fun i => by
          fun_prop
        have hopen : ∀ᶠ u in nhds (0 : ℝ), ∀ i : Fin 1, (I i).a 0 x.2.2 < x.2.1 i + u * v.2 i ∧
            x.2.1 i + u * v.2 i < (I i).b (Fin.last (K i)) x.2.2 :=
          Filter.eventually_all.2 fun i => by
            refine (hcont i).continuousAt.eventually (isOpen_Ioo.mem_nhds ?_)
            show _ < x.2.1 i + 0 * v.2 i ∧ _
            simpa using hx'.2 i
        filter_upwards [hopen] with u hu
        refine ⟨(x.1, x.2.1 + u • v.2, x.2.2), ?_, rfl⟩
        show (x.1 - γ x.2.2.1, x.2.1 + u • v.2, x.2.2) ∈ τ.M
        rw [hM]
        exact ⟨hx'.1, fun i => by simpa using hu i⟩
    have hfin : Module.finrank ℝ
        (LinearMap.ker (LinearMap.fst ℝ (Fin r → ℝ) (Fin 1 → ℝ))) = 1 := by
      rw [LinearMap.ker_fst, LinearMap.finrank_range_of_inj LinearMap.inr_injective,
        Module.finrank_fin_fun]
    rw [← Submodule.eq_of_le_of_finrank_eq hle
      (hfin.trans ((τ.translateAlong γ hγ hb).finrank_verticalSpace hx).symm)]
    rfl

/-- **A moving point.**  A smooth bounded path of points off the slots of a multiplied bordism is a
smoothing of the end of the half-interval along the constant family at its frame. -/
theorem isSmoothing_pointPath (γ : (Fin (l + 1) → ℝ) → Fin r → ℝ) (hγ : ContDiff ℝ ∞ γ)
    (hb : ∃ C, ∀ s : ExtSimplex l, ‖γ s.1‖ ≤ C)
    (hfree : ∀ (s : Fin (l + 1) → ℝ) q, extendZero r (γ s) (bodySlot 0 q) = 0) :
    pointDatum.IsSmoothing (ContinuousMap.const _ onlyFrame) (pointPath γ) := by
  refine ⟨fun j => ?_, ?_⟩
  · obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    have hD : ∀ p : ExtSimplex l × PointVector,
        p ∈ pointDatum.smoothingDomain (ContinuousMap.const _ onlyFrame) 0 ↔ p.2 = 0 := fun p =>
      linkVectors_pointShape _ p.2
    have hc : Continuous fun p : ExtSimplex l × PointVector =>
        ((extendZero r (γ p.1.1), 0) : PointVector) :=
      (continuous_pi fun i => by
        by_cases hi : i < r
        · simp only [extendZero, dif_pos hi]
          exact (continuous_apply _).comp
            (hγ.continuous.comp (continuous_subtype_val.comp continuous_fst))
        · simp only [extendZero, dif_neg hi]
          exact continuous_const).prodMk continuous_const
    refine ⟨fun p => (extendZero r (γ p.1.1), 0), ?_, hc.continuousOn, fun p hp q hq h =>
      Prod.ext (congrArg Prod.fst h :) (((hD p).1 hp).trans ((hD q).1 hq).symm),
      fun p _ q => ⟨hfree _ q, rfl⟩, fun s₀ => ⟨Set.univ, isOpen_univ, trivial, 0, r,
        fun s _ => γ s.1, ⟨fun _ _ => contDiff_const, fun m => ?_⟩, fun p hp _ => ⟨0, 0, ?_, ?_⟩⟩⟩
    · ext w
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨w.1, (hD _).2 h1, Prod.ext rfl h2.symm⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(hD p).1 hp, rfl⟩
    · rcases m with _ | m
      · refine ((continuousMultilinearCurryFin0 ℝ (Fin 0 → ℝ)
          (Fin r → ℝ)).symm.continuous.comp (hγ.continuous.comp
            (continuous_subtype_val.comp continuous_fst))).continuousOn.congr fun p _ => ?_
        exact congrFun iteratedFDeriv_zero_eq_comp p.2
      · refine (continuousOn_const (c := 0)).congr fun p _ => ?_
        beta_reduce
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
        rfl
    · rw [(hD p).1 hp, extendZero_of_fin_zero]
      rfl
    · exact Prod.ext rfl (funext fun i => by simp [extendZero])
  · refine (StructuredShape.isTuple_zero_iff _ _ _ _).2 ?_
    let I := StructuredSingularityDatum.linkIntervalsOver 1 0 l
    obtain ⟨τ, hI, hM, hV⟩ := exists_moved_box γ hγ hb I
    let e : ∀ x : τ.M, verticalSpace τ.M x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) := fun x =>
      { toFun := fun v => WithLp.toLp 2 v.1.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun w => ⟨(0, WithLp.ofLp w), (hV x.1 x.2 _).2 rfl⟩
        left_inv := fun v => Subtype.ext (Prod.ext ((hV x.1 x.2 _).1 v.2).symm rfl)
        right_inv := fun _ => rfl }
    let σ : StrSimplex (EuclideanSpace ℝ (Fin 1)) (Trivial PUnit (EuclideanSpace ℝ (Fin 1))) r 1 1
        (fun d => (morphismIndex 1 0 d).len) l :=
      StrSimplex.ofContinuous τ (fun _ => PUnit.unit) continuous_const e
        ((Bundle.Trivial.isInducing_toProd PUnit _).continuous_iff.2
          (continuous_const.prodMk ((PiLp.continuous_toLp 2 _).comp
            (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))))
    have h : IsBundleStratum (j := 0) 0 I fun _ : Fin 1 => σ.graphInf :=
      (isBundleStratum_zero_iff (j := 0) _ _).2 ⟨⟨r, fun _ => ⟨σ, hI, rfl⟩⟩,
        Subsingleton.pairwise⟩
    have he : σ.graphInf =
        pointDatum.smoothedCylinder (ContinuousMap.const _ onlyFrame) (pointPath γ) 0 := by
      ext z
      constructor
      · rintro ⟨q, rfl⟩
        have hq : q.1.1 ∈ {x : Total r 1 l | x.1 = γ x.2.2.1 ∧ x.2 ∈ boxFamily I} := hM ▸ q.2.1
        have hv : q.1.2.1 = 0 := (hV _ q.2.1 _).1 q.2.2
        refine ⟨hq.2, fun d hd => absurd hd (Nat.not_lt_zero _), 0, ⟨rfl, ?_⟩,
          q.1.2.2 0, 0, funext fun d => by simp [linkDirection, Fin.fin_one_eq_zero d],
          rfl, ?_⟩
        · exact Prod.ext (congrArg (extendZero r) hq.1)
            (funext fun i => by simp [hv, extendZero])
        · exact congrArg (fun u => (⟨PUnit.unit, WithLp.toLp 2 u⟩ : (pointShape.bundle 0).Total))
            (funext fun d => congrArg q.1.2.2 (Fin.fin_one_eq_zero d))
      · rintro ⟨h2, -, e₁, ⟨-, h1⟩, b, v, hv, -, h4⟩
        have hx : ((γ z.1.1.2.2.1, z.1.1.2) : Total r 1 l) ∈ τ.M := hM ▸ ⟨rfl, h2⟩
        refine ⟨⟨(((γ z.1.1.2.2.1, z.1.1.2) : Total r 1 l), ((0 : Fin r → ℝ), z.1.2.2)), hx,
          (hV _ hx _).2 rfl⟩, Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) ?_⟩
        · exact (congrArg Prod.fst h1 :).symm
        · exact (funext fun i => by simp [extendZero]).trans (congrArg Prod.snd h1 :).symm
        · refine Eq.trans ?_ h4.symm
          exact congrArg (fun u => (⟨PUnit.unit, WithLp.toLp 2 u⟩ : (pointShape.bundle 0).Total))
            (funext fun d => by
              show z.1.2.2 d = b
              rw [hv]
              simp [linkDirection, Fin.fin_one_eq_zero d])
    exact he ▸ h

/-- Over a vertex every smoothing of the end of the half-interval is one point off the slots. -/
theorem exists_eq_pointPath (p : pointDatum.smoothFrames _⦋0⦌) :
    ∃ (r : ℕ) (a : Fin r → ℝ), (∀ q, extendZero r a (bodySlot 0 q) = 0) ∧
      p.1 = (ContinuousMap.const _ onlyFrame, pointPath fun _ => a) := by
  have hp : p.1.1 = ContinuousMap.const _ onlyFrame := ContinuousMap.ext fun s => by
    show p.1.1 s = onlyFrame
    generalize p.1.1 s = α
    obtain ⟨x, b⟩ := α
    cases x
    exact congrArg (TotalSpace.mk PUnit.unit)
      (DFunLike.ext b _ fun i => absurd i.isLt (by omega))
  have hD : ∀ w : ExtSimplex 0 × PointVector,
      w ∈ pointDatum.smoothingDomain p.1.1 0 ↔ w.2 = 0 := fun w => linkVectors_pointShape _ w.2
  obtain ⟨σ, hS, -, -, hfree, hsm⟩ := p.2.1 0
  obtain ⟨U, -, hU, r₀, r', Ψ, -, hr⟩ := hsm (ExtSimplex.vertex 0)
  obtain ⟨e, u, he, hσ⟩ := hr (ExtSimplex.vertex 0, 0) ((hD _).2 rfl) hU
  have hu : u = 0 := funext fun i => by
    have h := congrFun (congrArg Prod.snd he :) i.val
    simpa [extendZero] using h.symm
  have hσ' : σ (ExtSimplex.vertex 0, 0) = (extendZero r' (Ψ (ExtSimplex.vertex 0) e), 0) := by
    rw [hσ, hu, map_zero]
    exact Prod.ext rfl (funext fun i => by simp [extendZero])
  refine ⟨r', Ψ (ExtSimplex.vertex 0) e, fun q => ?_, Prod.ext hp (funext fun j => ?_)⟩
  · have h := (hfree (ExtSimplex.vertex 0, 0) ((hD _).2 rfl) q).1
    rwa [hσ'] at h
  · obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    have hv : ∀ w : ExtSimplex 0 × PointVector, w.2 = 0 → w = (ExtSimplex.vertex 0, 0) :=
      fun w hw => Prod.ext (Subsingleton.elim (α := ExtSimplex 0) _ _) hw
    rw [hS]
    ext w
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain rfl := hv q ((hD q).1 hq)
      exact ⟨rfl, hσ'⟩
    · rintro ⟨h1, h2⟩
      exact ⟨w.1, (hD _).2 h1, Prod.ext rfl ((congrArg σ (hv _ h1)).trans (hσ'.trans h2.symm))⟩

/-- A point given in `ℝ^r` is the same point in a larger space of coordinates. -/
theorem extendZero_extend {r' : ℕ} (h : r ≤ r') (a : Fin r → ℝ) :
    extendZero r' (fun i : Fin r' => extendZero r a i) = extendZero r a := by
  funext i
  by_cases hi : i < r'
  · simp [extendZero, hi]
  · have : ¬ i < r := fun h' => hi (h'.trans_le h)
    simp [extendZero, hi, this]

/-- **The choice of a smoothing is immaterial.**  Any two smoothed frames of the end of the
half-interval over a vertex are the two ends of an edge of smoothed frames. -/
theorem exists_edge_smoothFrames (p q : pointDatum.smoothFrames _⦋0⦌) :
    ∃ e : pointDatum.smoothFrames _⦋1⦌,
      SimplicialObject.δ pointDatum.smoothFrames 1 e = p ∧
        SimplicialObject.δ pointDatum.smoothFrames 0 e = q := by
  obtain ⟨r₁, a₁, h₁, hp⟩ := exists_eq_pointPath p
  obtain ⟨r₂, a₂, h₂, hq⟩ := exists_eq_pointPath q
  let r := max r₁ r₂
  let A : Fin r → ℝ := fun i => extendZero r₁ a₁ i
  let B : Fin r → ℝ := fun i => extendZero r₂ a₂ i
  let γ : (Fin (1 + 1) → ℝ) → Fin r → ℝ := fun s =>
    A + Real.smoothTransition (s 1) • (B - A)
  have hγ : ContDiff ℝ ∞ γ := contDiff_const.add
    ((Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ 1)).smul contDiff_const)
  have hb : ∃ C, ∀ s : ExtSimplex 1, ‖γ s.1‖ ≤ C := ⟨‖A‖ + ‖B - A‖, fun s =>
    (norm_add_le _ _).trans (add_le_add le_rfl (by
      rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)))⟩
  have hA : extendZero r A = extendZero r₁ a₁ := extendZero_extend (le_max_left r₁ r₂) a₁
  have hB : extendZero r B = extendZero r₂ a₂ := extendZero_extend (le_max_right r₁ r₂) a₂
  have hfree : ∀ (s : Fin (1 + 1) → ℝ) q, extendZero r (γ s) (bodySlot 0 q) = 0 := fun s q => by
    by_cases hi : bodySlot 0 q < r
    · have e1 : A ⟨_, hi⟩ = 0 := h₁ q
      have e2 : B ⟨_, hi⟩ = 0 := h₂ q
      simp [γ, extendZero, hi, e1, e2]
    · simp [extendZero, hi]
  refine ⟨⟨(ContinuousMap.const _ onlyFrame, pointPath γ), isSmoothing_pointPath γ hγ hb hfree⟩,
    ?_, ?_⟩
  all_goals refine Subtype.ext ?_
  · rw [hp]
    refine Prod.ext rfl (funext fun _ => Set.ext fun w => and_congr_right fun _ => ?_)
    show w.2 = (extendZero r (γ (ExtSimplex.pushforward (Fin.succAbove (1 : Fin 2)) w.1.1.1)), 0)
        ↔ _
    have h0 : ExtSimplex.pushforward (Fin.succAbove (1 : Fin 2)) w.1.1.1 1 = 0 := by
      simp [ExtSimplex.pushforward, Fin.succAbove, Finset.filter_singleton]
    simp [γ, h0, hA]
  · rw [hq]
    refine Prod.ext rfl (funext fun _ => Set.ext fun w => and_congr_right fun _ => ?_)
    show w.2 = (extendZero r (γ (ExtSimplex.pushforward (Fin.succAbove (0 : Fin 2)) w.1.1.1)), 0)
        ↔ _
    have h1 : ExtSimplex.pushforward (Fin.succAbove (0 : Fin 2)) w.1.1.1 1 = 1 := by
      have h : w.1.1.1 0 = 1 := by
        have := w.1.1.2
        simpa using this
      simp [ExtSimplex.pushforward, Fin.succAbove, Finset.filter_singleton, h]
    show w.2 = (extendZero r
      (A + Real.smoothTransition (ExtSimplex.pushforward (Fin.succAbove (0 : Fin 2)) w.1.1.1 1) •
        (B - A)), 0) ↔ _
    rw [h1, Real.smoothTransition.one, one_smul, add_sub_cancel, hB]

end CobordismSingularities.SimpleData
