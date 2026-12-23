/-
Tests for the simplicial spaces of non-compact embedded bordisms.
-/
import Canon.Bordism.PreCob
import Canon.Bordism.Higher.SubmanifoldSpace.Sanity
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Tests for non-compact embedded bordisms

In the plane `ℝ × ℝ` a point gives a simplex of dimension zero at the levels that differ from its
height, a vertical line gives one of dimension one at all levels, and a horizontal line gives
none, since the height is not proper on it. A point may be pushed off to infinity and tends to
the empty manifold along the line, while a point that stays inside does not, and neither does
a point that moves off to infinity in the direction of `V` at a fixed height; moving the point
moves the simplex continuously. The slab topology is finer than that of the space of closed
submanifolds, missing a slab is an open condition, the spaces are `T1`, and the simplices with
distinct levels form open subspaces.
-/

noncomputable section

namespace HigherBord

namespace PreCobSanity

open Set Filter Function CategoryTheory Opposite
open scoped ContDiff Topology Simplicial

universe u

section General

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {n k : ℕ}

/-- A simplicial operator composes the levels and keeps the submanifold. -/
theorem preCob_map_apply {a b : SimplexCategoryᵒᵖ} (θ : a ⟶ b)
    (x : PreCobPoint V n a.unop.len) :
    (((preCob V n).map θ).hom x : PreCobPoint V n b.unop.len).1 =
      (x.1.1 ∘ θ.unop.toOrderHom, x.1.2) :=
  rfl

/-- The slab topology is finer than the topology in which only compact parts are controlled. -/
theorem continuous_toSubmanifoldSpace :
    Continuous (X := slabSubmanifoldSpace V n) (Y := SubmanifoldSpace (univ : Set (V × ℝ)) n)
      id := by
  refine continuous_def.2 fun s hs M hM => ?_
  obtain ⟨K, i, ε, hK, -, hεc, hε, hsub⟩ := SubmanifoldSpaceSanity.isOpen_iff.1 hs M hM
  obtain ⟨R, hR⟩ := (hK.image continuous_snd).isBounded.subset_closedBall 0
  refine ⟨R, i, ε, hεc, hε, (ClosedSubmanifold.basicNhd_mono ?_ le_rfl fun _ => le_rfl).trans hsub⟩
  intro q hq
  have h := mem_closedBall_zero_iff.1 (hR ⟨q, hq, rfl⟩)
  exact abs_le.1 (by rwa [← Real.norm_eq_abs])

/-- Missing a slab `V × [-R, R]` is an open condition. -/
theorem isOpen_setOf_misses_slab (R : ℝ) :
    IsOpen {N : slabSubmanifoldSpace V n | Subtype.val N ∩ Prod.snd ⁻¹' Icc (-R) R = ∅} := by
  intro M hM
  have hout : ∀ x : M.1, 0 < |(x : V × ℝ).2| - R := fun x =>
    sub_pos.2 <| lt_of_not_ge fun h =>
      Set.eq_empty_iff_forall_notMem.1 hM x.1 ⟨x.2, abs_le.1 h⟩
  refine ⟨R, 0, fun x => |(x : V × ℝ).2| - R, ((continuous_abs.comp continuous_snd).comp
    continuous_subtype_val).sub continuous_const, hout, ?_⟩
  rintro N ⟨j, -, hnear, hN⟩
  refine Set.eq_empty_iff_forall_notMem.2 fun q hq => ?_
  rw [hN] at hq
  obtain ⟨⟨x, rfl⟩, hxR⟩ := hq
  obtain ⟨g, -, hgj, hb⟩ := hnear x
  have h := hb 0 le_rfl
  rw [norm_iteratedFDeriv_zero, hgj.self_of_nhds] at h
  have h2 : |(j x).2 - (x : V × ℝ).2| < |(x : V × ℝ).2| - R := by
    rw [← Real.norm_eq_abs]
    exact (norm_snd_le (j x - (x : V × ℝ))).trans_lt h
  have h3 : |(j x).2| ≤ R := abs_le.2 hxR
  linarith [abs_sub_abs_le_abs_sub (x : V × ℝ).2 (j x).2, abs_sub_comm (x : V × ℝ).2 (j x).2]

/-- The spaces of simplices are `T1`. -/
theorem t1Space [FiniteDimensional ℝ V] (k : SimplexCategoryᵒᵖ) :
    T1Space ((preCob V n).obj k) := by
  have : ProperSpace (V × ℝ) := FiniteDimensional.proper ℝ (V × ℝ)
  have := SubmanifoldSpaceSanity.t1Space (E := V × ℝ) (d := n) isOpen_univ
  have : T1Space (slabSubmanifoldSpace V n) :=
    t1Space_of_injective_of_continuous (Y := SubmanifoldSpace (univ : Set (V × ℝ)) n)
      (f := fun M => M) (fun _ _ h => h) continuous_toSubmanifoldSpace
  exact Topology.IsEmbedding.subtypeVal.t1Space (X := PreCobPoint V n k.unop.len)

/-- Weakly increasing lists are strictly increasing on an open set. -/
theorem isOpen_setOf_strict : IsOpen {x : PreCobPoint V n k | StrictMono x.1.1} := by
  have h : {x : PreCobPoint V n k | StrictMono x.1.1} =
      ⋂ i : Fin k, {x | x.1.1 i.castSucc < x.1.1 i.succ} := by
    ext x
    simp [Fin.strictMono_iff_lt_succ]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_lt
    ((continuous_apply _).comp (continuous_fst.comp continuous_subtype_val))
    ((continuous_apply _).comp (continuous_fst.comp continuous_subtype_val))

/-- The inclusion of the simplices with distinct levels is an open embedding in each degree,
onto those simplices. -/
theorem range_strictInclusion (k : SemiSimplexCategoryᵒᵖ) :
    range (fun x => ((preCobStrictInclusion V n).app k).hom x) =
      {x : PreCobPoint V n k.unop.len | StrictMono x.1.1} :=
  Subtype.range_val

theorem isOpenEmbedding_strictInclusion (k : SemiSimplexCategoryᵒᵖ) :
    Topology.IsOpenEmbedding (fun x => ((preCobStrictInclusion V n).app k).hom x) :=
  IsOpen.isOpenEmbedding_subtypeVal
    (isOpen_setOf_strict (V := V) (n := n) (k := k.unop.len))

end General

/-! ### Points and lines in the plane -/

/-- A point of the plane, as a closed submanifold of dimension zero. -/
def point (a : ℝ × ℝ) : ClosedSubmanifold (univ : Set (ℝ × ℝ)) 0 :=
  ⟨{a}, subset_univ _, by simp, by
    rintro x rfl
    refine ⟨2, fun y => ![y.1 - x.1, y.2 - x.2], by simp, ?_, fun z => ⟨(z 0, z 1), ?_⟩,
      univ, isOpen_univ, trivial, ?_⟩
    · exact contDiff_pi.2 (Fin.forall_fin_two.2 ⟨contDiff_fst.sub contDiff_const,
        contDiff_snd.sub contDiff_const⟩)
    · have h : HasFDerivAt (fun y : ℝ × ℝ => ![y.1 - x.1, y.2 - x.2])
          (ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ ℝ,
            ContinuousLinearMap.snd ℝ ℝ ℝ]) x :=
        hasFDerivAt_pi'' (Fin.forall_fin_two.2 ⟨hasFDerivAt_fst.sub_const _,
          hasFDerivAt_snd.sub_const _⟩)
      rw [h.fderiv]
      funext i
      fin_cases i <;> rfl
    · ext y
      simp [funext_iff, Fin.forall_fin_two, sub_eq_zero, Prod.ext_iff]⟩

theorem tangentSpace_point (a : ℝ × ℝ) : tangentSpace ({a} : Set (ℝ × ℝ)) a = ⊥ := by
  obtain ⟨c, F, hc, hF⟩ : ∃ (c : ℕ) (F : ℝ × ℝ → Fin c → ℝ),
      c + 0 = Module.finrank ℝ (ℝ × ℝ) ∧ IsLocalEquation {a} a F := (point a).2.2.2 a rfl
  rw [tangentSpace_eq_ker hF rfl, LinearMap.ker_eq_bot]
  have hdim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ (Fin c → ℝ) := by
    rw [Module.finrank_fin_fun]
    omega
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hF.2.1

/-- A point of the plane with the levels `t` is a simplex exactly when the levels increase weakly
and avoid its height: for manifolds of dimension zero every point is critical. -/
theorem isPreCobPair_point {k : ℕ} (t : Fin (k + 1) → ℝ) (a : ℝ × ℝ) :
    IsPreCobPair ℝ 0 ((t, point a) : PreCobPair ℝ 0 k) ↔ Monotone t ∧ ∀ i, t i ≠ a.2 := by
  constructor
  · rintro ⟨hm, -, hreg⟩
    refine ⟨hm, fun i hi => ?_⟩
    obtain ⟨v, hv, hv2⟩ := hreg i a rfl hi.symm
    rw [show PreCobPair.manifold ((t, point a) : PreCobPair ℝ 0 k) = {a} from rfl,
      tangentSpace_point, Submodule.mem_bot] at hv
    exact hv2 (by simp [hv])
  · rintro ⟨hm, hne⟩
    refine ⟨hm, ?_, fun i x hx hi => ?_⟩
    · have : CompactSpace (PreCobPair.manifold ((t, point a) : PreCobPair ℝ 0 k)) :=
        isCompact_iff_compactSpace.1 isCompact_singleton
      exact (continuous_snd.comp continuous_subtype_val).isProperMap
    · exact absurd (hi.symm.trans (congrArg Prod.snd (show x = a from hx))) (hne i)

/-- The level `0`, the only one of a simplex of degree zero. -/
def zeroLevel : Fin 1 → ℝ := fun _ => 0

/-- The point `(c, s)` of the plane with the level `0`, for `s ≠ 0`. -/
def pointSimplex (c s : ℝ) (hs : s ≠ 0) : PreCobPoint ℝ 0 0 :=
  ⟨(zeroLevel, point (c, s)), (isPreCobPair_point _ _).2 ⟨monotone_const, fun _ => hs.symm⟩⟩

/-- The empty manifold with the level `0`. -/
def emptySimplex : PreCobPoint ℝ 0 0 :=
  ⟨(zeroLevel, SubmanifoldSpaceSanity.emptySub univ 0), monotone_const, by
    have : CompactSpace (PreCobPair.manifold
        ((zeroLevel, SubmanifoldSpaceSanity.emptySub univ 0) : PreCobPair ℝ 0 0)) :=
      isCompact_iff_compactSpace.1 isCompact_empty
    exact (continuous_snd.comp continuous_subtype_val).isProperMap,
    fun _ _ hx => hx.elim⟩

/-- Points pushed to infinity tend to the empty manifold. -/
theorem tendsto_push_off : Tendsto (fun m : ℕ => pointSimplex 0 (m + 1) m.cast_add_one_ne_zero)
    atTop (𝓝 emptySimplex) := by
  refine tendsto_subtype_rng.2 (Tendsto.prodMk_nhds tendsto_const_nhds ?_)
  refine tendsto_nhds.2 fun s hs hmem => ?_
  obtain ⟨R, k, ε, -, -, hsub⟩ := hs _ hmem
  filter_upwards [eventually_gt_atTop ⌈R⌉₊] with m hm
  refine hsub ⟨fun x => x.1, ?_, fun x => x.2.elim, ?_⟩
  · have : IsEmpty ((SubmanifoldSpaceSanity.emptySub (univ : Set (ℝ × ℝ)) 0).1 : Set (ℝ × ℝ)) :=
      ⟨fun x => x.2.elim⟩
    exact ⟨Topology.IsEmbedding.subtypeVal, fun _ ⟨x, _⟩ => isEmptyElim x, isEmptyElim⟩
  · have hout : ((0 : ℝ), (m : ℝ) + 1) ∉ Prod.snd ⁻¹' Icc (-R) R := fun h => by
      have h1 : (m : ℝ) + 1 ≤ R := h.2
      have : (R : ℝ) ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
      have : ((⌈R⌉₊ : ℝ)) < m := by exact_mod_cast hm
      linarith
    simp [point, SubmanifoldSpaceSanity.emptySub, hout]

/-- A point that stays does not tend to the empty manifold. -/
theorem not_tendsto_stay : ¬ Tendsto (fun _ : ℕ => pointSimplex 0 1 one_ne_zero) atTop
    (𝓝 emptySimplex) := by
  intro h
  have hopen : IsOpen {x : PreCobPoint ℝ 0 0 | PreCobPair.manifold x.1 ∩ {((0 : ℝ), (1 : ℝ))} = ∅} :=
    (SubmanifoldSpaceSanity.isOpen_setOf_misses (d := 0) isCompact_singleton
      (subset_univ _)).preimage
        (continuous_toSubmanifoldSpace.comp (continuous_snd.comp continuous_subtype_val))
  obtain ⟨m, hm⟩ := (h.eventually_mem (hopen.mem_nhds (Set.empty_inter _))).exists
  exact Set.eq_empty_iff_forall_notMem.1 hm _ ⟨rfl, rfl⟩

/-- Points that run off to infinity in the direction of `V` at a height inside a slab do not tend
to the empty manifold. -/
theorem not_tendsto_escape (x : ℕ → (preCob ℝ 0).obj (op ⦋0⦌)) (e : (preCob ℝ 0).obj (op ⦋0⦌))
    (hx : ∀ m : ℕ, PreCobPair.manifold (Subtype.val (x m)) = {((m : ℝ), (1 : ℝ))})
    (he : PreCobPair.manifold (Subtype.val e) = ∅) : ¬ Tendsto x atTop (𝓝 e) := by
  intro h
  have hopen : IsOpen {y : PreCobPoint ℝ 0 0 |
      PreCobPair.manifold y.1 ∩ Prod.snd ⁻¹' Icc (-2 : ℝ) 2 = ∅} :=
    (isOpen_setOf_misses_slab 2).preimage (continuous_snd.comp continuous_subtype_val)
  have hmem : e ∈ {y : PreCobPoint ℝ 0 0 |
      PreCobPair.manifold y.1 ∩ Prod.snd ⁻¹' Icc (-2 : ℝ) 2 = ∅} := by
    show PreCobPair.manifold (Subtype.val e) ∩ _ = ∅
    rw [he, Set.empty_inter]
  obtain ⟨m, hm⟩ := (h.eventually_mem (hopen.mem_nhds hmem)).exists
  have hmm : ((m : ℝ), (1 : ℝ)) ∈ PreCobPair.manifold (Subtype.val (x m)) := by
    rw [hx]; rfl
  exact Set.eq_empty_iff_forall_notMem.1 hm _
    ⟨hmm, show (1 : ℝ) ∈ Icc (-2 : ℝ) 2 by norm_num⟩

/-- The points of `not_tendsto_escape` are simplices. -/
theorem exists_escape : ∃ (x : ℕ → (preCob ℝ 0).obj (op ⦋0⦌)) (e : (preCob ℝ 0).obj (op ⦋0⦌)),
    (∀ m : ℕ, PreCobPair.manifold (Subtype.val (x m)) = {((m : ℝ), (1 : ℝ))}) ∧
      PreCobPair.manifold (Subtype.val e) = ∅ :=
  ⟨fun m => pointSimplex m 1 one_ne_zero, emptySimplex, fun _ => rfl, rfl⟩

/-- A simplex follows its submanifold continuously. -/
theorem tendsto_movingPoint : Tendsto (fun c : ℝ => pointSimplex c 1 one_ne_zero) (𝓝 0)
    (𝓝 (pointSimplex 0 1 one_ne_zero)) := by
  refine tendsto_subtype_rng.2 (Tendsto.prodMk_nhds tendsto_const_nhds ?_)
  refine tendsto_nhds.2 fun s hs hmem => ?_
  obtain ⟨R, k, ε, -, hε, hsub⟩ := hs _ hmem
  let p : (point (0, 1)).1 := ⟨(0, 1), rfl⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (hε p)] with c hc
  refine hsub ⟨fun x => x.1 + (c, 0), ⟨?_, subset_univ _, fun x => ?_⟩, fun x => ?_, ?_⟩
  · exact (Homeomorph.addRight ((c, 0) : ℝ × ℝ)).isEmbedding.comp
      Topology.IsEmbedding.subtypeVal
  · refine ⟨fun z => z + (c, 0), contDiff_id.add contDiff_const,
      Eventually.of_forall fun _ => rfl, fun v _ hv => ?_⟩
    rw [fderiv_add_const, fderiv_fun_id] at hv
    simpa using hv
  · refine ⟨fun _ => (c, 0), contDiff_const, Eventually.of_forall fun y => by simp,
      fun i _ => ?_⟩
    have hx : x = p := Subtype.ext x.2
    rcases i.eq_zero_or_pos with rfl | hi
    · rw [norm_iteratedFDeriv_zero, hx]
      simpa [Prod.norm_def] using hc
    · rw [iteratedFDeriv_const_of_ne hi.ne']
      simpa using hε x
  · ext q
    simp only [mem_inter_iff]
    refine and_congr_left fun _ => ⟨fun hq => ⟨p, ?_⟩, ?_⟩
    · rw [show q = (c, 1) from hq]
      simp [p]
    · rintro ⟨⟨x, rfl⟩, rfl⟩
      show ((0 : ℝ), (1 : ℝ)) + (c, 0) = (c, 1)
      simp

/-- The level curve of a coordinate `f` of the plane. -/
def levelLine (f : ℝ × ℝ →L[ℝ] ℝ) (hf : Surjective f) : ClosedSubmanifold (univ : Set (ℝ × ℝ)) 1 :=
  ⟨f ⁻¹' {0}, subset_univ _, by
    rw [inter_univ]
    exact (isClosed_singleton.preimage f.continuous).closure_subset, fun x hx => by
    refine ⟨1, fun y _ => f y, by simp, contDiff_pi.2 fun _ => f.contDiff, fun z => ?_,
      univ, isOpen_univ, trivial, ?_⟩
    · obtain ⟨e, he⟩ := hf (z 0)
      refine ⟨e, ?_⟩
      rw [(hasFDerivAt_pi.2 fun (_ : Fin 1) => f.hasFDerivAt (x := x)).fderiv]
      funext i
      simp [he, Fin.fin_one_eq_zero i]
    · ext y
      simp [funext_iff]⟩

/-- The vertical line through the origin. -/
def verticalLine : ClosedSubmanifold (univ : Set (ℝ × ℝ)) 1 :=
  levelLine (ContinuousLinearMap.fst ℝ ℝ ℝ) Prod.fst_surjective

/-- The horizontal line through the origin. -/
def horizontalLine : ClosedSubmanifold (univ : Set (ℝ × ℝ)) 1 :=
  levelLine (ContinuousLinearMap.snd ℝ ℝ ℝ) Prod.snd_surjective

/-- The vertical line is a simplex at every weakly increasing list of levels. -/
theorem isPreCobPair_verticalLine {k : ℕ} {t : Fin (k + 1) → ℝ} (ht : Monotone t) :
    IsPreCobPair ℝ 1 ((t, verticalLine) : PreCobPair ℝ 1 k) := by
  refine ⟨ht, ?_, fun i x hx _ => ?_⟩
  · let h : verticalLine.1 ≃ₜ ℝ :=
      { toFun := fun y => y.1.2
        invFun := fun s => ⟨(0, s), rfl⟩
        left_inv := fun y => Subtype.ext (Prod.ext (show (0 : ℝ) = y.1.1 from y.2.symm) rfl)
        right_inv := fun _ => rfl
        continuous_toFun := continuous_snd.comp continuous_subtype_val
        continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _ }
    exact h.isProperMap
  · refine ⟨(0, 1), mem_tangentSpace_of_hasDerivAt (γ := fun s : ℝ => x + s • ((0 : ℝ), (1 : ℝ)))
      ?_ (by simp) (Eventually.of_forall fun s => ?_), by norm_num⟩
    · simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), (1 : ℝ))).const_add x
    · show (x + s • ((0 : ℝ), (1 : ℝ))).1 = 0
      have hx1 : x.1 = 0 := hx
      simp [hx1]

/-- The horizontal line is a simplex at no level: its height is not proper. -/
theorem not_isPreCobPair_horizontalLine {k : ℕ} (t : Fin (k + 1) → ℝ) :
    ¬ IsPreCobPair ℝ 1 ((t, horizontalLine) : PreCobPair ℝ 1 k) := by
  rintro ⟨-, hp, -⟩
  have hc := (hp.isCompact_preimage (isCompact_singleton (x := (0 : ℝ)))).image
    continuous_subtype_val
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall 0
  have hmem : ((|R| + 1, 0) : ℝ × ℝ) ∈ horizontalLine.1 := rfl
  have h := (norm_fst_le _).trans (mem_closedBall_zero_iff.1
    (hR ⟨⟨_, hmem⟩, rfl, rfl⟩))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
  linarith [le_abs_self R]

/-- In `preCob` the points pushed to infinity along the line converge to the empty manifold, so
the spaces of simplices are not discrete. -/
theorem exists_tendsto_push_off :
    ∃ (x : ℕ → (preCob ℝ 0).obj (op ⦋0⦌)) (e : (preCob ℝ 0).obj (op ⦋0⦌)),
      (∀ m : ℕ, PreCobPair.manifold (Subtype.val (x m)) = {((0 : ℝ), (m : ℝ) + 1)}) ∧
        PreCobPair.manifold (Subtype.val e) = ∅ ∧ Tendsto x atTop (𝓝 e) :=
  ⟨fun m => pointSimplex 0 (m + 1) m.cast_add_one_ne_zero, emptySimplex, fun _ => rfl, rfl,
    tendsto_push_off⟩

/-- In `preCob` a point of the plane moved sideways gives converging simplices. -/
theorem exists_tendsto_movingPoint :
    ∃ x : ℝ → (preCob ℝ 0).obj (op ⦋0⦌),
      (∀ c : ℝ, PreCobPair.manifold (Subtype.val (x c)) = {(c, (1 : ℝ))}) ∧
        Tendsto x (𝓝 0) (𝓝 (x 0)) :=
  ⟨fun c => pointSimplex c 1 one_ne_zero, fun _ => rfl, tendsto_movingPoint⟩

/-- For `n = 1` the vertical line with any weakly increasing levels is a simplex of `preCob`. -/
theorem exists_verticalLine_simplex {k : ℕ} {t : Fin (k + 1) → ℝ} (ht : Monotone t) :
    ∃ x : (preCob ℝ 1).obj (op ⦋k⦌), (Subtype.val x).1 = t ∧
      PreCobPair.manifold (Subtype.val x) = {q : ℝ × ℝ | q.1 = 0} :=
  ⟨(⟨(t, verticalLine), isPreCobPair_verticalLine ht⟩ : PreCobPoint ℝ 1 k), rfl, rfl⟩

/-- For `n = 1` the horizontal line is the manifold of no simplex of `preCob`. -/
theorem horizontalLine_not_simplex {k : ℕ} (x : (preCob ℝ 1).obj (op ⦋k⦌)) :
    PreCobPair.manifold (Subtype.val x) ≠ {q : ℝ × ℝ | q.2 = 0} := by
  intro h
  obtain ⟨⟨t, M⟩, hx⟩ := x
  have hM : M = horizontalLine := Subtype.ext h
  subst hM
  exact not_isPreCobPair_horizontalLine t hx

/-- For `n = 0` a point of the plane is a simplex of `preCob` exactly at the weakly increasing
levels that avoid its height. -/
theorem exists_point_simplex_iff {k : ℕ} (t : Fin (k + 1) → ℝ) (a : ℝ × ℝ) :
    (∃ x : (preCob ℝ 0).obj (op ⦋k⦌), (Subtype.val x).1 = t ∧
      PreCobPair.manifold (Subtype.val x) = {a}) ↔ Monotone t ∧ ∀ i, t i ≠ a.2 := by
  refine ⟨fun ⟨x, ht, hm⟩ => ?_, fun h => ⟨(⟨(t, point a), (isPreCobPair_point t a).2 h⟩ :
    PreCobPoint ℝ 0 k), rfl, rfl⟩⟩
  obtain ⟨⟨s, M⟩, hx⟩ := x
  have hM : M = point a := Subtype.ext hm
  have hs : s = t := ht
  subst hM hs
  exact (isPreCobPair_point s a).1 hx

end PreCobSanity

end HigherBord

end
