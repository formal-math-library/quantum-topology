/-
Vector fields that point into a manifold with boundary on a hyperplane.
-/
import Canon.Lemmas.Bordism.Higher.ColouredBoundary.CutDomain
import Canon.Lemmas.Bordism.Higher.TangentField
import Canon.Lemmas.CobordismProgram.LongManifold.Projection
import Canon.Lemmas.CobordismProgram.StructuredFamily
import Canon.Lemmas.Manifold.SupportedSeries

/-!
# Fields that point into a manifold with boundary on a hyperplane

A family of manifolds with boundary in a half-space, with the boundary on the bounding hyperplane,
has a smooth tangent field that points into it along the boundary.

## Main definitions and result

* `HigherBord.IsHalfFamily`: the families of manifolds with boundary.
* `HigherBord.IsInwardField`: the fields.
* `HigherBord.exists_isInwardField`: they exist.
-/

open Set Filter Topology
open CobordismProgram.LongManifold (IsSubmersed)
open scoped ContDiff NNReal

noncomputable section

namespace HigherBord

variable {r n d l m : ℕ}

/-- Near its point `x` the set `S` is the part in the half-space of the family of manifolds `N`,
which crosses the hyperplane transversally, also inside the cuts. -/
structure IsHalfAt (n : ℕ) (D : CutDomain d l) (S N : Set (Total (r + 1) d l))
    (x : Total (r + 1) d l) : Prop where
  mem : x ∈ N
  isSubmersed : IsSubmersed n N
  hasEquationAt : HasEquationAt n (D.dirs x.2) N x
  eventually_iff : ∀ᶠ y in 𝓝 x, 0 ≤ y.1 0 → (y ∈ S ↔ y ∈ N)
  transverse : x.1 0 = 0 → ∃ u ∈ verticalSpace N x, u.1 0 ≠ 0 ∧ ∀ j ∈ D.dirs x.2, u.2 j = 0

/-- A **family of manifolds with boundary** in a half-space, whose boundary is the part on the
hyperplane. -/
structure IsHalfFamily (n : ℕ) (D : CutDomain d l) (S : Set (Total (r + 1) d l)) : Prop where
  nonneg : ∀ x ∈ S, 0 ≤ x.1 0
  subset_base : ∀ x ∈ S, x.2 ∈ D.base
  isClosed : ∀ x ∈ closure S, x.2 ∈ D.base → x ∈ S
  exists_isHalfAt : ∀ x ∈ S, ∃ N, IsHalfAt n D S N x

variable {D : CutDomain d l} {S N : Set (Total (r + 1) d l)} {x : Total (r + 1) d l}

/-- Near a point of the boundary there is a smooth field that is tangent to the family of manifolds,
crosses the hyperplane and keeps the cut coordinates. -/
theorem IsHalfAt.exists_field (h : IsHalfAt n D S N x) (hx : x.1 0 = 0) :
    ∃ (X : Ambient (r + 1) d l → Ambient (r + 1) d l) (U : Set (Ambient (r + 1) d l)), IsOpen U ∧
      x.toAmbient ∈ U ∧ ContDiffOn ℝ ∞ X U ∧ (∀ e, (X e).2.2 = 0) ∧
      (∀ e, ∀ j ∈ D.dirs x.2, (X e).2.1 j = 0) ∧ (X x.toAmbient).1 0 = 1 ∧
      ∀ e ∈ U, e ∈ Total.toAmbient '' N → IsTangent (Total.toAmbient '' N) e (X e) := by
  classical
  obtain ⟨c, F, hc, hF, h1, h2⟩ := h.hasEquationAt
  obtain ⟨u, hu, hu0, huJ⟩ := h.transverse hx
  let J := D.dirs x.2
  let P : Ambient (r + 1) d l →L[ℝ] ℝ × (J → ℝ) × (Fin (l + 1) → ℝ) :=
    ((ContinuousLinearMap.proj 0).comp (.fst ℝ _ _)).prod
      (((ContinuousLinearMap.pi fun j : J => ContinuousLinearMap.proj j.1).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (.snd ℝ _ _))).prod
          ((ContinuousLinearMap.snd ℝ _ _).comp (.snd ℝ _ _)))
  have hP (e : Ambient (r + 1) d l) : P e = (e.1 0, (fun j => e.2.1 j.1), e.2.2) := rfl
  have hker : fderiv ℝ F x.toAmbient (u.1, u.2, 0) = 0 := tangentSpace_le_ker hF hu
  let T : Submodule ℝ (ℝ × (J → ℝ) × (Fin (l + 1) → ℝ)) :=
    Submodule.prod ⊤ (Submodule.prod ⊤ (simplexDirection l))
  have hsub : IsSubmersiveOnAt (n + l) (Total.toAmbient '' N)
      (P : Ambient (r + 1) d l →ₗ[ℝ] ℝ × (J → ℝ) × (Fin (l + 1) → ℝ)) T x.toAmbient := by
    refine ⟨⟨x, h.mem, rfl⟩, c, F, hc, hF, fun e he => ⟨trivial, trivial,
      (mem_simplexDirection _).2 (h1 e he)⟩, fun w hw => ?_⟩
    obtain ⟨e, he, hev, het⟩ := h2 (fun j => if hj : j ∈ J then w.2.1 ⟨j, hj⟩ else 0) w.2.2
      ((mem_simplexDirection _).1 hw.2.2)
    refine ⟨e + ((w.1 - e.1 0) / u.1 0) • (u.1, u.2, 0),
      by rw [map_add, map_smul, he, hker, smul_zero, add_zero], ?_⟩
    refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) ?_)
    · simp [hP, hu0]
    · simp [hP, huJ j.1 j.2, het j.1 j.2]
    · simp [hP, hev]
  have hT : ∀ e ∈ Total.toAmbient '' N, ∀ w, IsTangent (Total.toAmbient '' N) e w →
      P w ∈ T := by
    rintro _ ⟨y, hy, rfl⟩ w hw
    obtain ⟨-, c, F, -, hF, hle, -⟩ := h.isSubmersed y hy
    exact ⟨trivial, trivial, hle w (hw c F hF)⟩
  obtain ⟨L, U, hU, hxU, hL, hLt⟩ := hsub.exists_tangent_lift (P := P) hT
    (W := fun _ => ContinuousLinearMap.inl ℝ ℝ ((J → ℝ) × (Fin (l + 1) → ℝ)))
    (.of_forall fun _ => contDiffAt_const) fun _ v => ⟨trivial, trivial, Submodule.zero_mem _⟩
  let Q (e : Ambient (r + 1) d l) : Ambient (r + 1) d l :=
    (e.1, fun j => if j ∈ J then 0 else e.2.1 j, 0)
  have hQs : ContDiff ℝ ∞ Q := contDiff_fst.prodMk ((contDiff_pi.2 fun j => by
    split_ifs
    · exact contDiff_const
    · fun_prop).prodMk contDiff_const)
  have hQ {e : Ambient (r + 1) d l} (he : e ∈ U) (heM : e ∈ Total.toAmbient '' N) :
      Q (L e 1) = L e 1 ∧ (L e 1).1 0 = 1 := by
    have h3 := (hLt e he heM 1).2
    rw [hP] at h3
    refine ⟨Prod.ext rfl (Prod.ext (funext fun j => ?_) (congrArg (fun w => w.2.2) h3).symm),
      congrArg Prod.fst h3⟩
    by_cases hj : j ∈ J
    · simpa [Q, hj] using (congrFun (congrArg (fun w => w.2.1) h3) ⟨j, hj⟩).symm
    · simp [Q, hj]
  refine ⟨fun e => Q (L e 1), U, hU, hxU, hQs.comp_contDiffOn (hL.clm_apply contDiffOn_const),
    fun e => rfl, fun e j hj => if_pos hj, (hQ hxU ⟨x, h.mem, rfl⟩).2, fun e he heM => ?_⟩
  · change IsTangent _ e (Q (L e 1))
    rw [(hQ he heM).1]
    exact (hLt e he heM 1).1

/-- The field `v` is **tangent to the manifolds with boundary** `S β` and points towards the
half-space. It keeps the coordinates of the simplex and the cut coordinates, and vanishes outside
the base. -/
structure IsInwardField (D : CutDomain d l) (S : Fin m → Set (Total (r + 1) d l))
    (v : Ambient (r + 1) d l → Ambient (r + 1) d l) : Prop where
  simplex (e) : (v e).2.2 = 0
  nonneg (e) : 0 ≤ (v e).1 0
  eq_zero (x : Total (r + 1) d l) : x.2 ∉ D.base → v x.toAmbient = 0
  cut (x : Total (r + 1) d l) : ∀ j ∈ D.dirs x.2, (v x.toAmbient).2.1 j = 0
  tangent (β) : ∀ x ∈ S β, 0 < x.1 0 →
    v x.toAmbient ∈ tangentSpace (Total.toAmbient '' S β) x.toAmbient

/-- The tangent space of a set depends on the part near the point. -/
theorem tangentSpace_image_congr {M N : Set (Total r d l)} {x : Total r d l}
    (h : ∀ᶠ y in 𝓝 x, y ∈ M ↔ y ∈ N) :
    tangentSpace (Total.toAmbient '' M) x.toAmbient =
      tangentSpace (Total.toAmbient '' N) x.toAmbient := by
  rw [Total.isInducing_toAmbient.nhds_eq_comap, eventually_comap] at h
  obtain ⟨U, hUs, hU, hxU⟩ := _root_.eventually_nhds_iff.1 h
  rw [← tangentSpace_inter_of_isOpen hU hxU, ← tangentSpace_inter_of_isOpen (M := _ '' N) hU hxU]
  congr 1
  ext e
  refine and_congr_left fun he => ⟨?_, ?_⟩ <;> rintro ⟨y, hy, rfl⟩
  · exact ⟨y, (hUs _ he y rfl).1 hy, rfl⟩
  · exact ⟨y, (hUs _ he y rfl).2 hy, rfl⟩

variable {S : Fin m → Set (Total (r + 1) d l)}

/-- At a point of the hyperplane there is such a field with compact support that does not vanish. -/
theorem exists_isInwardField_at (hS : ∀ β, IsHalfFamily n D (S β))
    (hdisj : Pairwise (Function.onFun Disjoint S)) (hbase : x.2 ∈ D.base) (hx0 : x.1 0 = 0) :
    ∃ w, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ IsInwardField D S w ∧
      0 < (w x.toAmbient).1 0 := by
  have hoff (β) (hx : x ∉ S β) : ∀ᶠ y in 𝓝 x, y ∉ S β := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun hc =>
      hx ((hS β).isClosed x hc hbase)] with y hy hy'
    exact hy (subset_closure hy')
  have hamb {P : Total (r + 1) d l → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
      ∃ V, IsOpen V ∧ x.toAmbient ∈ V ∧ ∀ y : Total (r + 1) d l, y.toAmbient ∈ V → P y := by
    rw [Total.isInducing_toAmbient.nhds_eq_comap, eventually_comap] at h
    obtain ⟨V, hVs, hV, hxV⟩ := _root_.eventually_nhds_iff.1 h
    exact ⟨V, hV, hxV, fun y hy => hVs _ hy y rfl⟩
  -- near the point there is such a field `X`
  obtain ⟨X, U, hU, hxU, hX, hX2, hX0, hXU⟩ : ∃ (X : Ambient (r + 1) d l → Ambient (r + 1) d l)
      (U : Set (Ambient (r + 1) d l)), IsOpen U ∧ x.toAmbient ∈ U ∧ ContDiffOn ℝ ∞ X U ∧
      (∀ e, (X e).2.2 = 0) ∧ 0 < (X x.toAmbient).1 0 ∧ ∀ y : Total (r + 1) d l, y.toAmbient ∈ U →
        (∀ j ∈ D.dirs y.2, (X y.toAmbient).2.1 j = 0) ∧
        ∀ β, y ∈ S β → 0 < y.1 0 →
          X y.toAmbient ∈ tangentSpace (Total.toAmbient '' S β) y.toAmbient := by
    by_cases hx : ∃ β, x ∈ S β
    · obtain ⟨β, hx⟩ := hx
      obtain ⟨N, h⟩ := (hS β).exists_isHalfAt x hx
      obtain ⟨X, U, hU, hxU, hX, hX2, hXJ, hX0, hXt⟩ := h.exists_field hx0
      obtain ⟨V, hV, hxV, h1⟩ := hamb ((h.eventually_iff.and ((eventually_all.2 fun β' =>
        eventually_all.2 fun hβ => hoff β' fun hx' => Set.disjoint_left.1 (hdisj hβ) hx' hx).and
          (continuous_snd.continuousAt.eventually (D.eventually_dirs_subset x.2)))).eventually_nhds)
      refine ⟨X, U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, hX.mono inter_subset_left, hX2,
        one_pos.trans_eq hX0.symm, fun y hy => ⟨fun j hj =>
          hXJ _ j ((h1 y hy.2).self_of_nhds.2.2 hj), fun β' hyβ hy0 => ?_⟩⟩
      have h2 := h1 y hy.2
      obtain rfl : β' = β := by_contra fun hβ => h2.self_of_nhds.2.1 β' hβ hyβ
      rw [tangentSpace_image_congr (N := N)]
      · exact mem_tangentSpace_iff.2 (hXt _ hy.1 ⟨y, (h2.self_of_nhds.1 hy0.le).1 hyβ, rfl⟩)
      · have h4 : ∀ᶠ z in 𝓝 y, 0 < z.1 0 := (isOpen_lt continuous_const (by fun_prop)).mem_nhds hy0
        filter_upwards [h2, h4] with z hz hz0
        exact hz.1 hz0.le
    · obtain ⟨V, hV, hxV, h1⟩ := hamb (eventually_all.2 fun β => hoff β fun h => hx ⟨β, h⟩)
      exact ⟨fun _ => (Pi.single 0 1, 0, 0), V, hV, hxV, contDiffOn_const, fun _ => rfl, by simp,
        fun y hy => ⟨fun _ _ => rfl, fun β hyβ => (h1 y hy β hyβ).elim⟩⟩
  obtain ⟨W, hW, hWI⟩ := CobordismProgram.exists_isOpen_ambient_of_isOpen (r + 1) D.isOpen_base
  have h2 : ∀ᶠ e in 𝓝 x.toAmbient, 0 < (X e).1 0 := by
    have h3 : ContinuousAt (fun e => (X e).1 0) x.toAmbient :=
      (continuousAt_apply 0 _).comp (hX.continuousOn.continuousAt (hU.mem_nhds hxU)).fst
    exact h3.eventually (lt_mem_nhds hX0)
  obtain ⟨f, hfs, hfc, hf, hf01, hfx⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    ((hU.eventually_mem hxU).and (h2.and (hW.eventually_mem ((hWI x).2 hbase))))
  have hf0 (e) : 0 ≤ f e := (hf01 ⟨e, rfl⟩).1
  have hfz (e) (he : f e ≠ 0) := hfs (subset_tsupport f he)
  refine ⟨fun e => f e • X e, contDiff_iff_contDiffAt.2 fun e => ?_, hfc.smul_right,
    ⟨fun e => by simp [hX2], fun e => ?_, fun y hy => ?_, fun y j hj => ?_,
      fun β' y hy hy0 => ?_⟩, ?_⟩
  · by_cases he : e ∈ tsupport f
    · exact hf.contDiffAt.smul (hX.contDiffAt (hU.mem_nhds (hfs he).1))
    · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => 0) ?_
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds he] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  · by_cases he : f e = 0
    · simp [he]
    · exact mul_nonneg (hf0 e) (hfz e he).2.1.le
  · by_cases he : f y.toAmbient = 0
    · simp [he]
    · exact (hy ((hWI y).1 (hfz _ he).2.2)).elim
  · by_cases he : f y.toAmbient = 0
    · simp [he]
    · simp [(hXU y (hfz _ he).1).1 j hj]
  · by_cases he : f y.toAmbient = 0
    · simp [he]
    · exact Submodule.smul_mem _ _ ((hXU y (hfz _ he).1).2 β' hy hy0)
  · simpa [hfx] using hX0

/-- **Manifolds with boundary on a hyperplane have a field that points into them.** It is bounded
with bounded derivative. -/
theorem exists_isInwardField (hS : ∀ β, IsHalfFamily n D (S β))
    (hdisj : Pairwise (Function.onFun Disjoint S)) :
    ∃ v, ContDiff ℝ ∞ v ∧ (∃ K, LipschitzWith K v) ∧ (∃ C : ℝ≥0, ∀ e, ‖v e‖ ≤ C) ∧
      IsInwardField D S v ∧ ∀ x : Total (r + 1) d l, x.2 ∈ D.base → x.1 0 = 0 →
        0 < (v x.toAmbient).1 0 := by
  -- countably many fields are enough
  let ι := {w : Ambient (r + 1) d l → Ambient (r + 1) d l //
    ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ IsInwardField D S w}
  let w₀ : ι := ⟨0, contDiff_const, HasCompactSupport.zero, ⟨fun _ => rfl, fun _ => le_rfl,
    fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => Submodule.zero_mem _⟩⟩
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun w : ι => {e | 0 < (w.1 e).1 0}) fun w => isOpen_lt continuous_const
      ((continuous_apply 0).comp w.2.1.continuous.fst)
  obtain ⟨g, hg⟩ := (hTc.insert w₀).exists_eq_range (insert_nonempty _ _)
  -- weights for their sum
  have hb (i j : ℕ) : ∃ C, ∀ e, ‖iteratedFDeriv ℝ i (g j).1 e‖ ≤ C :=
    ((g j).2.2.1.iteratedFDeriv i).exists_bound_of_continuous
      ((g j).2.1.continuous_iteratedFDeriv (mod_cast le_top))
  choose C hC using hb
  have hC0 (i j) : 0 ≤ C i j := (norm_nonneg _).trans (hC i j 0)
  let w (j : ℕ) : ℝ := (1 + ∑ i ∈ Finset.range (j + 1), C i j)⁻¹
  have hw1 (j) : 1 ≤ 1 + ∑ i ∈ Finset.range (j + 1), C i j :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hC0 i j)
  have hw (j) : 0 < w j := inv_pos.2 (one_pos.trans_le (hw1 j))
  have hB (i j e) : |w j| * ‖iteratedFDeriv ℝ i (g j).1 e‖ ≤ 1 + ∑ j ∈ Finset.range i, C i j := by
    have h1 := mul_le_mul_of_nonneg_left (hC i j e) (hw j).le
    rw [abs_of_pos (hw j)]
    rcases le_or_gt i j with hij | hij
    · have h2 : w j * C i j ≤ 1 := by
        rw [inv_mul_le_one₀ (one_pos.trans_le (hw1 j))]
        exact (Finset.single_le_sum (f := fun i => C i j) (fun i _ => hC0 i j)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hij))).trans (le_add_of_nonneg_left zero_le_one)
      exact (h1.trans h2).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hC0 i j))
    · have h2 : w j * C i j ≤ C i j :=
        mul_le_of_le_one_left (hC0 i j) (inv_le_one_of_one_le₀ (hw1 j))
      exact (h1.trans h2).trans ((Finset.single_le_sum (f := fun j => C i j) (fun j _ => hC0 i j)
        (Finset.mem_range.2 hij)).trans (le_add_of_nonneg_left zero_le_one))
  have ha : Summable fun j : ℕ => |(1 / 2 : ℝ) ^ j| := by
    simpa only [abs_of_pos (pow_pos (one_half_pos (α := ℝ)) _)] using summable_geometric_two
  obtain ⟨hv, hsum, hv0, hv1⟩ := Manifold.contDiff_tsum_weighted (fun j => (g j).2.1) hB ha
  have hc (j : ℕ) : 0 < (1 / 2 : ℝ) ^ j * w j := mul_pos (by positivity) (hw j)
  have hL (L : Ambient (r + 1) d l →L[ℝ] ℝ) (e) : HasSum (fun j => (1 / 2 : ℝ) ^ j * w j *
      L ((g j).1 e)) (L (∑' j, ((1 / 2 : ℝ) ^ j * w j) • (g j).1 e)) := by
    simpa using (hsum e).hasSum.mapL L
  have hL0 (L : Ambient (r + 1) d l →L[ℝ] ℝ) (e) (h : ∀ j, L ((g j).1 e) = 0) :
      L (∑' j, ((1 / 2 : ℝ) ^ j * w j) • (g j).1 e) = 0 := by
    rw [← (hL L e).tsum_eq]
    simp [h]
  let p₀ : Ambient (r + 1) d l →L[ℝ] ℝ := (ContinuousLinearMap.proj 0).comp (.fst ℝ _ _)
  have hp₀ (e j) : 0 ≤ (1 / 2 : ℝ) ^ j * w j * p₀ ((g j).1 e) :=
    mul_nonneg (hc j).le ((g j).2.2.2.nonneg e)
  refine ⟨_, hv, ⟨_, lipschitzWith_of_nnnorm_fderiv_le (C := Real.toNNReal _)
    (hv.differentiable (by simp)) fun e =>
      NNReal.coe_le_coe.1 ((hv1 e).trans (Real.le_coe_toNNReal _))⟩,
    ⟨Real.toNNReal _, fun e => (hv0 e).trans (Real.le_coe_toNNReal _)⟩,
    ⟨fun e => funext fun i => ?_, fun e => ?_, fun x hx => ?_, fun x j hj => ?_,
      fun β x hx hx0 => ?_⟩, fun x hx hx0 => ?_⟩
  · exact hL0 ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      (.snd ℝ _ _))) e fun j => congrFun ((g j).2.2.2.simplex e) i
  · exact ((hL p₀ e).tsum_eq.symm.trans_ge (tsum_nonneg (hp₀ e)))
  · simp [(g _).2.2.2.eq_zero x hx]
  · exact hL0 ((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.fst ℝ _ _).comp
      (.snd ℝ _ _))) _ fun i => (g i).2.2.2.cut x j hj
  · exact tsum_mem (Submodule.closed_of_finiteDimensional _) fun j =>
      Submodule.smul_mem _ _ ((g j).2.2.2.tangent β x hx hx0)
  · obtain ⟨u, hu1, hu2, hu3, hu4⟩ := exists_isInwardField_at hS hdisj hx hx0
    obtain ⟨u', hu', hux⟩ := mem_iUnion₂.1 (hT.ge (mem_iUnion.2 ⟨⟨u, hu1, hu2, hu3⟩, hu4⟩))
    obtain ⟨j, rfl⟩ := hg.le (mem_insert_of_mem _ hu')
    exact ((hL p₀ _).summable.tsum_pos (hp₀ _) j (mul_pos (hc j) hux)).trans_eq (hL p₀ _).tsum_eq

end HigherBord

end
