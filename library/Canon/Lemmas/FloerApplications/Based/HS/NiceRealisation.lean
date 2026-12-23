/-
Lemmas only: based diagrams with the picture of the nice model of a handleslide.
-/
import Canon.Lemmas.FloerApplications.Based.IND.DiagramIndexFormula
import Canon.Lemmas.FloerAnalysis.HS.NiceModelAdmissible

/-!
# Based diagrams realising the nice model

The results of `Canon.Lemmas.FloerAnalysis.HS.NiceModelDiagram` and
`Canon.Lemmas.FloerAnalysis.HS.NiceModelAdmissible` that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.

## Main results

* `FarFloer.Based.NiceRealisation`: the hypothesis.
* `FarFloer.Based.NiceRealisation.bijective_generator`: the generators.
* `FarFloer.Based.NiceRealisation.isNiceDiagram`, `NiceRealisation.isAdmissible`: niceness and
  admissibility.
-/

open Set HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.NiceModel
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Based

variable (D : BasedDiagram) (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The diagram `D` looks like the nice model with thin pairs indexed by `ι`: a numbering of the
circles of both families, and a table of its regions with the crossings of the model on the
circles of the model and, up to half turns of the charts, the quarters of the model. -/
structure NiceRealisation where
  /-- The numbering of the circles, the same for both families. -/
  idx : Bool ⊕ ι ≃ Fin D.d
  /-- The regions, crossings and quarters. -/
  table : RegionTable (range ∘ D.lower) (range ∘ D.upper) (range D.w) (RegionName ι) (Crossing ι)
  /-- The crossings lie on the circles of the first family of the model. -/
  lower_mem : ∀ c, (table.crossing c : D.Surface) ∈ range (D.lower (idx (lowerIndex c)))
  /-- The crossings lie on the circles of the second family of the model. -/
  upper_mem : ∀ c, (table.crossing c : D.Surface) ∈ range (D.upper (idx (upperIndex c)))
  /-- The quarters are those of the model, up to a half turn. -/
  quarter_eq : ∀ c, table.quarter c = modelQuarter c ∨
    table.quarter c = fun j : ZMod 4 => modelQuarter c (j + 2 : ZMod 4)

namespace NiceRealisation

variable {D ι} (R : NiceRealisation D ι)

omit [Fintype ι] [DecidableEq ι] in
/-- Alternating sums and sums of the quarters are those of the model. -/
theorem quarterValue_sums (v : RegionName ι → ℤ) (c : Crossing ι) :
    R.table.quarterValue v c 0 - R.table.quarterValue v c 1 + R.table.quarterValue v c 2 -
        R.table.quarterValue v c 3 = alternating v c ∧
      ∑ j : ZMod 4, R.table.quarterValue v c j = ∑ j : Fin 4, value v c j := by
  rcases R.quarter_eq c with h | h
  · simp only [RegionTable.quarterValue, h, alternating, value]
    exact ⟨rfl, rfl⟩
  · simp only [RegionTable.quarterValue, h, alternating, value]
    refine ⟨?_, Equiv.sum_comp (Equiv.addRight (2 : ZMod 4))
      fun j => (modelQuarter c j).elim 0 v⟩
    show (modelQuarter c (2 : Fin 4)).elim 0 v - (modelQuarter c (3 : Fin 4)).elim 0 v +
      (modelQuarter c (0 : Fin 4)).elim 0 v - (modelQuarter c (1 : Fin 4)).elim 0 v = _
    ring

omit [Fintype ι] in
/-- The regions have the corners of the model. -/
theorem corners_eq (n : RegionName ι) : R.table.corners n = cornerNumber n := by
  classical
  let σ : Crossing ι → ZMod 4 := fun c => if R.table.quarter c = modelQuarter c then 0 else 2
  have hσ : ∀ c j, R.table.quarter c j = modelQuarter c (j + σ c : ZMod 4) := fun c j => by
    by_cases h : R.table.quarter c = modelQuarter c
    · simp only [σ, if_pos h]
      rw [h]
      exact congrArg (modelQuarter c) (add_zero j).symm
    · simp only [σ, if_neg h]
      rw [(R.quarter_eq c).resolve_left h]
  let e : Crossing ι × ZMod 4 ≃ Crossing ι × ZMod 4 :=
    Equiv.prodCongrRight fun c => Equiv.addRight (σ c)
  rw [RegionTable.corners, ← ncard_quarter_eq n, ← ncard_image_of_injective _ e.injective]
  refine congrArg ncard ?_
  rw [e.image_eq_preimage_symm]
  ext ⟨c, j⟩
  show R.table.quarter (e.symm (c, j)).1 (e.symm (c, j)).2 = _ ↔ modelQuarter c _ = _
  rw [hσ]
  simp [e]

omit [Fintype ι] in
/-- The diagram is nice. -/
theorem isNiceDiagram (R : NiceRealisation D ι) :
    Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) :=
  R.table.isNiceDiagram fun n => by
    rw [R.corners_eq]
    rcases n with r | l
    · cases r <;> simp [cornerNumber]
    · simp [cornerNumber]

/-- The tuple of the points of a generator of the model. -/
def tuple (x : Gen × (ι → Bool)) (k : Fin D.d) : D.Surface :=
  R.table.crossing (crossingAt x (R.idx.symm k))

/-- The generator of the diagram named by a generator of the model. -/
def generator (x : Gen × (ι → Bool)) : D.Generator :=
  ⟨SymmetricProductSpace.mk (R.tuple x),
    ⟨R.tuple x, fun k => by
        simpa [tuple, lowerIndex_crossingAt] using R.lower_mem (crossingAt x (R.idx.symm k)), rfl⟩,
    by
      let τ : Equiv.Perm (Fin D.d) :=
        (R.idx.symm.trans (Equiv.ofBijective _ (bijective_pairing x))).trans R.idx
      refine ⟨R.tuple x ∘ τ.symm, fun k => ?_, ?_⟩
      · have h := R.upper_mem (crossingAt x (R.idx.symm (τ.symm k)))
        rw [upperIndex_crossingAt] at h
        have he : R.idx (pairing x (R.idx.symm (τ.symm k))) = k := τ.apply_symm_apply k
        rw [he] at h
        exact h
      · exact (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨τ, funext fun k => by simp⟩⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The generators of the diagram are those of the model. -/
theorem bijective_generator : Function.Bijective R.generator := by
  constructor
  · intro x y h
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (congrArg Subtype.val h)
    have hσ1 : ∀ k, σ k = k := fun k => by
      by_contra hne
      have h1 := R.lower_mem (crossingAt x (R.idx.symm (σ k)))
      rw [lowerIndex_crossingAt, Equiv.apply_symm_apply] at h1
      have h2 := R.lower_mem (crossingAt y (R.idx.symm k))
      rw [lowerIndex_crossingAt, Equiv.apply_symm_apply] at h2
      have hk := congrFun hσ k
      simp only [tuple, Function.comp_apply] at hk
      rw [hk] at h2
      exact Set.disjoint_left.1 (D.lower_disjoint hne) h1 h2
    refine crossingAt_injective (funext fun i => R.table.crossing.injective (Subtype.ext ?_))
    have := congrFun hσ (R.idx i)
    simpa [tuple, hσ1] using this.symm
  · rintro ⟨_, ⟨P, hP, rfl⟩, Q, hQ, hQP⟩
    obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hQP
    have hmem : ∀ k, P k ∈ curveUnion (range ∘ D.lower) ∩ curveUnion (range ∘ D.upper) := fun k =>
      ⟨mem_iUnion.2 ⟨k, hP k⟩, mem_iUnion.2 ⟨τ k, (congrFun hτ k).symm ▸ hQ (τ k)⟩⟩
    set c : Bool ⊕ ι → Crossing ι := fun i => R.table.crossing.symm ⟨P (R.idx i), hmem _⟩
    have hc : ∀ i, (R.table.crossing (c i) : D.Surface) = P (R.idx i) := fun i => by simp [c]
    have hlow : ∀ i, lowerIndex (c i) = i := fun i => by
      by_contra hne
      exact Set.disjoint_left.1 (D.lower_disjoint fun e => hne (R.idx.injective e))
        (R.lower_mem (c i)) ((hc i).symm ▸ hP (R.idx i))
    have hup : ∀ i, R.idx (upperIndex (c i)) = τ (R.idx i) := fun i => by
      by_contra hne
      exact Set.disjoint_left.1 (D.upper_disjoint hne) (R.upper_mem (c i))
        ((hc i).symm ▸ (congrFun hτ (R.idx i)).symm ▸ hQ (τ (R.idx i)))
    obtain ⟨x, hx⟩ := exists_eq_crossingAt hlow fun i i' h => by
      have := (hup i).symm.trans ((congrArg R.idx h).trans (hup i'))
      exact R.idx.injective (τ.injective this)
    refine ⟨x, Subtype.ext (congrArg SymmetricProductSpace.mk (funext fun k => ?_))⟩
    show (R.table.crossing (crossingAt x (R.idx.symm k)) : D.Surface) = P k
    rw [hx, hc, Equiv.apply_symm_apply]

omit [Fintype ι] in
open Classical in
/-- How often a generator passes through a crossing. -/
theorem count_generator (x : Gen × (ι → Bool)) (c : Crossing ι) :
    ((SymmetricProductSpace.points (R.generator x).1).count (R.table.crossing c : D.Surface) : ℤ) =
      occurs x c := by
  show ((SymmetricProductSpace.points (SymmetricProductSpace.mk (R.tuple x))).count _ : ℤ) = _
  rw [DomainBoundary.count_points_mk]
  have he : (Finset.univ.filter fun k => R.tuple x k = (R.table.crossing c : D.Surface)) =
      if crossingAt x (lowerIndex c) = c then {R.idx (lowerIndex c)} else ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, tuple, Subtype.val_injective.eq_iff,
      R.table.crossing.injective.eq_iff]
    split_ifs with h
    · rw [Finset.mem_singleton]
      refine ⟨fun hk => ?_, fun hk => by rw [hk, Equiv.symm_apply_apply, h]⟩
      rw [← hk, lowerIndex_crossingAt, Equiv.apply_symm_apply]
    · simp only [Finset.notMem_empty, iff_false]
      exact fun hk => h (by rw [← hk, lowerIndex_crossingAt])
  rw [he, occurs]
  split_ifs <;> simp

omit [DecidableEq ι] in
/-- The point measure of a spread function at a generator. -/
theorem pointMeasure_generator (v : RegionName ι → ℤ) (x : Gen × (ι → Bool)) :
    pointMeasure (range ∘ D.lower) (range ∘ D.upper) (R.table.spread v) (R.generator x).1 =
      ∑ k, ((∑ j, value v (crossingAt x k) j : ℤ) : ℚ) / 4 := by
  show pointMeasure _ _ _ (SymmetricProductSpace.mk (R.tuple x)) = _
  rw [pointMeasure, SymmetricProductSpace.points_mk, Multiset.map_coe, Multiset.sum_coe,
    List.map_ofFn, List.sum_ofFn, ← R.idx.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Function.comp_apply, tuple, Equiv.symm_apply_apply]
  rw [R.table.pointMeasureAt_eq, (R.quarterValue_sums v _).2]

/-- A class whose domain is a spread function has the index of the model. -/
theorem four_mul_index {x y : Gen × (ι → Bool)} {v : RegionName ι → ℤ}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (R.generator x).1 (R.generator y).1}
    (hφ : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (R.table.spread v)) {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) :
    4 * μ = indexFour x.1 y.1 (coeff v).1 + ∑ l, thinIndex ((coeff v).2 l) := by
  have h := D.maslovIndex_eq_measures (R.generator x) (R.generator y) hμ hφ
  rw [R.table.eulerMeasure_eq, R.pointMeasure_generator, R.pointMeasure_generator] at h
  simp only [R.corners_eq, indexSum_eq] at h
  rw [eq_div_iff (by norm_num : (4 : ℚ) ≠ 0)] at h
  rw [mul_comm]
  exact_mod_cast h

omit [Fintype ι] [DecidableEq ι] in
/-- A spread function vanishes at the basepoints. -/
theorem spread_w (v : RegionName ι → ℤ) (m : Fin D.k) : R.table.spread v (D.w m) = 0 :=
  R.table.spread_eq_zero v (mem_range_self m) (mem_connectedComponentIn (D.w_notMem m))

omit [Fintype ι] in
/-- The corners of a spread function are those of two generators exactly when its coefficients
satisfy the corner equations of the model. -/
theorem hasCorners_spread_iff (v : RegionName ι → ℤ) (x y : Gen × (ι → Bool)) :
    DomainBoundary.HasCorners (⋃ k, range (D.lower k)) (⋃ k, range (D.upper k))
        (R.table.spread v) (R.generator x).1 (R.generator y).1 ↔
      IsCoreDomain x.1 y.1 (coeff v).1 ∧
        ∀ l, IsThinDomain (x.2 l) (y.2 l) ((coeff v).2 l) := by
  classical
  rw [← cornerEquations_iff]
  constructor
  · intro h c
    have := DomainBoundary.HasCorners.alternatingSum_eq h (R.table.spread_constant v)
      (R.table.crossing c).2 one_ne_zero (R.table.straightening c) (R.table.axes c)
    rw [R.count_generator, R.count_generator, R.table.alternatingSum_eq,
      (R.quarterValue_sums v c).1] at this
    exact this
  · intro h p hp
    obtain ⟨c, hc⟩ := R.table.crossing.surjective ⟨p, hp⟩
    have hcp : (R.table.crossing c : D.Surface) = p := congrArg Subtype.val hc
    subst hcp
    refine ⟨R.table.chart c, R.table.straightening c, R.table.axes c, ?_⟩
    rw [R.count_generator, R.count_generator, R.table.alternatingSum_eq,
      (R.quarterValue_sums v c).1]
    exact h c

include R in
omit [DecidableEq ι] in
/-- A realisation has at least two circles in each family. -/
theorem two_le_d : 2 ≤ D.d := by
  have := Fintype.card_congr R.idx
  simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin] at this
  omega

omit [Fintype ι] in
/-- **A realisation of the nice model is admissible.** -/
theorem isAdmissible (R : NiceRealisation D ι) :
    D.IsAdmissible := by
  intro φ hφ hpos p hp
  have hoff : (univ : Set D.Surface) \ (circleSet D.lower ∪ circleSet D.upper) =
      offCurves (range ∘ D.lower) (range ∘ D.upper) := by
    rw [← compl_eq_univ_sdiff]; rfl
  rw [hoff] at hpos hp
  have hf : ∀ z ∉ curveUnion (range ∘ D.lower) ∪ curveUnion (range ∘ D.upper),
      ∀ y ∈ connectedComponentIn
          (curveUnion (range ∘ D.lower) ∪ curveUnion (range ∘ D.upper))ᶜ z, φ y = φ z :=
    fun z hz y hy => hφ.1 z (hoff.symm ▸ hz) y (hoff.symm ▸ hy)
  set v : RegionName ι → ℤ := fun n => regionValue φ (R.table.region n)
  have heq := R.table.eqOn_spread hf (fun w hw => hφ.2.1 w hw)
  have hv : ∀ n, 0 ≤ v n := fun n => by
    obtain ⟨q⟩ : Nonempty (R.table.region n) :=
      let ⟨e⟩ := R.table.disc n
      ⟨e.symm ⟨0, Metric.mem_ball_self one_pos⟩⟩
    rw [show v n = φ q from (RegionTable.apply_eq_regionValue hf (R.table.region_mem n) q.2).symm]
    exact hpos q (RegionTable.mem_offCurves (R.table.region_mem n) q.2)
  have halt : ∀ c, alternating v c = 0 := fun c => by
    have hchart := R.table.isCrossingChart c
    set q : ZMod 4 → D.Surface := quadrantPoint (CornerChart.onUniv (R.table.chart c))
    have hq : ∀ j, q j ∈ HeegaardFloer.cornerSet (CornerChart.onUniv (R.table.chart c)) j :=
      fun j => ⟨_, CornerChart.middle_mem_sector j, rfl⟩
    have h := hφ.2.2 _ (R.table.crossing c).2 _ hchart q hq
    have hsum : ∑ j : ZMod 4, (-1) ^ j.val * φ (q j) =
        φ (q 0) - φ (q 1) + φ (q 2) - φ (q 3) := by
      rw [show (∑ j : ZMod 4, (-1) ^ j.val * φ (q j)) = _ from
        Fin.sum_univ_four fun j : ZMod 4 => (-1) ^ j.val * φ (q j)]
      show (-1) ^ 0 * φ (q 0) + (-1) ^ 1 * φ (q 1) + (-1) ^ 2 * φ (q 2) + (-1) ^ 3 * φ (q 3) = _
      ring
    have hval : ∀ j, φ (q j) = R.table.quarterValue v c j := fun j => by
      rw [heq (quadrantPoint_mem_offCurves hchart j), R.table.spread_quadrantPoint]
    rw [hsum, hval, hval, hval, hval, (R.quarterValue_sums v c).1] at h
    exact h
  rw [heq hp, RegionTable.spread]
  split_ifs
  · exact eq_zero_of_periodic halt hv _
  · rfl

end NiceRealisation

end FarFloer.Based

end
