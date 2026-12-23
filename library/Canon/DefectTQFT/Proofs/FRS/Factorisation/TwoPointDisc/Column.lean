/-
The comparison of the two networks of a two-point disc in one column.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.TwoPointDisc.ArcNet
import Canon.DefectTQFT.Proofs.FRS.Factorisation.TwoPointDisc.ColumnFigure
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Network
import Canon.DefectTQFT.Proofs.FRS.Factorisation.TwoPointDisc.PlanarFigure
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.SpaceMap
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Value
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# The two networks in the column over the middle of the disc

A column over the middle of a two-point disc maps into the connecting manifold.  Outside it the
network of the disc and the straight arc are the same lines, inside it they are the two drawings;
so they give one vector when the coupon of the arc is the value of the drawing.

## Main definitions

* `DefectTQFT.FRS.TwoPointDisc.columnMap`: the map of the column.

## Main results

* `DefectTQFT.FRS.TwoPointDisc.exists_isSpaceMap`: it is a positive embedding.
* `DefectTQFT.FRS.TwoPointDisc.fillingVector_discNet_eq`: the networks give one vector.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj Set Filter Function DGGPR
open RibbonGraphB DefectTQFT.TwoPointDisc DefectTQFT.FrobeniusNetwork DGGPR.Spanning
open DefectTQFT.RT (drawingColumn)
open scoped Manifold ContDiff Topology

noncomputable section

universe v

namespace DefectTQFT.FRS.TwoPointDisc

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {A : C} [FrobeniusObj A] {M N : Mod C A} {U U' : C}
  {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  (T : TwoPointDisc A M N U U' ψ ψ') {τ : ℝ}

/-- The place in the disc of a point of the column. -/
def columnPlace (q : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (q.2.1 - 1 / 2, -(11 / 20) * (q.2.2 - 1 / 2))

/-- The map of the column, of half width `τ`. -/
def columnMap (τ : ℝ) (q : ℝ × ℝ × ℝ) : T.sheet.carrier × ℝ :=
  (T.pt (columnPlace q), τ * (2 * q.1 - 1))

theorem contDiff_columnPlace : ContDiff ℝ ∞ columnPlace := by
  unfold columnPlace
  fun_prop

theorem columnPlace_cubePt (p : ℝ × ℝ) : columnPlace (cubePt p) = p := by
  simp [columnPlace, cubePt]
  exact Prod.ext rfl (by ring)

theorem columnPlace_mem {q : ℝ × ℝ × ℝ} (hq : q ∈ column) :
    (columnPlace q).1 ^ 2 + (columnPlace q).2 ^ 2 < 1 := by
  obtain ⟨⟨-, h1, h2⟩, h3, h4⟩ := hq
  show (q.2.1 - 1 / 2) ^ 2 + (-(11 / 20) * (q.2.2 - 1 / 2)) ^ 2 < 1
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
    mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h4)]

omit [IsAlgClosed k] [RigidCategory C] in
theorem columnMap_cubePt (p : ℝ × ℝ) : T.columnMap τ (cubePt p) = (T.pt p, 0) :=
  Prod.ext (congrArg T.pt (columnPlace_cubePt p)) (by norm_num [columnMap, cubePt])

omit [IsAlgClosed k] [RigidCategory C] in
/-- The differential of the map of the column. -/
theorem mfderiv_columnMap (τ : ℝ) {q : ℝ × ℝ × ℝ}
    (hq : (columnPlace q).1 ^ 2 + (columnPlace q).2 ^ 2 < 1) (w : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (T.columnMap τ) q w :
        EuclideanSpace ℝ (Fin 2) × ℝ) =
      (T.ptDeriv (columnPlace q) (w.2.1, -(11 / 20) * w.2.2), 2 * τ * w.1) := by
  let L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((-(11 / 20) : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have hplace : HasFDerivAt columnPlace L q := by
    have e : columnPlace = fun q => L q + ((-(1 / 2), 11 / 40) : ℝ × ℝ) := by
      funext q
      simp [columnPlace, L]
      exact ⟨by ring, by ring⟩
    rw [e]
    exact L.hasFDerivAt.add_const _
  have hpt : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) T.pt (columnPlace q) :=
    ((T.contMDiffOn_pt _ hq.le).contMDiffAt (mem_of_superset
      ((isOpen_lt (f := fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) (g := fun _ => (1 : ℝ))
        (by fun_prop) continuous_const).mem_nhds hq)
      fun p hp => le_of_lt (α := ℝ) hp)).mdifferentiableAt (by simp)
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) (T.pt ∘ columnPlace) q :=
    hpt.comp q hplace.differentiableAt.mdifferentiableAt
  have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => τ * (2 * q.1 - 1))
      ((τ * 2) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) q :=
    ((((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.const_mul (2 : ℝ)).sub_const 1).const_mul
      τ).congr_fderiv (by rw [smul_smul])
  have e1 := mfderiv_comp_apply q hpt hplace.differentiableAt.mdifferentiableAt w
  rw [mfderiv_eq_fderiv, hplace.fderiv] at e1
  have e := DFunLike.congr_fun (mfderiv_prodMk h1 h2.differentiableAt.mdifferentiableAt) w
  rw [mfderiv_eq_fderiv, h2.fderiv] at e
  refine e.trans (Prod.ext e1 ?_)
  show τ * 2 * w.1 = _
  ring

omit [IsAlgClosed k] [RigidCategory C] in
/-- **The column embeds positively.** -/
theorem exists_isSpaceMap (D : Double T.sheet) :
    ∃ τ, 0 < τ ∧ ∃ V, IsSpaceMap D (T.columnMap τ) V := by
  let U₁ : Set (ℝ × ℝ × ℝ) := {q | (columnPlace q).1 ^ 2 + (columnPlace q).2 ^ 2 < 1}
  have hU₁ : IsOpen U₁ := isOpen_lt (by unfold columnPlace; fun_prop) continuous_const
  have hh : ContinuousOn (fun q => D.height (T.pt (columnPlace q))) U₁ :=
    D.isBoundaryDefining.contMDiff.continuous.comp_continuousOn
      (T.contMDiffOn_pt.continuousOn.comp contDiff_columnPlace.continuous.continuousOn
        fun q hq => le_of_lt (α := ℝ) hq)
  obtain ⟨m, hm, hmle⟩ : ∃ m, 0 < m ∧ ∀ q ∈ column, m ≤ D.height (T.pt (columnPlace q)) := by
    obtain ⟨q₀, hq₀, hmin⟩ := isCompact_column.exists_isMinOn
      ⟨((0 : ℝ), (0 : ℝ), (0 : ℝ)), by simp [column, unitSquare]⟩
      (hh.mono fun q hq => columnPlace_mem hq)
    refine ⟨_, ?_, hmin⟩
    have := (T.height_pos_iff D (le_of_lt (α := ℝ) (columnPlace_mem hq₀))).2 (columnPlace_mem hq₀)
    simpa using this
  refine ⟨√m / 2, by positivity, U₁ ∩ (fun q => D.height (T.pt (columnPlace q)) -
      (√m / 2 * (2 * q.1 - 1)) ^ 2) ⁻¹' Ioi 0, ?_⟩
  have hinj : InjOn (T.columnMap (√m / 2)) U₁ := fun a ha b hb hab => by
    have h1 : columnPlace a = columnPlace b :=
      T.injOn_pt (le_of_lt (α := ℝ) ha) (le_of_lt (α := ℝ) hb) (congrArg Prod.fst hab)
    have h2 := congrArg Prod.snd hab
    simp only [columnPlace, columnMap, Prod.mk.injEq] at h1 h2
    have h3 := mul_left_cancel₀ (by positivity : (√m / 2) ≠ 0) h2
    exact Prod.ext (by linarith) (Prod.ext (by linarith [h1.1]) (by linarith [h1.2]))
  refine ⟨?_, fun q hq => ⟨columnPlace_mem hq, ?_⟩, ?_, hinj.mono inter_subset_left,
    fun q hq => ?_, fun q hq => ⟨T.pt_mem_interior hq.1, ?_⟩⟩
  · exact (hh.sub (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ =>
      (√m / 2 * (2 * q.1 - 1)) ^ 2).continuousOn).isOpen_inter_preimage hU₁ isOpen_Ioi
  · have h1 := hq.1.1.1
    have h2 := hq.1.1.2
    refine (sub_pos (α := ℝ)).2 ?_
    have e : (√m / 2 * (2 * q.1 - 1)) ^ 2 ≤ m / 4 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hm.le]
      nlinarith [mul_nonneg h1 (sub_nonneg.2 h2)]
    linarith [hmle q hq]
  · exact (T.contMDiffOn_pt.comp contDiff_columnPlace.contMDiff.contMDiffOn
      fun q hq => le_of_lt (α := ℝ) hq.1).prodMk
      (show ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => √m / 2 * (2 * q.1 - 1) by
        fun_prop).contMDiff.contMDiffOn
  · -- turn the cube so that the first two axes are horizontal
    let turnCyclic : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := frameMap (0, 1, 0) (0, 0, 1) (1, 0, 0)
    obtain ⟨w, rfl⟩ : ∃ w, turnCyclic w = q :=
      ⟨(q.2.1, q.2.2, q.1), by
        simp only [turnCyclic, frameMap_apply, Prod.smul_mk, smul_eq_mul, mul_zero,
          _root_.mul_one, Prod.mk_add_mk, add_zero, zero_add]⟩
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (T.columnMap (√m / 2))
        (turnCyclic w) := by
      refine (((T.contMDiffOn_pt.comp contDiff_columnPlace.contMDiff.contMDiffOn
        (fun q hq => le_of_lt (α := ℝ) hq)).prodMk
        (show ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => √m / 2 * (2 * q.1 - 1) by
          fun_prop).contMDiff.contMDiffOn).contMDiffAt (hU₁.mem_nhds hq.1)).mdifferentiableAt
        (by simp)
    have hd' := hd.comp w turnCyclic.differentiableAt.mdifferentiableAt
    refine Manifold.Orientation.PreservesAt.of_comp_right (preservesAt_space_of_det3_pos ?_) ?_ hd
      turnCyclic.differentiableAt.mdifferentiableAt
    · rw [turnCyclic.fderiv]
      simp [turnCyclic, frameMap_apply, det3]
    have ha : ∀ v : ℝ × ℝ × ℝ,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (T.columnMap (√m / 2) ∘ turnCyclic) w v =
          ((T.ptDeriv (columnPlace (turnCyclic w))
              ((turnCyclic v).2.1, -(11 / 20) * (turnCyclic v).2.2),
            2 * (√m / 2) * (turnCyclic v).1) : EuclideanSpace ℝ (Fin 2) × ℝ) := fun v => by
      refine (mfderiv_comp_apply w hd turnCyclic.differentiableAt.mdifferentiableAt v).trans ?_
      rw [mfderiv_eq_fderiv, turnCyclic.fderiv]
      exact T.mfderiv_columnMap _ hq.1 _
    refine preservesAt_slab (u := T.ptDeriv (columnPlace (turnCyclic w)) (1, 0))
      (v := T.ptDeriv (columnPlace (turnCyclic w)) (0, -(11 / 20))) (a := 0) (b := 0)
      (β := 2 * (√m / 2)) ?_ (by positivity) ?_ ?_ ?_
    · refine (T.isPositivePair_iff (x := T.pt (columnPlace (turnCyclic w))) _ _).2 ?_
      erw [T.rate_mfderiv_pt hq.1, T.rate_mfderiv_pt hq.1]
      norm_num
    all_goals
      refine (ha _).trans ?_
      simp only [turnCyclic, frameMap_apply, Prod.smul_mk, smul_eq_mul, mul_zero, _root_.mul_one,
        Prod.mk_add_mk, add_zero, zero_add, zero_smul]
    exacts [rfl, rfl, Prod.ext (map_zero _) rfl]
  · have h : 0 < D.height (T.pt (columnPlace q)) - (√m / 2 * (2 * q.1 - 1)) ^ 2 := hq.2
    exact sub_pos.1 h

omit [IsAlgClosed k] [RigidCategory C] in
/-- The image of a lift in the column is the lift to the slice. -/
theorem image_cubeLift {Q : Set ((ℝ × ℝ) × (ℝ × ℝ) × C)} (hτ : 0 < τ)
    (hQ : ∀ z ∈ Q, z.1.1 ^ 2 + z.1.2 ^ 2 < 1) :
    (fun z => (⟨T.columnMap τ z.1,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (T.columnMap τ) z.1 z.2.1,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (T.columnMap τ) z.1 z.2.2.1, z.2.2.2⟩ :
      Σ x : T.sheet.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C)) '' cubeLift Q = T.sliceLift Q := by
  have key : ∀ (p w : ℝ × ℝ) (Y : C) (b c : ℝ), (p, w, Y) ∈ Q →
      (⟨T.columnMap τ (cubePt p),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (T.columnMap τ) (cubePt p) (cubeLin w),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (T.columnMap τ) (cubePt p)
          ((b, (0 : ℝ), (0 : ℝ)) + c • cubeLin w), Y⟩ :
        Σ x : T.sheet.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
          TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) =
      ⟨(T.pt p, 0), ((T.ptDeriv p w, 0) : EuclideanSpace ℝ (Fin 2) × ℝ),
        ((T.ptDeriv p (c • w), 2 * τ * b) : EuclideanSpace ℝ (Fin 2) × ℝ), Y⟩ := by
    intro p w Y b c hP
    have hp : (columnPlace (cubePt p)).1 ^ 2 + (columnPlace (cubePt p)).2 ^ 2 < 1 := by
      rw [columnPlace_cubePt]
      exact hQ _ hP
    have hv : ∀ x : ℝ, ∀ u : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (T.columnMap τ) (cubePt p) ((x, (0 : ℝ), (0 : ℝ)) + cubeLin u) :
          EuclideanSpace ℝ (Fin 2) × ℝ) = (T.ptDeriv p u, 2 * τ * x) := fun x u => by
      refine (T.mfderiv_columnMap τ hp _).trans ?_
      rw [columnPlace_cubePt]
      simp only [cubeLin_apply, Prod.mk_add_mk, add_zero, zero_add]
      congr 2
      exact Prod.ext rfl (by ring)
    have hsig : ∀ {x y : T.sheet.carrier × ℝ} {v v' n n' : EuclideanSpace ℝ (Fin 2) × ℝ}, x = y →
        v = v' → n = n' →
        (⟨x, v, n, Y⟩ : Σ x : T.sheet.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
          TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) = ⟨y, v', n', Y⟩ := fun h h' h'' => by
      subst h h' h''
      rfl
    refine hsig (T.columnMap_cubePt p) ?_ ?_
    · refine Eq.trans ?_ ((hv 0 w).trans (Prod.ext rfl (mul_zero _)))
      congr 1
      simp [cubeLin_apply]
      rfl
    · rw [← map_smul cubeLin]
      exact hv b (c • w)
  ext z
  constructor
  · rintro ⟨_, ⟨p, w, Y, hP, b, hb, c, rfl⟩, rfl⟩
    exact ⟨p, w, Y, hP, hQ _ hP, 2 * τ * b, by positivity, c, key p w Y b c hP⟩
  · rintro ⟨p, w, Y, hP, -, b, hb, c, rfl⟩
    refine ⟨_, ⟨p, w, Y, hP, b / (2 * τ), by positivity, c, rfl⟩, ?_⟩
    refine (key p w Y (b / (2 * τ)) c hP).trans ?_
    rw [mul_div_cancel₀ _ (by positivity)]

omit [IsAlgClosed k] [RigidCategory C] in
/-- The lifts of the outer lines miss the column. -/
theorem notMem_image_of_outer {Y Y' : C} {z} (hz : z ∈ T.sliceLift (outerTrace Y Y')) :
    z.1 ∉ T.columnMap τ '' columnSlab := by
  obtain ⟨p, w, Z, hP, hin, b, -, c, rfl⟩ := hz
  rintro ⟨q, hq, he⟩
  have hq' := columnSlab_subset_column hq
  obtain rfl := T.injOn_pt (le_of_lt (α := ℝ) (columnPlace_mem hq')) (le_of_lt (α := ℝ) hin)
    (congrArg Prod.fst he)
  obtain ⟨-, h1, h2⟩ := hq
  have h33 : 33 / 40 ≤ |(columnPlace q).2| := by
    rcases hP with h | h <;> obtain ⟨y, hy, t, -, e⟩ := (mem_tagged_vseg (by norm_num)).1 h <;>
      rw [(congrArg (fun z => z.1.2) e : (columnPlace q).2 = y)]
    · rw [uIcc_of_ge (by norm_num)] at hy
      exact hy.1.trans (le_abs_self y)
    · rw [uIcc_of_le (by norm_num)] at hy
      exact le_trans (by linarith [hy.2]) (neg_le_abs y)
  have : |(columnPlace q).2| < 33 / 40 := abs_lt.2 (by
    simp only [columnPlace]
    constructor <;> linarith)
  linarith

omit [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RigidCategory C] in
theorem inColumn_lt {P : Set ((ℝ × ℝ) × (ℝ × ℝ) × C)} :
    ∀ z ∈ inColumn P, z.1.1 ^ 2 + z.1.2 ^ 2 < 1 := fun z hz => by
  nlinarith [abs_le.1 hz.2.1, abs_lt.1 hz.2.2, sq_abs z.1.1, sq_abs z.1.2]

omit [IsAlgClosed k] [RigidCategory C] in
/-- A network whose lines are the outer lines and a drawing has the figure split at the column. -/
theorem sliceLift_split {Y Y' : C} {P : Set ((ℝ × ℝ) × (ℝ × ℝ) × C)}
    (hP : P ⊆ outerTrace Y Y' ∪ inColumn P) :
    T.sliceLift (outerTrace Y Y' ∪ P) =
      T.sliceLift (outerTrace Y Y') ∪ T.sliceLift (inColumn P) := by
  rw [← T.sliceLift_union]
  exact congrArg T.sliceLift (Subset.antisymm (union_subset subset_union_left hP)
    (union_subset_union_right _ fun _ hz => hz.1))

omit [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RigidCategory C] in
theorem iUnion_stroke (o : Fin 4 → C) :
    ⋃ r, tagged (stroke 1 r) (o r) = outerTrace (o 0) (o 1) ∪ discTrace o := by
  have h0 : ∀ L, stroke L 0 = legPt L true := fun L => by simp [stroke]
  have h1 : ∀ L, stroke L 1 = legPt L false := fun L => by simp [stroke]
  have h2 : stroke 1 2 = stroke capParam 2 := by simp [stroke]
  have h3 : stroke 1 3 = stroke capParam 3 := by simp [stroke]
  have hu : ⋃ r, tagged (stroke 1 r) (o r) = (tagged (stroke 1 0) (o 0) ∪
      tagged (stroke 1 1) (o 1)) ∪
      (tagged (stroke 1 2) (o 2) ∪ tagged (stroke 1 3) (o 3)) := by
    ext z
    simp only [mem_iUnion, mem_union, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]
    tauto
  have hc : ⋃ r, tagged (stroke capParam r) (o r) = (tagged (stroke capParam 0) (o 0) ∪
      tagged (stroke capParam 1) (o 1)) ∪
      (tagged (stroke capParam 2) (o 2) ∪ tagged (stroke capParam 3) (o 3)) := by
    ext z
    simp only [mem_iUnion, mem_union, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]
    tauto
  rw [discTrace, hu, hc, h2, h3,
    h0, h0, h1, h1, tagged_stroke true (o 0), tagged_stroke false (o 1)]
  simp only [if_true, Bool.false_eq_true, if_false, outerTrace, lineTrace]
  rw [tagged_vseg_union (b := 33 / 40) (Or.inr ⟨by norm_num, by norm_num⟩) (o 0),
    tagged_vseg_union (b := -(33 / 40)) (Or.inl ⟨by norm_num, by norm_num⟩) (o 1)]
  ext z
  simp only [mem_union]
  tauto

omit [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RigidCategory C] in
theorem iUnion_arcLeg (Y : Fin 2 → C) :
    ⋃ r, tagged (arcLeg r) (Y r) = outerTrace (Y 0) (Y 1) ∪ arcTrace (Y 0) (Y 1) := by
  have h0 : arcLeg 0 = vseg 1 (1 / 4) := funext fun s => by
    simp [arcLeg, vseg]
    ring
  have h1 : arcLeg 1 = vseg (-1) (-(1 / 4)) := funext fun s => by
    simp [arcLeg, vseg]
    ring
  have hu : ⋃ r, tagged (arcLeg r) (Y r) = tagged (arcLeg 0) (Y 0) ∪ tagged (arcLeg 1) (Y 1) := by
    ext z
    simp only [mem_iUnion, mem_union, Fin.exists_fin_two]
  rw [hu, h0, h1, tagged_vseg_union (b := 33 / 40) (Or.inr ⟨by norm_num, by norm_num⟩) (Y 0),
    tagged_vseg_union (a := 33 / 40) (b := 11 / 40) (Or.inr ⟨by norm_num, by norm_num⟩) (Y 0),
    tagged_vseg_union (b := -(33 / 40)) (Or.inl ⟨by norm_num, by norm_num⟩) (Y 1),
    tagged_vseg_union (a := -(33 / 40)) (b := -(11 / 40)) (Or.inl ⟨by norm_num, by norm_num⟩) (Y 1),
    arcTrace, outerTrace, lineTrace]
  ext z
  simp only [mem_union]
  tauto

variable {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d) (hθ : TensorCat.IsModular k θ)
  (hd : d ^ 2 = TensorCat.premodularDim k θ)

include hθ hd in
/-- **The network of the disc and the arc coloured by its value give one vector.** -/
theorem fillingVector_discNet_eq {D : Double T.sheet} {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1)
    {f : U ⟶ U'ᘁ} (hf : discComposite k θ M.X N.X U U' ψ.1 ψ'.1 = f)
    {B B' : DecoratedCobordism DecoratedSurface.empty D.surface} (hB : IsCarried D T.discNet B)
    (hB' : IsCarried D (T.arcNet hδ f) B') :
    fillingVector Z.map Z.unit B = fillingVector Z.map Z.unit B' := by
  obtain ⟨τ, hτ, V, hV⟩ := T.exists_isSpaceMap D
  set o : Fin 4 → C := ![U, U', N.X, M.X]
  let d₀ := discDiagram o ψ.1 ψ'.1
  let d₁ := arcDiagram (X := o 0) (Y := o 1) hδ f
  have hX : (RibbonDiagramB.point (o 0, true)).IsCentred :=
    Boundary.isCentred_of_pts_eq_singleton rfl
  have hY : (RibbonDiagramB.point (o 1, false)).IsCentred :=
    Boundary.isCentred_of_pts_eq_singleton rfl
  have hd₀ : ∀ c, ∀ q ∈ unitSquare, (d₀.plaque c q).1 = 1 / 2 ∧
      ∃ s : ℝ, 0 < s ∧ fderiv ℝ (d₀.plaque c) q (0, 1) = (0, 0, s) := fun c q _ =>
    ⟨rfl, 1 / 55, by norm_num, by
      show fderiv ℝ (cubePt ∘ squarePt c) q (0, 1) = _
      rw [((hasFDerivAt_cubePt _).comp q
        ((contDiff_squarePt c).differentiable (by simp) q).hasFDerivAt).fderiv]
      show cubeLin (fderiv ℝ (squarePt c) q (0, 1)) = _
      rw [show fderiv ℝ (squarePt c) q (0, 1) = _ from fderiv_squarePt c q _]
      simp [cubeLin_apply]
      norm_num⟩
  have hd₁ : ∀ c, ∀ q ∈ unitSquare, (d₁.plaque c q).1 = 1 / 2 ∧
      ∃ s : ℝ, 0 < s ∧ fderiv ℝ (d₁.plaque c) q (0, 1) = (0, 0, s) := fun c q _ =>
    ⟨rfl, 10 / 11, by norm_num, by
      show fderiv ℝ (fun q => cubePt (columnSquare δ q)) q (0, 1) = _
      rw [fderiv_cube_columnSquare]
      norm_num⟩
  have hval : d₀.presentedVal hθ.1.2 hX hY = d₁.presentedVal hθ.1.2 hX hY := by
    refine Arrow.mk_injective _ _ (Eq.trans ?_ (presentedVal_arcDiagram hθ.1.2 hδ f hX hY).symm)
    rw [presentedVal_discDiagram (k := k) o ψ.1 ψ'.1 hθ.1.2 hX hY]
    exact (arrow_mk_eqToHom_comp _ _ _).trans (congrArg Arrow.mk hf)
  have himage : ∀ (F : Figure C) (P : Set ((ℝ × ℝ) × (ℝ × ℝ) × C)), F.1 = cubeLift (inColumn P) →
      (Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (T.columnMap τ) F).1 = T.sliceLift (inColumn P) := by
    intro F P hF
    show _ '' F.1 = _
    rw [hF]
    exact T.image_cubeLift hτ inColumn_lt
  have hcp : ∀ {n : ℕ} (σ : Fin n → ℝ × ℝ → ℝ × ℝ) (col : Fin n → Arrow C),
      {w : (unitSquare → T.sheet.carrier × ℝ) × Arrow C | ∃ c, w.2 = col c ∧
        IsSameCoupon (fun q => (T.pt (σ c q), (0 : ℝ))) w.1} =
      {w | ∃ w₀ ∈ range (fun c : Fin n => (unitSquare.domRestrict fun q => cubePt (σ c q), col c)),
        w.2 = w₀.2 ∧ IsSameCoupon (T.columnMap τ ∘ w₀.1) w.1} := by
    intro n σ col
    have e : ∀ c, T.columnMap τ ∘ unitSquare.domRestrict (fun q => cubePt (σ c q)) =
        fun q : unitSquare => (T.pt (σ c q), (0 : ℝ)) := fun c =>
      funext fun q => T.columnMap_cubePt _
    ext w
    constructor
    · rintro ⟨c, h, hs⟩
      exact ⟨_, ⟨c, rfl⟩, h, (e c).symm ▸ hs⟩
    · rintro ⟨_, ⟨c, rfl⟩, h, hs⟩
      exact ⟨c, h, e c ▸ hs⟩
  refine fillingVector_eq_of_spaceMap Z hθ hd hV hX hY hd₀ hd₁ hval
    (R := (T.sliceLift (outerTrace (o 0) (o 1)), ∅))
    (fun z hz => T.notMem_image_of_outer hz) (fun w hw => absurd hw (Set.notMem_empty w))
    (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) hB hB'
  · show _ = _ ∪ _
    rw [himage _ _ (drawingColumn_discDiagram o ψ.1 ψ'.1),
      T.strandFigure_drawn D T.discNet (stroke 1) (contDiff_stroke one_pos) mapsTo_stroke
        (fun _ _ => rfl) (fun _ _ => rfl)]
    exact (congrArg T.sliceLift (iUnion_stroke o)).trans (T.sliceLift_split (discTrace_subset o))
  · show _ = ∅ ∪ _
    rw [empty_union]
    exact hcp squarePt fun c => Arrow.mk (T.discNet.colouring.coupon c)
  · show _ = _ ∪ _
    rw [himage _ _ (drawingColumn_arcDiagram (X := o 0) (Y := o 1) hδ f),
      T.strandFigure_drawn D (T.arcNet hδ f) arcLeg contDiff_arcLeg mapsTo_arcLeg
        (fun _ _ => rfl) (fun _ _ => rfl)]
    exact (congrArg T.sliceLift (iUnion_arcLeg ![U, U'])).trans
      (T.sliceLift_split (arcTrace_subset _ _))
  · show _ = ∅ ∪ _
    rw [empty_union]
    exact hcp (fun _ : Fin 1 => columnSquare δ) fun _ => Arrow.mk f

end DefectTQFT.FRS.TwoPointDisc

end
