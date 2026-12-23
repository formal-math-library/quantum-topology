/-
The essential curves of a punctured surface, in terms of homotopy.
-/
import Canon.Lemmas.Skein.Centre.PeripheralCentral
import Canon.Lemmas.Surface.PeripheralAroundLoop
import Canon.Lemmas.Surface.PlaneChartsCurve
import Canon.Surface.CurveGraph

/-!
# Essential curves in terms of homotopy

Masur and Minsky build the curve complex from simple closed curves up to homotopy.  They leave out
the trivial curves, which are homotopic to constant maps, and the peripheral ones, which can be
moved arbitrarily near to a puncture.  `Surface.IsEssentialCurve` speaks of discs instead: the curve
bounds neither a disc nor a disc with one puncture.  On a closed surface less finitely many points
both descriptions agree.

## Main result

* `Checks.EssentialCurve.isEssentialCurve_range_iff`
-/

open Set Metric Topology Surface

namespace Checks.EssentialCurve

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {ι : S → X} {γ : C(Circle, S)}

/-- An open subset of a surface has plane charts. -/
theorem hasPlaneCharts_of_isOpenEmbedding [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    (hι : IsOpenEmbedding ι) : Port.HasPlaneCharts S := fun x => by
  have : Nonempty S := ⟨x⟩
  exact ⟨((hι.toOpenPartialHomeomorph ι).trans (chartAt (EuclideanSpace ℝ (Fin 2)) (ι x))).trans
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph, by simp⟩

/-- A simple closed curve that can be moved arbitrarily near to a puncture bounds a disc with at
most one puncture: it is contractible once the puncture is filled in. -/
theorem boundsDisk_or_isPeripheralLoop [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    (hι : IsOpenEmbedding ι) (hfin : (range ι)ᶜ.Finite) (hγ : IsEmbedding γ) {v : X}
    (hv : v ∉ range ι)
    (h : ∀ U ∈ 𝓝 v, ∃ δ : C(Circle, S), γ.Homotopic δ ∧ ∀ z, ι (δ z) ∈ U) :
    BoundsDisk (range γ) ∨ IsPeripheralLoop (range γ) := by
  -- the surface with the puncture `v` filled in
  let T : Set X := insert v (range ι)
  have hT : IsOpen T := by
    rw [← isClosed_compl_iff]
    exact (hfin.subset (compl_subset_compl.2 (subset_insert _ _))).isClosed
  let j : C(S, T) := ⟨fun x => ⟨ι x, .inr (mem_range_self x)⟩, hι.continuous.subtype_mk _⟩
  have hj : IsEmbedding j := IsEmbedding.of_comp j.continuous continuous_subtype_val hι.isEmbedding
  -- a disc of this surface around `v`, and a curve in it
  let e := (chartAt (EuclideanSpace ℝ (Fin 2)) v).restrOpen T hT
  have hve : v ∈ e.source := ⟨mem_chart_source _ v, mem_insert _ _⟩
  obtain ⟨r, hr, hre⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hve)
  obtain ⟨δ, hδ, hU⟩ := h (e.source ∩ e ⁻¹' ball (e v) r)
    ((e.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hve, mem_ball_self hr⟩)
  have hjn : (j.comp γ).Nullhomotopic := by
    have : ContractibleSpace (ball (e v) r) :=
      (convex_ball (e v) r).contractibleSpace ⟨_, mem_ball_self hr⟩
    let k : C(ball (e v) r, T) := ⟨fun y => ⟨e.symm y, (e.map_target (hre y.2)).2⟩,
      (e.continuousOn_symm.comp_continuous continuous_subtype_val fun y => hre y.2).subtype_mk _⟩
    let δ' : C(Circle, ball (e v) r) := ⟨fun z => ⟨e (ι (δ z)), (hU z).2⟩,
      (e.continuousOn.comp_continuous (hι.continuous.comp δ.continuous)
        fun z => (hU z).1).subtype_mk _⟩
    have hk : k.comp δ' = j.comp δ := ContinuousMap.ext fun z => Subtype.ext (e.left_inv (hU z).1)
    obtain ⟨y, hy⟩ := (Circle.nullhomotopic_of_contractibleSpace δ').comp_right k
    exact ⟨y, ((ContinuousMap.Homotopic.refl j).comp hδ).trans (hk ▸ hy)⟩
  obtain ⟨g, hg, hgC⟩ := IsContractibleCurve.boundsDisk_of_hasPlaneCharts
    (hasPlaneCharts_of_isOpenEmbedding hT.isOpenEmbedding_subtypeVal)
    ⟨j.comp γ, hj.comp hγ, rfl, hjn⟩
  have hf : IsEmbedding fun z => (g z : X) := IsEmbedding.subtypeVal.comp hg
  have hfC : (fun z => (g z : X)) '' {z | ‖(z : ℂ)‖ = 1} = ι '' range γ := by
    rw [← image_image, hgC, ← range_comp, ← range_comp]
    rfl
  by_cases hvg : v ∈ range fun z => (g z : X)
  · refine .inr (IsPeripheralLoopAround.isPeripheralLoop hι.isEmbedding
      (isPeripheralLoopAround_iff.2 ⟨fun ⟨x, _, hx⟩ => hv ⟨x, hx⟩, _, hf, hfC, ?_⟩))
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hvg, hv⟩)
    rintro _ ⟨⟨z, rfl⟩, hz⟩
    exact (g z).2.resolve_right hz
  · have hmem : ∀ z, ∃ x, ι x = g z := fun z => (g z).2.resolve_left fun h => hvg ⟨z, h⟩
    choose g' hg' using hmem
    have hcomp : ι ∘ g' = fun z => (g z : X) := funext hg'
    refine .inl ⟨g', IsEmbedding.of_comp
      (hι.isEmbedding.continuous_iff.2 (hcomp ▸ hf.continuous)) hι.continuous (hcomp ▸ hf),
      hι.injective.image_injective ?_⟩
    rw [← hfC, ← hcomp, image_comp]

/-- A peripheral loop can be moved arbitrarily near to some puncture. -/
theorem exists_homotopic_of_isPeripheralLoop [CompactSpace X] [T2Space X] (hι : IsOpenEmbedding ι)
    (hfin : (range ι)ᶜ.Finite) (h : IsPeripheralLoop (range γ)) :
    ∃ v ∉ range ι, ∀ U ∈ 𝓝 v, ∃ δ : C(Circle, S), γ.Homotopic δ ∧ ∀ z, ι (δ z) ∈ U := by
  obtain ⟨f, hf, hfC⟩ := h
  obtain ⟨v, hv, hfv⟩ := exists_forall_mem_nhds_exists_forall_norm_lt hι hfin hf
  refine ⟨v, hv, fun U hU => ?_⟩
  obtain ⟨r, hr, hfr⟩ := hfv U hU
  -- the curve in the punctured disc
  have hmem : ∀ z, γ z ∈ range f := fun z =>
    image_subset_range _ _ (hfC.symm.subset (mem_range_self z))
  let σ : Circle → ↥(closedBall (0 : ℂ) 1 \ {0}) := fun z =>
    hf.isEmbedding.toHomeomorph.symm ⟨γ z, hmem z⟩
  have hσc : Continuous σ :=
    hf.isEmbedding.toHomeomorph.symm.continuous.comp (γ.continuous.subtype_mk _)
  have hfσ : ∀ z, f (σ z) = γ z := fun z => congrArg Subtype.val
    (hf.isEmbedding.toHomeomorph.apply_symm_apply ⟨γ z, hmem z⟩)
  have hσ1 : ∀ z, ‖(σ z : ℂ)‖ = 1 := fun z => by
    obtain ⟨w, hw, hwz⟩ := hfC.symm.subset (mem_range_self z)
    rwa [hf.injective ((hfσ z).trans hwz.symm)]
  -- shrink it radially
  let s : ℝ := min (r / 2) 1
  have hs : 0 < s := lt_min (half_pos hr) one_pos
  let c : unitInterval → ℝ := fun t => 1 - t + t * s
  have hc : ∀ t, 0 < c t ∧ c t ≤ 1 := fun t => by
    have h1 : s ≤ 1 := min_le_right _ _
    constructor <;> nlinarith [t.2.1, t.2.2]
  let p : unitInterval × Circle → ↥(closedBall (0 : ℂ) 1 \ {0}) := fun q =>
    ⟨c q.1 * σ q.2, by
      rw [mem_closedBall_zero_iff, norm_mul, hσ1, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hc _).1.le]
      exact (hc _).2, mul_ne_zero (Complex.ofReal_ne_zero.2 (hc _).1.ne') (σ q.2).2.2⟩
  have hpc : Continuous p := Continuous.subtype_mk (by fun_prop) _
  refine ⟨⟨fun z => f (p (1, z)), by fun_prop⟩, ⟨{
      toFun := fun q => f (p q)
      continuous_toFun := hf.continuous.comp hpc
      map_zero_left := fun z => by
        rw [← hfσ]
        exact congrArg f (Subtype.ext (by simp [p, c]))
      map_one_left := fun _ => rfl }⟩, fun z => hfr _ ?_⟩
  have h1 : ‖(p (1, z) : ℂ)‖ = s := by
    simp [p, c, hσ1, abs_of_pos hs]
  exact h1 ▸ (min_le_left _ _).trans_lt (half_lt_self hr)

/-- **Essential curves in terms of homotopy.**  Let `ι` embed `S` in a closed surface, with finitely
many points missing, the punctures.  A simple closed curve of `S` is essential exactly when it is
neither null-homotopic nor homotopic to curves arbitrarily near to a puncture. -/
theorem isEssentialCurve_range_iff [CompactSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] (hι : IsOpenEmbedding ι) (hfin : (range ι)ᶜ.Finite)
    (hγ : IsEmbedding γ) :
    IsEssentialCurve (range γ) ↔ ¬ γ.Nullhomotopic ∧
      ¬ ∃ v ∉ range ι, ∀ U ∈ 𝓝 v, ∃ δ : C(Circle, S), γ.Homotopic δ ∧ ∀ z, ι (δ z) ∈ U := by
  have : T2Space S := hι.isEmbedding.t2Space
  constructor
  · rintro ⟨-, hd, hp⟩
    exact ⟨fun hn => hd (IsContractibleCurve.boundsDisk_of_hasPlaneCharts
      (hasPlaneCharts_of_isOpenEmbedding hι) ⟨γ, hγ, rfl, hn⟩), fun ⟨_, hv, h⟩ =>
      (boundsDisk_or_isPeripheralLoop hι hfin hγ hv h).elim hd hp⟩
  · rintro ⟨hn, hp⟩
    exact ⟨⟨γ, hγ, rfl⟩, fun hd => hn (((isContractibleCurve_iff_forall_parametrisation _).1
      hd.isContractibleCurve).2 γ hγ rfl), fun h =>
      hp (exists_homotopic_of_isPeripheralLoop hι hfin h)⟩

end Checks.EssentialCurve
