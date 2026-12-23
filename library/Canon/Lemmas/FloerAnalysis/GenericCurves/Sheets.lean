/-
The points of a family of unordered tuples in a surface as functions on small squares.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.Corner
import Canon.Lemmas.SeibergWitten.DiscSurface.Basic
import Mathlib.Analysis.Convex.Measure

/-!
# Sheets over squares

Let the tuples of points of a surface depend continuously on a parameter in a strip, and let the
points of each tuple be different for the parameters in a compact set.  This set is covered by small
squares, over which the points are functions of the parameter in disjoint discs of the surface.

## Main results

* `FloerAnalysis.GenericCurves.exists_discs`: the points as functions of the tuple.
* `FloerAnalysis.GenericCurves.exists_sheets`: the points as functions on small squares.
-/

open Filter Function Manifold MeasureTheory Metric Set
open SeibergWitten.DiscSurface SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff

namespace FloerAnalysis.GenericCurves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ} {z₀ : S}

/-- **Sheets near a tuple** of different points. -/
theorem exists_discs {s₀ : SymmetricProductSpace S g} (hs : (points s₀).Nodup)
    (hz : z₀ ∉ points s₀) : ∃ (φ : Fin g → OpenPartialHomeomorph S ℂ) (c : Fin g → ℂ)
      (r : Fin g → ℝ), (∀ j, φ j ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S ∧
        closedBall (c j) (r j) ⊆ (φ j).target) ∧
      ∀ᶠ s in 𝓝 s₀, z₀ ∉ points s ∧ (points s).Nodup ∧
        (∀ j, s ∈ onePoint (φ j) (c j) (r j) g) ∧
          points s = (Finset.univ : Finset (Fin g)).val.map fun j =>
            (φ j).symm (c j + coordinate (φ j) (c j) (r j) s) := by
  obtain ⟨p, rfl⟩ := isQuotientMap_mk.surjective s₀
  have hp : Injective p := by rwa [points_mk, Multiset.coe_nodup, List.nodup_ofFn] at hs
  have hz' (j : Fin g) : z₀ ≠ p j := fun h => hz (mem_points_mk.2 ⟨j, h.symm⟩)
  obtain ⟨W, hW, hWd⟩ := ((finite_range p).insert z₀).t2_separation
  have hW' : Pairwise (onFun Disjoint fun j => W (p j)) := fun i j hij =>
    hWd (.inr ⟨i, rfl⟩) (.inr ⟨j, rfl⟩) (hp.ne hij)
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin g → OpenPartialHomeomorph S ℂ, ∀ j, φ j = chartAt ℂ (p j) :=
    ⟨_, fun j => rfl⟩
  have hφp (j : Fin g) : p j ∈ (φ j).source := hφ j ▸ mem_chart_source ℂ (p j)
  have hsymm (j : Fin g) : Tendsto (φ j).symm (𝓝 (φ j (p j))) (𝓝 (p j)) := by
    have h1 := ((φ j).continuousAt_symm ((φ j).map_source (hφp j))).tendsto
    rwa [(φ j).left_inv (hφp j)] at h1
  have hr (j : Fin g) := nhds_basis_closedBall.eventually_iff.1
    (((φ j).open_target.eventually_mem ((φ j).map_source (hφp j))).and
      ((hsymm j).eventually ((hW (p j)).2.eventually_mem (hW (p j)).1)))
  choose r hr0 hr using hr
  have hrt (j : Fin g) : closedBall (φ j (p j)) (r j) ⊆ (φ j).target := fun w hw => (hr j hw).1
  refine ⟨φ, fun j => φ j (p j), r,
    fun j => ⟨hφ j ▸ IsManifold.chart_mem_maximalAtlas (p j), hrt j⟩, ?_⟩
  have h1 (j : Fin g) : SymmetricProductSpace.mk p ∈ onePoint (φ j) (φ j (p j)) (r j) g := by
    refine ⟨p j, _, points_mk_eq_cons p j, hφp j, by simpa using hr0 j, fun q hq hqs => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hq
    by_contra! h
    have h1 := (hr j (mem_closedBall_iff_norm.2 h)).2
    rw [(φ j).left_inv hqs] at h1
    exact disjoint_left.1 (hW' (Finset.ne_of_mem_erase (Finset.mem_def.2 hi))) (hW (p i)).1 h1
  filter_upwards [eventually_all.2 fun j => (isOpen_onePoint (hrt j)).eventually_mem (h1 j)]
    with s hs'
  have h2 := mk_symm_add_coordinate hW' (fun j w hw => (hr j hw).2) hs'
  have h3 (j : Fin g) : (φ j).symm (φ j (p j) + coordinate (φ j) (φ j (p j)) (r j) s) ∈ W (p j) :=
    (hr j (by simpa [mem_closedBall_iff_norm] using (symm_add_coordinate_mem (hs' j)).1.le)).2
  have h4 := congrArg points h2.symm
  rw [points_mk, ← Fin.univ_val_map] at h4
  refine ⟨fun h => ?_, ?_, hs', h4⟩
  · rw [h4] at h
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 h
    exact disjoint_left.1 (hWd (.inl rfl) (.inr ⟨j, rfl⟩) (hz' j)) (hW z₀).1 (hj ▸ h3 j)
  · rw [h4]
    refine Finset.univ.nodup.map fun i j hij => ?_
    by_contra h
    exact disjoint_left.1 (hW' h) (h3 i) (hij ▸ h3 j)

/-- **Small squares** which cover a compact set of the plane. -/
private theorem exists_squares {A : Set ℂ} (hA : IsCompact A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (x : Fin n → ℂ) (K : Fin n → Set ℂ),
      (∀ i, x i ∈ A ∧ IsCompact (K i) ∧ K i ⊆ ball (x i) δ) ∧ A ⊆ ⋃ i, K i ∧
      ∀ (B : Set ℂ) (f : ℂ → ℝ), (∀ i, K i ⊆ B) → (∀ ζ, 0 ≤ f ζ) → IntegrableOn f B →
        ∑ i, ∫ ζ in K i, f ζ ≤ ∫ ζ in B, f ζ := by
  have hh : 0 < δ / 4 := by positivity
  let F (z : ℂ) : ℤ × ℤ := (⌊(δ / 4)⁻¹ * z.re⌋, ⌊(δ / 4)⁻¹ * z.im⌋)
  have hF {z w : ℂ} (h : F z = F w) : dist z w ≤ δ / 2 := by
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (congrArg Prod.fst h)
    have h2 := Int.abs_sub_lt_one_of_floor_eq_floor (congrArg Prod.snd h)
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hh), inv_mul_lt_one₀ hh] at h1 h2
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im]
    linarith
  have hFk (k : ℤ × ℤ) : F ⁻¹' {k} =
      ((δ / 4)⁻¹ • Complex.reLm) ⁻¹' Ico (k.1 : ℝ) (k.1 + 1) ∩
        ((δ / 4)⁻¹ • Complex.imLm) ⁻¹' Ico (k.2 : ℝ) (k.2 + 1) := by
    ext z
    simp [F, Prod.ext_iff, Int.floor_eq_iff]
  have hc (k : ℤ × ℤ) : Convex ℝ (F ⁻¹' {k}) :=
    hFk k ▸ ((convex_Ico _ _).linear_preimage _).inter ((convex_Ico _ _).linear_preimage _)
  have hm (k : ℤ × ℤ) : MeasurableSet (F ⁻¹' {k}) := hFk k ▸
    (measurableSet_Ico.preimage (LinearMap.continuous_of_finiteDimensional _).measurable).inter
      (measurableSet_Ico.preimage (LinearMap.continuous_of_finiteDimensional _).measurable)
  have hfin : (F '' A).Finite := by
    obtain ⟨C, hC⟩ := hA.isBounded.subset_closedBall 0
    refine ((finite_Icc ⌊(δ / 4)⁻¹ * -C⌋ ⌊(δ / 4)⁻¹ * C⌋).prod
      (finite_Icc ⌊(δ / 4)⁻¹ * -C⌋ ⌊(δ / 4)⁻¹ * C⌋)).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    have h1 := mem_closedBall_zero_iff.1 (hC hz)
    have h2 := abs_le.1 ((Complex.abs_re_le_norm z).trans h1)
    have h3 := abs_le.1 ((Complex.abs_im_le_norm z).trans h1)
    exact ⟨⟨Int.floor_mono (by gcongr; exact h2.1), Int.floor_mono (by gcongr; exact h2.2)⟩,
      Int.floor_mono (by gcongr; exact h3.1), Int.floor_mono (by gcongr; exact h3.2)⟩
  have := hfin.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (F '' A)
  have hx (i : Fin n) : ∃ x ∈ A, F x = e.symm i := (e.symm i).2
  choose x hxA hx using hx
  have hK (i : Fin n) : closure (F ⁻¹' {(e.symm i : ℤ × ℤ)}) ⊆ closedBall (x i) (δ / 2) :=
    closure_minimal (fun z hz => hF (Eq.trans hz (hx i).symm)) isClosed_closedBall
  refine ⟨n, x, fun i => closure (F ⁻¹' {(e.symm i : ℤ × ℤ)}), fun i => ⟨hxA i,
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (hK i),
      (hK i).trans (closedBall_subset_ball (by linarith))⟩, fun z hz => ?_, fun B f hB hf hfi => ?_⟩
  · exact mem_iUnion.2 ⟨e ⟨F z, z, hz, rfl⟩, subset_closure (by simp)⟩
  · have h1 (i : Fin n) := subset_closure.trans (hB i)
    calc ∑ i, ∫ ζ in closure (F ⁻¹' {(e.symm i : ℤ × ℤ)}), f ζ
        = ∑ i, ∫ ζ in F ⁻¹' {(e.symm i : ℤ × ℤ)}, f ζ := Finset.sum_congr rfl fun i _ =>
          setIntegral_congr_set (closure_ae_eq_of_null_frontier ((hc _).addHaar_frontier volume))
      _ = ∫ ζ in ⋃ i, F ⁻¹' {(e.symm i : ℤ × ℤ)}, f ζ := by
          refine (integral_iUnion_fintype (fun i => hm _) (fun i j hij => ?_)
            fun i => hfi.mono_set (h1 i)).symm
          exact disjoint_left.2 fun z hz hz' =>
            hij (e.symm.injective (Subtype.ext (hz.symm.trans hz')))
      _ ≤ ∫ ζ in B, f ζ := setIntegral_mono_set hfi (.of_forall hf) (iUnion_subset h1).eventuallyLE

/-- **The sheets of a family of tuples** over small squares, with a partition of unity. -/
theorem exists_sheets {q : ℂ → SymmetricProductSpace S g}
    (hq : ContinuousOn q (verticalStrip 0 1)) {A : Set ℂ} (hA : IsCompact A)
    (hAq : ∀ ζ ∈ A, ζ ∈ verticalStrip 0 1 ∧ (points (q ζ)).Nodup ∧ z₀ ∉ points (q ζ)) :
    ∃ (n : ℕ) (U K : Fin n → Set ℂ) (χ : Fin n → ℂ → ℝ)
      (φ : Fin n → Fin g → OpenPartialHomeomorph S ℂ) (c : Fin n → Fin g → ℂ)
      (r : Fin n → Fin g → ℝ),
      (∀ i, IsOpen (U i) ∧ IsCompact (K i) ∧ K i ⊆ U i ∧ IsPlaneTest (U i) (χ i)) ∧
      A ⊆ ⋃ i, K i ∧ (∀ ζ ∈ A, ∑ i, χ i ζ = 1) ∧
      (∀ f : ℂ → ℝ, (∀ ζ, 0 ≤ f ζ) → IntegrableOn f (verticalStrip 0 1) →
        ∑ i, ∫ ζ in K i, f ζ ≤ ∫ ζ in verticalStrip 0 1, f ζ) ∧
      ∀ i, (∀ j, φ i j ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S ∧
          closedBall (c i j) (r i j) ⊆ (φ i j).target) ∧
        ∀ ζ ∈ U i, ζ ∈ verticalStrip 0 1 ∧ z₀ ∉ points (q ζ) ∧ (points (q ζ)).Nodup ∧
          (∀ j, q ζ ∈ onePoint (φ i j) (c i j) (r i j) g) ∧
          points (q ζ) = (Finset.univ : Finset (Fin g)).val.map fun j =>
            (φ i j).symm (c i j + coordinate (φ i j) (c i j) (r i j) (q ζ)) := by
  have h1 (ζ : A) := exists_discs (hAq ζ ζ.2).2.1 (hAq ζ ζ.2).2.2
  choose φ c r hφ h1 using h1
  have hs : IsOpen (verticalStrip 0 1) := isOpen_Ioo.preimage Complex.continuous_re
  have h2 (ζ : A) := _root_.eventually_nhds_iff.1 <| (hs.eventually_mem (hAq ζ ζ.2).1).and <|
    (hq.continuousAt (hs.mem_nhds (hAq ζ ζ.2).1)).eventually (h1 ζ)
  choose W hW using h2
  obtain ⟨δ, hδ, hδW⟩ := lebesgue_number_lemma_of_metric hA (fun ζ => (hW ζ).2.1)
    fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, (hW ⟨z, hz⟩).2.2⟩
  obtain ⟨n, x, K, hK, hAK, hint⟩ := exists_squares hA hδ
  choose w hw using fun i => hδW (x i) (hK i).1
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) hA.isClosed
    (fun i => ball (x i) δ) (fun i => isOpen_ball) (hAK.trans (iUnion_mono fun i => (hK i).2.2))
  refine ⟨n, fun i => ball (x i) δ, K, fun i => χ i, fun i => φ (w i), fun i => c (w i),
    fun i => r (w i), fun i => ⟨isOpen_ball, (hK i).2.1, (hK i).2.2, (χ i).contMDiff.contDiff,
      (isCompact_closedBall (x i) δ).of_isClosed_subset (isClosed_tsupport _)
        ((hχ i).trans ball_subset_closedBall), hχ i⟩, hAK, fun ζ hζ => ?_,
    fun f => hint _ f fun i z hz => ((hW (w i)).1 z (hw i ((hK i).2.2 hz))).1,
    fun i => ⟨hφ (w i), fun ζ hζ => (hW (w i)).1 ζ (hw i hζ)⟩⟩
  rw [← finsum_eq_sum_of_fintype]
  exact χ.sum_eq_one hζ

end FloerAnalysis.GenericCurves
