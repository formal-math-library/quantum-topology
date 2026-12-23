import Canon.Lemmas.DefectTQFT.SmoothBord.Smoothing.Local
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smoothing barycentric coordinates near a closed set

Local smooth approximations of the barycentric coordinates of a `C¹` triangulation are joined by a
partition of unity.  As its functions are chosen first, and the approximations are as close as one
likes, the sum still grows as the coordinates do in the directions of those which are not small.

## Main results

* `TriangulationB.IsOfClass.exists_smoothing`: the smooth approximations.
-/

open Set Filter Topology Metric AbstractSimplicialComplex
open DefectTQFT (coordinates)
open FieldTheoryResults.Orbifold (continuous_coordinates mem_simplex_iff)
open scoped Manifold ContDiff

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] {T : TriangulationB M}

/-- The coordinates that are at least `ε` at points near `x` do not vanish at `x`. -/
theorem eventually_coordinates_lt (x : M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ v, coordinates T x v = 0 → coordinates T y v < ε :=
  eventually_all.2 fun v => by
    by_cases hv : coordinates T x v = 0
    · exact ((((continuous_apply v).comp continuous_coordinates).tendsto x).eventually_lt_const
        (by simpa [hv] using hε)).mono fun y hy _ => hy
    · exact Eventually.of_forall fun _ h => absurd h hv

/-- A triangulated space is compact. -/
theorem compactSpace (T : TriangulationB M) : CompactSpace M :=
  @Homeomorph.compactSpace _ _ _ _ T.complex.compactSpace_realization T.toHomeomorph

/-- Outside an open set that contains the simplices of `B` the sums of the coordinates of the other
vertices are bounded below. -/
theorem exists_forall_le_sum_compl {B : Set (Finset (Fin T.numVertices))} {U : Set M}
    (hU : IsOpen U) (hBU : ⋃ s ∈ B, T.simplex s ⊆ U) :
    ∃ d > 0, ∀ s ∈ B, ∀ x ∉ U, d ≤ ∑ v ∈ sᶜ, coordinates T x v := by
  have := T.compactSpace
  have h1 (s : Finset (Fin T.numVertices)) :
      ∃ d > 0, s ∈ B → ∀ x ∈ Uᶜ, d ≤ ∑ v ∈ sᶜ, coordinates T x v := by
    by_cases hs : s ∈ B
    · obtain ⟨d, hd, h⟩ := hU.isClosed_compl.isCompact.exists_forall_le' (continuous_finsetSum sᶜ
        fun v _ => (continuous_apply v).comp (continuous_coordinates (T := T))).continuousOn
        fun x hx => by
          obtain ⟨t, -, ht⟩ := exists_coordinates_mem (T := T) x
          refine (Finset.sum_nonneg fun v _ => ht.1.1 v).lt_of_ne' fun h => hx (hBU (mem_biUnion hs
            (mem_simplex_iff.2 ⟨ht.1, fun v hv => ?_⟩)))
          exact (Finset.sum_eq_zero_iff_of_nonneg fun v _ => ht.1.1 v).1 h v (Finset.mem_compl.2 hv)
      exact ⟨d, hd, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hs⟩
  choose d hd0 hd using h1
  obtain ⟨s₀, h⟩ := Finite.exists_min d
  exact ⟨d s₀, hd0 s₀, fun s hs x hx => (h s).trans (hd s hs x hx)⟩

variable [ChartedSpace H M]

/-- A smooth function is Lipschitz, with one constant, with respect to the coordinates which are not
small. -/
theorem IsOfClass.exists_forall_eventually_abs_sub_le [IsManifold I 1 M] (hT : T.IsOfClass I 1)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∀ᶠ p in 𝓝 (x, x),
      (∀ v, coordinates T x v < ε → coordinates T p.1 v = coordinates T p.2 v) →
        |f p.1 - f p.2| ≤ C * ‖coordinates T p.1 - coordinates T p.2‖ := by
  have := T.compactSpace
  suffices h : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ (univ : Set M), ∀ᶠ p in 𝓝 (x, x),
      (∀ v, coordinates T x v < ε → coordinates T p.1 v = coordinates T p.2 v) →
        |f p.1 - f p.2| ≤ C * ‖coordinates T p.1 - coordinates T p.2‖ by
    simpa using h
  refine isCompact_univ.induction_on ⟨0, le_rfl, by simp⟩ ?_ ?_ fun x _ => ?_
  · exact fun s t hst ⟨C, hC, h⟩ => ⟨C, hC, fun x hx => h x (hst hx)⟩
  · rintro s t ⟨C, hC, h⟩ ⟨C', hC', h'⟩
    refine ⟨max C C', hC.trans (le_max_left _ _), fun x hx => ?_⟩
    rcases hx with hx | hx
    · exact (h x hx).mono fun p hp hd => (hp hd).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact (h' x hx).mono fun p hp hd => (hp hd).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · obtain ⟨L, hL⟩ := hT.exists_forall_eventually_norm_sub_le (hf x)
    have h := hL 1 one_pos
    rw [nhds_prod_eq, eventually_prod_self_iff'] at h
    obtain ⟨W, hW, hWL⟩ := h
    rw [nhdsWithin_univ]
    refine ⟨_, inter_mem (interior_mem_nhds.2 hW) (eventually_coordinates_lt (T := T) x hε),
      ‖L‖ + 1, by positivity, fun y hy => ?_⟩
    have hyW := mem_interior_iff_mem_nhds.1 hy.1
    filter_upwards [prod_mem_nhds hyW hyW] with p hp hd
    have h1 := hWL _ hp.1 _ hp.2 fun v hv => hd v (hy.2 v hv)
    have h2 := L.le_opNorm (coordinates T p.1 - coordinates T p.2)
    have h3 := norm_le_norm_sub_add (f p.1 - f p.2) (L (coordinates T p.1 - coordinates T p.2))
    rw [← Real.norm_eq_abs]
    linarith

/-- **Smoothing of barycentric coordinates** near a closed set of interior points: smooth functions
approximate the coordinates of a `C¹` triangulation, as closely as one likes, such that the error
changes slowly in the directions of the coordinates which are not small. -/
theorem IsOfClass.exists_smoothing [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    (hT : T.IsOfClass I 1) {K : Set M} (hK : IsClosed K) (hKI : ∀ x ∈ K, I.IsInteriorPoint x)
    {ε δ η : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ l : M → Fin T.numVertices → ℝ, ∀ x ∈ K,
      ContMDiffAt I 𝓘(ℝ, Fin T.numVertices → ℝ) ∞ l x ∧ ‖l x - coordinates T x‖ ≤ δ ∧
      ∀ᶠ p in 𝓝 (x, x), (∀ v, coordinates T x v < ε → coordinates T p.1 v = coordinates T p.2 v) →
        ‖l p.1 - l p.2 - (coordinates T p.1 - coordinates T p.2)‖ ≤
          η * ‖coordinates T p.1 - coordinates T p.2‖ := by
  classical
  have := T.compactSpace
  choose! U hU hUl using fun x (hx : x ∈ K) => hT.exists_local_smoothing (hKI x hx) (half_pos hη)
  let V : M → Set M := fun x =>
    interior (U x ∩ {y | ∀ v, coordinates T x v = 0 → coordinates T y v < ε})
  obtain ⟨t, ht, hKt⟩ := hK.isCompact.elim_nhds_subcover V fun x hx =>
    interior_mem_nhds.2 (inter_mem (hU x hx) (eventually_coordinates_lt x hε))
  let W : Option t → Set M := fun i => i.elim Kᶜ fun x => V x
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ W
    (by rintro (_ | x); exacts [hK.isOpen_compl, isOpen_interior]) fun y _ => by
      by_cases hy : y ∈ K
      · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hKt hy)
        exact mem_iUnion.2 ⟨some ⟨x, hx⟩, hyx⟩
      · exact mem_iUnion.2 ⟨none, hy⟩
  choose C hC0 hC using fun x : t =>
    hT.exists_forall_eventually_abs_sub_le ((f (some x)).contMDiff.of_le (by simp)) hε
  have hCsum : 0 ≤ ∑ x, C x := Finset.sum_nonneg fun x _ => hC0 x
  obtain ⟨δ₁, hδ₁, hδ₁δ, hδ₁η⟩ : ∃ δ₁ > 0, δ₁ ≤ δ ∧ (∑ x, C x) * δ₁ ≤ η / 2 :=
    ⟨min δ (η / 2 / (∑ x, C x + 1)), lt_min hδ (by positivity), min_le_left _ _,
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hCsum).trans (by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith)⟩
  choose l hl1 hl2 hl3 using fun x : t => hUl x (ht x x.2) δ₁ hδ₁
  refine ⟨fun y => ∑ x, f (some x) y • l x y, fun y hy => ?_⟩
  -- near `y` the functions of the partition with `l` add up to one
  have hsum : ∀ᶠ z in 𝓝 y, ∑ x, f (some x) z = 1 := by
    have h0 : ∀ᶠ z in 𝓝 y, f none z = 0 :=
      notMem_tsupport_iff_eventuallyEq.1 fun h => hf none h hy
    filter_upwards [h0] with z hz
    have := f.sum_eq_one (mem_univ z)
    rwa [finsum_eq_sum_of_fintype, Fintype.sum_option, hz, zero_add] at this
  have hcase : ∀ x : t, V x ∈ 𝓝 y ∨ ∀ᶠ z in 𝓝 y, f (some x) z = 0 := fun x => by
    by_cases h : y ∈ tsupport (f (some x))
    · exact Or.inl (isOpen_interior.mem_nhds (hf (some x) h))
    · exact Or.inr (notMem_tsupport_iff_eventuallyEq.1 h)
  refine ⟨contMDiffAt_finsetSum fun x _ => ?_, ?_, ?_⟩
  · rcases hcase x with hx | hx
    · exact (f (some x)).contMDiff.contMDiffAt.smul ((hl1 x).contMDiffAt
        (mem_of_superset hx (interior_subset.trans inter_subset_left)))
    · exact (contMDiffAt_const (c := (0 : Fin T.numVertices → ℝ))).congr_of_eventuallyEq
        (hx.mono fun z hz => by simp only [hz, zero_smul])
  · have h1 : ∑ x, f (some x) y • l x y - coordinates T y =
        ∑ x, f (some x) y • (l x y - coordinates T y) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum.self_of_nhds, one_smul]
    rw [h1]
    refine (norm_sum_le_of_le _ (n := fun x => f (some x) y * δ) fun x _ => ?_).trans_eq (by
      rw [← Finset.sum_mul, hsum.self_of_nhds, one_mul])
    rw [norm_smul, Real.norm_of_nonneg (f.nonneg _ _)]
    rcases hcase x with hx | hx
    · exact mul_le_mul_of_nonneg_left ((hl2 x y (interior_subset (mem_of_mem_nhds hx)).1).trans
        hδ₁δ) (f.nonneg _ _)
    · simp [hx.self_of_nhds]
  · have hpair : ∀ {P : M → Prop}, (∀ᶠ z in 𝓝 y, P z) → ∀ᶠ p in 𝓝 (y, y), P p.1 ∧ P p.2 :=
      fun h => (continuous_fst.continuousAt.eventually h).and
        (continuous_snd.continuousAt.eventually h)
    have hx : ∀ᶠ p in 𝓝 (y, y), ∀ x : t,
        (∀ v, coordinates T y v < ε → coordinates T p.1 v = coordinates T p.2 v) →
          ‖f (some x) p.1 • (l x p.1 - l x p.2 - (coordinates T p.1 - coordinates T p.2)) +
            (f (some x) p.1 - f (some x) p.2) • (l x p.2 - coordinates T p.2)‖ ≤
            f (some x) p.1 * (η / 2 * ‖coordinates T p.1 - coordinates T p.2‖) +
              C x * δ₁ * ‖coordinates T p.1 - coordinates T p.2‖ := eventually_all.2 fun x => by
      rcases hcase x with hx | hx
      · filter_upwards [hpair hx, hC x y] with p hp hpC hd
        have h1 := interior_subset hp.1
        have h2 := interior_subset hp.2
        have h3 := interior_subset (mem_of_mem_nhds hx)
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg (f.nonneg _ _)]
          exact mul_le_mul_of_nonneg_left (hl3 x _ h1.1 _ h2.1 fun v hv => hd v (h3.2 v hv))
            (f.nonneg _ _)
        · rw [norm_smul, mul_right_comm]
          exact mul_le_mul (hpC hd) (hl2 x _ h2.1) (norm_nonneg _)
            (mul_nonneg (hC0 x) (norm_nonneg _))
      · filter_upwards [hpair hx] with p hp _
        rw [hp.1, hp.2, zero_smul, sub_zero, zero_smul, add_zero, norm_zero, zero_mul, zero_add]
        exact mul_nonneg (mul_nonneg (hC0 x) hδ₁.le) (norm_nonneg _)
    filter_upwards [hx, hpair hsum] with p hp hs hd
    have h1 : ∑ x, f (some x) p.1 • l x p.1 - ∑ x, f (some x) p.2 • l x p.2 -
        (coordinates T p.1 - coordinates T p.2) =
        ∑ x, (f (some x) p.1 • (l x p.1 - l x p.2 - (coordinates T p.1 - coordinates T p.2)) +
          (f (some x) p.1 - f (some x) p.2) • (l x p.2 - coordinates T p.2)) := by
      simp only [smul_sub, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_smul, hs.1, hs.2, one_smul]
      abel
    rw [h1]
    refine (norm_sum_le_of_le _ fun x _ => hp x hd).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, hs.1]
    nlinarith [mul_le_mul_of_nonneg_right hδ₁η
      (norm_nonneg (coordinates T p.1 - coordinates T p.2))]

end TriangulationB
