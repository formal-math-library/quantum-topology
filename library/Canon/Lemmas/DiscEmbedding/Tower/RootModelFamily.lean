/-
The embedded models of finitely many disjoint first stages, together.
-/
import Canon.Lemmas.DiscEmbedding.Tower.RootModels

/-!
# The embedded models of a family of first stages

Let finitely many disjoint first stages in the interior have frames, planar data for all small
thicknesses, and discs that are near their rims one to one, continuous and open.  Let the closed
set `X` meet each stage only on its rim and each disc near its rim only there.  Then there are
models of one small thickness in any neighbourhood of the stages, pairwise disjoint, meeting `X`
only on their rims and reaching no farther over a socket than twice the thickness.

## Main results

* `DiscEmbedding.exists_rootModelFamily`: the models.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

open StageEmbedding StageHandle

theorem topRadius_nil : topRadius [] = 3 / 4 := by norm_num [topRadius, sheetRadius, levelAt]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [T2Space M]
  [IsManifold (𝓡∂ 4) ∞ M]

/-- **The embedded models of a family of first stages.** -/
theorem exists_rootModelFamily {ι : Type} [Finite ι] {n : ι → ℕ} {X : Set M} (hX : IsClosed X)
    {St : ι → Set M} (hStd : Pairwise (Disjoint on St))
    (hSti : ∀ i, St i ⊆ (𝓡∂ 4).interior M)
    {D : ι → ℂ × ℂ → M} {e : ι → ℝ} {C : (Σ i, Fin (n i) × Bool) → ℂ × ℂ → M}
    {c : ι → Bool → ℝ} {φ : ι → Bool → ℝ → ℝ} {N : ι → M × ℂ → M} {κ : ι → ℝ}
    (hF : ∀ i, IsStageFrame (𝓡∂ 4) (D i) (e i) (fun j s => C ⟨i, (j, s)⟩) (c i) (φ i) (St i)
      (N i) (κ i))
    (hDc : ∀ i, ContinuousOn (fun x => D i (x, 0)) {x | 1 - κ i ≤ ‖x‖ ∧ ‖x‖ ≤ 1})
    (hDi : ∀ i, InjOn (fun x => D i (x, 0)) {x | 1 - κ i ≤ ‖x‖ ∧ ‖x‖ ≤ 1})
    (hDo : ∀ i, ∀ x : ℂ, ‖x‖ = 1 → 𝓝 (D i (x, 0)) ≤ map (D i) (𝓝 (x, 0)))
    (hplanar : ∀ i, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∃ (L : Bool → ℝ → ℝ) (β : Fin (n i) → ℝ × ℝ × ℝ → M) (θ : ℂ → M),
        (∀ s, IsTurn (c i s) (φ i s) η (L s)) ∧
        (∀ j, ContinuousOn (β j) SaddleBlock.surface ∧ InjOn (β j) SaddleBlock.surface ∧
          ∀ s t y, |y| ≤ 1 →
            β j (bandPoint L s t y) = C ⟨i, (j, s)⟩ (⟨t, holeLevel s * (η * y)⟩, 0)) ∧
        IsPlanarMap (D i) (St i) (κ i) η β θ)
    (hXSt : ∀ i, ∀ y ∈ X ∩ St i, ∃ x : ℂ, ‖x‖ = 1 ∧ D i (x, 0) = y)
    (hXrim : ∃ a > (0 : ℝ), ∀ i x v,
      D i (x, v) ∈ X → 1 - a ≤ ‖x‖ → ‖x‖ ≤ 1 → ‖v‖ ≤ a → ‖x‖ = 1) :
    ∃ a > (0 : ℝ), ∀ U, IsOpen U → (⋃ i, St i) ⊆ U → ∀ ε₀ > (0 : ℝ),
      ∃ ε ∈ Ioo 0 ε₀, ∃ (η : ℝ) (ψ : ι → ℂ × ℂ → M) (ζ ν : (Σ i, Fin (n i) × Bool) → ℝ),
        (0 < η ∧ η ≤ ε) ∧
        (∀ i, ContinuousOn (ψ i) (blockDom (cellRadius []) (topRadius []) (rootHandle (n i))) ∧
          InjOn (ψ i) (blockDom (cellRadius []) (topRadius []) (rootHandle (n i))) ∧
          MapsTo (ψ i) (blockDom (cellRadius []) (topRadius []) (rootHandle (n i)))
            (U ∩ (𝓡∂ 4).interior M) ∧
          (∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ ≤ topRadius [] → ψ i (z, w) = D i (z, η • w)) ∧
          ∀ y ∈ blockDom (cellRadius []) (topRadius []) (rootHandle (n i)),
            ψ i y ∈ X → ‖y.1‖ = 1) ∧
        (Pairwise fun i j =>
          Disjoint (ψ i '' blockDom (cellRadius []) (topRadius []) (rootHandle (n i)))
            (ψ j '' blockDom (cellRadius []) (topRadius []) (rootHandle (n j)))) ∧
        (∀ s, 0 < ζ s ∧ ζ s * topRadius [] ≤ ε ∧ |ν s| = 1) ∧
        (∀ s t w, ‖w‖ ≤ topRadius [] →
          ψ s.1 (longMap (cellRadius []) (rootHandle (n s.1) s.2) (edgePoint t w)) =
            stateCollar (shiftCircle (C s) ε) (ζ s) t 0 (stageFibre (ν s) w)) ∧
        ∀ s z w, |z.im| ≤ a → ‖w‖ ≤ a →
          C s (z, w) ∈ ⋃ i, ψ i '' blockDom (cellRadius []) (topRadius []) (rootHandle (n i)) →
            w.re ≤ ε := by
  classical
  have hT : topRadius [] = 3 / 4 := topRadius_nil
  -- disjoint open sets about the stages, and the boxes about the rims
  obtain ⟨O, hO, hOd⟩ : ∃ O : ι → Set M, (∀ i, IsOpen (O i) ∧ St i ⊆ O i) ∧
      Pairwise (Disjoint on O) := by
    obtain ⟨s, hs, hsd⟩ := Pairwise.exists_mem_filter_of_disjoint
      (l := fun i => 𝓝ˢ (St i)) fun i j hij => separatedNhds_iff_disjoint.1
        (SeparatedNhds.of_isCompact_isCompact (hF i).isCompact (hF j).isCompact (hStd hij))
    exact ⟨fun i => interior (s i), fun i => ⟨isOpen_interior,
      subset_interior_iff_mem_nhdsSet.2 (hs i)⟩,
      fun i j hij => (hsd hij).mono interior_subset interior_subset⟩
  choose δ hδ _ hCO using fun i => exists_thinImage (hF i) (hO i).1 (hO i).2
  obtain ⟨a₁, ha₁, hXrim⟩ := hXrim
  obtain ⟨a, ⟨ha, haa⟩, ha'⟩ := ((eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds ha₁))).and
      (eventually_all.2 fun i => eventually_nhdsWithin_of_eventually_nhds
        ((eventually_le_nhds (hF i).pos).and (eventually_le_nhds (hδ i)))) :
        ∀ᶠ a in 𝓝[>] (0 : ℝ), _).exists
  let W : ι → Set M := fun i => interior (D i '' {p | |‖p.1‖ - 1| < a ∧ ‖p.2‖ < a})
  have hW : ∀ i, ∀ y ∈ X ∩ St i, y ∈ W i := fun i y hy => by
    obtain ⟨x, hx, rfl⟩ := hXSt i y hy
    have hB : IsOpen {p : ℂ × ℂ | |‖p.1‖ - 1| < a ∧ ‖p.2‖ < a} :=
      (isOpen_lt (continuous_abs.comp (continuous_fst.norm.sub continuous_const))
        continuous_const).inter (isOpen_lt continuous_snd.norm continuous_const)
    exact mem_interior_iff_mem_nhds.2 (hDo i x hx (image_mem_map (hB.mem_nhds
      ⟨by simpa [hx] using ha, by simpa using ha⟩)))
  refine ⟨a, ha, fun U hU hStU ε₀ hε₀ => ?_⟩
  set V : ι → Set M := fun i => U ∩ O i ∩ (𝓡∂ 4).interior M ∩ (X \ W i)ᶜ with hV
  choose η₁ hη₁ _ hmodel using fun i => exists_rootModel (hF i) (hDc i) (hDi i)
    (U := V i)
    (((hU.inter (hO i).1).inter (ModelWithCorners.isOpen_interior (I := 𝓡∂ 4) (M := M) (n := ∞)
      (by simp))).inter (hX.sdiff isOpen_interior).isOpen_compl)
    fun y hy => ⟨⟨⟨hStU (mem_iUnion.2 ⟨i, hy⟩), (hO i).2 hy⟩, hSti i hy⟩,
      fun h => h.2 (hW i y ⟨h.1, hy⟩)⟩
  obtain ⟨η, ⟨hη, hη0⟩, hη'⟩ := ((eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (half_pos hε₀)))).and
      (eventually_all.2 fun i => (eventually_nhdsWithin_of_eventually_nhds
        (eventually_le_nhds (hη₁ i))).and (hplanar i)) : ∀ᶠ η in 𝓝[>] (0 : ℝ), _).exists
  choose L β θ hL hβ hθ using fun i => (hη' i).2
  choose ψ hψc hψi hψV hrim hread hsock hrimx using fun i =>
    hmodel i η hη (hη' i).1 (L i) (β i) (θ i) (hL i) (hβ i) (hθ i)
  have hη0' : 0 < η := hη
  refine ⟨2 * η, ⟨by positivity, by linarith⟩, η / topRadius [], ψ, fun _ => η / topRadius [],
    fun s => e s.1, ⟨by rw [hT]; positivity, by rw [hT]; linarith⟩, fun i => ⟨hψc i, hψi i,
      fun y hy => ⟨(hψV i hy).1.1.1, (hψV i hy).1.2⟩, hrim i, fun y hy hyX => ?_⟩,
    fun i j hij => (hOd hij).mono (fun y ⟨z, hz, he⟩ => he ▸ (hψV i hz).1.1.2)
      (fun y ⟨z, hz, he⟩ => he ▸ (hψV j hz).1.1.2),
    fun s => ⟨by rw [hT]; positivity, by rw [hT]; linarith, (hF s.1).abs_sign⟩,
    fun s t w hw => hread s.1 s.2 t w hw, fun s z w hz hw hm => ?_⟩
  · obtain ⟨⟨x, v⟩, ⟨hx, hv⟩, he⟩ := interior_subset
      (not_not.1 fun h => (hψV i hy).2 ⟨hyX, h⟩ : ψ i y ∈ W i)
    obtain ⟨h1, h2⟩ := hrimx i x v (hx.le.trans (ha' i).1) (hv.le.trans (ha' i).1) y hy he.symm
    exact h2 (hXrim i x v (by rwa [he]) (by linarith [(abs_lt.1 hx).1]) h1 (hv.le.trans haa))
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    obtain ⟨k, j, σ⟩ := s
    obtain rfl : i = k := by_contra fun hik => by
      obtain ⟨y, hy, hye⟩ := hi
      exact disjoint_left.1 (hOd hik) (hye ▸ (hψV i hy).1.1.2)
        (hCO k j σ (z, w) (hz.trans (ha' k).2) (hw.trans (ha' k).2))
    exact hsock i j σ (z, w) (hz.trans (ha' i).1) (hw.trans (ha' i).1) hi

end DiscEmbedding
