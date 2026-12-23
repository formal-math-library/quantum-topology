/-
The number of common points of two surfaces is invariant under homotopy.
-/
import Canon.Lemmas.EmbeddedContact.Index.Difference
import Canon.Lemmas.Manifold.SignedZeros.Homotopy

/-!
# Intersection numbers and homotopies

Two surfaces in `ℝ × M` whose common points, in an open set of pairs of points, form a compact set
have an intersection number there, also if they are only continuous.  It is the number of zeros of
their difference.  For transverse smooth surfaces it is the number of common points, with signs, and
it does not change along homotopies whose common points form a compact set.

## Main definitions

* `EmbeddedContact.HasIntersectionNumber α Ω g g' n`: the surfaces `g` and `g'` meet `n` times at
  the pairs of points in `Ω`.

## Main results

* `EmbeddedContact.hasIntersectionNumber_of_transverse`: transverse common points are counted with
  their signs.
* `EmbeddedContact.HasIntersectionNumber.of_homotopy`: homotopy invariance.
* `EmbeddedContact.HasIntersectionNumber.unique`: there is just one intersection number.
* `EmbeddedContact.intersectionCount_eq_of_homotopy`: the number of transverse common points does
  not change along a homotopy.
-/

open Filter Manifold3 Set SignedZeros Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [TopologicalSpace D'] [ChartedSpace ℂ D']
  {Δ : ℝ × M → ℝ × M → ℂ × ℂ} {Ω Ω' : Set (D × D')} {g : D → ℝ × M} {g' : D' → ℝ × M} {n n' : ℤ}

/-- The pairs of points of `ℝ × M` near which `Δ` vanishes only at equal points. -/
def detected (Δ : ℝ × M → ℝ × M → ℂ × ℂ) : Set ((ℝ × M) × ℝ × M) :=
  interior {q | Δ q.1 q.2 = 0 → q.1 = q.2}

variable (α) in
/-- The surfaces `g` and `g'` have the *intersection number* `n` in the open set `Ω` of pairs of
points: there their difference has `n` zeros. -/
def HasIntersectionNumber (Ω : Set (D × D')) (g : D → ℝ × M) (g' : D' → ℝ × M) (n : ℤ) : Prop :=
  ∀ Δ : ℝ × M → ℝ × M → ℂ × ℂ, IsDifference α Δ → HasZeroNumber pairChart
    {r ∈ Ω | (g r.1, g' r.2) ∈ detected Δ} (fun r => Δ (g r.1) (g' r.2)) n

/-- Common points are the zeros of the difference. -/
theorem IsDifference.mem_detected_and_eq_zero_iff (hΔ : IsDifference α Δ) {q q' : ℝ × M} :
    (q, q') ∈ detected Δ ∧ Δ q q' = 0 ↔ q = q' := by
  refine ⟨fun h => interior_subset h.1 h.2, ?_⟩
  rintro rfl
  exact ⟨subset_interior_iff_mem_nhdsSet.2 hΔ.eventually_eq rfl, hΔ.self q⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [ChartedSpace ℂ D]
  [ChartedSpace ℂ D'] in
/-- The pairs in `Ω` with detected images form an open set. -/
theorem isOpen_detected (hΩ : IsOpen Ω) (hg : ContinuousOn (fun r : D × D' => (g r.1, g' r.2)) Ω) :
    IsOpen {r ∈ Ω | (g r.1, g' r.2) ∈ detected Δ} :=
  hg.isOpen_inter_preimage hΩ isOpen_interior

/-- The difference of continuous surfaces is continuous. -/
theorem IsDifference.continuousOn (hΔ : IsDifference α Δ) {X : Type*} [TopologicalSpace X]
    {f f' : X → ℝ × M} {S : Set X} (hf : ContinuousOn (fun x => (f x, f' x)) S) :
    ContinuousOn (fun x => Δ (f x) (f' x)) S :=
  hΔ.contMDiff.continuous.comp_continuousOn hf

/-- Pairs of points that are not common do not matter. -/
theorem HasIntersectionNumber.mono (h : HasIntersectionNumber α Ω g g' n) (hΩ : Ω ⊆ Ω')
    (h' : ∀ r ∈ Ω', g r.1 = g' r.2 → r ∈ Ω) : HasIntersectionNumber α Ω' g g' n := by
  intro Δ hΔ
  exact (h Δ hΔ).mono (fun x hx => ⟨hΩ hx.1, hx.2⟩) fun x hx h0 =>
    ⟨h' x hx.1 (hΔ.mem_detected_and_eq_zero_iff.1 ⟨hx.2, h0⟩), hx.2⟩

/-- The intersection number depends on the surfaces over `Ω` only. -/
theorem HasIntersectionNumber.congr (h : HasIntersectionNumber α Ω g g' n) {f : D → ℝ × M}
    {f' : D' → ℝ × M} (hf : ∀ r ∈ Ω, g r.1 = f r.1) (hf' : ∀ r ∈ Ω, g' r.2 = f' r.2) :
    HasIntersectionNumber α Ω f f' n := by
  intro Δ hΔ
  obtain ⟨K, ε, hK, hKV, hz, hε, hn⟩ := h Δ hΔ
  refine ⟨K, ε, hK, fun x hx => ⟨(hKV hx).1, ?_⟩, fun x hx h0 => hz x ⟨hx.1, ?_⟩ ?_, hε,
    fun G hG hGr hGf => hn G hG hGr fun x hx => ?_⟩
  · rw [← hf x (hKV hx).1, ← hf' x (hKV hx).1]
    exact (hKV hx).2
  · rw [hf x hx.1, hf' x hx.1]
    exact hx.2
  · change Δ (g x.1) (g' x.2) = 0
    rw [hf x hx.1, hf' x hx.1]
    exact h0
  · change ‖G x - Δ (g x.1) (g' x.2)‖ < ε
    rw [hf x (hKV hx).1, hf' x (hKV hx).1]
    exact hGf x hx

variable [T2Space D] [T2Space D'] {G : ℝ → D → ℝ × M} {H : ℝ → D' → ℝ × M} {U : Set D} {U' : Set D'}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [ChartedSpace ℂ D]
  [ChartedSpace ℂ D'] in
/-- The common points along a homotopy, over a compact set with none on its border. -/
theorem isCompact_common [T2Space M] (hG : ContinuousOn (fun q : ℝ × D => G q.1 q.2) (Icc 0 1 ×ˢ U))
    (hH : ContinuousOn (fun q : ℝ × D' => H q.1 q.2) (Icc 0 1 ×ˢ U')) {C : Set (D × D')}
    (hC : IsCompact C) (hCU : C ⊆ U ×ˢ U')
    (hint : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r ∈ C, G t r.1 = H t r.2 → r ∈ interior C) :
    IsCompact {q : ℝ × D × D' | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ interior C ∧
      G q.1 q.2.1 = H q.1 q.2.2} := by
  have h1 : IsClosed {q ∈ Icc (0 : ℝ) 1 ×ˢ C | G q.1 q.2.1 = H q.1 q.2.2} :=
    (isCompact_Icc.prod hC).isClosed.isClosed_eq
      (hG.comp (f := fun q : ℝ × D × D' => (q.1, q.2.1)) (by fun_prop) fun q hq =>
        ⟨hq.1, (hCU hq.2).1⟩)
      (hH.comp (f := fun q : ℝ × D × D' => (q.1, q.2.2)) (by fun_prop) fun q hq =>
        ⟨hq.1, (hCU hq.2).2⟩)
  convert (isCompact_Icc.prod hC).of_isClosed_subset h1 fun q hq => hq.1 using 1
  exact ext fun q => ⟨fun h => ⟨⟨h.1, interior_subset h.2.1⟩, h.2.2⟩,
    fun h => ⟨h.1.1, hint q.1 h.1.1 q.2 h.1.2 h.2, h.2⟩⟩

variable [IsManifold 𝓘(ℂ) ω D] [IsManifold 𝓘(ℂ) ω D']

omit [T2Space D] [T2Space D'] in
/-- The charts of a product of two surfaces are oriented. -/
theorem isOrientedAtlas_pairChart : IsOrientedAtlas (pairChart : D × D' → _) :=
  isOrientedAtlas_chartAt.prod isOrientedAtlas_chartAt

/-- **Transverse common points** are counted with their signs. -/
theorem hasIntersectionNumber_of_transverse (hΩ : IsOpen Ω)
    (hg : ContinuousOn (fun r : D × D' => (g r.1, g' r.2)) Ω)
    (hc : IsCompact {r ∈ Ω | g r.1 = g' r.2})
    (hs : ∀ r ∈ Ω, g r.1 = g' r.2 →
      (∀ᶠ z in 𝓝 r.1, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g z) ∧
      ∀ᶠ w in 𝓝 r.2, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g' w)
    (htr : TransverseOn α g g' Ω) :
    HasIntersectionNumber α Ω g g' (intersectionCount α g g' Ω) := by
  intro Δ hΔ
  have hz : {r ∈ Ω | (g r.1, g' r.2) ∈ detected Δ} ∩ (fun r => Δ (g r.1) (g' r.2)) ⁻¹' {0} =
      {r ∈ Ω | g r.1 = g' r.2} := by
    ext r
    exact ⟨fun h => ⟨h.1.1, hΔ.mem_detected_and_eq_zero_iff.1 ⟨h.1.2, h.2⟩⟩,
      fun h => ⟨⟨h.1, (hΔ.mem_detected_and_eq_zero_iff.2 h.2).1⟩,
        (hΔ.mem_detected_and_eq_zero_iff.2 h.2).2⟩⟩
  have hsgn : ∀ r ∈ Ω, g r.1 = g' r.2 → jacobianSign pairChart (fun r => Δ (g r.1) (g' r.2)) r =
      intersectionSign α g g' r.1 r.2 := fun r hr h =>
    hΔ.jacobianSign_eq ((hs r hr h).1.self_of_nhds.of_le (by simp))
      ((hs r hr h).2.self_of_nhds.of_le (by simp)) h
  have h1 := isOrientedAtlas_pairChart.hasZeroNumber_of_regular
    (isOpen_detected (Δ := Δ) hΩ hg) (f := fun r => Δ (g r.1) (g' r.2)) (by rwa [hz])
    fun r hr h0 => by
      have h := hΔ.mem_detected_and_eq_zero_iff.1 ⟨hr.2, h0⟩
      refine ⟨?_, by rw [hsgn r hr.1 h]; exact htr r hr.1 h⟩
      filter_upwards [(hs r hr.1 h).1.prod_nhds (hs r hr.1 h).2] with r' hr'
      exact smoothAt_pair (hΔ.contMDiff _) hr'.1 hr'.2
  convert h1 using 1
  rw [count, hz]
  exact finsum_mem_congr rfl fun r hr => (hsgn r hr.1 hr.2).symm

/-- There is just one intersection number. -/
theorem HasIntersectionNumber.unique [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hΩ : IsOpen Ω)
    (hg : ContinuousOn (fun r : D × D' => (g r.1, g' r.2)) Ω)
    (h : HasIntersectionNumber α Ω g g' n) (h' : HasIntersectionNumber α Ω g g' n') : n = n' := by
  obtain ⟨Δ, hΔ⟩ := exists_isDifference hα he
  exact isOrientedAtlas_pairChart.hasZeroNumber_unique (isOpen_detected hΩ hg)
    ((hΔ.continuousOn hg).mono fun r hr => hr.1) (h Δ hΔ) (h' Δ hΔ)

/-- **Homotopy invariance** of the intersection number: it is constant along a homotopy whose common
points form a compact set. -/
theorem HasIntersectionNumber.of_homotopy (hΩ : IsOpen Ω) (hΩU : Ω ⊆ U ×ˢ U')
    (hG : ContinuousOn (fun q : ℝ × D => G q.1 q.2) (Icc 0 1 ×ˢ U))
    (hH : ContinuousOn (fun q : ℝ × D' => H q.1 q.2) (Icc 0 1 ×ˢ U'))
    (hc : IsCompact {q : ℝ × D × D' | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Ω ∧ G q.1 q.2.1 = H q.1 q.2.2})
    (h : HasIntersectionNumber α Ω (G 0) (H 0) n) : HasIntersectionNumber α Ω (G 1) (H 1) n := by
  intro Δ hΔ
  let θ : ℝ → ℝ := fun t => projIcc (0 : ℝ) 1 zero_le_one t
  have hθ : Continuous θ := continuous_subtype_val.comp continuous_projIcc
  have hθt : ∀ t ∈ Icc (0 : ℝ) 1, θ t = t := fun t ht => by
    simp only [θ, projIcc_of_mem _ ht]
  have hcont : ContinuousOn (fun q : ℝ × D × D' => (G (θ q.1) q.2.1, H (θ q.1) q.2.2))
      (univ ×ˢ Ω) :=
    (hG.comp (f := fun q : ℝ × D × D' => (θ q.1, q.2.1)) (by fun_prop) fun q hq =>
      ⟨(projIcc (0 : ℝ) 1 zero_le_one q.1).2, (hΩU hq.2).1⟩).prodMk
    (hH.comp (f := fun q : ℝ × D × D' => (θ q.1, q.2.2)) (by fun_prop) fun q hq =>
      ⟨(projIcc (0 : ℝ) 1 zero_le_one q.1).2, (hΩU hq.2).2⟩)
  let Λ : Set (ℝ × D × D') :=
    {q ∈ univ ×ˢ Ω | (G (θ q.1) q.2.1, H (θ q.1) q.2.2) ∈ detected Δ}
  have hz : {q ∈ Λ | q.1 ∈ Icc (0 : ℝ) 1 ∧ Δ (G (θ q.1) q.2.1) (H (θ q.1) q.2.2) = 0} =
      {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Ω ∧ G q.1 q.2.1 = H q.1 q.2.2} := by
    ext q
    constructor
    · rintro ⟨⟨hq, hd⟩, ht, h0⟩
      have h1 := hΔ.mem_detected_and_eq_zero_iff.1 ⟨hd, h0⟩
      rw [hθt _ ht] at h1
      exact ⟨ht, hq.2, h1⟩
    · rintro ⟨ht, hq, h1⟩
      rw [← hθt _ ht] at h1
      have h2 := hΔ.mem_detected_and_eq_zero_iff.2 h1
      exact ⟨⟨⟨mem_univ _, hq⟩, h2.1⟩, ht, h2.2⟩
  have hΛt : ∀ t ∈ Icc (0 : ℝ) 1, {r | (t, r) ∈ Λ} =
      {r ∈ Ω | (G t r.1, H t r.2) ∈ detected Δ} := fun t ht => by
    ext r
    simp [Λ, hθt t ht]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h2 := isOrientedAtlas_pairChart.hasZeroNumber_of_homotopy (n := n) (Ω := Λ)
    (F := fun t r => Δ (G (θ t) r.1) (H (θ t) r.2))
    (hcont.isOpen_inter_preimage (isOpen_univ.prod hΩ) isOpen_interior)
    ((hΔ.continuousOn hcont).mono fun q hq => hq.1) (by rwa [hz])
    (by rw [hΛt 0 h0, hθt 0 h0]; exact h Δ hΔ)
  rwa [hΛt 1 h1, hθt 1 h1] at h2

/-- **Homotopy invariance** of the number of transverse common points, counted with signs. -/
theorem intersectionCount_eq_of_homotopy [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hU : IsOpen U)
    (hU' : IsOpen U') (hG : ContinuousOn (fun q : ℝ × D => G q.1 q.2) (Icc 0 1 ×ˢ U))
    (hH : ContinuousOn (fun q : ℝ × D' => H q.1 q.2) (Icc 0 1 ×ˢ U'))
    (hGs : ∀ t : ℝ, t = 0 ∨ t = 1 → ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (G t) U)
    (hHs : ∀ t : ℝ, t = 0 ∨ t = 1 → ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (H t) U')
    {C : Set (D × D')} (hC : IsCompact C) (hCU : C ⊆ U ×ˢ U')
    (hint : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r ∈ C, G t r.1 = H t r.2 → r ∈ interior C)
    (htr : ∀ t : ℝ, t = 0 ∨ t = 1 → TransverseOn α (G t) (H t) C) :
    intersectionCount α (G 0) (H 0) C = intersectionCount α (G 1) (H 1) C := by
  have hICU : interior C ⊆ U ×ˢ U' := interior_subset.trans hCU
  have hc := isCompact_common hG hH hC hCU hint
  have h01 : ∀ t : ℝ, t = 0 ∨ t = 1 → t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl) <;> simp
  have hcont : ∀ t : ℝ, t = 0 ∨ t = 1 →
      ContinuousOn (fun r : D × D' => (G t r.1, H t r.2)) (interior C) := fun t ht =>
    ((hGs t ht).continuousOn.comp continuousOn_fst fun r hr => (hICU hr).1).prodMk
      ((hHs t ht).continuousOn.comp continuousOn_snd fun r hr => (hICU hr).2)
  have hcount : ∀ t : ℝ, t = 0 ∨ t = 1 → HasIntersectionNumber α (interior C) (G t) (H t)
      (intersectionCount α (G t) (H t) C) := fun t ht => by
    have h1 : intersectionCount α (G t) (H t) C = intersectionCount α (G t) (H t) (interior C) :=
      finsum_mem_congr (ext fun r => ⟨fun h => ⟨hint t (h01 t ht) r h.1 h.2, h.2⟩,
        fun h => ⟨interior_subset h.1, h.2⟩⟩) fun _ _ => rfl
    rw [h1]
    refine hasIntersectionNumber_of_transverse isOpen_interior (hcont t ht) ?_
      (fun r hr _ => ⟨?_, ?_⟩) fun r hr => htr t ht r (interior_subset hr)
    · convert (hc.inter_right ((isClosed_singleton (x := t)).preimage continuous_fst)).image
        continuous_snd using 1
      ext r
      exact ⟨fun h => ⟨(t, r), ⟨⟨h01 t ht, h⟩, rfl⟩, rfl⟩,
        by rintro ⟨⟨t, r⟩, ⟨h, rfl⟩, rfl⟩; exact h.2⟩
    · filter_upwards [hU.mem_nhds (hICU hr).1] with z hz using
        (hGs t ht).contMDiffAt (hU.mem_nhds hz)
    · filter_upwards [hU'.mem_nhds (hICU hr).2] with z hz using
        (hHs t ht).contMDiffAt (hU'.mem_nhds hz)
  exact HasIntersectionNumber.unique hα he isOpen_interior (hcont 1 (.inr rfl))
    ((hcount 0 (.inl rfl)).of_homotopy isOpen_interior hICU hG hH hc) (hcount 1 (.inr rfl))

end EmbeddedContact
