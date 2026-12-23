import Canon.Lemmas.DecompositionSpace.BallToBall.CommonImage
import Canon.Lemmas.DecompositionSpace.Collapse

/-!
# Comparing two balls along a common design

Let two balls `S` and `H` share a closed set, the design, and let the rest of each be covered by
a null family of disjoint closed sets: the gaps in `S`, the holes in `H`, matched across the
design. If each hole shrinks in null families and no hole lies in the interior of the closure of
their union, then `S` and `H` are homeomorphic by a map which is the given one on any closed part
of the design that misses the holes and contains the boundary sphere. Both balls are mapped onto
one space, `H` with its holes collapsed, and the ball to ball theorem applies to the map of `S`.
-/

open Set Metric Function Topology

namespace DiscEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {S H : Type*} [MetricSpace S] [CompactSpace S] [MetricSpace H] [CompactSpace H]

/-- The map of `S` to `H` with its holes collapsed is continuous: the design goes by a continuous
map, each gap to one point, compatibly, and the gaps form a null family of sets meeting the
design. -/
theorem continuous_of_design {Q : Type*} [MetricSpace Q] {β : S → Q} {DS : Set S}
    (hDS : IsClosed DS) (hβ : ContinuousOn β DS) {ι : Type*} {gap : ι → Set S}
    (hgap : ∀ i, IsClosed (gap i)) (hnull : ∀ δ > (0 : ℝ), {i | δ ≤ diam (gap i)}.Finite)
    (hmeet : ∀ i, (gap i ∩ DS).Nonempty) (hcover : ∀ x ∉ DS, ∃ i, x ∈ gap i)
    (hconst : ∀ i, ∀ x ∈ gap i, ∀ y ∈ gap i, β x = β y) : Continuous β := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1
    (hDS.isCompact.uniformContinuousOn_of_continuous hβ) ε hε
  obtain ⟨r, hr, hrδ, hrD⟩ : ∃ r > 0, r ≤ δ / 3 ∧ (x ∉ DS → Disjoint (ball x (2 * r)) DS) := by
    by_cases hx : x ∈ DS
    · exact ⟨δ / 3, by positivity, le_rfl, fun h => absurd hx h⟩
    · obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.1 hDS.isOpen_compl x hx
      refine ⟨min (r / 2) (δ / 3), lt_min (half_pos hr) (by positivity), min_le_right _ _,
        fun _ => disjoint_left.2 fun z hz hzD => hr' (ball_subset_ball ?_ hz) hzD⟩
      linarith [min_le_left (r / 2) (δ / 3)]
  set T := ⋃ i ∈ {i | r ≤ diam (gap i)} ∩ {i | x ∉ gap i}, gap i with hT
  have hTc : IsClosed T :=
    ((hnull r hr).subset inter_subset_left).isClosed_biUnion fun i _ => hgap i
  obtain ⟨ρ, hρ, hρT⟩ := Metric.isOpen_iff.1 hTc.isOpen_compl x fun h => by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 h
    exact hi.2 hxi
  refine ⟨min ρ r, lt_min hρ hr, fun {x'} hx' => ?_⟩
  have hxρ : dist x' x < ρ := hx'.trans_le (min_le_left _ _)
  have hxr : dist x' x < r := hx'.trans_le (min_le_right _ _)
  by_cases hsame : ∃ i, x ∈ gap i ∧ x' ∈ gap i
  · obtain ⟨i, h, h'⟩ := hsame
    rw [hconst i x' h' x h, dist_self]
    exact hε
  push Not at hsame
  have hx'' : ∃ d ∈ DS, β x' = β d ∧ dist d x < 2 * r := by
    by_cases hxD : x' ∈ DS
    · exact ⟨x', hxD, rfl, by linarith⟩
    obtain ⟨j, hj⟩ := hcover x' hxD
    have hjsmall : diam (gap j) < r := by
      by_contra hc
      exact hρT (mem_ball.2 hxρ)
        (mem_iUnion₂.2 ⟨j, ⟨not_lt.1 hc, fun h => hsame j h hj⟩, hj⟩)
    obtain ⟨d, hdj, hdD⟩ := hmeet j
    refine ⟨d, hdD, hconst j x' hj d hdj, ?_⟩
    linarith [dist_triangle d x' x,
      dist_le_diam_of_mem (isBounded_of_compactSpace (s := gap j)) hdj hj]
  obtain ⟨d, hdD, hd, hdx⟩ := hx''
  have hxD : x ∈ DS := by
    by_contra hxD
    exact disjoint_left.1 (hrD hxD) (mem_ball.2 hdx) hdD
  rw [hd]
  exact hδ' d hdD x hxD (hdx.trans_le (by linarith))

/-- **Design comparison.** Two balls with a common design and matched null families of gaps and
shrinkable holes covering its complements are homeomorphic, by a map equal to the given one over
a closed set `K` of `H` that contains the boundary sphere and misses the holes. -/
theorem exists_homeomorph_of_design
    (eS : S ≃ₜ closedBall (0 : E) 1) (eH : H ≃ₜ closedBall (0 : E) 1)
    {DS : Set S} (hDS : IsClosed DS) {φ : DS → H} (hφ : Continuous φ) (hφi : Injective φ)
    (hbdS : eS ⁻¹' DecompositionSpace.BallToBall.boundary E ⊆ DS)
    (hbd : ∀ x : DS, eS x ∈ DecompositionSpace.BallToBall.boundary E ↔
      eH (φ x) ∈ DecompositionSpace.BallToBall.boundary E)
    {ι : Type*} {gap : ι → Set S} {hole : ι → Set H}
    (hgap : ∀ i, IsClosed (gap i)) (hhole : ∀ i, IsCompact (hole i))
    (hgapd : Pairwise fun i j => Disjoint (gap i) (gap j))
    (hholed : Pairwise fun i j => Disjoint (hole i) (hole j))
    (hgapn : ∀ δ > (0 : ℝ), {i | δ ≤ diam (gap i)}.Finite)
    (hholen : ∀ δ > (0 : ℝ), {i | δ ≤ diam (hole i)}.Finite)
    (hgapc : ∀ x ∉ DS, ∃ i, x ∈ gap i) (hholec : ∀ z ∉ range φ, ∃ i, z ∈ hole i)
    (hmatch : ∀ i (x : DS), (x : S) ∈ gap i ↔ φ x ∈ hole i)
    (hmeet : ∀ i, (gap i ∩ DS).Nonempty)
    (hshr : ∀ i, DecompositionSpace.ShrinksInNullFamilies (hole i))
    (hedge : ∀ i, (hole i ∩ closure (closure (⋃ j, hole j))ᶜ).Nonempty)
    {K : Set H} (hK : IsClosed K)
    (hKb : eH ⁻¹' DecompositionSpace.BallToBall.boundary E ⊆ K)
    (hKh : ∀ i, Disjoint K (hole i)) :
    ∃ h : S ≃ₜ H, ∀ x : DS, φ x ∈ K → h x = φ x := by
  classical
  have hne : ∀ i, (hole i).Nonempty := fun i => (hedge i).mono inter_subset_left
  choose a ha using hne
  choose idx hidx using hgapc
  have hinj : Injective hole := fun i j h => by
    by_contra hij
    exact disjoint_left.1 (hholed hij) (ha i) (h ▸ ha i)
  obtain ⟨q, hq, hqs, hqK, hqr⟩ := DecompositionSpace.exists_collapse_of_null
    (𝓐 := range hole) (by rintro _ ⟨i, rfl⟩; exact hhole i)
    (pairwiseDisjoint_range_iff.2 fun i j h => hholed fun he => h (he ▸ rfl))
    (fun δ hδ => ((hholen δ hδ).image hole).subset (by
      rintro _ ⟨⟨i, rfl⟩, hd⟩
      exact ⟨i, hd, rfl⟩))
    (by rintro _ ⟨i, rfl⟩; exact hshr i) hK.isOpen_compl
    (by rintro _ ⟨i, rfl⟩; exact fun z hz hzK => disjoint_left.1 (hKh i) hzK hz)
  rw [compl_compl] at hqK
  have hsame : ∀ {x y : H} {i}, q x = q y → y ∈ hole i → x ∈ hole i := by
    intro x y i h hy
    rcases (hqr x y).1 h with rfl | ⟨_, ⟨j, rfl⟩, hxj, hyj⟩
    · exact hy
    · by_cases hij : j = i
      · exact hij ▸ hxj
      · exact absurd hy (disjoint_left.1 (hholed hij) hyj)
  have hqeq : ∀ {x y : H} {i}, x ∈ hole i → y ∈ hole i → q x = q y := fun {x y i} hx hy =>
    (hqr x y).2 (Or.inr ⟨hole i, mem_range_self i, hx, hy⟩)
  set β : S → H := fun x => if hx : x ∈ DS then q (φ ⟨x, hx⟩) else q (a (idx x hx)) with hβ
  have hβD : ∀ x : DS, β x = q (φ x) := fun x => by rw [hβ]; simp [x.2]
  have hβg : ∀ i, ∀ x ∈ gap i, β x = q (a i) := by
    intro i x hx
    by_cases hD : x ∈ DS
    · rw [hβD ⟨x, hD⟩]
      exact hqeq ((hmatch i ⟨x, hD⟩).1 hx) (ha i)
    · have : idx x hD = i := by
        by_contra hne
        exact disjoint_left.1 (hgapd hne) (hidx x hD) hx
      rw [hβ]; simp [hD, this]
  have hfib : ∀ i x, β x = q (a i) → x ∈ gap i := by
    intro i x hx
    by_cases hD : x ∈ DS
    · rw [hβD ⟨x, hD⟩] at hx
      exact (hmatch i ⟨x, hD⟩).2 (hsame hx (ha i))
    · have h := hβg _ x (hidx x hD)
      rw [h] at hx
      have := hsame hx (ha i)
      rcases eq_or_ne (idx x hD) i with he | he
      · exact he ▸ hidx x hD
      · exact absurd this (disjoint_left.1 (hholed he) (ha _))
  have hsingle : ∀ y, (β ⁻¹' {y}).Nontrivial → ∃ i, y = q (a i) ∧ β ⁻¹' {y} = gap i := by
    rintro y ⟨x, hx, x', hx', hne⟩
    have key : ∀ i, (x ∈ gap i ∨ x' ∈ gap i) → ∃ i, y = q (a i) ∧ β ⁻¹' {y} = gap i := by
      intro i hi
      have hy : y = q (a i) := by
        rcases hi with h | h
        · exact hx.symm.trans (hβg i x h)
        · exact hx'.symm.trans (hβg i x' h)
      exact ⟨i, hy, Set.ext fun z => ⟨fun hz => hfib i z (hz.trans hy),
        fun hz => (hβg i z hz).trans hy.symm⟩⟩
    by_cases hg : ∃ i, x ∈ gap i ∨ x' ∈ gap i
    · obtain ⟨i, hi⟩ := hg
      exact key i hi
    push Not at hg
    have hD : x ∈ DS := by_contra fun h => (hg _).1 (hidx x h)
    have hD' : x' ∈ DS := by_contra fun h => (hg _).2 (hidx x' h)
    have hx₁ : q (φ ⟨x, hD⟩) = y := (hβD ⟨x, hD⟩).symm.trans hx
    have hx₂ : q (φ ⟨x', hD'⟩) = y := (hβD ⟨x', hD'⟩).symm.trans hx'
    rcases (hqr _ _).1 (hx₁.trans hx₂.symm) with he | ⟨_, ⟨i, rfl⟩, h, -⟩
    · exact absurd (congrArg Subtype.val (hφi he)) hne
    · exact absurd ((hmatch i ⟨x, hD⟩).2 h) (hg i).1
  have hcont : Continuous β := by
    refine continuous_of_design hDS ?_ hgap hgapn hmeet (fun x hx => ⟨_, hidx x hx⟩)
      fun i x hx y hy => (hβg i x hx).trans (hβg i y hy).symm
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hq.comp hφ).congr fun x => (hβD x).symm
  have hsurj : Surjective β := by
    intro y
    obtain ⟨z, rfl⟩ := hqs y
    by_cases hz : ∃ i, z ∈ hole i
    · obtain ⟨i, hi⟩ := hz
      obtain ⟨x, hx, -⟩ := hmeet i
      exact ⟨x, (hβg i x hx).trans (hqeq (ha i) hi)⟩
    · obtain ⟨x, rfl⟩ := not_not.1 (fun h => hz (hholec z h))
      exact ⟨x, hβD x⟩
  have hqKiff : ∀ z, q z ∈ K → z ∈ K ∧ q z = z := by
    intro z hz
    rcases (hqr (q z) z).1 (hqK hz) with he | ⟨_, ⟨i, rfl⟩, h, -⟩
    · exact ⟨he ▸ hz, he⟩
    · exact absurd h (disjoint_left.1 (hKh i) hz)
  have hKpre : ∀ x, β x ∈ K → ∃ hx : x ∈ DS, φ ⟨x, hx⟩ ∈ K ∧ β x = φ ⟨x, hx⟩ := by
    intro x hx
    by_cases hD : x ∈ DS
    · rw [hβD ⟨x, hD⟩] at hx ⊢
      exact ⟨hD, hqKiff _ hx⟩
    · rw [hβg _ x (hidx x hD)] at hx
      exact absurd (ha _) (disjoint_left.1 (hKh _) (hqKiff _ hx).1)
  have hKD : ∀ x : DS, φ x ∈ K → β x = φ x := fun x hx => (hβD x).trans (hqK hx)
  have hbij : BijOn β (eS ⁻¹' DecompositionSpace.BallToBall.boundary E)
      (eH ⁻¹' DecompositionSpace.BallToBall.boundary E) := by
    refine ⟨fun x hx => ?_, fun x hx x' hx' h => ?_, fun z hz => ?_⟩
    · have hb := (hbd ⟨x, hbdS hx⟩).1 hx
      rw [hKD ⟨x, hbdS hx⟩ (hKb hb)]
      exact hb
    · rw [hKD ⟨x, hbdS hx⟩ (hKb ((hbd _).1 hx)),
        hKD ⟨x', hbdS hx'⟩ (hKb ((hbd _).1 hx'))] at h
      exact congrArg Subtype.val (hφi h)
    · obtain ⟨x, rfl⟩ : z ∈ range φ := by_contra fun h => by
        obtain ⟨i, hi⟩ := hholec z h
        exact disjoint_left.1 (hKh i) (hKb hz) hi
      exact ⟨x, (hbd x).2 hz, hKD x (hKb hz)⟩
  obtain ⟨h, -, hh⟩ := DecompositionSpace.BallToBall.exists_homeomorph_of_charts eS eH hcont
    hsurj hbij hK hKb
    (fun x hx x' hx' he => by
      obtain ⟨hD, -, h1⟩ := hKpre x hx
      obtain ⟨hD', -, h2⟩ := hKpre x' hx'
      rw [h1, h2] at he
      exact congrArg Subtype.val (hφi he))
    (fun ε hε => ((hgapn ε hε).image fun i => q (a i)).subset fun y hy => by
      obtain ⟨i, hyi, hi⟩ := hsingle y hy.1
      exact ⟨i, show ε ≤ diam (gap i) by rw [← hi]; exact hy.2, hyi.symm⟩)
    (by
      rw [eq_empty_iff_forall_notMem]
      intro y hy
      set U := ⋃ i, hole i
      set O := interior (closure {y | (β ⁻¹' {y}).Nontrivial})
      have hsub : closure {y | (β ⁻¹' {y}).Nontrivial} ⊆ q '' closure U :=
        closure_minimal (fun y hy => by
          obtain ⟨i, rfl, -⟩ := hsingle y hy
          exact mem_image_of_mem q (subset_closure (mem_iUnion.2 ⟨i, ha i⟩)))
          (isClosed_closure.isCompact.image hq).isClosed
      have hpre : q ⁻¹' O ⊆ closure U := fun z hz => by
        obtain ⟨w, hw, hwz⟩ := hsub (interior_subset hz)
        rcases (hqr w z).1 hwz with rfl | ⟨_, ⟨i, rfl⟩, -, h⟩
        · exact hw
        · exact subset_closure (mem_iUnion.2 ⟨i, h⟩)
      obtain ⟨z, rfl⟩ := hqs y
      have hO : IsOpen (q ⁻¹' O) := isOpen_interior.preimage hq
      obtain ⟨z', hz'O, hz'U⟩ := mem_closure_iff.1 (hpre hy) _ hO hy
      obtain ⟨i, hi⟩ := mem_iUnion.1 hz'U
      obtain ⟨w, hwi, hw⟩ := hedge i
      obtain ⟨w', hw'O, hw'U⟩ := mem_closure_iff.1 hw _ hO
        (show q w ∈ O from hqeq hi hwi ▸ hz'O)
      exact hw'U (hpre hw'O))
    one_pos
  refine ⟨h, fun x hx => ?_⟩
  rw [hh x (by rw [mem_preimage, hKD x hx]; exact hx), hKD x hx]

end DiscEmbedding
