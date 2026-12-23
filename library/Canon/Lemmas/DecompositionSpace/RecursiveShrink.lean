import Canon.Lemmas.DecompositionSpace.NullShrink
import Canon.Lemmas.DecompositionSpace.Quotient

/-!
# Sets that shrink in stages

If a compact set `A` shrinks in null families and, after collapsing `A`, the image of a larger set
`K` does so too, then `K` shrinks in null families. Iterating this treats sets with a filtration
whose successive images are star-shaped in charts, as needed in the shrinking arguments of the
disc embedding theorem.
-/

open Set Metric Function

namespace DecompositionSpace

variable {X : Type*} [MetricSpace X]

/-- A point shrinks in null families. -/
theorem shrinksInNullFamilies_singleton (x : X) : ShrinksInNullFamilies ({x} : Set X) :=
  fun _ _ _ U _ _ ε hε => ⟨Homeomorph.refl X, fun _ _ => rfl,
    fun a ha b hb => by simp [mem_singleton_iff.mp ha, mem_singleton_iff.mp hb, hε.le],
    fun _ _ => Or.inl fun _ _ => rfl⟩

variable [CompactSpace X]

/-- A map collapsing exactly a set that shrinks in null families is a uniform limit of
homeomorphisms agreeing with it outside any given neighbourhood of that set. -/
theorem exists_homeomorph_near_collapse {q : X → X} (hq : Continuous q) (hqs : Surjective q)
    {a : X} (hinj : ∀ x x', q x = q x' → q x ≠ a → x = x')
    (hA : ShrinksInNullFamilies (q ⁻¹' {a})) {W : Set X} (hW : IsOpen W) (hAW : q ⁻¹' {a} ⊆ W)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : X ≃ₜ X, (∀ x, dist (q x) (G x) < δ) ∧ EqOn G q Wᶜ := by
  refine exists_homeomorph_near_of_single hq hqs a hinj (fun V hV hAV θ hθ => ?_) hδ
  obtain ⟨h, hfix, hsmall, -⟩ := hA ∅ (by simp) (fun δ _ => by simp) (V ∩ W) (hV.inter hW)
    (subset_inter hAV hAW) (θ / 2) (half_pos hθ)
  refine ⟨h, hfix.mono (compl_subset_compl.mpr inter_subset_left),
    hfix.mono (compl_subset_compl.mpr inter_subset_right), ?_⟩
  refine (diam_le_of_forall_dist_le (half_pos hθ).le ?_).trans_lt (half_lt_self hθ)
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact hsmall x hx y hy

/-- The shrinking step once the collapsed set is already small: a homeomorphism shrinks `K`,
keeping each member of the null family fixed or making it small. -/
theorem exists_shrink_of_small_collapse {q : X → X} (hq : Continuous q)
    {a : X} (hinj : ∀ x x', q x = q x' → q x ≠ a → x = x')
    (hA : ∀ W : Set X, IsOpen W → q ⁻¹' {a} ⊆ W → ∀ δ : ℝ, 0 < δ →
      ∃ G : X ≃ₜ X, (∀ x, dist (q x) (G x) < δ) ∧ EqOn G q Wᶜ)
    {K : Set X} (hK : IsCompact K) (hAK : q ⁻¹' {a} ⊆ K)
    (hqK : ShrinksInNullFamilies (q '' K)) {𝓛 : Set (Set X)}
    (h𝓛 : ∀ L ∈ 𝓛, IsCompact L ∧ Disjoint L K)
    (hnull : ∀ δ : ℝ, 0 < δ → {L ∈ 𝓛 | δ ≤ diam L}.Finite) {U : Set X} (hU : IsOpen U)
    (hKU : K ⊆ U) {η : ℝ} (hη : 0 < η)
    (hsmall : ∀ x ∈ q ⁻¹' {a}, ∀ y ∈ q ⁻¹' {a}, dist x y < η) :
    ∃ H : X ≃ₜ X, EqOn H id Uᶜ ∧ (∀ x ∈ K, ∀ y ∈ K, dist (H x) (H y) ≤ η) ∧
      ∀ L ∈ 𝓛, EqOn H id L ∨ ∀ x ∈ L, ∀ y ∈ L, dist (H x) (H y) ≤ 9 * η := by
  have hfib : ∀ x z, q z = q x → z = x ∨ (x ∈ q ⁻¹' {a} ∧ z ∈ q ⁻¹' {a}) := fun x z he => by
    rcases eq_or_ne (q z) a with h | h
    · exact Or.inr ⟨he.symm.trans h, h⟩
    · exact Or.inl (hinj z x he h)
  obtain ⟨r, hr, hrU, hrL⟩ := exists_thickening_avoids hK h𝓛 hnull hη hU hKU
  set W := thickening (min r η) (q ⁻¹' {a}) with hWdef
  have hAW : q ⁻¹' {a} ⊆ W := self_subset_thickening (lt_min hr hη) _
  have hWr : W ⊆ thickening r K :=
    (thickening_mono (min_le_left _ _) _).trans (thickening_subset_of_subset r hAK)
  have hWd : ∀ x ∈ W, ∀ y ∈ W, dist x y ≤ 3 * η := by
    intro x hx y hy
    obtain ⟨a₁, ha₁, hx₁⟩ := mem_thickening_iff.mp hx
    obtain ⟨a₂, ha₂, hy₂⟩ := mem_thickening_iff.mp hy
    linarith [dist_triangle4_right x a₁ y a₂, dist_triangle4 x a₁ a₂ y,
      hsmall a₁ ha₁ a₂ ha₂, dist_comm a₂ y, min_le_right r η]
  obtain ⟨G₀, -, hG₀⟩ := hA W isOpen_thickening hAW 1 one_pos
  obtain ⟨m, hm, hmod⟩ := uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous G₀.symm.continuous) η hη
  set 𝓛' : Set (Set X) := (fun L => q '' (L ∩ univ)) '' 𝓛 with h𝓛'
  obtain ⟨g, hgU, hgK, hgL⟩ := hqK 𝓛' (by
      rintro _ ⟨L, hL, rfl⟩
      refine ⟨by simpa using (h𝓛 L hL).1.image hq, disjoint_left.mpr ?_⟩
      rintro _ ⟨x, hx, rfl⟩ ⟨k, hk, hkx⟩
      refine disjoint_left.mp (h𝓛 L hL).2 hx.1 ?_
      rcases hfib x k hkx with rfl | h
      exacts [hk, hAK h.1])
    (fun d hd => null_image isCompact_univ hq.continuousOn hnull (fun L hL => (h𝓛 L hL).1) hd)
    (q '' Uᶜ)ᶜ (hU.isClosed_compl.isCompact.image hq).isClosed.isOpen_compl (by
      rintro _ ⟨k, hk, rfl⟩ ⟨x, hx, hxk⟩
      rcases hfib k x hxk with rfl | h
      exacts [hx (hKU hk), hx (hKU (hAK h.2))]) (m / 4) (by positivity)
  obtain ⟨d, hd, hgmod⟩ := uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) (m / 4) (by positivity)
  obtain ⟨G₁, hG₁near, hG₁⟩ := hA W isOpen_thickening hAW d hd
  have hnear : ∀ x, dist (g (G₁ x)) (g (q x)) < m / 4 := fun x =>
    hgmod (by rw [dist_comm]; exact hG₁near x)
  have hclose : ∀ x y, dist (g (q x)) (g (q y)) ≤ m / 4 →
      dist (G₀.symm (g (G₁ x))) (G₀.symm (g (G₁ y))) ≤ η := fun x y hxy => (hmod (by
    linarith [dist_triangle4 (g (G₁ x)) (g (q x)) (g (q y)) (g (G₁ y)), hnear x, hnear y,
      dist_comm (g (q y)) (g (G₁ y))])).le
  refine ⟨(G₁.trans g).trans G₀.symm, fun x hx => ?_, fun x hx y hy => ?_, fun L hL => ?_⟩
  · have hxW : x ∉ W := fun hc => hx (hrU (hWr hc))
    have hgq : g (q x) = q x := hgU fun hc => hc ⟨x, hx, rfl⟩
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hG₁ hxW, hgq, G₀.symm_apply_eq]
    exact (hG₀ hxW).symm
  · exact hclose x y (hgK _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩)
  · rcases hgL _ (mem_image_of_mem _ hL) with hf | hs
    · by_cases hmeet : Disjoint W L
      · refine Or.inl fun x hx => ?_
        have hxW : x ∉ W := fun hc => disjoint_left.mp hmeet hc hx
        rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hG₁ hxW,
          hf ⟨x, ⟨hx, trivial⟩, rfl⟩, G₀.symm_apply_eq]
        exact (hG₀ hxW).symm
      · have hLd : diam L < η := by
          by_contra hc
          exact hmeet ((hrL L hL (not_lt.mp hc)).mono_left hWr)
        have hmove : ∀ x ∈ L, dist (G₀.symm (g (G₁ x))) x ≤ 4 * η := by
          intro x hx
          have h1 : dist (G₀.symm (g (G₁ x))) (G₀.symm (q x)) ≤ η := (hmod (by
            have hfix : g (q x) = q x := hf ⟨x, ⟨hx, trivial⟩, rfl⟩
            have := hnear x
            rw [hfix] at this
            linarith)).le
          have h2 : dist (G₀.symm (q x)) x ≤ 3 * η := by
            set z := G₀.symm (q x) with hz
            rcases em (z ∈ W) with hzW | hzW
            · rcases em (x ∈ W) with hxW | hxW
              · exact hWd z hzW x hxW
              · rw [hz, ← hG₀ hxW, G₀.symm_apply_apply, dist_self]; positivity
            · have hzq : q z = q x := by rw [← hG₀ hzW, hz, G₀.apply_symm_apply]
              rcases hfib x z hzq with he | he
              · rw [he, dist_self]; positivity
              · exact absurd (hAW he.2) hzW
          linarith [dist_triangle (G₀.symm (g (G₁ x))) (G₀.symm (q x)) x]
        refine Or.inr fun x hx y hy => ?_
        simp only [Homeomorph.trans_apply]
        linarith [dist_triangle4 (G₀.symm (g (G₁ x))) x y (G₀.symm (g (G₁ y))), hmove x hx,
          hmove y hy, dist_comm y (G₀.symm (g (G₁ y))),
          dist_le_diam_of_mem (h𝓛 L hL).1.isBounded hx hy]
    · exact Or.inr fun x hx y hy =>
        (hclose x y (hs _ ⟨x, ⟨hx, trivial⟩, rfl⟩ _ ⟨y, ⟨hy, trivial⟩, rfl⟩)).trans
          (by linarith)

/-- **Shrinking in stages.** Let `q` collapse exactly `A = q ⁻¹' {a}`, where `A` shrinks in null
families. If `K` contains `A` and `q '' K` shrinks in null families, then so does `K`. -/
theorem shrinksInNullFamilies_of_collapse {q : X → X} (hq : Continuous q) (hqs : Surjective q)
    {a : X} (hinj : ∀ x x', q x = q x' → q x ≠ a → x = x')
    (hA : ShrinksInNullFamilies (q ⁻¹' {a})) {K : Set X} (hK : IsCompact K)
    (hAK : q ⁻¹' {a} ⊆ K) (hqK : ShrinksInNullFamilies (q '' K)) :
    ShrinksInNullFamilies K := by
  intro 𝓛 h𝓛 hnull U hU hKU ε hε
  set η := ε / 9 with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨h, hhU, hhA, hhL⟩ := hA 𝓛
    (fun L hL => ⟨(h𝓛 L hL).1, (h𝓛 L hL).2.mono_right hAK⟩) hnull U hU (hAK.trans hKU)
    (η / 2) (half_pos hη)
  have happrox : ∀ W : Set X, IsOpen W → (q ∘ h.symm) ⁻¹' {a} ⊆ W → ∀ δ : ℝ, 0 < δ →
      ∃ G : X ≃ₜ X, (∀ x, dist ((q ∘ h.symm) x) (G x) < δ) ∧ EqOn G (q ∘ h.symm) Wᶜ := by
    intro W hW hsub δ hδ
    obtain ⟨G, hG, hGW⟩ := exists_homeomorph_near_collapse hq hqs hinj hA
      (hW.preimage h.continuous)
      (fun x hx => hsub (by simpa using hx) : q ⁻¹' {a} ⊆ h ⁻¹' W) hδ
    refine ⟨h.symm.trans G, fun x => hG (h.symm x), fun x hx => hGW ?_⟩
    simpa using hx
  obtain ⟨H, hHU, hHK, hHL⟩ := exists_shrink_of_small_collapse (q := q ∘ h.symm) (a := a)
    (hq.comp h.symm.continuous)
    (fun x x' he hne => h.symm.injective (hinj _ _ he hne)) happrox
    (hK.image h.continuous)
    (fun x hx => ⟨h.symm x, hAK hx, h.apply_symm_apply x⟩)
    (by simpa [image_image] using hqK)
    (𝓛 := (fun L => h '' L) '' 𝓛)
    (by
      rintro _ ⟨L, hL, rfl⟩
      exact ⟨(h𝓛 L hL).1.image h.continuous,
        (disjoint_image_iff h.injective).mpr (h𝓛 L hL).2⟩)
    (fun d hd => by
      simpa using null_image isCompact_univ h.continuous.continuousOn hnull
        (fun L hL => (h𝓛 L hL).1) hd)
    hU (by
      rintro _ ⟨x, hx, rfl⟩
      by_contra hc
      exact hc (by rw [h.injective (hhU hc)]; exact hKU hx))
    hη (fun x hx y hy => by
      have := hhA _ hx _ hy
      simp only [Homeomorph.apply_symm_apply] at this
      linarith)
  refine ⟨h.trans H, fun x hx => ?_, fun x hx y hy => ?_, fun L hL => ?_⟩
  · rw [Homeomorph.trans_apply, hhU hx]; exact hHU hx
  · exact (hHK _ (mem_image_of_mem h hx) _ (mem_image_of_mem h hy)).trans (by linarith)
  · rcases hHL _ (mem_image_of_mem _ hL) with hH | hH
    · rcases hhL L hL with hh | hh
      · exact Or.inl fun x hx => (hH (mem_image_of_mem h hx)).trans (hh hx)
      · refine Or.inr fun x hx y hy => ?_
        simp only [Homeomorph.trans_apply, hH (mem_image_of_mem h hx),
          hH (mem_image_of_mem h hy), id]
        linarith [hh x hx y hy]
    · exact Or.inr fun x hx y hy =>
        (hH _ (mem_image_of_mem h hx) _ (mem_image_of_mem h hy)).trans (by linarith)

end DecompositionSpace
