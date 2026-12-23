/-
A tubed surface is compressible while another strand of its side is left.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.Circles
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.Defs
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.Pairing
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Peripheral.Sides

/-!
# Tubed surfaces compress while a strand is left

In a side of a split with fewest circles each circle left by a tube is conjugate, in the image of
the group of the tubed surface, to another one or its inverse.  Capping circles and keeping two of
those left gives a free group in which they are not.  So the tubed surface, with some strands
filled, is not injective in the first piece with these strands filled while another one is left.

## Main results

* `CyclicSurgery.Split.not_tubedInjective_of_strand_left`
-/

open Set Function Topology FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] (S : Split M)
  (hor : Canon.IsOrientableManifold 3 M) (hbd : range S.torus = TopManifold.boundary 3 M)
  [PathConnectedSpace S.surface] (x₀ : S.surface)
  (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)
  (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
  {τ : Circle × Circle → M} (hτ : IsEmbedding τ) {Ψ : Circle × Circle ≃ₜ Circle × Circle}
  (hP : ∀ q, S.torus q = τ (Ψ q)) {a b : ℤ}
  (hΨ : ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
      ⟨fun z => (z ^ a, z ^ b), by fun_prop⟩ ∨
    ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
      ⟨fun z => (z ^ (-a), z ^ (-b)), by fun_prop⟩)
  (hmin : ∀ G' : Set M, Canon.IsSmoothTwoSidedSurface G' → IsConnected G' →
    (G' ∩ range τ).Nonempty → HasSlope τ a b G' → Manifold3.IsPi1Injective G' →
    IsCompressedWithin τ a b G' S.pieceOne (2 * S.num) →
    Nat.card (ConnectedComponents (τ ⁻¹' G')) < 2 * S.num →
      Manifold3.IsBoundaryParallel G')
  (hinj : Injective
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.surface, M)) x₀))
  (hess : ¬ (S.circle 0).Nullhomotopic)

include hor hbd h₁ h₂ hflat hτ hP hΨ hmin hinj hess in
/-- **A tubed surface compresses while a strand is left.**  With the strands `L` filled the
surface tubed along a further strand `i` is not injective in the first piece, if a third strand
`j` is left. -/
theorem not_tubedInjective_of_strand_left {L : Finset ℕ} (hL : L ⊆ Finset.range S.num) {i j : ℕ}
    (hi : i < S.num) (hj : j < S.num) (hiL : i ∉ L) (hjL : j ∉ L) (hij : i ≠ j) :
    ¬ (S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles L)).comap
        (S.tubedHomOne x₀ i) ≤
      S.circleKernel (S.intoTubed (2 * i + 1) x₀) (filledCircles L) := by
  intro hle
  have hsurf : IsPathConnected S.surface := isPathConnected_iff_pathConnectedSpace.2 ‹_›
  have hM : TopManifold.IsTopologicalManifold 3 M := TopManifold.IsTopologicalManifold.ofOther hor.1
  set l := 2 * i + 1
  set x := S.intoTubed l x₀
  have := isPathConnected_iff_pathConnectedSpace.1 (S.isPathConnected_tubedAt hsurf l)
  have hmem : ∀ {m p}, m < S.num → m ≠ i → p = 1 ∨ p = 2 → 2 * m + p ∈ S.otherCircles l :=
    fun {m p} hm hmi hp => ⟨fun h => hmi ((filledCircles_modEq hm hi hp (Or.inl rfl)).1 h).1,
      fun h => hmi ((filledCircles_modEq hm hi hp (Or.inr rfl)).1 h).1⟩
  have hfill : ∀ k ∈ filledCircles L, k ∈ S.otherCircles l := by
    rintro k ⟨m, hm, rfl | rfl⟩
    · exact hmem (Finset.mem_range.1 (hL hm)) (fun h => hiL (h ▸ hm)) (Or.inl rfl)
    · exact hmem (Finset.mem_range.1 (hL hm)) (fun h => hiL (h ▸ hm)) (Or.inr rfl)
  -- the ends of the strand left are not among the filled circles
  have hfree : ∀ {p}, p = 1 ∨ p = 2 →
      ∀ k ∈ filledCircles L, ¬ k ≡ 2 * j + p [MOD 2 * S.num] := by
    rintro p hp k ⟨m, hm, rfl | rfl⟩ h
    · exact hjL (((filledCircles_modEq (Finset.mem_range.1 (hL hm)) hj (Or.inl rfl) hp).1 h).1 ▸ hm)
    · exact hjL (((filledCircles_modEq (Finset.mem_range.1 (hL hm)) hj (Or.inr rfl) hp).1 h).1 ▸ hm)
  have hk : 2 * j + 1 ∈ S.otherCircles l := hmem hj hij.symm (Or.inl rfl)
  obtain ⟨U, -, idx, gen, ρ, -, -, hpair, -, -, -, -, -, hconj⟩ :=
    S.exists_pairing hor hbd hflat hτ hP hΨ hmin hess (odd_two_mul_add_one i)
      (S.isPathConnected_tubedAt hsurf _) x
  obtain ⟨⟨k', hk'⟩, hidx, hne⟩ := hpair ⟨2 * j + 1, hk⟩
  -- loops along the two circles
  let f : ∀ k, C(Circle, S.tubedAt l) := fun k =>
    ⟨fun u => ⟨S.circle k u, Or.inl (S.circle_mem_surface k u)⟩,
      (S.circle k).continuous.subtype_mk _⟩
  obtain ⟨y, hy⟩ := exists_representsLoop x (f (2 * j + 1))
  obtain ⟨y', hy'⟩ := exists_representsLoop x (f k')
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := hconj ⟨_, hk⟩ (f _) (fun _ => rfl) y hy
  obtain ⟨_, ⟨p', rfl⟩, hp'⟩ := hconj ⟨_, hk'⟩ (f _) (fun _ => rfl) y' hy'
  rw [hidx] at hp'
  set K := S.circleKernel x (filledCircles L) with hK
  -- in the tubed surface with the strands filled the two are conjugate up to inverse
  have hyy : ∃ c, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (c * y ^ ε * c⁻¹)⁻¹ * y' ∈ K := by
    set ι := FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.tubedAt l, M)) x
    obtain ⟨ε, hε, h⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        ι y' = ι (p' * p⁻¹) * ι y ^ ε * (ι (p' * p⁻¹))⁻¹ := by
      rcases hp with hp | hp <;> rcases hp' with hp' | hp'
      · exact ⟨1, Or.inl rfl, by rw [hp, hp', map_mul, map_inv]; group⟩
      · exact ⟨-1, Or.inr rfl, by rw [hp, hp', map_mul, map_inv]; group⟩
      · exact ⟨-1, Or.inr rfl, by rw [hp, hp', map_mul, map_inv]; group⟩
      · exact ⟨1, Or.inl rfl, by rw [hp, hp', map_mul, map_inv]; group⟩
    refine ⟨p' * p⁻¹, ε, hε, hle (Subgroup.mem_comap.2 ?_)⟩
    have hι : ∀ z, S.pieceHomOne x₀ (S.tubedHomOne x₀ i z) = ι z :=
      DFunLike.congr_fun (S.pieceHomOne_comp_tubedHomOne x₀ i)
    have he : ι ((p' * p⁻¹ * y ^ ε * (p' * p⁻¹)⁻¹)⁻¹ * y') = 1 := by
      rw [map_mul, map_inv, inv_mul_eq_one, h]
      simp only [map_mul, map_inv, map_zpow]
    rw [show S.tubedHomOne x₀ i ((p' * p⁻¹ * y ^ ε * (p' * p⁻¹)⁻¹)⁻¹ * y') = 1 from
      (S.injective_pieceHom x₀ hM h₁ h₂ hflat hinj).1 (((hι _).trans he).trans
        (map_one (S.pieceHomOne x₀)).symm)]
    exact one_mem _
  obtain ⟨c, ε, hε, hc⟩ := hyy
  by_cases hk'L : ∃ k ∈ filledCircles L, k ≡ k' [MOD 2 * S.num]
  · -- then the first circle is capped
    obtain ⟨k, hkL, hkk⟩ := hk'L
    obtain ⟨_, ψ, γ, δ, hγ, -, -, hψ, -, hker⟩ := S.exists_hom_two_circles hor hbd hsurf hflat hk
      (hmem hj hij.symm (Or.inr rfl) : 2 * j + 2 ∈ S.otherCircles l)
      (fun h => by simpa using ((filledCircles_modEq hj hj (Or.inl rfl) (Or.inr rfl)).1 h).2) x
    have hle' : K ≤ ψ.ker :=
      hker _ fun k hk => ⟨hfill k hk, hfree (Or.inl rfl) k hk, hfree (Or.inr rfl) k hk⟩
    have hy'K : y' ∈ K := S.mem_circleKernel_of_representsLoop hkL (f k')
      (fun u => DFunLike.congr_fun (S.circle_eq_of_modEq hkk.symm) u) hy'
    have h1 : ψ y ^ ε = 1 := by
      have h := MonoidHom.mem_ker.1 (hle' hc)
      rw [map_mul, map_inv, inv_mul_eq_one, MonoidHom.mem_ker.1 (hle' hy'K), map_mul, map_mul,
        map_inv, conj_eq_one_iff, map_zpow] at h
      exact h
    have h2 : ψ y = 1 := by
      rcases hε with rfl | rfl <;> simpa using h1
    obtain ⟨h, hh⟩ := hψ (f _) y (fun _ => rfl) hy
    rcases hh with hh | hh <;> rw [h2] at hh <;> apply hγ
    · exact conj_eq_one_iff.1 hh.symm
    · exact inv_eq_one.1 (conj_eq_one_iff.1 hh.symm)
  · -- then both are left and not conjugate
    simp only [not_exists, not_and] at hk'L
    obtain ⟨_, ψ, γ, δ, -, -, hγδ, hψ, hψ', hker⟩ := S.exists_hom_two_circles hor hbd hsurf hflat
      hk hk' (fun h => hne h.symm) x
    have hle' : K ≤ ψ.ker := hker _ fun k hk => ⟨hfill k hk, hfree (Or.inl rfl) k hk, hk'L k hk⟩
    have h1 := MonoidHom.mem_ker.1 (hle' hc)
    rw [map_mul, map_inv, inv_mul_eq_one, map_mul, map_mul, map_inv, map_zpow] at h1
    obtain ⟨u, hu⟩ := hψ (f _) y (fun _ => rfl) hy
    obtain ⟨v, hv⟩ := hψ' (f _) y' (fun _ => rfl) hy'
    obtain ⟨s, hs, hu⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ψ y = u * γ ^ s * u⁻¹ := by
      rcases hu with hu | hu
      exacts [⟨1, Or.inl rfl, by rw [zpow_one, hu]⟩, ⟨-1, Or.inr rfl, by rw [zpow_neg_one, hu]⟩]
    obtain ⟨t, ht, hv⟩ : ∃ t : ℤ, (t = 1 ∨ t = -1) ∧ ψ y' = v * δ ^ t * v⁻¹ := by
      rcases hv with hv | hv
      exacts [⟨1, Or.inl rfl, by rw [zpow_one, hv]⟩, ⟨-1, Or.inr rfl, by rw [zpow_neg_one, hv]⟩]
    rw [hu, hv, conj_zpow] at h1
    have hδ : δ ^ t = (v⁻¹ * ψ c * u) * (γ ^ s) ^ ε * (v⁻¹ * ψ c * u)⁻¹ := by
      calc δ ^ t = v⁻¹ * (v * δ ^ t * v⁻¹) * v := by group
        _ = _ := by rw [← h1]; group
    have hδ' : δ = (v⁻¹ * ψ c * u) * γ ^ (s * ε * t) * (v⁻¹ * ψ c * u)⁻¹ := by
      rw [zpow_mul, zpow_mul, ← conj_zpow, ← hδ, ← zpow_mul]
      rcases ht with rfl | rfl <;> simp
    obtain ⟨n₁, n₂⟩ := hγδ (v⁻¹ * ψ c * u)
    obtain h | h : s * ε * t = 1 ∨ s * ε * t = -1 := by
      rcases hs with rfl | rfl <;> rcases hε with rfl | rfl <;> rcases ht with rfl | rfl <;> simp
    · exact n₁ (by rwa [h, zpow_one] at hδ')
    · exact n₂ (by rwa [h, zpow_neg_one] at hδ')

end CyclicSurgery.Split

end
