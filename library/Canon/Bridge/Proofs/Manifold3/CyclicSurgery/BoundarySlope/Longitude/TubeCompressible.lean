/-
A tubed surface of two halves is compressible while there is room.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.HalfCircles
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.HalfCollapse
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.Pairing
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.TubeTransfer

/-!
# A tubed surface compresses while there is room

Let the two ends of each strand left by a tube be conjugate, up to inversion, in the image of the
tubed surface in the first piece.  Collapsed onto the first half, with some strands and the tube's
end killed, one end of a strand left is trivial and the other of infinite order.  So with these
strands filled the tubed surface is not injective.

## Main results

* `CyclicSurgery.Split.DoubledHalves.not_isFilledInjective_of_hasRoom`
* `CyclicSurgery.Split.DoubledHalves.not_isFilledInjective_of_pairing`: the pairs come from the
  pairing homomorphism of the split along the tube.
-/

open Set Function Topology FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace CyclicSurgery.Split.DoubledHalves

variable {M : Type} [TopologicalSpace M] [T2Space M] {S : Split M} (H : S.DoubledHalves)

/-- **A tubed surface compresses while there is room.**  The hypothesis is that the ends of each
other strand are paired in the image of the tubed surface. -/
theorem not_isFilledInjective_of_hasRoom {L : Finset ℕ} (hL : L ⊆ Finset.range S.num) {i : ℕ}
    (hi : i < S.num) (hroom : H.HasRoom (insert i L)) (x : S.tubedAt (2 * i + 1))
    (hpairs : ∀ j < S.num, j ≠ i → ∀ f f' : C(Circle, S.tubedAt (2 * i + 1)), (∀ u, (f u : M) = S.circle (2 * j + 1) u) →
      (∀ u, (f' u : M) = S.circle (2 * j + 2) u) →
      ∀ y y' : FundamentalGroup (S.tubedAt (2 * i + 1)) x, RepresentsLoop y f →
        RepresentsLoop y' f' → ∃ c : FundamentalGroup (S.tubedAt (2 * i + 1)) x, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
          FundamentalGroup.map ⟨Set.inclusion (S.tubedAt_subset_pieceOne i), continuous_inclusion _⟩
              x y' =
            FundamentalGroup.map ⟨Set.inclusion (S.tubedAt_subset_pieceOne i),
              continuous_inclusion _⟩ x (c * y ^ ε * c⁻¹)) :
    ¬ S.IsFilledInjective (S.tubedAt_subset_pieceOne i) L := by
  classical
  intro hinj
  obtain ⟨j, hj, hjL, hroom⟩ := hroom
  have hji : j ≠ i := fun e => hjL (e ▸ Finset.mem_insert_self i L)
  have := isPathConnected_iff_pathConnectedSpace.1 (H.isPathConnected_tubedAt i)
  let fc : ℕ → C(Circle, S.tubedAt (2 * i + 1)) := fun k =>
    ⟨fun u => ⟨S.circle k u, Or.inl (S.circle_mem_surface k u)⟩,
      (S.circle k).continuous.subtype_mk _⟩
  obtain ⟨p, χ, hzero, hkeep⟩ := H.exists_halfCollapse i (L := filledCircles (insert i L))
    ⟨i, Finset.mem_insert_self i L, .inl rfl⟩ x
  have hodd : ∀ m, decide (Odd (2 * m + 1)) = true := fun m => by simp
  have heven : ∀ m, decide (Odd (2 * m + 2)) = false := fun m => by simp [parity_simps]
  let g : C(Circle, H.half true) :=
    ⟨fun u => ⟨S.circle (2 * j + 1) u, hodd j ▸ H.circle_mem _ u⟩,
      (S.circle _).continuous.subtype_mk _⟩
  have := isPathConnected_iff_pathConnectedSpace.1 (H.isPathConnected true)
  obtain ⟨y, hy⟩ := exists_representsLoop x (fc (2 * j + 1))
  obtain ⟨y', hy'⟩ := exists_representsLoop x (fc (2 * j + 2))
  obtain ⟨d, hd⟩ := exists_representsLoop p g
  obtain ⟨c, ε, hε, hc⟩ := hpairs j hj hji _ _ (fun _ => rfl) (fun _ => rfl) y y' hy hy'
  -- the filled circles die in the collapse
  have hker : S.circleKernel x (filledCircles L) ≤ χ.ker :=
    S.circleKernel_le_of_representsLoop χ fun k hk f hf => by
      obtain ⟨z, hz⟩ := exists_representsLoop x f
      refine ⟨z, hz, ?_⟩
      cases hb : decide (Odd k)
      · exact hzero f (fun u => hf u ▸ hb ▸ H.circle_mem k u) z hz
      · let f' : C(Circle, H.half true) :=
          ⟨fun u => ⟨f u, hf u ▸ hb ▸ H.circle_mem k u⟩,
            (continuous_subtype_val.comp f.continuous).subtype_mk _⟩
        obtain ⟨e, he⟩ := exists_representsLoop p f'
        have h := hkeep f f' (fun u => rfl) z e hz he
        obtain ⟨m, hm, hmk⟩ := hk
        rw [(QuotientGroup.eq_one_iff e).2 (S.mem_circleKernel_of_representsLoop
          (show k ∈ filledCircles (insert i L) from ⟨m, Finset.mem_insert_of_mem hm, hmk⟩) f' hf he)] at h
        exact isConj_one_left.1 h
  have h1 : χ y' = χ (c * y ^ ε * c⁻¹) := by
    have hmem : y' * (c * y ^ ε * c⁻¹)⁻¹ ∈ S.circleKernel x (filledCircles L) :=
      hinj x (Subgroup.mem_comap.2 (by
        rw [map_mul, map_inv, hc, mul_inv_cancel]
        exact one_mem _))
    exact mul_inv_eq_one.1 (by simpa only [map_mul, map_inv] using MonoidHom.mem_ker.1 (hker hmem))
  rw [hzero (fc (2 * j + 2)) (fun u => heven j ▸ H.circle_mem _ u) y' hy', map_mul, map_mul,
    map_inv, map_zpow, eq_comm, conj_eq_one_iff] at h1
  have hy1 : χ y = 1 := by rcases hε with rfl | rfl <;> simpa using h1
  have h := hkeep (fc (2 * j + 1)) g (fun u => rfl) y d hy hd
  rw [hy1] at h
  have hd1 : d ^ (1 : ℤ) ∈ S.circleKernel p (filledCircles (insert i L)) := by
    rw [zpow_one]
    exact (QuotientGroup.eq_one_iff d).1 (isConj_one_right.1 h)
  refine H.zpow_notMem_filledCircles (Finset.insert_subset (Finset.mem_range.2 hi) hL) hj hjL
    (.inl rfl) (f := g) (fun _ => rfl) hd ?_ one_ne_zero hd1
  exact hroom

variable [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  (hor : Canon.IsOrientableManifold 3 M) (hbd : range S.torus = TopManifold.boundary 3 M)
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
  (hess : ¬ (S.circle 0).Nullhomotopic)
  (hinj : ∀ z : S.pieceOne, Injective
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.pieceOne, M)) z))
  (θ : C(M, Circle)) {f : ℝ → ℝ} (hf : Continuous f)
  (hfθ : ∀ t, θ (S.plane (0, t)) = Circle.exp (f t)) {c : Circle}
  (hc : ∀ p : ℤ, θ (S.plane (0, p)) = c) (hpiece : ∀ z ∈ S.pieceOne, θ z ≠ 1)
  (hcross : ∀ j k : ℤ, f ((2 * j : ℤ) : ℝ) = f ((2 * k : ℤ) : ℝ) → j = k)
  (hmal : ∀ {l : ℕ} (hl : Odd l) (hn : 2 ≤ S.num)
    [PathConnectedSpace (S.tubeSplit hl hn).surface] (x₀ : (S.tubeSplit hl hn).surface)
    (g : FundamentalGroup M (x₀ : M)),
    g * (S.tubeSplit hl hn).periodHom x₀ (.ofAdd (1, 0)) * g⁻¹ ∈
        ((S.tubeSplit hl hn).periodHom x₀).range →
      g ∈ ((S.tubeSplit hl hn).periodHom x₀).range)

include hor hbd hflat hτ hP hΨ hmin hess hinj hf hfθ hc hpiece hcross hmal in
/-- **A tubed surface compresses while there is room**, in the doubled setting: read in the split
along the tube, the pairing homomorphism pairs the two ends of each strand left. -/
theorem not_isFilledInjective_of_pairing {L : Finset ℕ} (hL : L ⊆ Finset.range S.num) {i : ℕ}
    (hi : i < S.num) (hroom : H.HasRoom (insert i L)) :
    ¬ S.IsFilledInjective (S.tubedAt_subset_pieceOne i) L := by
  obtain ⟨j₀, hj₀, hj₀L, -⟩ := id hroom
  have hn : 2 ≤ S.num := by
    have : j₀ ≠ i := fun e => hj₀L (e ▸ Finset.mem_insert_self i L)
    omega
  obtain ⟨E, hE, ⟨G⟩⟩ := S.exists_tubeSplit_push i hn
  let T := S.tubeSplit (odd_two_mul_add_one i) hn
  have htube := H.isPathConnected_tubedAt i
  have : PathConnectedSpace T.surface := isPathConnected_iff_pathConnectedSpace.1
    (S.isPathConnected_tubeSplit_surface (odd_two_mul_add_one i) hn htube)
  obtain ⟨⟨m₀, hm₀⟩⟩ := htube.nonempty.to_subtype
  let x : S.tubedAt (2 * i + 1) := ⟨m₀, hm₀⟩
  obtain ⟨U, -, idx, h, -, -, -, hadj, -, -, -, -, -, hcirc⟩ :=
    S.exists_tubeSplit_bandHom hor hbd hflat hτ hP hΨ hmin hess hinj θ hf hfθ hc hpiece hcross
      (odd_two_mul_add_one i) hn htube (E x) (hmal _ hn (E x))
  refine H.not_isFilledInjective_of_hasRoom hL hi hroom x fun j hj hji g g' hg hg' y y' hy hy' => ?_
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 ((S.image_otherStrand hi).ge
    (Finset.mem_erase.2 ⟨hji, Finset.mem_range.2 hj⟩))
  rw [Finset.mem_range] at hm
  -- the two ends in the split along the tube
  have hend : ∀ p, p = 1 ∨ p = 2 → ∀ (g : C(Circle, S.tubedAt (2 * i + 1))),
      (∀ u, (g u : M) = S.circle (2 * S.otherStrand i m + p) u) → ∀ u,
        ((E : C(S.tubedAt (2 * i + 1), T.surface)).comp g u : M) = T.circle (2 * m + p) u :=
    fun p hp g hg u => by
      refine hE _ ⟨by omega, by omega⟩ _ u ((hg u).trans ?_)
      rw [S.circle_eq_of_modEq (S.add_tube_modEq i m p)]
  let eE : FundamentalGroup (S.tubedAt (2 * i + 1)) x →* FundamentalGroup T.surface (E x) :=
    FundamentalGroup.map (E : C(S.tubedAt (2 * i + 1), T.surface)) x
  obtain ⟨_, ⟨d, rfl⟩, hd⟩ := hcirc ⟨2 * m + 1, mem_univ _⟩ _ (hend 1 (.inl rfl) g hg) (eE y)
    (hy.map _)
  obtain ⟨_, ⟨d', rfl⟩, hd'⟩ := hcirc ⟨2 * m + 2, mem_univ _⟩ _ (hend 2 (.inr rfl) g' hg') (eE y')
    (hy'.map _)
  rw [hadj ⟨2 * m + 1, mem_univ _⟩ ⟨2 * m + 2, mem_univ _⟩ ⟨m, rfl⟩ (Nat.ModEq.refl _)] at hd'
  obtain ⟨e, he⟩ := (FundamentalGroup.map_homeomorph_bijective E x).surjective (d' * d⁻¹)
  -- the split along the tube back in the first piece
  set κ := FundamentalGroup.map (⟨Set.inclusion (S.tubedAt_subset_pieceOne i),
    continuous_inclusion _⟩ : C(S.tubedAt (2 * i + 1), S.pieceOne)) x
  have hκ : ∀ a b, T.surfaceHomOne (E x) (eE a) = T.surfaceHomOne (E x) (eE b) → κ a = κ b :=
    fun a b hab => by
      refine (fundamentalGroupMulEquivOfPath (G.evalAt x)).injective ?_
      rw [← map_eq_mulEquivOfPath_evalAt G x a, ← map_eq_mulEquivOfPath_evalAt G x b,
        FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply,
        FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply]
      exact congrArg (FundamentalGroup.map (S.pushedIncl (2 * i + 1)) _) hab
  obtain ⟨ε, hε, heq⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      T.surfaceHomOne (E x) (eE y') = T.surfaceHomOne (E x) (eE e) *
        T.surfaceHomOne (E x) (eE y) ^ ε * (T.surfaceHomOne (E x) (eE e))⁻¹ := by
    rw [show eE e = d' * d⁻¹ from he, map_mul, map_inv]
    rcases hd with hd | hd <;> rcases hd' with hd' | hd'
    · exact ⟨1, .inl rfl, by rw [hd, hd']; simp only [T]; group⟩
    · exact ⟨-1, .inr rfl, by rw [hd, hd']; simp only [T]; group⟩
    · exact ⟨-1, .inr rfl, by rw [hd, hd']; simp only [T]; group⟩
    · exact ⟨1, .inl rfl, by rw [hd, hd']; simp only [T]; group⟩
  exact ⟨e, ε, hε, hκ _ _ (by simpa only [map_mul, map_inv, map_zpow] using heq)⟩

end CyclicSurgery.Split.DoubledHalves

end
