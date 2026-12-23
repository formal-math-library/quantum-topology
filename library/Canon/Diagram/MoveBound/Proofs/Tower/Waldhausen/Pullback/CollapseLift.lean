/-
Lifts of points of a target to the list of its cut, one on each side of the surface.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.CollapseWeights

/-!
# Sides of the surface of a cut target

The closed bands of the surface are closed by a linear map from the list of the cut to the target.
In a tetrahedron the points of the cut on one side of the disc go onto the half of the tetrahedron
on that side.  So a point of the target and a label on its side determine one point of the list of
the cut: on the surface one of the two preimages, elsewhere the only one.

## Main results

* `LowDimensionalTopology.Tower.IsBandCollapse.existsUnique_lift`: **one lift on each side.**

This file contains auxiliary lemmas only.
-/

open Set Function Topology NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3

noncomputable section

namespace LowDimensionalTopology.Tower

variable {d : ℕ × List (List ℕ)} {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {y : Fin (tetraList d).length × Fin 10 → ℕ} {s j : ℕ}


namespace IsBandCollapse

variable {dZ : ℕ × List (List ℕ)} {L Q : (Fin (dZ.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ}
  (hc : IsBandCollapse d V y dZ L Q) (hd : IsTetrahedronList d) (hy : IsTargetCut s j d V y)
  {u : Fin (dZ.1 + 1) → ℝ}
include hc hd hy

/-- Every point of the list of the cut lies in a placed tetrahedron, with both its images. -/
theorem exists_tetrahedron (hu : u ∈ tetrahedraSpace dZ) :
    ∃ t : Fin (tetraList d).length, ∀ i, L u i ≠ 0 ∨ Q u i ≠ 0 → i ∈ range (V t) := by
  obtain ⟨l, hl, -, h0⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 (hc.mapsTo hu)
  obtain ⟨t, ht⟩ := exists_tetrahedron_of_mem hd hy.label hl
  refine ⟨t, fun i hi => (ht i).2 (by_contra fun hn => ?_)⟩
  exact hi.elim (fun h => h ((hc.supp u hu i).1 (h0 i hn))) fun h => h (h0 i hn)

omit hy in
/-- The placed list lies in the target. -/
theorem place_mem (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4),
    cornerLabel (tetraList d) t b = V t b) (hu : u ∈ tetrahedraSpace dZ) :
    L u ∈ cutComplement V y ∧ L u ∈ tetrahedraSpace d :=
  ⟨hc.image_place.subset (mem_image_of_mem L hu),
    cutComplement_subset_space hd hV y (hc.image_place.subset (mem_image_of_mem L hu))⟩

section InTetrahedron

variable {t : Fin (tetraList d).length} {k : Fin 7} (hk : y (t, k.castLE (by norm_num)) ≠ 0)
  {A : Finset (Fin 4)} (hA : IsDiscSide k A)
include hk hA

/-- **The map back keeps the halves.** -/
theorem half_collapse (hu : u ∈ tetrahedraSpace dZ) (hut : ∀ i, L u i ≠ 0 → i ∈ range (V t))
    (h58 : 5 / 8 ≤ ∑ b ∈ A, L u (V t b)) : 1 / 2 ≤ ∑ b ∈ A, Q u (V t b) := by
  classical
  have hQt : ∀ {v}, v ∈ tetrahedraSpace dZ → (∀ i, L v i ≠ 0 → i ∈ range (V t)) →
      ∀ i, Q v i ≠ 0 → i ∈ range (V t) := fun hv hvt i hi =>
    hvt i fun h => hi ((hc.supp _ hv i).2 h)
  have hmid : ∀ {v}, v ∈ tetrahedraSpace dZ → (∀ i, L v i ≠ 0 → i ∈ range (V t)) →
      (∑ b ∈ A, Q v (V t b) = 1 / 2 ↔
        3 / 8 ≤ ∑ b ∈ A, L v (V t b) ∧ ∑ b ∈ A, L v (V t b) ≤ 5 / 8) := fun hv hvt => by
    rw [← (discSide_iff hy hk hA (hc.mapsTo hv) (hQt hv hvt)).1, hc.band _ hv,
      (discSide_iff hy hk hA (hc.place_mem hd hy.label hv).2 hvt).2.1]
  rcases h58.eq_or_lt with he | hlt
  · exact ((hmid hu hut).2 ⟨by linarith, he.ge⟩).ge
  -- the open half is convex
  set C : Set (Fin (d.1 + 1) → ℝ) := {a | (a ∈ stdSimplex ℝ (Fin (d.1 + 1)) ∧
    ∀ i, i ∉ range (V t) → a i = 0) ∧ 5 / 8 < ∑ b ∈ A, a (V t b)} with hCdef
  have hspace : ∀ a ∈ C, a ∈ tetrahedraSpace d ∧ ∀ i, a i ≠ 0 → i ∈ range (V t) := by
    rintro a ⟨⟨ha1, ha0⟩, -⟩
    obtain ⟨l, hl, e⟩ := mem_tetraList.1 (List.getElem_mem (l := tetraList d) t.isLt)
    refine ⟨NormalSurfaces.Conjugacy.mem_tetrahedraSpace.2 ⟨l, hl, ha1, fun i hi => ha0 i ?_⟩,
      fun i hi => by_contra fun h => hi (ha0 i h)⟩
    rw [mem_range_label_iff hd hy.label, ← e, mem_sortLabels]
    exact fun h => hi h.2
  have hCcut : C ⊆ L '' tetrahedraSpace dZ := fun a ha => by
    rw [hc.image_place, (discSide_iff hy hk hA (hspace a ha).1 (hspace a ha).2).2.2.1]
    exact Or.inr ha.2.le
  have hconv : Convex ℝ C := by
    refine Convex.inter ((convex_stdSimplex ℝ _).inter ?_) ?_
    · exact fun a ha b hb p q _ _ _ i hi => by simp [ha i hi, hb i hi]
    · have h := convex_halfSpace_gt
        (∑ b ∈ A, LinearMap.proj (R := ℝ) (φ := fun _ : Fin (d.1 + 1) => ℝ) (V t b)).isLinear
        (5 / 8 : ℝ)
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.proj_apply] at h
      exact h
  set ψ := invFunOn L (tetrahedraSpace dZ)
  have hψ : LeftInvOn ψ L (tetrahedraSpace dZ) := hc.injOn_place.leftInvOn_invFunOn
  have : CompactSpace (tetrahedraSpace dZ) := compactSpace_tetrahedraSpace
  have hψc : ContinuousOn ψ (L '' tetrahedraSpace dZ) := by
    refine continuousOn_iff_isClosed.2 fun F hF => ⟨L '' (tetrahedraSpace dZ ∩ F),
      (((isCompact_iff_compactSpace.2 this).inter_right hF).image
        L.continuous_of_finiteDimensional).isClosed, ?_⟩
    ext a
    constructor
    · rintro ⟨hF', v, hv, rfl⟩
      exact ⟨⟨v, ⟨hv, by rwa [mem_preimage, hψ hv] at hF'⟩, rfl⟩, v, hv, rfl⟩
    · rintro ⟨⟨v, ⟨hv, hvF⟩, rfl⟩, ha⟩
      exact ⟨by rw [mem_preimage, hψ hv]; exact hvF, ha⟩
  set F : (Fin (d.1 + 1) → ℝ) → ℝ := fun a => ∑ b ∈ A, Q (ψ a) (V t b)
  have hF : ContinuousOn F C :=
    continuousOn_finsetSum _ fun b _ => (continuous_apply _).comp_continuousOn
      (Q.continuous_of_finiteDimensional.comp_continuousOn (hψc.mono hCcut))
  have hLu : L u ∈ C := by
    obtain ⟨l, -, h1, -⟩ :=
      NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 (hc.place_mem hd hy.label hu).2
    exact ⟨⟨h1, fun i hi => not_not.1 fun h => hi (hut i h)⟩, hlt⟩
  obtain ⟨b₀, hb₀⟩ := hA.compl.2.1
  set c : Fin (d.1 + 1) → ℝ := Pi.single (V t b₀) 1
  have hinj := hy.numbers.label_injective t
  have hc1 : ∑ b ∈ A, c (V t b) = 1 := by
    simp [c, Pi.single_apply, hinj.eq_iff, Finset.sum_ite_eq', hb₀]
  have hcC : c ∈ C := ⟨⟨single_mem_stdSimplex ℝ _, fun i hi =>
    Pi.single_eq_of_ne (M := fun _ => ℝ) (fun e : i = V t b₀ => hi ⟨b₀, e.symm⟩) _⟩,
    by rw [hc1]; norm_num⟩
  have hFc : F c = 1 := by
    obtain ⟨v, hv, hvc⟩ := hCcut hcC
    have hQv : ∀ i, i ≠ V t b₀ → Q v i = 0 := fun i hi =>
      (hc.supp v hv i).2 (by rw [hvc]; exact Pi.single_eq_of_ne (M := fun _ => ℝ) hi _)
    obtain ⟨l, -, h1, -⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 (hc.mapsTo hv)
    show ∑ b ∈ A, Q (ψ c) (V t b) = 1
    rw [← hvc, hψ hv, Finset.sum_eq_single b₀ (fun b _ hb => hQv _ fun e => hb (hinj e))
      (fun h => absurd hb₀ h), ← h1.2, Finset.sum_eq_single (V t b₀) (fun i _ hi => hQv i hi)
      (by simp)]
  by_contra! hu2
  have hFu : F (L u) < 1 / 2 := by simpa [F, hψ hu] using hu2
  obtain ⟨a, ha, hav⟩ := hconv.isPreconnected.intermediate_value hLu hcC hF
    (show (1 / 2 : ℝ) ∈ Icc (F (L u)) (F c) from ⟨hFu.le, by rw [hFc]; norm_num⟩)
  obtain ⟨v, hv, rfl⟩ := hCcut ha
  have hvt := (hspace _ ha).2
  have := ((hmid hv hvt).1 (by simpa [F, hψ hv] using hav)).2
  linarith [ha.2]

/-- **A preimage on every half.** -/
theorem exists_preimage_half {z : Fin (d.1 + 1) → ℝ} (hz : z ∈ tetrahedraSpace d)
    (hzt : ∀ i, z i ≠ 0 → i ∈ range (V t)) (hhalf : 1 / 2 ≤ ∑ b ∈ A, z (V t b)) :
    ∃ v ∈ tetrahedraSpace dZ, Q v = z ∧ (∀ i, L v i ≠ 0 → i ∈ range (V t)) ∧
      5 / 8 ≤ ∑ b ∈ A, L v (V t b) := by
  classical
  set K := tetrahedraSpace dZ ∩ (L ⁻¹' {a | (∀ i, i ∉ range (V t) → a i = 0) ∧
    5 / 8 ≤ ∑ b ∈ A, a (V t b)})
  have hgt : ∀ z ∈ tetrahedraSpace d, (∀ i, z i ≠ 0 → i ∈ range (V t)) →
      1 / 2 < ∑ b ∈ A, z (V t b) → z ∈ Q '' K := by
    intro z hz hzt hgt
    obtain ⟨v, hv, rfl⟩ := hc.surjOn hz
    have hvt : ∀ i, L v i ≠ 0 → i ∈ range (V t) := fun i hi =>
      hzt i fun h => hi ((hc.supp v hv i).1 h)
    refine ⟨v, ⟨hv, fun i hi => not_not.1 fun h => hi (hvt i h), ?_⟩, rfl⟩
    obtain ⟨hcut, hmem⟩ := hc.place_mem hd hy.label hv
    refine ((discSide_iff hy hk hA hmem hvt).2.2.1.1 hcut).resolve_left fun h38 => ?_
    have h1 := (discSide_iff hy hk hA hmem hvt).2.2.2
    have h2 := half_collapse hc hd hy hk hA.compl.1 hv hvt (by linarith)
    have h3 := (discSide_iff hy hk hA hz hzt).2.2.2
    linarith
  suffices h : z ∈ Q '' K by
    obtain ⟨v, ⟨hv, hvt, h58⟩, rfl⟩ := h
    exact ⟨v, hv, rfl, fun i hi => by_contra fun h => hi (hvt i h), h58⟩
  rcases hhalf.eq_or_lt with he | hlt
  swap
  · exact hgt z hz hzt hlt
  have : CompactSpace (tetrahedraSpace dZ) := compactSpace_tetrahedraSpace
  have hclosed : IsClosed (Q '' K) := by
    refine (((isCompact_iff_compactSpace.2 this).inter_right (IsClosed.preimage
      L.continuous_of_finiteDimensional ?_)).image Q.continuous_of_finiteDimensional).isClosed
    simp only [ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const).inter
        (isClosed_le continuous_const (continuous_finsetSum _ fun b _ => continuous_apply _))
  obtain ⟨b₀, hb₀⟩ := hA.compl.2.1
  have hinj := hy.numbers.label_injective t
  set c : Fin (d.1 + 1) → ℝ := Pi.single (V t b₀) 1
  obtain ⟨l, hl, e⟩ := mem_tetraList.1 (List.getElem_mem (l := tetraList d) t.isLt)
  obtain ⟨l', -, hz1, -⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hz
  have hpath : ∀ r ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap z c r ∈ Q '' K := by
    intro r hr
    have hsupp : ∀ i, AffineMap.lineMap z c r i ≠ 0 → i ∈ range (V t) := fun i hi =>
      by_contra fun hn => hi (by
        simp [AffineMap.lineMap_apply_module, not_not.1 fun h => hn (hzt i h), c,
          Pi.single_eq_of_ne (M := fun _ => ℝ) (fun e : i = V t b₀ => hn ⟨b₀, e.symm⟩)])
    refine hgt _ (NormalSurfaces.Conjugacy.mem_tetrahedraSpace.2 ⟨l, hl,
      (convex_stdSimplex ℝ _).lineMap_mem hz1 (single_mem_stdSimplex ℝ _) ⟨hr.1.le, hr.2⟩,
      fun i hi => not_not.1 fun h => hi ?_⟩) hsupp ?_
    · have := (mem_range_label_iff hd hy.label t i).1 (hsupp i h)
      rw [← e, mem_sortLabels] at this
      exact this.2
    · simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← he]
      have : ∑ b ∈ A, c (V t b) = 1 := by
        simp [c, Pi.single_apply, hinj.eq_iff, Finset.sum_ite_eq', hb₀]
      rw [this]
      linarith [hr.1]
  have h0 : z ∈ closure (AffineMap.lineMap z c '' Ioc (0 : ℝ) 1) := by
    refine mem_closure_image (f := fun r : ℝ => AffineMap.lineMap (k := ℝ) z c r) (x := 0)
      AffineMap.lineMap_continuous.continuousAt ?_ |> fun h => by simpa using h
    rw [closure_Ioc zero_ne_one]
    exact left_mem_Icc.2 zero_le_one
  exact hclosed.closure_subset_iff.2 (image_subset_iff.2 hpath) h0

end InTetrahedron

/-- The side of a placed point in a tetrahedron with a disc. -/
theorem exists_discSide {t : Fin (tetraList d).length} {k : Fin 7}
    (hk : y (t, k.castLE (by norm_num)) ≠ 0) (hu : u ∈ tetrahedraSpace dZ)
    (hut : ∀ i, L u i ≠ 0 → i ∈ range (V t)) :
    ∃ A, IsDiscSide k A ∧ 5 / 8 ≤ ∑ b ∈ A, L u (V t b) := by
  obtain ⟨hcut, hmem⟩ := hc.place_mem hd hy.label hu
  obtain ⟨-, -, hcc, hs⟩ := discSide_iff hy hk (A := separatedCorners k) (Or.inl rfl) hmem hut
  rcases hcc.1 hcut with h | h
  · exact ⟨_, Or.inr rfl, by linarith⟩
  · exact ⟨_, Or.inl rfl, h⟩

omit hc in
/-- A label on the side of a point is in every side with more weight. -/
theorem mem_of_isSideLabel {t : Fin (tetraList d).length} {k : Fin 7}
    (hk : y (t, k.castLE (by norm_num)) ≠ 0) {A : Finset (Fin 4)} (hA : IsDiscSide k A)
    {z : Fin (d.1 + 1) → ℝ} (hz : z ∈ tetrahedraSpace d) (hzt : ∀ i, z i ≠ 0 → i ∈ range (V t))
    (h : 1 / 2 < ∑ b ∈ A, z (V t b)) {b : Fin 4}
    (hb : IsSideLabel (placedBand V y {0}) z (V t b)) : b ∈ A := by
  have hsum := (discSide_iff hy hk hA hz hzt).2.2.2
  obtain ⟨h₁, h₂⟩ := ((isSideLabel_iff hd hy hz hzt).1 hb).2 k hk
  rw [separatedWeight_apply] at h₁ h₂
  by_contra hbA
  rcases hA with rfl | rfl
  · linarith [h₂ hbA]
  · rw [Finset.mem_compl, not_not] at hbA
    rw [compl_compl] at hsum
    linarith [h₁ hbA]

/-- A placed point has a label on its side. -/
theorem exists_isSideLabel (hu : u ∈ tetrahedraSpace dZ) :
    ∃ i, IsSideLabel (placedBand V y {0}) (L u) i := by
  obtain ⟨t, ht⟩ := hc.exists_tetrahedron hd hy hu
  have hut : ∀ v, L u v ≠ 0 → v ∈ range (V t) := fun v h => ht v (Or.inl h)
  have hmem := (hc.place_mem hd hy.label hu).2
  by_cases hex : ∃ k : Fin 7, y (t, k.castLE (by norm_num)) ≠ 0
  · obtain ⟨k, hk⟩ := hex
    obtain ⟨A, hA, h58⟩ := hc.exists_discSide hd hy hk hu hut
    obtain ⟨b, hb, hb0⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ b ∈ A, L u (V t b) ≠ 0 by linarith)
    have hsum := (discSide_iff hy hk hA hmem hut).2.2.2
    refine ⟨V t b, (isSideLabel_iff hd hy hmem hut).2 ⟨hb0, fun k' hk' => ?_⟩⟩
    obtain rfl := hy.eq_of_ne_zero hk' hk
    rw [separatedWeight_apply]
    rcases hA with rfl | rfl
    · exact ⟨fun _ => by linarith, fun h => absurd hb h⟩
    · rw [compl_compl] at hsum
      exact ⟨fun h => absurd h (Finset.mem_compl.1 hb), fun _ => by linarith⟩
  · obtain ⟨l, -, h1, -⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hmem
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.2.trans_ne one_ne_zero)
    obtain ⟨b, rfl⟩ := hut i hi
    exact ⟨V t b, (isSideLabel_iff hd hy hmem hut).2
      ⟨hi, fun k hk => absurd ⟨k, hk⟩ hex⟩⟩

/-- **One lift on each side.** -/
theorem existsUnique_lift {z : Fin (d.1 + 1) → ℝ} (hz : z ∈ tetrahedraSpace d) {i : Fin (d.1 + 1)}
    (hi : IsSideLabel (placedBand V y {0}) z i) :
    ∃! w, w ∈ tetrahedraSpace dZ ∧ Q w = z ∧ IsSideLabel (placedBand V y {0}) (L w) i := by
  classical
  obtain ⟨l, hl, -, h0⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hz
  obtain ⟨t, ht⟩ := exists_tetrahedron_of_mem hd hy.label hl
  have hzt : ∀ v, z v ≠ 0 → v ∈ range (V t) := fun v h =>
    (ht v).2 (by_contra fun hn => h (h0 v hn))
  obtain ⟨b, rfl⟩ := hzt i hi.1
  have hplace : ∀ {w}, w ∈ tetrahedraSpace dZ → Q w = z →
      L w ∈ tetrahedraSpace d ∧ ∀ v, L w v ≠ 0 → v ∈ range (V t) := fun hw he =>
    ⟨(hc.place_mem hd hy.label hw).2,
      fun v hv => hzt v fun h => hv ((hc.supp _ hw v).1 (he ▸ h))⟩
  by_cases hband : z ∈ placedBand V y {0}
  · obtain ⟨k, hk, hhalf⟩ := (mem_surface_iff hy hz hzt).1 hband
    rw [separatedWeight_apply] at hhalf
    have hsum := (discSide_iff hy hk (A := separatedCorners k) (Or.inl rfl) hz hzt).2.2.2
    obtain ⟨A, hA, hbA, hAz⟩ : ∃ A, IsDiscSide k A ∧ b ∈ A ∧
        ∑ c ∈ A, z (V t c) = 1 / 2 := by
      by_cases hb : b ∈ separatedCorners k
      · exact ⟨_, Or.inl rfl, hb, hhalf⟩
      · exact ⟨_, Or.inr rfl, Finset.mem_compl.2 hb, by linarith⟩
    obtain ⟨v, hv, hvz, hvt, hv58⟩ := exists_preimage_half hc hd hy hk hA hz hzt hAz.ge
    obtain ⟨v', hv', hv'z, hv't, hv'58⟩ :=
      exists_preimage_half hc hd hy hk hA.compl.1 hz hzt (by
        linarith [(discSide_iff hy hk hA hz hzt).2.2.2])
    have hside : ∀ {w}, w ∈ tetrahedraSpace dZ → Q w = z →
        (IsSideLabel (placedBand V y {0}) (L w) (V t b) ↔
          5 / 8 ≤ ∑ c ∈ A, L w (V t c)) := fun {w} hw he => by
      obtain ⟨hmem, hwt⟩ := hplace hw he
      obtain ⟨-, -, hcc, hs⟩ := discSide_iff hy hk hA hmem hwt
      constructor
      · intro h
        refine (hcc.1 (hc.place_mem hd hy.label hw).1).resolve_left fun h38 => ?_
        have := mem_of_isSideLabel hd hy hk hA.compl.1 hmem hwt (by linarith) h
        exact Finset.mem_compl.1 this hbA
      · intro h
        refine (isSideLabel_iff hd hy hmem hwt).2
          ⟨fun h0 => hi.1 (he ▸ (hc.supp w hw _).2 h0), fun k' hk' => ?_⟩
        obtain rfl := hy.eq_of_ne_zero hk' hk
        rw [separatedWeight_apply]
        rcases hA with rfl | rfl
        · exact ⟨fun _ => by linarith, fun hn => absurd hbA hn⟩
        · rw [compl_compl] at hs
          exact ⟨fun hn => absurd hn (Finset.mem_compl.1 hbA), fun _ => by linarith⟩
    refine ⟨v, ⟨hv, hvz, (hside hv hvz).2 hv58⟩, fun w ⟨hw, hwz, hwi⟩ => ?_⟩
    have hvv : v ≠ v' := fun e => by
      subst e
      linarith [(discSide_iff hy hk hA (hplace hv hvz).1 hvt).2.2.2]
    have hset : {v, v'} = tetrahedraSpace dZ ∩ Q ⁻¹' {z} := by
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.finite_of_ncard_ne_zero ?_)
      · rintro _ (rfl | rfl)
        exacts [⟨hv, hvz⟩, ⟨hv', hv'z⟩]
      · rw [hc.two z hband, Set.ncard_pair hvv]
      · rw [hc.two z hband]; norm_num
    have hmem : w ∈ ({v, v'} : Set (Fin (dZ.1 + 1) → ℝ)) := hset ▸ ⟨hw, hwz⟩
    rcases hmem with rfl | rfl
    · rfl
    · linarith [(discSide_iff hy hk hA (hplace hw hwz).1 (hplace hw hwz).2).2.2.2,
        (hside hw hwz).1 hwi]
  · obtain ⟨w, hw, rfl⟩ := hc.surjOn hz
    refine ⟨w, ⟨hw, rfl, ?_⟩, fun w' ⟨hw', he, _⟩ => hc.injOn ⟨hw', ?_⟩ ⟨hw, hband⟩ he⟩
    · obtain ⟨hmem, hwt⟩ := hplace hw rfl
      refine (isSideLabel_iff hd hy hmem hwt).2
        ⟨fun h => hi.1 ((hc.supp w hw _).2 h), fun k hk => ?_⟩
      obtain ⟨A, hA, h58⟩ := hc.exists_discSide hd hy hk hw hwt
      have hhalf := half_collapse hc hd hy hk hA hw hwt h58
      have hgt : 1 / 2 < ∑ c ∈ A, Q w (V t c) := lt_of_le_of_ne hhalf fun e =>
        hband ((discSide_iff hy hk hA hz hzt).1.2 e.symm)
      have hbA := mem_of_isSideLabel hd hy hk hA hz hzt hgt hi
      have hs := (discSide_iff hy hk hA hmem hwt).2.2.2
      rw [separatedWeight_apply]
      rcases hA with rfl | rfl
      · exact ⟨fun _ => by linarith, fun hn => absurd hbA hn⟩
      · rw [compl_compl] at hs
        exact ⟨fun hn => absurd hn (Finset.mem_compl.1 hbA), fun _ => by linarith⟩
    · rwa [mem_preimage, he]

end IsBandCollapse

end LowDimensionalTopology.Tower
