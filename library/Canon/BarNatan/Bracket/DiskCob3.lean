/-
The category of smoothings in a disc and of topological cobordisms in the cylinder over it.
-/
import Canon.BarNatan.EmbeddedCob3
import Canon.Lemmas.BarNatan.VerticalHomeo
import Canon.Lemmas.TopManifold.FlatCurtain

/-!
# The category `Cob³(B)` with topological cobordisms

Let `B` be a finite set of points of the unit circle.  The objects of Bar-Natan's category
`Cob³(B)` are the smoothings with boundary `B`, and its morphisms are the cobordisms between them
in the cylinder over the disc, up to isotopies that preserve the boundary.  In
`BarNatan.EmbeddedCob3` curves, surfaces and isotopies are smooth; here they are topological:
curves and surfaces are locally flat, and an isotopy is a continuous family of homeomorphisms.

## Main definitions

* `BarNatan.DiskCob3 B`: the category `Cob³(B)`.
* `BarNatan.DiskCob3.IsSmoothing B T`: the set `T` is a smoothing with boundary `B`, and
  `BarNatan.DiskCob3.Smoothing B`: the type of these smoothings.
* `BarNatan.DiskCob3.IsCobordism S S' C`: the set `C` is a cobordism from `S` to `S'`.
* `BarNatan.DiskCob3.Isotopic C C'`: an isotopy that fixes the boundary of the cylinder carries
  `C` to `C'`.
* `BarNatan.DiskCob3.homMk C hC`: the morphism that the cobordism `C` is up to isotopy.

## Main results

* `BarNatan.DiskCob3.isotopic_iff`: two sets are isotopic as soon as one homeomorphism that fixes
  the boundary of the cylinder carries one to the other.

## Implementation notes

Curves are straight near the circle, and surfaces are straight near the wall and the two discs.
So pictures can be glued along circles and surfaces along discs.
-/

open Set Metric Filter Topology unitInterval CategoryTheory TopManifold

namespace BarNatan

open CylinderCobordism (solidCylinder)
open EmbeddedCob3 (stack curtain)

namespace DiskCob3

/-- The set `T` is a **smoothing** with boundary `B`, for a finite set `B` of points of the unit
circle: a compact curve without crossings in the closed unit disc, made of arcs and closed loops,
which meets the circle in `B`.  The curve is locally flat inside the disc, and near the circle it
consists of the radial segments that end in the points of `B`. -/
def IsSmoothing (B T : Set ℂ) : Prop :=
  B.Finite ∧ B ⊆ sphere 0 1 ∧ IsCompact T ∧ T ⊆ closedBall 0 1 ∧
    (∀ z ∈ T, ‖z‖ < 1 → HasFlatChartAt 2 1 T z) ∧
    ∀ᶠ r : ℝ in 𝓝[≤] 1, ∀ b ∈ sphere (0 : ℂ) 1, (r • b ∈ T ↔ b ∈ B)

/-- The smoothings with boundary `B`. -/
def Smoothing (B : Set ℂ) : Type :=
  {T : Set ℂ // IsSmoothing B T}

variable {B : Set ℂ}

/-- The set of points of a smoothing. -/
def Smoothing.curve (S : Smoothing B) : Set ℂ :=
  S.1

/-- The set `C` is a **cobordism** from the smoothing `S` to the smoothing `S'`: a compact surface
in the solid cylinder `D × [0, 1]` over the closed unit disc `D` which is locally flat inside the
cylinder and straight near its boundary.  So near the top disc `C` is the product of `S` with an
interval, near the bottom disc it is the product of `S'` with an interval, and near the wall it
consists of the vertical strips over the radial segments that end in the points of `B`. -/
def IsCobordism (S S' : Smoothing B) (C : Set (ℂ × ℝ)) : Prop :=
  IsCompact C ∧ C ⊆ solidCylinder ∧
    (∀ p ∈ C, p ∈ interior solidCylinder → HasFlatChartAt 3 2 C p) ∧
    (∀ᶠ t : ℝ in 𝓝[≤] 1, ∀ z, ((z, t) ∈ C ↔ z ∈ S.curve)) ∧
    (∀ᶠ t : ℝ in 𝓝[≥] 0, ∀ z, ((z, t) ∈ C ↔ z ∈ S'.curve)) ∧
    ∀ᶠ r : ℝ in 𝓝[≤] 1, ∀ b ∈ sphere (0 : ℂ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ((r • b, t) ∈ C ↔ b ∈ B)

/-- An **isotopy** that fixes the boundary of the solid cylinder carries the set `C` to the set
`C'`: there is a continuous family `H s`, for `s` in `[0, 1]`, of homeomorphisms of space, each of
which moves only points inside the cylinder, such that `H 0` is the identity and `H 1` maps `C`
onto `C'`. -/
def Isotopic (C C' : Set (ℂ × ℝ)) : Prop :=
  ∃ H : I → (ℂ × ℝ) ≃ₜ (ℂ × ℝ), Continuous (fun x : I × ℂ × ℝ => H x.1 x.2) ∧
    (∀ p, H 0 p = p) ∧ (∀ s, ∀ p ∉ interior solidCylinder, H s p = p) ∧ H 1 '' C = C'

/-! ### The parts of the definitions -/

namespace Smoothing

variable (S : Smoothing B)

include S in
theorem finite : B.Finite := S.2.1

include S in
theorem subset_sphere : B ⊆ sphere 0 1 := S.2.2.1

theorem isCompact : IsCompact S.curve := S.2.2.2.1

theorem subset_closedBall : S.curve ⊆ closedBall 0 1 := S.2.2.2.2.1

theorem isFlat : ∀ z ∈ S.curve, ‖z‖ < 1 → HasFlatChartAt 2 1 S.curve z := S.2.2.2.2.2.1

theorem isRadial : ∀ᶠ r : ℝ in 𝓝[≤] 1, ∀ b ∈ sphere (0 : ℂ) 1, (r • b ∈ S.curve ↔ b ∈ B) :=
  S.2.2.2.2.2.2

end Smoothing

variable {S S' S'' : Smoothing B} {C D : Set (ℂ × ℝ)}

namespace IsCobordism

variable (hC : IsCobordism S S' C)

include hC

theorem isCompact : IsCompact C := hC.1

theorem subset_solidCylinder : C ⊆ solidCylinder := hC.2.1

theorem isFlat : ∀ p ∈ C, p ∈ interior solidCylinder → HasFlatChartAt 3 2 C p := hC.2.2.1

theorem top : ∀ᶠ t : ℝ in 𝓝[≤] 1, ∀ z, ((z, t) ∈ C ↔ z ∈ S.curve) := hC.2.2.2.1

theorem bottom : ∀ᶠ t : ℝ in 𝓝[≥] 0, ∀ z, ((z, t) ∈ C ↔ z ∈ S'.curve) := hC.2.2.2.2.1

theorem wall : ∀ᶠ r : ℝ in 𝓝[≤] 1, ∀ b ∈ sphere (0 : ℂ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    ((r • b, t) ∈ C ↔ b ∈ B) :=
  hC.2.2.2.2.2

end IsCobordism

/-! ### Isotopies -/

theorem mem_interior_solidCylinder {p : ℂ × ℝ} :
    p ∈ interior solidCylinder ↔ ‖p.1‖ < 1 ∧ 0 < p.2 ∧ p.2 < 1 := by
  rw [solidCylinder, interior_prod_eq, interior_closedBall _ one_ne_zero, interior_Icc]
  simp

/-- **Alexander's trick**: two sets are isotopic as soon as one homeomorphism that moves only
points inside the cylinder carries one to the other. -/
theorem isotopic_iff {C C' : Set (ℂ × ℝ)} : Isotopic C C' ↔
    ∃ h : (ℂ × ℝ) ≃ₜ (ℂ × ℝ), (∀ p ∉ interior solidCylinder, h p = p) ∧ h '' C = C' := by
  refine ⟨fun ⟨H, _, _, hs, h1⟩ => ⟨H 1, hs 1, h1⟩, fun ⟨h, hs, h1⟩ => ?_⟩
  have hK : Convex ℝ solidCylinder := (convex_closedBall 0 1).prod (convex_Icc 0 1)
  have hb : Bornology.IsBounded solidCylinder := isBounded_closedBall.prod (isBounded_Icc 0 1)
  obtain ⟨H, hc, h0, hoff, rfl⟩ :=
    h.exists_isotopy_of_eq_off hK.interior (hb.subset interior_subset) hs
  exact ⟨H, hc, h0, hoff, h1⟩

theorem Isotopic.refl (C : Set (ℂ × ℝ)) : Isotopic C C :=
  isotopic_iff.2 ⟨Homeomorph.refl _, fun _ _ => rfl, image_id C⟩

theorem Isotopic.symm {C C' : Set (ℂ × ℝ)} (h : Isotopic C C') : Isotopic C' C := by
  obtain ⟨g, hg, rfl⟩ := isotopic_iff.1 h
  refine isotopic_iff.2 ⟨g.symm, fun p hp => g.symm_apply_eq.2 (hg p hp).symm, ?_⟩
  rw [← image_comp, g.symm_comp_self, image_id]

theorem Isotopic.trans {C C' C'' : Set (ℂ × ℝ)} (h : Isotopic C C') (h' : Isotopic C' C'') :
    Isotopic C C'' := by
  obtain ⟨g, hg, rfl⟩ := isotopic_iff.1 h
  obtain ⟨k, hk, rfl⟩ := isotopic_iff.1 h'
  exact isotopic_iff.2 ⟨g.trans k, fun p hp => by
    rw [Homeomorph.trans_apply, hg p hp, hk p hp], image_comp k g C⟩

/-- The homeomorphism of `ℂ × ℝ` that carries the solid cylinder onto its lower half, for `c = 0`,
or onto its upper half, for `c = 1`. -/
noncomputable def halve (c : ℝ) : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) :=
  (Homeomorph.refl ℂ).prodCongr ((Homeomorph.addRight c).trans (Homeomorph.mulRight₀ 2⁻¹ (by simp)))

theorem halve_apply (c : ℝ) (p : ℂ × ℝ) : halve c p = (p.1, (p.2 + c) / 2) := rfl

theorem stack_eq (C D : Set (ℂ × ℝ)) : stack C D = halve 0 '' D ∪ halve 1 '' C := by
  rw [EmbeddedCob3.stack_eq_union]
  congr 2
  funext p
  rw [halve_apply, add_zero]

/-- A homeomorphism that moves only points inside the cylinder, carried out in the lower or in the
upper half of the cylinder. -/
theorem exists_homeomorph_halve (c : ℝ) {g : (ℂ × ℝ) ≃ₜ (ℂ × ℝ)}
    (hg : ∀ p ∉ interior solidCylinder, g p = p) : ∃ k : (ℂ × ℝ) ≃ₜ (ℂ × ℝ),
      (∀ p, ¬(‖p.1‖ < 1 ∧ c / 2 < p.2 ∧ p.2 < (c + 1) / 2) → k p = p) ∧
      ∀ C, k '' (halve c '' C) = halve c '' (g '' C) := by
  refine ⟨(halve c).symm.trans (g.trans (halve c)), fun p hp => ?_, fun C => ?_⟩
  · obtain ⟨q, rfl⟩ := (halve c).surjective p
    rw [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, Homeomorph.trans_apply, hg]
    rw [halve_apply] at hp
    refine fun hq => hp ?_
    have := mem_interior_solidCylinder.1 hq
    exact ⟨this.1, by dsimp only; linarith, by dsimp only; linarith⟩
  · simp only [← image_comp]
    congr 1
    funext p
    simp

/-- Stacks of isotopic sets are isotopic. -/
theorem Isotopic.stack {C C' D D' : Set (ℂ × ℝ)} (hC : C ⊆ solidCylinder)
    (hD' : D' ⊆ solidCylinder) (h : Isotopic C C') (h' : Isotopic D D') :
    Isotopic (stack C D) (stack C' D') := by
  obtain ⟨g, hg, rfl⟩ := isotopic_iff.1 h
  obtain ⟨k, hk, rfl⟩ := isotopic_iff.1 h'
  obtain ⟨u, hu, hu'⟩ := exists_homeomorph_halve 1 hg
  obtain ⟨l, hl, hl'⟩ := exists_homeomorph_halve 0 hk
  refine isotopic_iff.2 ⟨l.trans u, fun p hp => ?_, ?_⟩
  · rw [mem_interior_solidCylinder] at hp
    rw [Homeomorph.trans_apply, hl p fun h => hp ⟨h.1, by linarith, by linarith⟩,
      hu p fun h => hp ⟨h.1, by linarith, by linarith⟩]
  · have e1 : l '' (halve 1 '' C) = halve 1 '' C := by
      refine (image_congr fun p hp => hl p ?_).trans (image_id' _)
      obtain ⟨q, hq, rfl⟩ := hp
      have := (EmbeddedCob3.mem_solidCylinder'.1 (hC hq)).2.1
      rw [halve_apply]
      rintro ⟨-, -, h⟩
      dsimp only at h
      linarith
    have e2 : u '' (halve 0 '' (k '' D)) = halve 0 '' (k '' D) := by
      refine (image_congr fun p hp => hu p ?_).trans (image_id' _)
      obtain ⟨q, hq, rfl⟩ := hp
      have := (EmbeddedCob3.mem_solidCylinder'.1 (hD' hq)).2.2
      rw [halve_apply]
      rintro ⟨-, h, -⟩
      dsimp only at h
      linarith
    rw [stack_eq, stack_eq, image_union]
    show (u ∘ l) '' _ ∪ (u ∘ l) '' _ = _
    rw [image_comp, image_comp, hl', e1, e2, hu']

/-! ### Curtains and stacks -/

/-- Near the top disc and near the bottom disc a cobordism is the curtain over its edge there. -/
theorem IsCobordism.exists_levels (hC : IsCobordism S S' C) : ∃ ε > 0, ε < 1 ∧
    (∀ z t, 1 - ε ≤ t → t ≤ 1 → ((z, t) ∈ C ↔ z ∈ S.curve)) ∧
      ∀ z t, 0 ≤ t → t ≤ ε → ((z, t) ∈ C ↔ z ∈ S'.curve) := by
  obtain ⟨l, hl, h⟩ := mem_nhdsLE_iff_exists_Icc_subset.1 hC.top
  obtain ⟨u, hu, h'⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hC.bottom
  obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min one_pos (lt_min (sub_pos.2 hl) hu))
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hε'
  obtain ⟨h2, h3⟩ := lt_min_iff.1 h2
  exact ⟨ε, hε, h1, fun z t ht ht' => h ⟨by linarith, ht'⟩ z,
    fun z t ht ht' => h' ⟨ht, by linarith⟩ z⟩

/-- The vertical curtain over a smoothing is a cobordism. -/
theorem isCobordism_curtain (S : Smoothing B) : IsCobordism S S (curtain S.curve) := by
  refine ⟨S.isCompact.prod isCompact_Icc, EmbeddedCob3.curtain_subset S.subset_closedBall,
    fun p hp hp' => ?_,
    mem_of_superset (Icc_mem_nhdsLE zero_lt_one) fun t ht z => and_iff_left ht,
    mem_of_superset (Icc_mem_nhdsGE zero_lt_one) fun t ht z => and_iff_left ht,
    S.isRadial.mono fun r hr b hb t ht => (and_iff_left ht).trans (hr b hb)⟩
  rw [mem_interior_solidCylinder] at hp'
  refine ((S.isFlat p.1 hp.1 hp'.1).prod_univ p.2).of_inter_eq (W := Prod.snd ⁻¹' Ioo (0 : ℝ) 1)
    (isOpen_Ioo.preimage continuous_snd) hp'.2 ?_
  ext q
  exact and_congr_left fun hq => ⟨fun h => ⟨h.1, Ioo_subset_Icc_self hq⟩, fun h => ⟨h.1, trivial⟩⟩

/-- A cobordism from `S` to `S'` stacked on a cobordism from `S'` to `S''` is a cobordism. -/
theorem IsCobordism.stack (hC : IsCobordism S S' C) (hD : IsCobordism S' S'' D) :
    IsCobordism S S'' (stack C D) := by
  have hCs := hC.subset_solidCylinder
  have hDs := hD.subset_solidCylinder
  obtain ⟨ε, hε, hε1, hCt, hCb⟩ := hC.exists_levels
  obtain ⟨δ, hδ, hδ1, hDt, hDb⟩ := hD.exists_levels
  have hlow : ∀ q : ℂ × ℝ, q.2 < 1 / 2 → (q ∈ EmbeddedCob3.stack C D ↔ q ∈ halve 0 '' D) :=
    fun q hq => by
      rw [stack_eq, mem_union, or_iff_left]
      rintro ⟨w, hw, rfl⟩
      have := (hCs hw).2.1
      rw [halve_apply] at hq
      linarith
  have hhigh : ∀ q : ℂ × ℝ, 1 / 2 < q.2 → (q ∈ EmbeddedCob3.stack C D ↔ q ∈ halve 1 '' C) :=
    fun q hq => by
      rw [stack_eq, mem_union, or_iff_right]
      rintro ⟨w, hw, rfl⟩
      have := (hDs hw).2.2
      rw [halve_apply] at hq
      linarith
  refine ⟨?_, EmbeddedCob3.stack_subset hCs hDs, fun p hp hp' => ?_, ?_, ?_, ?_⟩
  · rw [stack_eq]
    exact (hD.isCompact.image (halve 0).continuous).union (hC.isCompact.image (halve 1).continuous)
  · rw [mem_interior_solidCylinder] at hp'
    rcases lt_trichotomy p.2 (1 / 2) with h | h | h
    · obtain ⟨q, hq, rfl⟩ := (hlow p h).1 hp
      have h' : (q.2 + 0) / 2 < 1 / 2 := h
      have h0 : 0 < (q.2 + 0) / 2 := hp'.2.1
      refine ((hD.isFlat q hq (mem_interior_solidCylinder.2 ⟨hp'.1, by linarith,
        by linarith⟩)).image_homeomorph (halve 0)).of_inter_eq (W := Prod.snd ⁻¹' Iio (1 / 2))
        (isOpen_Iio.preimage continuous_snd) h ?_
      ext q
      exact and_congr_left fun hq => (hlow q hq).symm
    · have key : ∀ q : ℂ × ℝ, q.2 ∈ Ioo (1 / 2 - δ / 2) (1 / 2 + ε / 2) →
          (q ∈ EmbeddedCob3.stack C D ↔ q.1 ∈ S'.curve) := fun q hq =>
        EmbeddedCob3.seam_iff (fun h => hDt _ _ (by linarith [hq.1]) h)
          (fun h h' => by linarith [(hDs h').2.2]) (fun h => hCb _ _ h (by linarith [hq.2]))
          (fun h h' => by linarith [(hCs h').2.1])
          ((le_total q.2 (1 / 2)).imp (fun h => by linarith) fun h => by linarith)
      have hpW : p.2 ∈ Ioo (1 / 2 - δ / 2) (1 / 2 + ε / 2) := ⟨by linarith, by linarith⟩
      refine ((S'.isFlat p.1 ((key p hpW).1 hp) hp'.1).prod_univ p.2).of_inter_eq
        (isOpen_Ioo.preimage continuous_snd) hpW ?_
      ext q
      exact and_congr_left fun hq => (and_iff_left trivial).trans (key q hq).symm
    · obtain ⟨q, hq, rfl⟩ := (hhigh p h).1 hp
      have h' : 1 / 2 < (q.2 + 1) / 2 := h
      have h1 : (q.2 + 1) / 2 < 1 := hp'.2.2
      refine ((hC.isFlat q hq (mem_interior_solidCylinder.2 ⟨hp'.1, by linarith,
        by linarith⟩)).image_homeomorph (halve 1)).of_inter_eq (W := Prod.snd ⁻¹' Ioi (1 / 2))
        (isOpen_Ioi.preimage continuous_snd) h ?_
      ext q
      exact and_congr_left fun hq => (hhigh q hq).symm
  · refine mem_of_superset (Icc_mem_nhdsLE (sub_lt_self 1 (half_pos hε))) fun t ht z => ?_
    have h1 := ht.1
    have h2 := ht.2
    rw [EmbeddedCob3.mem_stack_of_gt hDs (by linarith)]
    exact hCt z _ (by linarith) (by linarith)
  · refine mem_of_superset (Icc_mem_nhdsGE (half_pos hδ)) fun t ht z => ?_
    have h1 := ht.1
    have h2 := ht.2
    rw [EmbeddedCob3.mem_stack_of_lt hCs (by linarith)]
    exact hDb z _ (by linarith) (by linarith)
  · filter_upwards [hC.wall, hD.wall] with r hr hr' b hb t ht
    rw [EmbeddedCob3.mem_stack]
    rcases le_total t (1 / 2) with h | h
    · rw [hr' b hb _ ⟨by linarith [ht.1], by linarith⟩, or_iff_left_of_imp]
      exact fun h' => (hr b hb _ (hCs h').2).1 h'
    · rw [hr b hb _ ⟨by linarith, by linarith [ht.2]⟩, or_iff_right_of_imp]
      exact fun h' => (hr' b hb _ (hDs h').2).1 h'

/-! ### The laws of a category -/

/-- Two cobordisms are isotopic if an increasing bijection `φ` of the interval `[0, 1]` carries the
heights of the points of one to those of the points of the other. -/
theorem isotopic_of_reparam {T T' : Smoothing B} {C' : Set (ℂ × ℝ)} (hC : IsCobordism S S' C)
    (hC' : IsCobordism T T' C') {φ : ℝ → ℝ} (hφ : Continuous φ) (hmono : StrictMonoOn φ (Icc 0 1))
    (h0 : φ 0 = 0) (h1 : φ 1 = 1)
    (h : ∀ z, ∀ t ∈ Icc (0 : ℝ) 1, ((z, t) ∈ C ↔ (z, φ t) ∈ C')) : Isotopic C C' := by
  obtain ⟨l, hl, hw⟩ := mem_nhdsLE_iff_exists_Icc_subset.1 (hC.wall.and hC'.wall)
  obtain ⟨g, hg, hg1, hgφ⟩ := exists_vertical_homeomorph hφ hmono h0 h1
    (sub_pos.2 (max_lt hl one_pos))
  have hmem : ∀ p, g p ∈ solidCylinder ↔ p ∈ solidCylinder := fun p => by
    by_cases hp : ‖p.1‖ < 1 ∧ 0 < p.2 ∧ p.2 < 1
    · refine iff_of_true (interior_subset (mem_interior_solidCylinder.2 ?_))
        (interior_subset (mem_interior_solidCylinder.2 hp))
      by_contra h
      exact h ((g.injective (hg _ h)).symm ▸ hp)
    · rw [hg p hp]
  have key : ∀ p, p ∈ C ↔ g p ∈ C' := fun p => by
    by_cases hp : p ∈ solidCylinder
    · rcases le_total ‖p.1‖ (max l 0) with hz | hz
      · rw [hgφ p (by linarith) hp.2]
        exact h p.1 p.2 hp.2
      · have hb : ‖p.1‖ • Complex.exp (p.1.arg * Complex.I) = p.1 := by
          rw [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
        have hb1 := mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I p.1.arg)
        obtain ⟨h1, h2⟩ := hw ⟨(le_max_left _ _).trans hz, mem_closedBall_zero_iff.1 hp.1⟩
        have h1 := h1 _ hb1 p.2 hp.2
        have h2 := h2 _ hb1 (g p).2 ((hmem p).2 hp).2
        rw [hb] at h1 h2
        rw [show (p.1, (g p).2) = g p from Prod.ext (hg1 p).symm rfl] at h2
        exact h1.trans h2.symm
    · exact iff_of_false (fun h => hp (hC.subset_solidCylinder h))
        fun h => hp ((hmem p).1 (hC'.subset_solidCylinder h))
  refine isotopic_iff.2 ⟨g, fun p hp => hg p fun h => hp (mem_interior_solidCylinder.2 h), ?_⟩
  ext q
  obtain ⟨p, rfl⟩ := g.surjective q
  rw [g.injective.mem_set_image, key]

/-- The curtain over the top edge of a cobordism stacked on the cobordism is isotopic to it. -/
theorem isotopic_curtain_stack (hC : IsCobordism S S' C) :
    Isotopic (EmbeddedCob3.stack (curtain S.curve) C) C := by
  obtain ⟨ε, hε, hε1, hCt, -⟩ := hC.exists_levels
  have hS := isCobordism_curtain S
  set c : ℝ := 2 * ε / (1 + ε) with hc
  have hc0 : 0 < c := by positivity
  have hc2 : c * (1 + ε) = 2 * ε := div_mul_cancel₀ _ (by positivity)
  refine isotopic_of_reparam (φ := fun t => min (2 * t) (1 - c * (1 - t))) (hS.stack hC) hC
    (by fun_prop) (fun a _ b _ h => min_lt_min (by linarith) (by nlinarith)) ?_ (by norm_num)
    fun z t ht => ?_
  · rw [mul_zero, sub_zero, mul_one, min_eq_left]
    nlinarith
  · rcases le_total t ((1 - ε) / 2) with h | h
    · rw [EmbeddedCob3.mem_stack_of_lt hS.subset_solidCylinder (by linarith), min_eq_left]
      nlinarith
    · have h1 := mul_le_mul_of_nonneg_left (by linarith : 1 - t ≤ (1 + ε) / 2) hc0.le
      have h2 := mul_nonneg hc0.le (sub_nonneg.2 ht.2)
      rw [min_eq_right (by nlinarith), hCt z _ (by linarith) (by linarith)]
      exact EmbeddedCob3.seam_iff (fun h' => hCt z _ (by linarith) h')
        (fun h' h'' => by linarith [(hC.subset_solidCylinder h'').2.2])
        (fun h' => and_iff_left ⟨h', by linarith [ht.2]⟩)
        (fun h' h'' => by linarith [(hS.subset_solidCylinder h'').2.1])
        ((le_total t (1 / 2)).imp (fun h => by linarith) fun h => by linarith)

/-- A cobordism stacked on the curtain over its bottom edge is isotopic to the cobordism. -/
theorem isotopic_stack_curtain (hC : IsCobordism S S' C) :
    Isotopic (EmbeddedCob3.stack C (curtain S'.curve)) C := by
  obtain ⟨ε, hε, hε1, -, hCb⟩ := hC.exists_levels
  have hS := isCobordism_curtain S'
  set c : ℝ := 2 * ε / (1 + ε) with hc
  have hc0 : 0 < c := by positivity
  have hc2 : c * (1 + ε) = 2 * ε := div_mul_cancel₀ _ (by positivity)
  refine isotopic_of_reparam (φ := fun t => max (2 * t - 1) (c * t)) (hC.stack hS) hC
    (by fun_prop) (fun a _ b _ h => max_lt_max (by linarith) (by nlinarith)) (by norm_num) ?_
    fun z t ht => ?_
  · rw [mul_one, mul_one, max_eq_left]
    · norm_num
    · nlinarith
  · rcases le_total ((1 + ε) / 2) t with h | h
    · rw [EmbeddedCob3.mem_stack_of_gt hS.subset_solidCylinder (by linarith), max_eq_left]
      nlinarith
    · have h1 := mul_le_mul_of_nonneg_left h hc0.le
      have h2 := mul_nonneg hc0.le ht.1
      rw [max_eq_right (by nlinarith), hCb z _ (by linarith) (by linarith)]
      exact EmbeddedCob3.seam_iff (fun h' => and_iff_left ⟨by linarith [ht.1], h'⟩)
        (fun h' h'' => by linarith [(hS.subset_solidCylinder h'').2.2])
        (fun h' => hCb z _ h' (by linarith))
        (fun h' h'' => by linarith [(hC.subset_solidCylinder h'').2.1])
        ((le_total t (1 / 2)).imp (fun h => by linarith) fun h => by linarith)

/-- Stacking is associative up to isotopy. -/
theorem isotopic_stack_assoc {T : Smoothing B} {E : Set (ℂ × ℝ)} (hC : IsCobordism S S' C)
    (hD : IsCobordism S' S'' D) (hE : IsCobordism S'' T E) :
    Isotopic (EmbeddedCob3.stack (EmbeddedCob3.stack C D) E)
      (EmbeddedCob3.stack C (EmbeddedCob3.stack D E)) := by
  refine isotopic_of_reparam (φ := fun t => max (t / 2) (max (t - 1 / 4) (2 * t - 1)))
    ((hC.stack hD).stack hE) (hC.stack (hD.stack hE)) (by fun_prop)
    (fun a _ b _ h => max_lt_max (by linarith) (max_lt_max (by linarith) (by linarith)))
    (by norm_num) (by norm_num) fun z t ht => ?_
  have out : ∀ {X : Set (ℂ × ℝ)}, X ⊆ solidCylinder → ∀ s, s < 0 ∨ 1 < s → (z, s) ∉ X :=
    fun hX s hs h => hs.elim (not_lt.2 (hX h).2.1) (not_lt.2 (hX h).2.2)
  have hCo := out hC.subset_solidCylinder
  have hDo := out hD.subset_solidCylinder
  have hEo := out hE.subset_solidCylinder
  simp only [EmbeddedCob3.mem_stack]
  rcases lt_trichotomy t (1 / 2) with h | rfl | h
  · rw [max_eq_left (max_le (by linarith) (by linarith)),
      show 2 * (2 * (t / 2)) = 2 * t by ring]
    have a1 := hDo (2 * (2 * t - 1)) (Or.inl (by linarith))
    have a2 := hCo (2 * (2 * t - 1) - 1) (Or.inl (by linarith))
    have a3 := hDo (2 * t - 1) (Or.inl (by linarith))
    have a4 := hCo (2 * (t / 2) - 1) (Or.inl (by linarith))
    tauto
  · norm_num
    have a1 := hCo (-1) (Or.inl (by norm_num))
    have a2 := hCo (-(1 / 2)) (Or.inl (by norm_num))
    tauto
  have a0 := hEo (2 * t) (Or.inr (by linarith))
  rcases lt_trichotomy t (3 / 4) with h' | rfl | h'
  · rw [max_eq_right (le_max_of_le_left (by linarith)), max_eq_left (by linarith),
      show 2 * (2 * (t - 1 / 4)) - 1 = 2 * (2 * t - 1) by ring]
    have a1 := hCo (2 * (2 * t - 1) - 1) (Or.inl (by linarith))
    have a2 := hEo (2 * (2 * (t - 1 / 4))) (Or.inr (by linarith))
    have a3 := hCo (2 * (t - 1 / 4) - 1) (Or.inl (by linarith))
    tauto
  · norm_num at a0 ⊢
    have a1 := hEo 2 (Or.inr (by norm_num))
    tauto
  · rw [max_eq_right (le_max_of_le_left (by linarith)), max_eq_right (by linarith)]
    have a1 := hDo (2 * (2 * t - 1)) (Or.inr (by linarith))
    have a2 := hEo (2 * (2 * (2 * t - 1))) (Or.inr (by linarith))
    have a3 := hDo (2 * (2 * (2 * t - 1)) - 1) (Or.inr (by linarith))
    tauto

/-! ### The category -/

/-- The relation of isotopy on the cobordisms from `S` to `S'`. -/
instance setoid (S S' : Smoothing B) : Setoid {C : Set (ℂ × ℝ) // IsCobordism S S' C} where
  r C C' := Isotopic C.1 C'.1
  iseqv := ⟨fun C => Isotopic.refl C.1, Isotopic.symm, Isotopic.trans⟩

/-- Smoothings with boundary `B` and cobordisms up to isotopy form a category: the identity of a
smoothing is the vertical curtain over it, and the composite of two cobordisms is the first one
stacked on the second one. -/
instance category (B : Set ℂ) : Category (Smoothing B) where
  Hom S S' := Quotient (setoid S S')
  id S := Quotient.mk _ ⟨curtain S.curve, isCobordism_curtain S⟩
  comp := Quotient.map₂ (fun C D => ⟨stack C.1 D.1, C.2.stack D.2⟩) fun C _ h _ D' h' =>
    Isotopic.stack C.2.subset_solidCylinder D'.2.subset_solidCylinder h h'
  id_comp := by
    rintro S S' ⟨C⟩
    exact Quotient.sound (isotopic_curtain_stack C.2)
  comp_id := by
    rintro S S' ⟨C⟩
    exact Quotient.sound (isotopic_stack_curtain C.2)
  assoc := by
    rintro S S' S'' T ⟨C⟩ ⟨D⟩ ⟨E⟩
    exact Quotient.sound (isotopic_stack_assoc C.2 D.2 E.2)

end DiskCob3

/-- The category **`Cob³(B)`** of Bar-Natan, for a finite set `B` of points of the unit circle.
Its objects are the smoothings with boundary `B`, the compact curves without crossings in the
closed unit disc that meet the circle in `B`.  A morphism from `S` to `S'` is a cobordism between
them up to isotopies that fix the boundary: a compact surface in the cylinder over the disc with
`S` on top, `S'` at the bottom and the vertical segments over `B` on the wall.  Morphisms are
composed by placing the first cobordism on top of the second one.

No orientation is recorded: the surfaces are orientable
(`BarNatan.DiscSystem.isOrientableManifold_of_mem_pieces`), and an orientation is no part of a
morphism.

The smooth category `BarNatan.EmbeddedCob3 B` has a functor to this one, which continues smooth
curves and surfaces along straight rays and strips near the boundary:
`BarNatan.DiskCob3.ofEmbedded`.

See more: bar-natan-tangles-cobordisms p.10
See more: bar-natan-tangles-cobordisms p.9
Convention: curves, surfaces and isotopies are topological; surfaces are orientable and carry no orientation; curves and surfaces are locally flat, and straight near the boundary; for `B = ∅` the curves lie in the open unit disc, which stands for the plane; if `B` is infinite or not on the circle there is no object. -/
def DiskCob3 (B : Set ℂ) : Cat.{0, 0} :=
  Cat.of (DiskCob3.Smoothing B)

namespace DiskCob3

variable {B : Set ℂ}

/-- The morphism of `Cob³(B)` that the cobordism `C` from `S` to `S'` is, up to isotopy. -/
def homMk {S S' : DiskCob3 B} (C : Set (ℂ × ℝ)) (hC : IsCobordism S S' C) : S ⟶ S' :=
  Quotient.mk (setoid S S') ⟨C, hC⟩

variable {S S' S'' : DiskCob3 B} {C C' D : Set (ℂ × ℝ)}

theorem exists_eq_homMk (f : S ⟶ S') : ∃ C hC, f = homMk C hC :=
  Quotient.inductionOn f fun C => ⟨C.1, C.2, rfl⟩

theorem homMk_eq_homMk {hC : IsCobordism S S' C} {hC' : IsCobordism S S' C'} :
    homMk C hC = homMk C' hC' ↔ Isotopic C C' :=
  Quotient.eq

theorem id_eq_homMk (S : DiskCob3 B) : 𝟙 S = homMk (curtain S.curve) (isCobordism_curtain S) :=
  rfl

theorem homMk_comp_homMk (hC : IsCobordism S S' C) (hD : IsCobordism S' S'' D) :
    homMk C hC ≫ homMk D hD = homMk (stack C D) (hC.stack hD) :=
  rfl

end DiskCob3

end BarNatan
