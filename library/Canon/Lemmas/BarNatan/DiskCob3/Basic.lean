/-
Smoothings and cobordisms near the boundary of the cylinder, and cobordisms in parts of the
cylinder.
-/
import Canon.BarNatan.Bracket.DiskCob3

/-!
# Smoothings and cobordisms: first lemmas

## Main definitions

* `BarNatan.rays B`: the rays from the origin through the points of `B`.
* `BarNatan.DiskCob3.openCylinder`: the inside of the cylinder over the disc.
* `BarNatan.DiskCob3.lower`, `BarNatan.DiskCob3.upper`: the two halves of the cylinder, stretched to
  the cylinder.

## Main results

* `BarNatan.DiskCob3.exists_radial`, `BarNatan.DiskCob3.IsCobordism.exists_radial`: near the circle
  and near the wall, smoothings and cobordisms consist of the points over the rays.
* `BarNatan.DiskCob3.isSmoothing_of_radial`, `BarNatan.DiskCob3.IsCobordism.of_radial`: smoothings
  and cobordisms from this condition.
* `BarNatan.DiskCob3.Isotopic.union`: an isotopy in a part of the cylinder.
-/

open Set Metric Filter Topology CategoryTheory
open TopManifold (HasFlatChartAt)

namespace BarNatan

open CylinderCobordism (solidCylinder)
open EmbeddedCob3 (stack curtain)

/-- The rays from the origin through the points of `B`, for a set `B` of points of the unit
circle. -/
def rays (B : Set ℂ) : Set ℂ :=
  {z | ∃ b ∈ B, z = ‖z‖ * b}

namespace DiskCob3

variable {B : Set ℂ}

/-- The inside of the cylinder over the closed unit disc. -/
abbrev openCylinder : Set (ℂ × ℝ) := interior solidCylinder

theorem mem_openCylinder {z : ℂ} {t : ℝ} : (z, t) ∈ openCylinder ↔ ‖z‖ < 1 ∧ 0 < t ∧ t < 1 :=
  mem_interior_solidCylinder

theorem isOpen_openCylinder : IsOpen openCylinder := isOpen_interior

theorem openCylinder_subset : openCylinder ⊆ solidCylinder := interior_subset

/-! ### Smoothings and cobordisms near the boundary -/

/-- A point of the disc off the centre lies on a ray through `B` when its direction lies in `B`. -/
theorem smul_mem_rays {r : ℝ} (hr : 0 < r) {b : ℂ} (hb : b ∈ sphere (0 : ℂ) 1) :
    r • b ∈ rays B ↔ b ∈ B := by
  have hb1 : ‖b‖ = 1 := mem_sphere_zero_iff_norm.1 hb
  have hn : ‖r • b‖ = r := by rw [norm_smul, hb1, mul_one, Real.norm_of_nonneg hr.le]
  constructor
  · rintro ⟨b', hb', h⟩
    rw [hn, Complex.real_smul] at h
    rwa [mul_left_cancel₀ (by exact_mod_cast hr.ne') h]
  · exact fun h => ⟨b, h, by rw [hn, Complex.real_smul]⟩

theorem exists_smul_eq (z : ℂ) : ∃ b ∈ sphere (0 : ℂ) 1, ‖z‖ • b = z :=
  ⟨Complex.exp (z.arg * Complex.I),
    mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I z.arg), by
      rw [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]⟩

/-- Near the circle a smoothing consists of the points on the rays through `B`. -/
theorem exists_radial (S : DiskCob3 B) :
    ∃ r < 1, ∀ z : ℂ, r < ‖z‖ → ‖z‖ ≤ 1 → (z ∈ S.curve ↔ z ∈ rays B) := by
  obtain ⟨l, hl, h⟩ := mem_nhdsLE_iff_exists_Icc_subset.1 S.isRadial
  refine ⟨max l 0, max_lt hl one_pos, fun z hz hz' => ?_⟩
  rw [max_lt_iff] at hz
  obtain ⟨b, hb, e⟩ := exists_smul_eq z
  have h1 := h ⟨hz.1.le, hz'⟩ b hb
  rw [← smul_mem_rays hz.2 hb, e] at h1
  exact h1

/-- A closed curve in the disc that consists near the circle of the points on the rays through `B`
is a smoothing. -/
theorem isSmoothing_of_radial (hB : B.Finite) (hB' : B ⊆ sphere 0 1) {K : Set ℂ} (hK : IsClosed K)
    (hK' : K ⊆ closedBall 0 1) (h : ∃ r < 1, ∀ z : ℂ, r < ‖z‖ → ‖z‖ ≤ 1 → (z ∈ K ↔ z ∈ rays B))
    (hflat : ∀ z ∈ K, ‖z‖ < 1 → HasFlatChartAt 2 1 K z) : IsSmoothing B K := by
  refine ⟨hB, hB', (isCompact_closedBall 0 1).of_isClosed_subset hK hK', hK', hflat, ?_⟩
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨u, hu, hu'⟩ := exists_between (max_lt hr one_pos)
  rw [max_lt_iff] at hu
  refine mem_of_superset (Icc_mem_nhdsLE hu') fun s hs b hb => ?_
  have hs0 : 0 < s := hu.2.trans_le hs.1
  have hn : ‖s • b‖ = s := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hb, mul_one, Real.norm_of_nonneg hs0.le]
  rw [h _ (by rw [hn]; exact hu.1.trans_le hs.1) (by rw [hn]; exact hs.2), smul_mem_rays hs0 hb]

namespace IsCobordism

variable {S S' : DiskCob3 B} {C : Set (ℂ × ℝ)}

theorem exists_top (hC : IsCobordism S S' C) :
    ∃ ε > 0, ∀ z t, 1 - ε < t → t ≤ 1 → ((z, t) ∈ C ↔ z ∈ S.curve) :=
  let ⟨ε, hε, _, h, _⟩ := hC.exists_levels
  ⟨ε, hε, fun z t ht => h z t ht.le⟩

theorem exists_bottom (hC : IsCobordism S S' C) :
    ∃ ε > 0, ∀ z t, 0 ≤ t → t < ε → ((z, t) ∈ C ↔ z ∈ S'.curve) :=
  let ⟨ε, hε, _, _, h⟩ := hC.exists_levels
  ⟨ε, hε, fun z t ht ht' => h z t ht ht'.le⟩

/-- Near the wall a cobordism consists of the points over the rays through `B`. -/
theorem exists_radial (hC : IsCobordism S S' C) : ∃ r < 1, ∀ z t, r < ‖z‖ → ‖z‖ ≤ 1 → 0 ≤ t →
    t ≤ 1 → ((z, t) ∈ C ↔ z ∈ rays B) := by
  obtain ⟨l, hl, h⟩ := mem_nhdsLE_iff_exists_Icc_subset.1 hC.wall
  refine ⟨max l 0, max_lt hl one_pos, fun z t hz hz' ht ht' => ?_⟩
  rw [max_lt_iff] at hz
  obtain ⟨b, hb, e⟩ := exists_smul_eq z
  have h1 := h ⟨hz.1.le, hz'⟩ b hb t ⟨ht, ht'⟩
  rw [← smul_mem_rays hz.2 hb, e] at h1
  exact h1

/-- A cobordism from a closed surface that consists near the wall of the points over the rays
through `B`. -/
theorem of_radial (hC : IsClosed C) (hC' : C ⊆ solidCylinder)
    (top : ∃ ε > 0, ∀ z t, 1 - ε < t → t ≤ 1 → ((z, t) ∈ C ↔ z ∈ S.curve))
    (bottom : ∃ ε > 0, ∀ z t, 0 ≤ t → t < ε → ((z, t) ∈ C ↔ z ∈ S'.curve))
    (radial : ∃ r < 1, ∀ z t, r < ‖z‖ → ‖z‖ ≤ 1 → 0 ≤ t → t ≤ 1 → ((z, t) ∈ C ↔ z ∈ rays B))
    (flat : ∀ p ∈ C, p ∈ openCylinder → HasFlatChartAt 3 2 C p) : IsCobordism S S' C := by
  refine ⟨((isCompact_closedBall _ _).prod isCompact_Icc).of_isClosed_subset hC hC', hC', flat,
    ?_, ?_, ?_⟩
  · obtain ⟨ε, hε, h⟩ := top
    exact mem_of_superset (Ioc_mem_nhdsLE (sub_lt_self 1 hε)) fun t ht z => h z t ht.1 ht.2
  · obtain ⟨ε, hε, h⟩ := bottom
    exact mem_of_superset (Ico_mem_nhdsGE hε) fun t ht z => h z t ht.1 ht.2
  · obtain ⟨r, hr, h⟩ := radial
    obtain ⟨u, hu, hu'⟩ := exists_between (max_lt hr one_pos)
    rw [max_lt_iff] at hu
    refine mem_of_superset (Icc_mem_nhdsLE hu') fun s hs b hb t ht => ?_
    have hs0 : 0 < s := hu.2.trans_le hs.1
    have hn : ‖s • b‖ = s := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 hb, mul_one, Real.norm_of_nonneg hs0.le]
    rw [h _ t (by rw [hn]; exact hu.1.trans_le hs.1) (by rw [hn]; exact hs.2) ht.1 ht.2,
      smul_mem_rays hs0 hb]

end IsCobordism

/-! ### Isotopies -/

attribute [refl] Isotopic.refl

/-- A homeomorphism that fixes all points off the open cylinder carries the open cylinder to
itself. -/
theorem apply_mem_openCylinder {h : (ℂ × ℝ) ≃ₜ (ℂ × ℝ)} (hh : ∀ p ∉ openCylinder, h p = p)
    {p : ℂ × ℝ} (hp : p ∈ openCylinder) : h p ∈ openCylinder := by
  by_contra hn
  exact hn ((h.injective (hh _ hn)).symm ▸ hp)

/-- Two homeomorphisms that carry the open cylinder to itself and agree off it carry each set to
isotopic sets. -/
theorem isotopic_image {g g' : (ℂ × ℝ) ≃ₜ (ℂ × ℝ)}
    (hg : ∀ p, g p ∈ openCylinder ↔ p ∈ openCylinder) (h : ∀ p ∉ openCylinder, g p = g' p)
    (C : Set (ℂ × ℝ)) : Isotopic (g '' C) (g' '' C) := by
  refine isotopic_iff.2 ⟨g.symm.trans g', fun p hp => ?_, ?_⟩
  · rw [Homeomorph.trans_apply, ← h _ fun hp' => hp ?_, g.apply_symm_apply]
    rwa [← hg, g.apply_symm_apply] at hp'
  · rw [image_image]
    exact image_congr fun p _ => by simp

/-- An isotopy moves the part of a set in a smaller cylinder: if `g` stretches a part of the
cylinder to the cylinder, then isotopic sets `C`, `C'` placed in this part are isotopic, together
with a set `X` that has no point in the inside of this part. -/
theorem Isotopic.union {g : (ℂ × ℝ) ≃ₜ (ℂ × ℝ)} (hg : ∀ p, g p ∈ openCylinder → p ∈ openCylinder)
    {C C' X : Set (ℂ × ℝ)} (h : Isotopic C C') (hX : ∀ p ∈ X, g p ∉ openCylinder) :
    Isotopic (g ⁻¹' C ∪ X) (g ⁻¹' C' ∪ X) := by
  obtain ⟨e, he, rfl⟩ := isotopic_iff.1 h
  refine isotopic_iff.2 ⟨g.trans (e.trans g.symm), fun p hp => ?_, ?_⟩
  · simp [he _ fun hp' => hp (hg p hp')]
  · rw [image_union]
    congr 1
    · ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨g q, hq, by simp⟩
      · rintro ⟨q, hq, hqp⟩
        exact ⟨g.symm q, by simpa using hq, by simp [hqp]⟩
    · refine (image_congr fun p hp => ?_).trans (image_id X)
      simp [he _ (hX p hp)]

/-! ### The halves of the cylinder -/

/-- The lower half of the cylinder, stretched to the cylinder. -/
noncomputable def lower : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) :=
  (Homeomorph.refl ℂ).prodCongr (Homeomorph.mulLeft₀ 2 two_ne_zero)

/-- The upper half of the cylinder, stretched to the cylinder. -/
noncomputable def upper : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) :=
  (Homeomorph.refl ℂ).prodCongr ((Homeomorph.mulLeft₀ 2 two_ne_zero).trans (Homeomorph.subRight 1))

@[simp]
theorem lower_apply (z : ℂ) (t : ℝ) : lower (z, t) = (z, 2 * t) := rfl

@[simp]
theorem upper_apply (z : ℂ) (t : ℝ) : upper (z, t) = (z, 2 * t - 1) := rfl

theorem stack_eq_union (C D : Set (ℂ × ℝ)) : stack C D = lower.symm '' D ∪ upper.symm '' C := by
  rw [lower.image_symm, upper.image_symm]
  rfl

end DiskCob3

end BarNatan
