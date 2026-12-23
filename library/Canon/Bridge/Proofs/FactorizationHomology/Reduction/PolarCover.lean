/-
The cover of the plane without its origin by the complements of rays.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.DiskShrink
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PolarSectors
import Mathlib.Order.Interval.Set.Infinite

/-!
# The cover by slits

The complement of a ray is the image of a sector of a whole turn, a slit. The sectors on the two
sides of two rays are disjoint, so an embedded plane that avoids both rays factors through one of
them. Small squares about the centres of finitely many embedded planes avoid a ray, and then so do
those of the embeddings near them.

* `FactorizationHomology.Bridge.sectorData`, `arc`, `range_sectorHom`: the sector of an interval of
  angles.
* `FactorizationHomology.Bridge.slitHom`, `range_slitHom`: the slits.
* `FactorizationHomology.Bridge.exists_slit`: shrunk planes avoid a ray.
-/

universe u

open CategoryTheory Set Topology
open scoped Real

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface

variable {l r : ℝ}

/-- The sector between two angles at most a whole turn apart. -/
def sectorData (l r : ℝ) (h : l < r) (hw : r - l ≤ 2 * π) : SectorData where
  radial := IncreasingMap.id
  twist _ := 0
  contDiff_twist := contDiff_const
  angle := IncreasingMap.arctanBox ((l + r) / 2) (r := (r - l) / π)
    (div_pos (sub_pos.2 h) Real.pi_pos)
  narrow x y := by
    change (l + r) / 2 + (r - l) / π * Real.arctan x - ((l + r) / 2 + (r - l) / π * Real.arctan y) < _
    have hd : Real.arctan x - Real.arctan y < π := by
      linarith [Real.arctan_lt_pi_div_two x, Real.neg_pi_div_two_lt_arctan y]
    have hq : (r - l) / π * π = r - l := div_mul_cancel₀ _ Real.pi_pos.ne'
    nlinarith [mul_lt_mul_of_pos_left hd (div_pos (sub_pos.2 h) Real.pi_pos)]

theorem range_sectorData_angle (h : l < r) (hw : r - l ≤ 2 * π) :
    range (sectorData l r h hw).angle = Ioo l r := by
  have hk : 0 < (r - l) / π := div_pos (sub_pos.2 h) Real.pi_pos
  have hq : (r - l) / π * (π / 2) = (r - l) / 2 := by field_simp
  ext t
  constructor
  · rintro ⟨x, rfl⟩
    change (l + r) / 2 + (r - l) / π * Real.arctan x ∈ Ioo l r
    constructor
    · nlinarith [mul_lt_mul_of_pos_left (Real.neg_pi_div_two_lt_arctan x) hk]
    · nlinarith [mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two x) hk]
  · rintro ⟨h1, h2⟩
    refine ⟨Real.tan ((t - (l + r) / 2) / ((r - l) / π)), ?_⟩
    change (l + r) / 2 + (r - l) / π * Real.arctan _ = t
    rw [Real.arctan_tan (by rw [lt_div_iff₀ hk]; linarith) (by rw [div_lt_iff₀ hk]; linarith),
      mul_div_cancel₀ _ hk.ne']
    ring

/-- The points whose direction is an angle between two numbers. -/
def arc (l r : ℝ) : Set puncturedPlane.{u} :=
  direction ⁻¹' ((fun t : ℝ => (t : Real.Angle)) '' Ioo l r)

/-- The embedding of the plane onto the sector between two angles. -/
def sectorHom (l r : ℝ) (h : l < r) (hw : r - l ≤ 2 * π) :
    Surface.plane.{u} false ⟶ puncturedPlane :=
  (sectorData l r h hw).hom

theorem range_sectorHom (h : l < r) (hw : r - l ≤ 2 * π) :
    range (Hom.toContinuousMap (sectorHom.{u} l r h hw)) = arc l r := by
  ext x
  rw [sectorHom, SectorData.mem_range_hom_iff _ Function.surjective_id]
  rw [show (range fun t => ((sectorData l r h hw).angle t : Real.Angle)) =
    (fun t : ℝ => (t : Real.Angle)) '' range (sectorData l r h hw).angle from range_comp _ _,
    range_sectorData_angle]
  rfl

/-- The embedding of the plane onto the complement of the ray at an angle. -/
def slitHom (c : ℝ) : Surface.plane.{u} false ⟶ puncturedPlane :=
  sectorHom c (c + 2 * π) (by linarith [Real.pi_pos]) (by linarith)

theorem arc_turn (c : ℝ) : arc.{u} c (c + 2 * π) = {x | direction x ≠ c} := by
  ext x
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, ht⟩ h
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      ((ht.trans h : (t : Real.Angle) = c))
    have : (k : ℝ) ≠ 0 := fun e => by rw [e] at hk; linarith
    have hk1 : |(k : ℝ)| < 1 := abs_lt.2 ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    exact this (by exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hk1))
  · intro h
    obtain ⟨t, ht⟩ : ∃ t : ℝ, (t : Real.Angle) = direction x := ⟨_, (direction x).coe_toReal⟩
    obtain ⟨h1, h2⟩ := toIcoMod_mem_Ico Real.two_pi_pos c t
    refine ⟨_, ⟨h1.lt_of_ne fun e => h ?_, h2⟩, (Real.Angle.coe_toIcoMod t c).trans ht⟩
    rw [← ht, ← Real.Angle.coe_toIcoMod t c, ← e]

theorem range_slitHom (c : ℝ) :
    range (Hom.toContinuousMap (slitHom.{u} c)) = {x | direction x ≠ c} :=
  (range_sectorHom _ _).trans (arc_turn c)

variable {c c' : ℝ}

theorem arc_union_arc (h₁ : c < c') (h₂ : c' < c + 2 * π) :
    arc.{u} c c' ∪ arc c' (c + 2 * π) = {x | direction x ≠ c ∧ direction x ≠ c'} := by
  ext x
  have hsub : ∀ {a b a' b' : ℝ}, a' ≤ a → b ≤ b' → arc.{u} a b ⊆ arc a' b' := fun ha hb =>
    preimage_mono (image_mono (Ioo_subset_Ioo ha hb))
  constructor
  · rintro (hx | hx)
    · exact ⟨(arc_turn c).subset (hsub le_rfl h₂.le hx),
        (arc_turn c').subset (by
          obtain ⟨t, ⟨t1, t2⟩, ht⟩ := hx
          exact ⟨t + 2 * π, ⟨by linarith, by linarith⟩, by simpa using ht⟩)⟩
    · exact ⟨(arc_turn c).subset (hsub h₁.le le_rfl hx),
        (arc_turn c').subset (hsub le_rfl (by linarith) hx)⟩
  · rintro ⟨hc, hc'⟩
    obtain ⟨t, ⟨t1, t2⟩, ht⟩ := (arc_turn c).symm.subset hc
    rcases lt_trichotomy t c' with h | h | h
    · exact Or.inl ⟨t, ⟨t1, h⟩, ht⟩
    · exact absurd (h ▸ ht.symm) hc'
    · exact Or.inr ⟨t, ⟨h, t2⟩, ht⟩

theorem disjoint_arc (h₁ : c < c') (h₂ : c' < c + 2 * π) :
    Disjoint (arc.{u} c c') (arc c' (c + 2 * π)) := by
  rw [Set.disjoint_left]
  rintro x ⟨t, ⟨t1, t2⟩, ht⟩ ⟨s, ⟨s1, s2⟩, hs⟩
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    ((hs.trans ht.symm : (s : Real.Angle) = t))
  have hk1 : |(k : ℝ)| < 1 := abs_lt.2 ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have : (k : ℝ) = 0 := by exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hk1)
  rw [this] at hk
  linarith

/-- Small squares about the centres of finitely many embedded planes avoid a ray, at an angle
other than finitely many given ones. -/
theorem exists_slit {ι : Type*} [Finite ι] {D : ι → Surface.{u} false}
    (cov : ∀ i, DiskCover (D i)) (f : ∀ i, D i ⟶ puncturedPlane) (avoid : Finset Real.Angle) :
    ∃ c ρ : ℝ, 0 < ρ ∧ (c : Real.Angle) ∉ avoid ∧
      ∀ i, MapsTo (Hom.toContinuousMap (f i)) ((cov i).squares ρ)
        (range (Hom.toContinuousMap (slitHom c))) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hpt : ∀ i, ((cov i).squares 0).Finite := fun i => finite_iUnion fun a => by
    refine Set.Finite.image _ ((Set.finite_singleton (ModelDisk.ofPlane.{u} 0)).subset fun p hp => ?_)
    refine (ModelDisk.ofPlane_toPlane p).symm.trans (congrArg _ (PiLp.ext fun j => ?_))
    exact abs_nonpos_iff.1 (hp j)
  let bad : Finset Real.Angle :=
    avoid ∪ Finset.univ.biUnion fun i => ((hpt i).image fun x =>
      direction (Hom.toContinuousMap (f i) x)).toFinset
  obtain ⟨c, -, hc⟩ : ∃ c ∈ Ico (0 : ℝ) (2 * π), (c : Real.Angle) ∉ bad := by
    by_contra! h
    refine (Ico_infinite Real.two_pi_pos) (Set.Finite.of_finite_image
      (bad.finite_toSet.subset (image_subset_iff.2 fun t ht => h t ht)) ?_)
    intro s hs t ht hst
    exact ((toIcoMod_eq_self (a := 0) Real.two_pi_pos).2 (by simpa using hs)).symm.trans
      ((Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hst).elim fun k hk => by
        rw [show s = t + k • (2 * π) by rw [zsmul_eq_mul]; linarith, toIcoMod_add_zsmul]
        exact (toIcoMod_eq_self Real.two_pi_pos).2 (by simpa using ht))
  simp only [bad, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Set.Finite.mem_toFinset, not_or, not_exists] at hc
  have hU : IsOpen {x : puncturedPlane.{u} | direction x ≠ c} :=
    isOpen_ne.preimage direction.continuous
  choose ρ hρ hsub using fun i => (cov i).exists_squares_subset (ρ := 0)
    (hU.preimage (Hom.toContinuousMap (f i)).continuous) fun x hx h => hc.2 i ⟨x, hx, h⟩
  obtain ⟨ρ₀, h0, hle⟩ : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ i, ρ₀ ≤ ρ i := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, fun i => hι.elim i⟩
    · obtain ⟨i, -, hi⟩ := Finset.univ.exists_min_image ρ Finset.univ_nonempty
      exact ⟨ρ i, hρ i, fun j => hi j (Finset.mem_univ j)⟩
  refine ⟨c, ρ₀, h0, hc.1, fun i x hx => ?_⟩
  rw [range_slitHom]
  exact hsub i ((cov i).squares_mono (hle i) hx)

end FactorizationHomology.Bridge

end
