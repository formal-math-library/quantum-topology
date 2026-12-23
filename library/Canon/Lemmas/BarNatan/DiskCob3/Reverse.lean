/-
Embedded cobordisms turned upside down.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Basic

/-!
# Cobordisms turned upside down

The reflection of the cylinder in its middle level carries the cobordisms from `S` to `S'` to the
cobordisms from `S'` to `S`.

## Main definitions

* `BarNatan.DiskCob3.reverse f`: the cobordism `f`, turned upside down.
-/

open Set Metric Topology CategoryTheory

noncomputable section

namespace BarNatan.DiskCob3

open CylinderCobordism (solidCylinder)
open EmbeddedCob3 (stack curtain mem_solidCylinder)

variable {B : Set ℂ} {S S' S'' : DiskCob3 B} {C C' : Set (ℂ × ℝ)}

/-- The reflection of `ℂ × ℝ` in the level `1 / 2`. -/
def flip : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) :=
  (Homeomorph.refl ℂ).prodCongr (Homeomorph.subLeft 1)

@[simp]
theorem flip_apply (z : ℂ) (t : ℝ) : flip (z, t) = (z, 1 - t) := rfl

@[simp]
theorem flip_flip (p : ℂ × ℝ) : flip (flip p) = p :=
  Prod.ext rfl (sub_sub_cancel 1 p.2)

theorem flip_mem_openCylinder {p : ℂ × ℝ} : flip p ∈ openCylinder ↔ p ∈ openCylinder := by
  obtain ⟨z, t⟩ := p
  rw [flip_apply, mem_openCylinder, mem_openCylinder]
  constructor <;> rintro ⟨h, h0, h1⟩ <;> exact ⟨h, by linarith, by linarith⟩

/-- A cobordism turned upside down is a cobordism. -/
theorem IsCobordism.reverse (hC : IsCobordism S S' C) : IsCobordism S' S (flip ⁻¹' C) := by
  refine .of_radial (hC.isCompact.isClosed.preimage flip.continuous) ?_ ?_ ?_ ?_ fun p hp hp' => ?_
  · rintro ⟨z, t⟩ hp
    have h : ‖z‖ ≤ 1 ∧ 0 ≤ 1 - t ∧ 1 - t ≤ 1 := mem_solidCylinder.1 (hC.subset_solidCylinder hp)
    exact mem_solidCylinder.2 ⟨h.1, by linarith [h.2.2], by linarith [h.2.1]⟩
  · obtain ⟨ε, hε, h⟩ := hC.exists_bottom
    exact ⟨ε, hε, fun z t ht ht' => h z (1 - t) (by linarith) (by linarith)⟩
  · obtain ⟨ε, hε, h⟩ := hC.exists_top
    exact ⟨ε, hε, fun z t ht ht' => h z (1 - t) (by linarith) (by linarith)⟩
  · obtain ⟨r, hr, h⟩ := hC.exists_radial
    exact ⟨r, hr, fun z t hz hz' ht ht' => h z (1 - t) hz hz' (by linarith) (by linarith)⟩
  · have h := (hC.isFlat _ hp (flip_mem_openCylinder.2 hp')).image_homeomorph flip.symm
    rwa [flip.symm_apply_apply, flip.image_symm] at h

theorem Isotopic.reverse (h : Isotopic C C') : Isotopic (flip ⁻¹' C) (flip ⁻¹' C') := by
  simpa using h.union (g := flip) (X := ∅) (fun p => flip_mem_openCylinder.1) fun p hp => hp.elim

/-- A cobordism turned upside down. -/
def reverse : (S ⟶ S') → (S' ⟶ S) :=
  Quotient.map (fun C => ⟨flip ⁻¹' C.1, C.2.reverse⟩) fun _ _ h => Isotopic.reverse h

theorem reverse_homMk (hC : IsCobordism S S' C) :
    reverse (homMk C hC) = homMk (flip ⁻¹' C) hC.reverse :=
  rfl

@[simp]
theorem reverse_reverse (f : S ⟶ S') : reverse (reverse f) = f := by
  obtain ⟨C, hC, rfl⟩ := exists_eq_homMk f
  have h : flip ⁻¹' (flip ⁻¹' C) = C := by
    ext p
    rw [mem_preimage, mem_preimage, flip_flip]
  simp only [reverse_homMk, h]

/-- The composite of two cobordisms turned upside down is the composite in the other order. -/
theorem reverse_comp (f : S ⟶ S') (g : S' ⟶ S'') : reverse (f ≫ g) = reverse g ≫ reverse f := by
  obtain ⟨C, hC, rfl⟩ := exists_eq_homMk f
  obtain ⟨D, hD, rfl⟩ := exists_eq_homMk g
  have h : flip ⁻¹' stack C D = stack (flip ⁻¹' D) (flip ⁻¹' C) := by
    ext ⟨z, t⟩
    rw [mem_preimage, flip_apply, EmbeddedCob3.mem_stack, EmbeddedCob3.mem_stack, or_comm]
    simp only [mem_preimage, flip_apply]
    ring_nf
  simp only [homMk_comp_homMk, reverse_homMk, h]

@[simp]
theorem reverse_id (S : DiskCob3 B) : reverse (𝟙 S) = 𝟙 S := by
  have h : flip ⁻¹' curtain S.curve = curtain S.curve := by
    ext ⟨z, t⟩
    rw [mem_preimage, flip_apply, EmbeddedCob3.mem_curtain, EmbeddedCob3.mem_curtain]
    constructor <;> rintro ⟨h, h0, h1⟩ <;> exact ⟨h, by linarith, by linarith⟩
  simp only [id_eq_homMk, reverse_homMk, h]

end BarNatan.DiskCob3
