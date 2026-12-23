/-
The angles of two pictures agree at the faces they share.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.EdgeMatch.Flip
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Tori

/-!
# The angles at a shared face

Where a rim of a picture meets a face it runs into the slot of an end of the arc, at the height of
the bottom of the cone.  Two blocks see a shared face through one coordinate and its mirror image,
so their arcs there run through one strand of the pair, in one direction, and give one angle.

## Main results

* `Canon.CraneYetter.UsedPicture.exists_slot`: a point of a rim on a face;
* `Canon.ShadowRow.RowData.arcLabel_eq_and_angle_eq`: the angles agree at a shared face.
-/

open Set Metric Function

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {B : BlockArcs} {K : Set (Fin 5)} {J : Set (Fin 10)} {X : Type*} [TopologicalSpace X]
  {A : Set X} {face : Fin 5 → Set X} {coord : Fin 5 → X → ℂ × ℝ} {rim : Fin 10 → Set X}
  {angle : Fin 10 → X → Circle}

/-- A point of a rim on a face is on the circle of the slot of an end of the arc. -/
theorem UsedPicture.exists_slot (P : UsedPicture B K J A face coord rim angle) {k : Fin 5}
    (hk : k ∈ K) {j : Fin 10} (hj : j ∈ J) {y : X} (hy : y ∈ A) (hr : y ∈ rim j)
    (hf : y ∈ face k) :
    ∃ up m, B.endAt j up = (k, m) ∧
      coord k y = (slotPoint m (slotFlip up (angle j y : ℂ)), -1) := by
  have hmem := (P.mem_face_iff k hk y hy).1 hf
  rw [P.picture_face k hk y ⟨hy, hf⟩, modelConeBoundary,
    toSphereThree_injective.mem_set_image, (fingerPoint_injective k).mem_set_image] at hmem
  obtain ⟨hn, hlo, -⟩ := coneModel_bounds (.inr hmem)
  obtain ⟨p, hp, hle, hpe⟩ := (P.mem_rim_iff j hj y hy).1 hr
  obtain ⟨s, hs⟩ := P.picture_rim j hj y ⟨hy, hr⟩
  obtain ⟨-, rfl⟩ := B.ribbonTube_inj j j p (s, (angle j y : ℂ)) (by linarith [hp.le])
    (by rw [Circle.norm_coe]; norm_num) (toSphereThree_injective (hpe.symm.trans hs))
  have e : ribbonTube (B.arc j) (s, (angle j y : ℂ)) = fingerPoint k (coord k y) :=
    toSphereThree_injective (hs.symm.trans (P.picture_face k hk y ⟨hy, hf⟩))
  have h2 : (coord k y).2 = -1 := by
    rw [e] at hle
    simp [fingerPoint] at hle
    linarith
  have h1 : |fingerPoint k (coord k y) 0 - 16 * (k : ℕ)| ≤ 1 := by
    simp [fingerPoint, abs_mul]
    linarith [Complex.abs_re_le_norm (coord k y).1]
  obtain ⟨up, m, hend, -, -, hx, hz⟩ := exists_upright_of_mem (B := B) (Finset.mem_univ j)
    (k := k) (p := (s, (angle j y : ℂ))) (Circle.norm_coe _).le e h1
    (by simp [fingerPoint, h2]; norm_num)
  refine ⟨up, m, hend, Prod.ext ?_ h2⟩
  simp [fingerPoint, strandShift] at hx hz
  cases up <;>
    (apply Complex.ext <;> simp [slotPoint, slotFlip] at hx hz ⊢ <;> linarith)

/-- The mirror carries the disc of a slot to that of the mirrored slot. -/
theorem fingerMirror_slotPoint (m : Fin 4) (e : ℂ) :
    fingerMirror (slotPoint m e, -1) = (slotPoint m.rev (-(starRingEnd ℂ) e), -1) := by
  obtain ⟨h1, h2⟩ := strandPlace_rev m
  refine Prod.ext (Complex.ext ?_ ?_) rfl <;> simp [fingerMirror, slotPoint, h1, h2]
  ring

end Canon.CraneYetter

namespace Canon.ShadowRow

open CraneYetter
open Geometry.SimplicialComplex.ShadowPicture (BlockPattern)

namespace RowData

variable {ν σ τ : Type} (R : RowData ν σ τ) {Y : Type} [TopologicalSpace Y]
  {region : ν → Set Y} {face : σ → Set Y} {H : σ → Y → ℂ × ℝ} {rim : ν → Fin 10 → Set Y}
  {angle : ν → Fin 10 → Y → Circle}
  (P : ∀ ξ, UsedPicture (R.pattern ξ).arcs (R.fingers ξ) (R.usedArcs ξ) (region ξ)
    (fun k => face (R.side ξ k).1) (fun k => faceChart H (R.side ξ k)) (rim ξ) (angle ξ))

include P

/-- **The angles agree at a shared face.** A point of rims at a face where two blocks meet is of
one component and has one angle for both. -/
theorem arcLabel_eq_and_angle_eq {ξ η : ν} (hne : ξ ≠ η) {y : Y}
    (hy : y ∈ region ξ ∩ region η) {k l : Fin 5} (hk : k ∈ R.fingers ξ) (hl : l ∈ R.fingers η)
    (hkl : (R.side ξ k).1 = (R.side η l).1) (hf : y ∈ face (R.side ξ k).1) {a a' : Fin 10}
    (ha : a ∈ R.usedArcs ξ) (ha' : a' ∈ R.usedArcs η) (hr : y ∈ rim ξ a) (hr' : y ∈ rim η a') :
    R.arcLabel ξ a = R.arcLabel η a' ∧ angle ξ a y = angle η a' y := by
  obtain ⟨up, m, hend, hc⟩ := (P ξ).exists_slot hk ha hy.1 hr hf
  obtain ⟨up', m', hend', hc'⟩ := (P η).exists_slot hl ha' hy.2 hr'
    (show y ∈ face (R.side η l).1 from hkl ▸ hf)
  have hd := R.pairDir_endAt ξ a up
    ((R.mem_usedArcs_iff ξ a up).1 ha).1 ((R.mem_usedArcs_iff ξ a up).1 ha).2
  have hd' := R.pairDir_endAt η a' up'
    ((R.mem_usedArcs_iff η a' up').1 ha').1 ((R.mem_usedArcs_iff η a' up').1 ha').2
  have hl₁ := R.label_endAt ha up
  have hl₂ := R.label_endAt ha' up'
  rw [BlockPattern.arcs_endAt] at hend hend'
  simp only [hend, hend'] at hd hd' hl₁ hl₂
  have hside : R.side ξ k ≠ R.side η l := fun e =>
    hne (congrArg Prod.fst ((R.existsUnique_side _).unique (y₁ := (ξ, k)) (y₂ := (η, l))
      ⟨hk, e⟩ ⟨hl, rfl⟩))
  obtain ⟨⟨c, b⟩, hb⟩ : ∃ x, x = R.side ξ k := ⟨_, rfl⟩
  obtain ⟨⟨c', b'⟩, hb'⟩ : ∃ x, x = R.side η l := ⟨_, rfl⟩
  rw [← hb, ← hb'] at hside hkl
  rw [← hb] at hc hd hl₁
  rw [← hb'] at hc' hd' hl₂
  obtain rfl : c = c' := hkl
  have hmir : fingerMirror (slotPoint m (slotFlip up (angle ξ a y : ℂ)), -1) =
      (slotPoint m' (slotFlip up' (angle η a' y : ℂ)), -1) := by
    rw [← hc, ← hc']
    cases b <;> cases b' <;>
      first
      | exact absurd rfl hside
      | simp [faceChart, fingerMirror]
  rw [fingerMirror_slotPoint] at hmir
  have hcircle : ∀ (u : Bool) (z : Circle), ‖slotFlip u (z : ℂ)‖ ≤ 1 := fun u z => by
    rw [norm_slotFlip, Circle.norm_coe]
  obtain rfl : m.rev = m' := eq_of_mem_slotDisc
    (x := (slotPoint m' (slotFlip up' (angle η a' y : ℂ)), -1))
    (mem_slotDisc_iff.2 ⟨-(starRingEnd ℂ) (slotFlip up (angle ξ a y : ℂ)),
      by rw [norm_neg, Complex.norm_conj]; exact hcircle _ _, hmir.symm⟩)
    (mem_slotDisc_iff.2 ⟨slotFlip up' (angle η a' y : ℂ), hcircle _ _, rfl⟩)
  have he := slotPoint_injective _ (Prod.ext_iff.1 hmir).1
  have hup : up' = !up ∧ R.arcLabel ξ a = R.arcLabel η a' := by
    rw [← hd, ← hd', ← hl₁, ← hl₂]
    cases b <;> cases b' <;>
      first
      | exact absurd rfl hside
      | simp [pairSlot, pairDir]
  refine ⟨hup.2, Subtype.ext ?_⟩
  rw [hup.1] at he
  cases up
  · simp only [Bool.not_false, slotFlip, cond_false, cond_true] at he
    exact (starRingEnd ℂ).injective (neg_inj.1 he)
  · simp only [Bool.not_true, slotFlip, cond_false, cond_true, map_neg, Complex.conj_conj,
      neg_neg] at he
    exact he

end RowData

end Canon.ShadowRow

end
