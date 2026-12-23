/-
Pictures in the patterns of the shapes of blocks from pictures in their planar patterns.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Rows.Planar
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.FaceTurns

/-!
# The twisted picture of a shape

A picture in the used part of the planar pattern of a shape is moved to one in the pattern of the
shape, the coordinates twisted at the finger `1` and the places along the arcs moved by functions
of the places alone.  There a turn by isotopies that rotate each slot rigidly turns the angle by
an amount that depends on the place alone.

## Main results

* `Canon.CraneYetter.BlockArcs.mem_Icc_of_tube_le`: the places up to the bottoms of the cones;
* `Canon.CraneYetter.UsedPicture.exists_place_eq`: the place of a point of a rim on a face;
* `Canon.CraneYetter.blockTurn_rigid`: the turn by rotations;
* `Canon.ShadowRow.RowShape.exists_usedPicture_twisted`: the twisted picture.
-/

open Set Metric Function
open Canon

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Up to the bottoms of the cones the places along an arc lie between those of the bottoms. -/
theorem BlockArcs.mem_Icc_of_tube_le (B : BlockArcs) (j : Fin 10) {s : ℝ} {e : ℂ}
    (h : ribbonTube (B.arc j) (s, e) 1 ≤ 383 / 16) : s ∈ Icc (-(23 / 16) : ℝ) (39 / 16) := by
  constructor
  · rcases le_or_gt s 0 with hs | hs
    · rw [(B.ribbonTube_eq j s e).1 hs] at h
      simp at h
      linarith
    · linarith
  · rcases le_or_gt 1 s with hs | hs
    · rw [(B.ribbonTube_eq j s e).2 hs] at h
      simp at h
      linarith
    · linarith

variable {B : BlockArcs} {K : Set (Fin 5)} {J : Set (Fin 10)} {X : Type*} [TopologicalSpace X]
  {A : Set X} {face : Fin 5 → Set X} {coord : Fin 5 → X → ℂ × ℝ} {rim : Fin 10 → Set X}
  {angle : Fin 10 → X → Circle}

/-- A point of a rim on a face is at the height of the bottom on an upright end at the finger. -/
theorem UsedPicture.exists_place_eq (P : UsedPicture B K J A face coord rim angle) {k : Fin 5}
    (hk : k ∈ K) {j : Fin 10} (hj : j ∈ J) {y : X} (hy : y ∈ A) (hr : y ∈ rim j) (hf : y ∈ face k)
    {s : ℝ} {e : ℂ} (he : ‖e‖ ≤ 1)
    (hs : P.picture y = toSphereThree (ribbonTube (B.arc j) (s, e))) :
    ∃ up, (B.endAt j up).1 = k ∧ s = uprightParam up (383 / 16) := by
  have hmem := (P.mem_face_iff k hk y hy).1 hf
  rw [P.picture_face k hk y ⟨hy, hf⟩, modelConeBoundary,
    toSphereThree_injective.mem_set_image, (fingerPoint_injective k).mem_set_image] at hmem
  obtain ⟨hn, hlo, -⟩ := coneModel_bounds (.inr hmem)
  obtain ⟨p, hp, hle, hpe⟩ := (P.mem_rim_iff j hj y hy).1 hr
  obtain ⟨-, rfl⟩ := B.ribbonTube_inj j j p (s, e) (by linarith [hp.le]) (by simp only; linarith)
    (toSphereThree_injective (hpe.symm.trans hs))
  have e' : ribbonTube (B.arc j) (s, e) = fingerPoint k (coord k y) :=
    toSphereThree_injective (hs.symm.trans (P.picture_face k hk y ⟨hy, hf⟩))
  rw [e'] at hle
  have h2 : fingerPoint k (coord k y) 1 = 383 / 16 := by
    simp [fingerPoint] at hle ⊢
    linarith
  have h1 : |fingerPoint k (coord k y) 0 - 16 * (k : ℕ)| ≤ 1 := by
    simp [fingerPoint, abs_mul]
    linarith [Complex.abs_re_le_norm (coord k y).1]
  obtain ⟨up, m, hend, -, hup, -, -⟩ := exists_upright_of_mem (B := B) (Finset.mem_univ j)
    (k := k) (p := (s, e)) he e' h1 (by linarith)
  exact ⟨up, by rw [hend], h2 ▸ hup⟩

theorem heightTime_bottom : heightTime (383 / 16) = 1 := by
  norm_num [heightTime, collarTime, unitClamp]

theorem continuous_heightTime : Continuous heightTime := by
  unfold heightTime collarTime
  exact continuous_unitClamp.comp (by fun_prop)

/-- Rotations of the slots turn the fibre by an angle that depends on the place alone. -/
theorem blockTurn_rigid {H : Fin 5 → ℝ → ℂ × ℝ → ℂ × ℝ} {j : Fin 10} {φ : Bool → ℝ → ℝ}
    (h : ∀ up t, ∀ e : ℂ, ‖e‖ = 1 →
      slotTurn (H (B.endAt j up).1 t) (B.endAt j up).2 false e = Circle.exp (φ up t) * e)
    (s : ℝ) (e : Circle) :
    blockTurn B H j s e = (Circle.exp (φ false (heightTime (45 / 2 - s)) -
      φ true (heightTime (43 / 2 + s))) * e : Circle) := by
  have hup : ∀ t, ∀ e : Circle, slotTurn (H (B.endAt j true).1 t) (B.endAt j true).2 true e =
      (Circle.exp (-φ true t) * e : Circle) := fun t e => by
    have hflip : ∀ f : ℂ × ℝ → ℂ × ℝ, ∀ m, slotTurn f m true (e : ℂ) =
        slotFlip true (slotTurn f m false (slotFlip true (e : ℂ))) := fun f m => by
      simp [slotTurn, slotFlip]
    rw [hflip, h true t _ (by rw [norm_slotFlip, Circle.norm_coe]), Circle.exp_neg, Circle.coe_mul,
      Circle.coe_inv_eq_conj]
    simp [slotFlip]
  simp only [blockTurn, comp_apply]
  rw [h false _ _ (Circle.norm_coe e), ← Circle.coe_mul, hup, ← mul_assoc, ← Circle.exp_add]
  congr 3
  ring

end Canon.CraneYetter

namespace Canon.ShadowRow

open CraneYetter
open Geometry.SimplicialComplex.ShadowPicture

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- **The twisted picture**: from the planar pattern of a shape to its pattern, whatever the
directions of the arcs, by a motion of the sphere fixed above the cones. -/
theorem RowShape.exists_usedPicture_twisted (s : RowShape) {b : Fin 10 → Bool} {K : Set (Fin 5)}
    {J : Set (Fin 10)} (hJ : ∀ j ∈ J, (j : ℕ) < s.arcCount) {X : Type*} [TopologicalSpace X]
    {R : Set X} {face : Fin 5 → Set X} {coord : Fin 5 → X → ℂ × ℝ} {rim : Fin 10 → Set X}
    {angle : Fin 10 → X → Circle}
    (P : UsedPicture (s.planar.turn b).arcs K J R face coord rim angle) :
    ∃ (P' : UsedPicture (s.pattern.turn b).arcs K J R face
        (fun k y => s.twist k (coord k y)) rim angle) (T : SphereThree ≃ₜ SphereThree),
      (∀ y, P'.picture y = T (P.picture y)) ∧ T SphereThree.northPole = SphereThree.northPole ∧
      (∀ q : E, 24 ≤ q 1 → T (toSphereThree q) = toSphereThree q) ∧
      ∀ j ∈ J, ∃ σ : ℝ → ℝ, ∀ t e, ‖e‖ ≤ 1 →
        ribbonTube ((s.planar.turn b).arcs.arc j) (t, e) 1 ≤ 383 / 16 →
          T (toSphereThree (ribbonTube ((s.planar.turn b).arcs.arc j) (t, e))) =
            toSphereThree (ribbonTube ((s.pattern.turn b).arcs.arc j) (σ t, e)) := by
  have upd : ∀ f : ℂ × ℝ → ℂ × ℝ,
      Function.update coord 1 (fun y => f (coord 1 y)) =
        fun k y => (if k = 1 then f else id) (coord k y) := fun f => by
    funext k y
    rcases eq_or_ne k 1 with rfl | hk
    · simp
    · simp [hk]
  cases s with
  | cross high a c =>
    have h : (RowShape.cross high a c).twist =
        fun k => if k = 1 then crossTwist (crossColumn high c) else id := funext fun _ => rfl
    obtain ⟨P', T, hP, hn, hT, hσ⟩ := exists_usedPicture_cross (high := high) (a := a) (c := c)
      (fun j hj => Fin.lt_def.2 (hJ j hj)) P
    revert P'
    rw [upd, h]
    intro P' hP
    exact ⟨P', T, hP, hn, fun q hq => hT q (.inr hq), hσ⟩
  | shift =>
    have h : RowShape.shift.twist = fun k => if k = 1 then shiftTwist else id :=
      funext fun _ => rfl
    obtain ⟨P', T, hP, hn, hT, hσ⟩ := exists_usedPicture_shift
      (fun j hj => Fin.lt_def.2 (hJ j hj)) P
    revert P'
    rw [upd, h]
    intro P' hP
    exact ⟨P', T, hP, hn, fun q hq => hT q (.inr hq), hσ⟩
  | _ => exact ⟨P, Homeomorph.refl _, fun _ => rfl, rfl, fun _ _ => rfl,
      fun _ _ => ⟨id, fun _ _ _ _ => rfl⟩⟩

end Canon.ShadowRow

end
