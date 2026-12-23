/-
Planar isotopies in the holes of a picture.
-/
import Canon.BarNatan.PlanarAlgebra.Placing
import Canon.Lemmas.BarNatan.ArcDrawing.HoleCylinder
import Canon.Lemmas.BarNatan.EmbeddedLocal.PlanarIsotopy

/-!
# Planar isotopies in the holes of a picture

Maps of the disc that keep the points of the circle can be placed into the holes of a picture of a
planar arc diagram, and the other points of the plane rest. So if curves in the holes move by planar
isotopies, then the placed curve moves continuously, and the surface that it sweeps out renames its
loops.

## Main definitions and results

* `RefinedNotions.ArcPicture.placedMap`: maps placed into the holes.
* `RefinedNotions.ArcPicture.exists_forget_map_placing_eq`: the cobordism underlying placed planar
  isotopies.
-/

open CategoryTheory Set Metric BarNatan BarNatan.EmbeddedCob3 CylinderCobordism Underlying
  RefinedNotions.EmbeddedLocal FurtherNotions

noncomputable section

namespace RefinedNotions.ArcPicture

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} (P : ArcPicture ks p)
  {φ ψ : Fin d → ℂ → ℂ}

/-- Maps of the disc that keep the points of the circle, placed into the holes of a picture. The
points outside the holes rest. -/
def placedMap (φ : Fin d → ℂ → ℂ) (z : ℂ) : ℂ :=
  z + ∑ i, P.axis i * (expand (φ i (shrink (P.coord i z))) - expand (shrink (P.coord i z)))

/-- The points outside the holes rest. -/
theorem placedMap_of_le (hφ : ∀ i z, ‖z‖ = 1 → φ i z = z) {z : ℂ} (hz : ∀ i, 2 ≤ ‖P.coord i z‖) :
    P.placedMap φ z = z := by
  rw [placedMap, Finset.sum_eq_zero, add_zero]
  intro i _
  rw [hφ, sub_self, mul_zero]
  rw [norm_shrink, radialStep_of_ge (hz i)]
  ring

/-- The maps in the holes. -/
theorem placedMap_hole (hφ : ∀ i z, ‖z‖ = 1 → φ i z = z) (i : Fin d) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    P.placedMap φ (P.hole i w) = P.hole i (expand (φ i (shrink w))) := by
  rw [placedMap, Finset.sum_eq_single i, coord_hole, expand_shrink hw, hole, hole]
  · ring
  · intro j _ hji
    have h2 : 2 ≤ ‖P.coord j (P.hole i w)‖ := by
      by_contra! h
      exact hji (P.eq_of_hole_eq (w := P.coord j (P.hole i w)) (v := w) (by linarith)
        (by linarith) (by rw [hole_coord]))
    rw [hφ, sub_self, mul_zero]
    rw [norm_shrink, radialStep_of_ge h2]
    ring
  · simp

/-- Every point lies in a hole or keeps its place. -/
theorem exists_hole_or (z : ℂ) : (∃ i w, ‖w‖ ≤ 2 ∧ P.hole i w = z) ∨ ∀ i, 2 < ‖P.coord i z‖ := by
  refine or_iff_not_imp_left.2 fun h i => ?_
  by_contra! hi
  exact h ⟨i, _, hi, P.hole_coord i z⟩

/-- The maps may move continuously. -/
theorem continuous_placedMap {X : Type*} [TopologicalSpace X] {φ : X → Fin d → ℂ → ℂ} {g : X → ℂ}
    (hφ : ∀ i, Continuous fun q : X × ℂ => φ q.1 i q.2)
    (hφ1 : ∀ x i z, ‖z‖ ≤ 1 → ‖φ x i z‖ ≤ 1) (hg : Continuous g) :
    Continuous fun x => P.placedMap (φ x) (g x) := by
  have hs : ∀ i, Continuous fun x => shrink (P.coord i (g x)) := fun i =>
    contDiff_shrink.continuous.comp ((P.contDiff_coord i).continuous.comp hg)
  refine hg.add (continuous_finsetSum _ fun i _ => continuous_const.mul (Continuous.sub ?_ ?_))
  · exact continuousOn_expand.comp_continuous ((hφ i).comp (continuous_id.prodMk (hs i))) fun x =>
      mem_closedBall_zero_iff.2 (hφ1 _ _ _ (norm_shrink_le _))
  · exact continuousOn_expand.comp_continuous (hs i) fun x =>
      mem_closedBall_zero_iff.2 (norm_shrink_le _)

/-- Placed maps are inverse to each other if the maps are. -/
theorem placedMap_placedMap (hφ : ∀ i z, ‖z‖ = 1 → φ i z = z) (hφ1 : ∀ i z, ‖z‖ ≤ 1 → ‖φ i z‖ ≤ 1)
    (hψ : ∀ i z, ‖z‖ = 1 → ψ i z = z) (h : ∀ i z, ψ i (φ i z) = z) (z : ℂ) :
    P.placedMap ψ (P.placedMap φ z) = z := by
  rcases P.exists_hole_or z with ⟨i, w, hw, rfl⟩ | hz
  · have h1 := expand_spec (hφ1 i (shrink w) (norm_shrink_le w))
    rw [P.placedMap_hole hφ i hw, P.placedMap_hole hψ i h1.1, h1.2, h, expand_shrink hw]
  · rw [P.placedMap_of_le hφ fun i => (hz i).le, P.placedMap_of_le hψ fun i => (hz i).le]

/-- **The placed curve** of the images of curves is the image of the placed curve. -/
theorem placedMap_image_curve {S : Fin d → Set ℂ} (hφ : ∀ i z, ‖z‖ = 1 → φ i z = z)
    (hφ1 : ∀ i z, ‖z‖ ≤ 1 → ‖φ i z‖ ≤ 1) (hψ : ∀ i z, ‖z‖ = 1 → ψ i z = z)
    (hψ1 : ∀ i z, ‖z‖ ≤ 1 → ‖ψ i z‖ ≤ 1) (h : ∀ i z, ψ i (φ i z) = z) (h' : ∀ i z, φ i (ψ i z) = z)
    (hS : ∀ i, IsSmoothing (range (markedPoint (ks i))) (S i)) :
    P.placedMap φ '' P.curve S = P.curve fun i => φ i '' S i := by
  have hT : ∀ i z, ‖z‖ = 1 → (z ∈ S i ↔ z ∈ range (markedPoint (ks i))) := fun i z hz =>
    (hS i).2.2.2.2 ▸ (and_iff_left (mem_sphere_zero_iff_norm.2 hz)).symm
  have hφS : ∀ i z, z ∈ φ i '' S i ↔ ψ i z ∈ S i := fun i z =>
    ⟨fun ⟨x, hx, e⟩ => e ▸ (h i x).symm ▸ hx, fun hz => ⟨_, hz, h' i z⟩⟩
  ext z
  have e : z ∈ P.placedMap φ '' P.curve S ↔ P.placedMap ψ z ∈ P.curve S :=
    ⟨fun ⟨x, hx, e⟩ => e ▸ (P.placedMap_placedMap hφ hφ1 hψ h x).symm ▸ hx,
      fun hz => ⟨_, hz, P.placedMap_placedMap hψ hψ1 hφ h' z⟩⟩
  rw [e]
  rcases P.exists_hole_or z with ⟨i, w, hw, rfl⟩ | hz
  · have h1 := expand_spec (hψ1 i (shrink w) (norm_shrink_le w))
    rw [P.placedMap_hole hψ i hw, P.hole_mem_curve_iff hT i (by linarith), h1.2,
      P.hole_mem_curve_iff (fun i z hz => by rw [hφS, hψ i z hz, hT i z hz]) i (by linarith), hφS]
  · rw [P.placedMap_of_le hψ fun i => (hz i).le, P.mem_curve_iff_of_notMem hz,
      P.mem_curve_iff_of_notMem hz]

/-- **Placed planar isotopies** rename the loops of the placed curve: the surfaces that they sweep
out are placed over the holes. -/
theorem exists_forget_map_placing_eq {S S' : ∀ i, EmbeddedCob3 (range (markedPoint (ks i)))}
    {Θ : Fin d → ℝ → ℂ → ℂ} (hΘ : ∀ i, IsDiscIsotopy (Θ i))
    (hS : ∀ i, Θ i 1 '' EmbeddedCob3.curve (S i) = EmbeddedCob3.curve (S' i)) :
    ∃ (e : ℂ ≃ₜ ℂ) (he : ∀ z, ‖z‖ = 1 → e z = z)
      (heS : e '' EmbeddedCob3.curve (P.placing.obj S) = EmbeddedCob3.curve (P.placing.obj S')),
      (Underlying.forget P.strictMono_arg rfl).map
        (P.placing.map fun i => (trackIso (hΘ i) (hS i)).hom) =
          Cob3.homMk (Cobordism.ofIso (isoOfHomeomorph P.strictMono_arg
            (isSmoothing_of_range_eq rfl _) (isSmoothing_of_range_eq rfl _) e he heS)) := by
  choose Θ' hΘ' hinv using fun i => (hΘ i).exists_inverse
  have hc : ∀ {Θ : Fin d → ℝ → ℂ → ℂ}, (∀ i, IsDiscIsotopy (Θ i)) → ∀ {ρ : ℝ → ℝ}, Continuous ρ →
      Continuous fun q : ℂ × ℝ => P.placedMap (fun i => Θ i (ρ q.2)) q.1 := fun h ρ hρ =>
    P.continuous_placedMap (fun i => (h i).1.1.continuous.comp
      ((hρ.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd))
      (fun q i z hz => (h i).norm_le_one hz _) continuous_fst
  have hid : ∀ {Θ : Fin d → ℝ → ℂ → ℂ} {Θ' : Fin d → ℝ → ℂ → ℂ}, (∀ i, IsDiscIsotopy (Θ i)) →
      (∀ i, IsDiscIsotopy (Θ' i)) → (∀ i t z, Θ' i t (Θ i t z) = z) → ∀ t z,
      P.placedMap (fun i => Θ' i t) (P.placedMap (fun i => Θ i t) z) = z := fun h h' hi t =>
    P.placedMap_placedMap (fun i => (h i).2 t) (fun i z hz => (h i).norm_le_one hz t)
      (fun i => (h' i).2 t) fun i => hi i t
  have h1 := hid hΘ hΘ' fun i t z => (hinv i t z).1
  have h2 := hid hΘ' hΘ fun i t z => (hinv i t z).2
  have hfix : ∀ t z, ‖z‖ = 1 → P.placedMap (fun i => Θ i t) z = z := fun t z hz =>
    P.placedMap_of_le (fun i => (hΘ i).2 t) fun i => by
      by_contra! h
      have := P.norm_hole_lt_one i (w := P.coord i z) (by linarith)
      rw [hole_coord, hz] at this
      exact lt_irrefl _ this
  have himg : ∀ t, P.placedMap (fun i => Θ i t) '' P.curve (fun i => EmbeddedCob3.curve (S i)) =
      P.curve fun i => Θ i t '' EmbeddedCob3.curve (S i) := fun t =>
    P.placedMap_image_curve (fun i => (hΘ i).2 t) (fun i z hz => (hΘ i).norm_le_one hz t)
      (fun i => (hΘ' i).2 t) (fun i z hz => (hΘ' i).norm_le_one hz t) (fun i z => (hinv i t z).1)
      (fun i z => (hinv i t z).2) fun i => (S i).2
  let E : ℝ → ℂ ≃ₜ ℂ := fun t =>
    { toFun := P.placedMap fun i => Θ i t
      invFun := P.placedMap fun i => Θ' i t
      left_inv := h1 t
      right_inv := h2 t
      continuous_toFun := (hc hΘ continuous_const).comp (Continuous.prodMk_left (0 : ℝ))
      continuous_invFun := (hc hΘ' continuous_const).comp (Continuous.prodMk_left (0 : ℝ)) }
  have heS : E 1 '' EmbeddedCob3.curve (P.placing.obj S) = EmbeddedCob3.curve (P.placing.obj S') :=
    (himg 1).trans (congrArg P.curve (funext hS))
  refine ⟨E 1, hfix 1, heS, ?_⟩
  have hC := fun i => isCobordism_track_ramp (hΘ i) (hS i)
  refine (congrArg (Underlying.forget P.strictMono_arg rfl).map
    (P.placeMap_homMk hC fun i => isVertical_track_ramp _)).trans ?_
  refine (forget_map_homMk_eq_iff _ _).2 ?_
  have hρ : Continuous fun t : ℝ => ramp (1 - t) :=
    contDiff_ramp.continuous.comp (continuous_const.sub continuous_id)
  refine isUnderlying_of_levels (E := fun t => E (ramp (1 - t))) (P.isCobordism_surface hC)
    (hc hΘ hρ :) (hc hΘ' hρ :) (fun t => hfix _) (fun z => ?_) (fun q => ?_) _ _ fun K _ => ?_
  · show P.placedMap (fun i => Θ i (ramp (1 - 1))) z = z
    simp only [sub_self, ramp_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num), placedMap, (hΘ _).1.2.1,
      mul_zero, Finset.sum_const_zero, add_zero]
  · refine (P.mem_surface_iff fun i => (hC i).2.2.2.1).trans (and_congr_right fun hq => ?_)
    refine Eq.to_iff (congrArg (q.1 ∈ ·) (Eq.trans ?_ (himg (ramp (1 - q.2))).symm))
    exact congrArg P.curve (funext fun i => Set.ext fun w => and_iff_right hq)
  · rw [sub_zero, ramp_of_ge (show 2 / 3 ≤ (1 : ℝ) by norm_num)]

end RefinedNotions.ArcPicture
