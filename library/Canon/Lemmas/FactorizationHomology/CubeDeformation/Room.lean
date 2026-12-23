import Canon.Lemmas.FactorizationHomology.CubeDeformation.Deform
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The room around centres, and small radii

The room around one of finitely many labelled centres in the cube is bounded by the distance to
the boundary and by half the distance to the other centres with the same label.  It is positive
and continuous, and gives radii that are small for an embedding of cubes in cubes.

## Main definitions and results

* `FactorizationHomology.CubeDeformation.room`, `continuous_room`: the room.
* `FactorizationHomology.CubeDeformation.toSmall`: small radii below given bounds.
-/

open Topology Set Metric
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.CubeDeformation

variable {n k l : ℕ} {ι α : Type*} [Fintype ι]

open Classical in
/-- The room around the centre `u` among centres with labels. -/
def room (lab : ι → α) (cen : ι → Fin n → ℝ) (u : ι) : ℝ :=
  (Finset.univ : Finset ι).inf' ⟨u, Finset.mem_univ u⟩ fun v =>
    if v ≠ u ∧ lab v = lab u then min (1 - ‖cen u‖) (dist (cen u) (cen v) / 2) else 1 - ‖cen u‖

/-- The room is at most the distance to the boundary. -/
theorem room_le (lab : ι → α) (cen : ι → Fin n → ℝ) (u : ι) : room lab cen u ≤ 1 - ‖cen u‖ := by
  classical
  exact (Finset.inf'_le _ (Finset.mem_univ u)).trans (le_of_eq (if_neg fun h => h.1 rfl))

/-- The rooms of two centres with the same label fit between them. -/
theorem room_add_room_le (lab : ι → α) (cen : ι → Fin n → ℝ) {u v : ι} (hne : v ≠ u)
    (he : lab v = lab u) : room lab cen u + room lab cen v ≤ dist (cen u) (cen v) := by
  classical
  have key : ∀ {u v : ι}, v ≠ u → lab v = lab u → room lab cen u ≤ dist (cen u) (cen v) / 2 :=
    fun {u v} hne he => (Finset.inf'_le _ (Finset.mem_univ v)).trans
      (le_of_eq_of_le (if_pos ⟨hne, he⟩) (min_le_right _ _))
  have h' := key hne.symm he.symm
  rw [dist_comm (cen v) (cen u)] at h'
  linarith [key hne he]

/-- The room around distinct centres in the cube is positive. -/
theorem room_pos {lab : ι → α} {cen : ι → Fin n → ℝ} {u : ι} (hu : ‖cen u‖ < 1)
    (hne : ∀ v, v ≠ u → lab v = lab u → cen v ≠ cen u) : 0 < room lab cen u := by
  classical
  refine (Finset.lt_inf'_iff _).2 fun v _ => ?_
  split_ifs with h
  · exact lt_min (sub_pos.2 hu) (half_pos (dist_pos.2 (hne v h.1 h.2).symm))
  · exact sub_pos.2 hu

/-- The room is continuous where the labels are locally constant. -/
theorem continuous_room {P : Type*} [TopologicalSpace P] {lab : P → ι → α}
    {cen : P → ι → Fin n → ℝ} (hlab : IsLocallyConstant lab)
    (hcen : ∀ v, Continuous fun p => cen p v) (u : ι) :
    Continuous fun p => room (lab p) (cen p) u := by
  classical
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  have h : Continuous fun p => room (lab p₀) (cen p) u := by
    refine Continuous.finset_inf'_apply _ fun v _ => ?_
    split_ifs <;> fun_prop
  refine h.continuousAt.congr ?_
  filter_upwards [hlab.eventually_eq p₀] with p hp
  rw [hp]

/-- The room around the centres of an embedding of cubes in cubes. -/
def ownRoom (e : CubeEmb n k l) (c : Fin k) : ℝ := room (target e) (centre e) c

/-- An embedding sends distinct centres to distinct points. -/
theorem centre_ne (e : CubeEmb n k l) {c c' : Fin k} (hne : c' ≠ c)
    (he : target e c' = target e c) : centre e c' ≠ centre e c := fun h =>
  hne (Prod.mk.inj (e.injective_map (show e.map (c', origin) = e.map (c, origin) from
    Prod.ext he (Subtype.ext h)))).1

/-- The centres lie in the open cube. -/
theorem norm_centre_lt (e : CubeEmb n k l) (c : Fin k) : ‖centre e c‖ < 1 :=
  norm_lt_one_of_mem_cube (e.map (c, origin)).2

/-- The room around the centres of an embedding is positive. -/
theorem ownRoom_pos (e : CubeEmb n k l) (c : Fin k) : 0 < ownRoom e c :=
  room_pos (norm_centre_lt e c) fun _ => centre_ne e

/-- The room around the centres of an embedding is continuous. -/
theorem continuous_ownRoom (c : Fin k) : Continuous fun e : CubeEmb n k l => ownRoom e c :=
  continuous_room ((IsLocallyConstant.iff_continuous _).2 (continuous_pi continuous_target))
    continuous_centre c

/-- The radii below the bounds `s`. -/
def radius (e : CubeEmb n k l) (s : Fin k → Ioi (0 : ℝ)) (c : Fin k) : ℝ :=
  min (s c : ℝ) (ownRoom e c) / (2 * (bound e c + 1))

/-- The reach of the radii below the bounds is half the smaller of the bound and the room. -/
theorem reach_radius (e : CubeEmb n k l) (s : Fin k → Ioi (0 : ℝ)) (c : Fin k) :
    reach e (radius e s) c = min (s c : ℝ) (ownRoom e c) / 2 := by
  have := bound_nonneg e c
  rw [reach, radius]
  field_simp

/-- These radii are small. -/
theorem isSmall_radius (e : CubeEmb n k l) (s : Fin k → Ioi (0 : ℝ)) :
    IsSmall e (radius e s) := fun c => by
  have hb := bound_nonneg e c
  have hm := lt_min (mem_Ioi.1 (s c).2) (ownRoom_pos e c)
  have ho := room_le (target e) (centre e) c
  have hle : min (s c : ℝ) (ownRoom e c) ≤ ownRoom e c := min_le_right _ _
  refine ⟨⟨div_pos hm (by linarith), ?_⟩, ?_, fun c' hne he => ?_⟩
  · rw [radius, div_le_iff₀ (by linarith)]
    unfold ownRoom at hle ⊢
    nlinarith [norm_nonneg (centre e c)]
  · rw [reach_radius]
    unfold ownRoom at hle hm ⊢
    linarith
  · rw [reach_radius, reach_radius]
    have hle' : min (s c' : ℝ) (ownRoom e c') ≤ ownRoom e c' := min_le_right _ _
    have := room_add_room_le (target e) (centre e) hne he
    unfold ownRoom at hle hle' hm ⊢
    linarith [lt_min (mem_Ioi.1 (s c').2) (ownRoom_pos e c'),
      dist_nonneg (x := centre e c) (y := centre e c')]

/-- An embedding with small radii below given bounds. -/
def toSmall (q : (Fin k → Ioi (0 : ℝ)) × CubeEmb n k l) : Small n k l :=
  ⟨(q.2, radius q.2 q.1), isSmall_radius q.2 q.1⟩

/-- The small radii are continuous in the embedding and the bounds. -/
theorem continuous_toSmall : Continuous (toSmall : _ → Small n k l) := by
  refine Continuous.subtype_mk (continuous_snd.prodMk (continuous_pi fun c => ?_)) _
  exact (((continuous_subtype_val.comp ((continuous_apply c).comp continuous_fst)).min
    ((continuous_ownRoom c).comp continuous_snd))).div₀
      (continuous_const.mul (((continuous_bound c).comp continuous_snd).add continuous_const))
      fun q => by linarith [bound_nonneg q.2 c]

/-- The reach of the small radii is below the bounds. -/
theorem reach_toSmall_le (q : (Fin k → Ioi (0 : ℝ)) × CubeEmb n k l) (c : Fin k) :
    reach q.2 (toSmall q).1.2 c ≤ (q.1 c : ℝ) / 2 := by
  show reach q.2 (radius q.2 q.1) c ≤ _
  rw [reach_radius]
  linarith [min_le_left (q.1 c : ℝ) (ownRoom q.2 c)]

end FactorizationHomology.CubeDeformation
