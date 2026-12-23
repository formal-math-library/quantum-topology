/-
Pictures that are placed into the holes of a picture.
-/
import Canon.Lemmas.BarNatan.ArcPicture.CirclePoints

/-!
# Pictures that are placed into the holes of a picture

## Main definitions

* `BarNatan.HoledDisc.inHole`: the similarity that places a disc into a hole of another.
* `BarNatan.ArcPicture.IsPlacing`: a picture is the result of placing pictures into the holes of a
  picture.
-/

open Set Metric Filter Topology
open scoped Real

noncomputable section

namespace BarNatan

namespace HoledDisc

variable {ι κ : Type} (H : HoledDisc ι) (i : ι) (G : HoledDisc κ)

/-- The similarity of the plane that places the disc `G` into the hole `i` of `H`, base point on
base point. -/
def inHole (z : ℂ) : ℂ :=
  H.centre i + H.radius i * ((H.start (some i) / G.start none : Circle) * z)

theorem inHole_point_none (θ : ℝ) : H.inHole i G (G.point none θ) = H.point (some i) θ := by
  simp only [inHole, point, Option.elim_none, Option.elim_some, zero_add, Complex.ofReal_one,
    one_mul, ← Circle.coe_mul, ← mul_assoc, div_mul_cancel]

theorem isHomeomorph_inHole : IsHomeomorph (H.inHole i G) :=
  (Homeomorph.addLeft _).isHomeomorph.comp ((Homeomorph.mulLeft₀ _
    (Complex.ofReal_ne_zero.2 (H.radius_pos i).ne')).isHomeomorph.comp
      (Homeomorph.mulLeft₀ _ (Circle.coe_ne_zero (H.start (some i) / G.start none))).isHomeomorph)

theorem dist_inHole (z w : ℂ) :
    dist (H.inHole i G z) (H.inHole i G w) = H.radius i * dist z w := by
  rw [dist_eq_norm, dist_eq_norm, inHole, inHole, add_sub_add_left_eq_sub, ← mul_sub, ← mul_sub,
    norm_mul, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (H.radius_pos i).le]

theorem inHole_zero : H.inHole i G 0 = H.centre i := by
  simp [inHole]

theorem inHole_mem_ball_iff {z w : ℂ} {r : ℝ} :
    H.inHole i G z ∈ ball (H.inHole i G w) (H.radius i * r) ↔ z ∈ ball w r := by
  rw [mem_ball, dist_inHole, mul_lt_mul_iff_right₀ (H.radius_pos i), mem_ball]

theorem inHole_mem_closedBall_iff {z w : ℂ} {r : ℝ} :
    H.inHole i G z ∈ closedBall (H.inHole i G w) (H.radius i * r) ↔ z ∈ closedBall w r := by
  rw [mem_closedBall, dist_inHole, mul_le_mul_iff_right₀ (H.radius_pos i), mem_closedBall]

theorem inHole_mem_ball {z : ℂ} :
    H.inHole i G z ∈ ball (H.centre i) (H.radius i) ↔ z ∈ ball 0 1 := by
  have := H.inHole_mem_ball_iff i G (z := z) (w := 0) (r := 1)
  rwa [inHole_zero, mul_one] at this

theorem inHole_mem_closedBall {z : ℂ} :
    H.inHole i G z ∈ closedBall (H.centre i) (H.radius i) ↔ z ∈ closedBall 0 1 := by
  have := H.inHole_mem_closedBall_iff i G (z := z) (w := 0) (r := 1)
  rwa [inHole_zero, mul_one] at this

end HoledDisc

variable {ι : Type} {ks : ι → ℕ} {k : ℕ} {κ : ι → Type} {ls : ∀ i, κ i → ℕ} {ι' : Type}

namespace ArcPicture

/-- The picture `F` is the result of placing the pictures `E i` into the holes of the picture `D`:
every `E i` is made smaller and turned so that its disc fills the hole `i`, base point on base point
and marked points on marked points.  The holes of `F` are the holes of all the `E i`, renamed along
`τ`. -/
structure IsPlacing (D : ArcPicture ι ks k) (E : ∀ i, ArcPicture (κ i) (ls i) (ks i))
    (τ : (Σ i, κ i) ≃ ι') (F : ArcPicture ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k) :
    Prop where
  angle_eq : ∀ i p, (E i).angle (Sum.inl p) = D.angle (Sum.inr ⟨i, p⟩)
  point_none : ∀ θ, F.point none θ = D.point none θ
  point_some : ∀ c θ, F.point (some c) θ = D.inHole (τ.symm c).1 (E (τ.symm c).1).toHoledDisc
    ((E (τ.symm c).1).point (some (τ.symm c).2) θ)
  sUnion_arcs : ⋃₀ F.arcs = ⋃₀ D.arcs ∪ ⋃ i, D.inHole i (E i).toHoledDisc '' ⋃₀ (E i).arcs

theorem sUnion_arcs_subset (P : ArcPicture ι ks k) : ⋃₀ P.arcs ⊆ P.surface := by
  rintro z ⟨A, hA, hz⟩
  rcases P.closed_or_ends A hA with h | ⟨x, y, -, h⟩
  · exact P.inner_subset_surface (h.2 hz)
  · by_cases hxy : z = P.mark x ∨ z = P.mark y
    · rcases hxy with rfl | rfl <;> exact P.range_circleMap_subset_surface _ (P.mark_mem _)
    · exact P.inner_subset_surface (h ⟨hz, hxy⟩)

/-- The angles of the marked points of a circle are those at which it meets the arcs. -/
theorem range_angle (P : ArcPicture ι ks k) (c : Option ι) :
    range (fun p => P.angle (endOn c p)) = {θ ∈ Ioo 0 (2 * π) | P.point c θ ∈ ⋃₀ P.arcs} := by
  refine Subset.antisymm (range_subset_iff.2 fun p => ⟨P.angle_mem _, ?_⟩)
    fun θ hθ => exists_angle_eq (Ioo_subset_Icc_self hθ.1) hθ.2
  rw [← P.mark_endOn]
  exact P.exists_arc _

variable {D : ArcPicture ι ks k} {E : ∀ i, ArcPicture (κ i) (ls i) (ks i)}
  {τ : (Σ i, κ i) ≃ ι'} {F : ArcPicture ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k}

namespace IsPlacing

variable (h : D.IsPlacing E τ F)

include h

theorem mark_eq (i : ι) (p : Fin (ks i)) :
    D.inHole i (E i).toHoledDisc ((E i).mark (Sum.inl p)) = D.mark (Sum.inr ⟨i, p⟩) :=
  (D.inHole_point_none i (E i).toHoledDisc _).trans (congrArg _ (h.angle_eq i p))

theorem centre_eq (c : ι') : F.centre c = D.inHole (τ.symm c).1 (E (τ.symm c).1).toHoledDisc
    ((E (τ.symm c).1).centre (τ.symm c).2) := by
  have h₀ := h.point_some c 0
  have h₁ := h.point_some c π
  simp only [HoledDisc.point, Option.elim_some, HoledDisc.inHole, Circle.coe_mul, Circle.coe_exp,
    Complex.exp_pi_mul_I, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h₀ h₁ ⊢
  linear_combination (h₀ + h₁) / 2

theorem radius_eq (c : ι') :
    F.radius c = D.radius (τ.symm c).1 * (E (τ.symm c).1).radius (τ.symm c).2 := by
  have key {ι : Type} (H : HoledDisc ι) (i : ι) :
      dist (H.point (some i) 0) (H.point (some i) π) = 2 * H.radius i := by
    have : H.point (some i) 0 - H.point (some i) π = 2 * H.radius i * H.start (some i) := by
      simp only [HoledDisc.point, Option.elim_some, Circle.coe_mul, Circle.coe_exp,
        Complex.exp_pi_mul_I, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
      ring
    rw [dist_eq_norm, this, norm_mul, norm_mul, Circle.norm_coe, Complex.norm_real,
      Real.norm_of_nonneg (H.radius_pos i).le, Complex.norm_two, mul_one]
  have h₁ := key F.toHoledDisc c
  rw [h.point_some, h.point_some, D.dist_inHole, key] at h₁
  linarith

/-- The holes of the result are the holes of the pictures that are placed. -/
theorem inHole_mem_iUnion_ball_iff {i : ι} {z : ℂ} (hz : z ∈ closedBall 0 1) :
    D.inHole i (E i).toHoledDisc z ∈ ⋃ c, ball (F.centre c) (F.radius c) ↔
      z ∈ ⋃ j, ball ((E i).centre j) ((E i).radius j) := by
  simp only [mem_iUnion]
  constructor
  · rintro ⟨c, hc⟩
    have hr := h.radius_eq c
    have hm := h.centre_eq c
    obtain ⟨⟨i', j⟩, hx⟩ : ∃ x, τ.symm c = x := ⟨_, rfl⟩
    rw [hx] at hr hm
    rw [hr, hm] at hc
    by_cases hi : i = i'
    · subst hi
      exact ⟨j, (D.inHole_mem_ball_iff i _).1 hc⟩
    · obtain ⟨w, hw⟩ := (D.isHomeomorph_inHole i' (E i').toHoledDisc).surjective
        (D.inHole i (E i).toHoledDisc z)
      rw [← hw, D.inHole_mem_ball_iff] at hc
      have h₁ := (D.inHole_mem_closedBall i' (E i').toHoledDisc).2
        (ball_subset_closedBall ((E i').closedBall_subset j (ball_subset_closedBall hc)))
      exact absurd (hw ▸ h₁) (disjoint_left.1 (D.pairwise_disjoint hi)
        ((D.inHole_mem_closedBall i (E i).toHoledDisc).2 hz))
  · rintro ⟨j, hj⟩
    obtain ⟨c, hc⟩ := τ.symm.surjective ⟨i, j⟩
    have hr := h.radius_eq c
    have hm := h.centre_eq c
    rw [hc] at hr hm
    exact ⟨c, hr ▸ hm ▸ (D.inHole_mem_ball_iff i _).2 hj⟩

/-- The disc with the holes removed is put together from those of the pictures. -/
theorem surface_eq :
    F.surface = D.surface ∪ ⋃ i, D.inHole i (E i).toHoledDisc '' (E i).surface := by
  have hF {c : ι'} : ball (F.centre c) (F.radius c) ⊆ ⋃ i, ball (D.centre i) (D.radius i) := by
    intro z hz
    obtain ⟨w, rfl⟩ :=
      (D.isHomeomorph_inHole (τ.symm c).1 (E (τ.symm c).1).toHoledDisc).surjective z
    rw [h.radius_eq, h.centre_eq, D.inHole_mem_ball_iff] at hz
    exact mem_iUnion.2 ⟨_, (D.inHole_mem_ball _ _).2
      ((E _).closedBall_subset _ (ball_subset_closedBall hz))⟩
  ext z
  constructor
  · rintro ⟨hz, hz'⟩
    by_cases hD : z ∈ ⋃ i, ball (D.centre i) (D.radius i)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hD
      obtain ⟨w, rfl⟩ := (D.isHomeomorph_inHole i (E i).toHoledDisc).surjective z
      have hw := ball_subset_closedBall ((D.inHole_mem_ball _ _).1 hi)
      exact .inr (mem_iUnion.2 ⟨i, w, ⟨hw, fun h' =>
        hz' ((h.inHole_mem_iUnion_ball_iff hw).2 h')⟩, rfl⟩)
    · exact .inl ⟨hz, hD⟩
  · rintro (⟨hz, hD⟩ | hz)
    · exact ⟨hz, fun h' => hD (iUnion_subset (fun _ => hF) h')⟩
    · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hz
      exact ⟨ball_subset_closedBall (D.closedBall_subset i ((D.inHole_mem_closedBall _ _).2 hw.1)),
        fun h' => hw.2 ((h.inHole_mem_iUnion_ball_iff hw.1).1 h')⟩

/-- The arcs of the result in the picture `D`. -/
theorem mem_sUnion_arcs_iff {z : ℂ} (hz : z ∈ D.surface) : z ∈ ⋃₀ F.arcs ↔ z ∈ ⋃₀ D.arcs := by
  rw [h.sUnion_arcs]
  refine ⟨?_, .inl⟩
  rintro (hD | hE)
  · exact hD
  obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hE
  have hw₁ := ((E i).sUnion_arcs_subset hw).1
  have hw₂ : w ∉ ball 0 1 := fun h' => hz.2 (mem_iUnion.2 ⟨i, (D.inHole_mem_ball i _).2 h'⟩)
  obtain ⟨A, hA, hwA⟩ := hw
  obtain ⟨x, hx, rfl⟩ := (E i).exists_mark_eq hA hwA (c := none) (by
    rw [(E i).range_circleMap_none]
    exact le_antisymm hw₁ (not_lt.1 hw₂))
  rcases x with p | y
  · rw [h.mark_eq]
    exact D.exists_arc _
  · cases hx

/-- The arcs of the result in the picture `E i`. -/
theorem inHole_mem_sUnion_arcs_iff {i : ι} {z : ℂ} (hz : z ∈ (E i).surface) :
    D.inHole i (E i).toHoledDisc z ∈ ⋃₀ F.arcs ↔ z ∈ ⋃₀ (E i).arcs := by
  rw [h.sUnion_arcs]
  refine ⟨?_, fun h' => .inr (mem_iUnion.2 ⟨i, z, h', rfl⟩)⟩
  have hz' := (D.inHole_mem_closedBall i (E i).toHoledDisc).2 hz.1
  rintro (hD | hE)
  · have h₁ : D.inHole i (E i).toHoledDisc z ∉ ball (D.centre i) (D.radius i) := fun h' =>
      (D.sUnion_arcs_subset hD).2 (mem_iUnion.2 ⟨i, h'⟩)
    obtain ⟨A, hA, hwA⟩ := hD
    obtain ⟨x, hx, hxz⟩ := D.exists_mark_eq hA hwA (c := some i) (by
      rw [D.range_circleMap_some]
      exact le_antisymm hz' (not_lt.1 h₁))
    rcases x with q | ⟨i, p⟩
    · cases hx
    cases hx
    rw [← h.mark_eq] at hxz
    rw [← (D.isHomeomorph_inHole i _).injective hxz]
    exact (E i).exists_arc _
  · obtain ⟨i', w, hw, hwz⟩ := mem_iUnion.1 hE
    by_cases hi : i = i'
    · subst hi
      rwa [← (D.isHomeomorph_inHole i _).injective hwz]
    · exact absurd (hwz ▸ (D.inHole_mem_closedBall i' (E i').toHoledDisc).2
        ((E i').sUnion_arcs_subset hw).1) (disjoint_left.1 (D.pairwise_disjoint hi) hz')

/-- The marked points of the outer circle of the result are those of `D`. -/
theorem mark_outer (q : Fin k) : F.mark (Sum.inl q) = D.mark (Sum.inl q) := by
  have := (F.angle_outer.range_inj D.angle_outer).1
    ((F.range_angle none).trans (Eq.trans ?_ (D.range_angle none).symm))
  · exact (h.point_none _).trans (congrArg _ (congrFun this q))
  · ext θ
    simp only [mem_ofPred_eq, h.point_none]
    exact and_congr_right fun _ => h.mem_sUnion_arcs_iff
      (D.range_circleMap_subset_surface none ⟨_, (D.point_eq none θ).symm⟩)

/-- The marked points of the holes of the result are those of the pictures that are placed. -/
theorem mark_hole (c : ι') (p : Fin (ls (τ.symm c).1 (τ.symm c).2)) : F.mark (Sum.inr ⟨c, p⟩) =
    D.inHole (τ.symm c).1 (E (τ.symm c).1).toHoledDisc
      ((E (τ.symm c).1).mark (Sum.inr ⟨(τ.symm c).2, p⟩)) := by
  have := ((F.angle_hole c).range_inj ((E (τ.symm c).1).angle_hole (τ.symm c).2)).1
    ((F.range_angle (some c)).trans (Eq.trans ?_ ((E _).range_angle (some (τ.symm c).2)).symm))
  · exact (h.point_some c _).trans (congrArg (fun θ => D.inHole _ (E (τ.symm c).1).toHoledDisc
      ((E (τ.symm c).1).point (some (τ.symm c).2) θ)) (congrFun this p))
  · ext θ
    simp only [mem_ofPred_eq, h.point_some]
    exact and_congr_right fun _ => h.inHole_mem_sUnion_arcs_iff
      ((E _).range_circleMap_subset_surface _ ⟨_, ((E _).point_eq _ θ).symm⟩)

end IsPlacing

end ArcPicture

end BarNatan
