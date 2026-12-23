/-
The complement of a string link in the complement of its closure.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Checks.StringLinkClosure.Link
import Canon.Lemmas.LinkHomotopy.Milnor.Exists

/-!
# From the complement of a string link to that of its closure

The standard map of the cylinder to the 3-sphere takes the complement of a string link to that of
its closure.

## Main definitions and results

* `Checks.StringLinkClosure.toComplement γ`: the map of the complements.
* `Checks.StringLinkClosure.wall_homotopic_refl`: the vertical loop over a point of the unit circle
  is null-homotopic.
-/

open Set Real DiscStringLink Metric Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Checks.StringLinkClosure

variable {n : ℕ} {p : Fin n ↪ openDisc}

/-- Points off a string link go to points off its closure. -/
theorem point_mem_complement (γ : DiscStringLink p) {q : ℂ × ℝ} (hq : q ∈ complement γ.curve) :
    point q ∈ (link γ).complement := by
  refine ((link γ).mem_complement _).2 fun i θ h => hq.2 (mem_iUnion.2 ⟨i, ?_⟩)
  rw [link_eq_point] at h
  obtain ⟨e1, m, e2⟩ := point_eq_iff.1 h
  have h1 := height_fract_mem γ i (θ / (2 * π))
  set s := Int.fract (θ / (2 * π))
  have e2' : γ.height i s = q.2 + m := e2
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have h2 := hq.1.2
  have hm : m = 0 ∨ m = -1 := by
    have h3 : (-2 : ℝ) < m := by linarith [h1.1, h2.2]
    have h4 : (m : ℝ) < 1 := by linarith [h1.2, h2.1]
    have h5 : -2 < m := by exact_mod_cast h3
    have h6 : m < 1 := by exact_mod_cast h4
    omega
  rcases hm with rfl | rfl
  · exact ⟨s, hs, Prod.ext e1 (by simpa using e2)⟩
  · -- the point lies in the top face over the end point of the string
    push_cast at e2'
    have h3 : q.2 = 1 := le_antisymm h2.2 (by linarith [h1.1])
    have h4 : s = 0 := by
      by_contra h
      exact (γ.height_mem_Ioo i (lt_of_le_of_ne hs.1 (Ne.symm h)) (Int.fract_lt_one _)).1.ne'
        (by linarith)
    rw [h4, γ.curve_zero] at e1
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, (γ.curve_one i).trans (Prod.ext e1 h3.symm)⟩

/-- The map of the complements. -/
def toComplement (γ : DiscStringLink p) : C(complement γ.curve, (link γ).complement) :=
  ⟨fun q => ⟨point q, point_mem_complement γ q.2⟩, by
    exact (continuous_point.comp continuous_subtype_val).subtype_mk _⟩

/-- The closure lies over the open disc. -/
theorem norm_shadow_link_lt (γ : DiscStringLink p) (i : Fin n) (θ : ℝ) :
    ‖LinkHomotopy.shadow (Manifold3.complexSphereHomeomorph.symm (link γ i θ))‖ < 1 := by
  have h : ‖(γ.curve i (Int.fract (θ / (2 * π)))).1‖ < 1 := mem_ball_zero_iff.1 (γ.strand i _).2
  rw [link_eq_point, point, Homeomorph.symm_apply_apply, LinkHomotopy.shadow_toSphere h.le]
  exact h

/-- A vertical loop over a point of the unit circle is null-homotopic in the complement. -/
theorem wall_homotopic_refl (γ : DiscStringLink p) {b : ℂ} (hb : ‖b‖ = 1)
    {x : (link γ).complement} (w : Path x x) (η : C(I, ℝ))
    (hw : ∀ t, (w t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = point (b, η t)) :
    w.Homotopic (Path.refl x) := by
  let e := Manifold3.complexSphereHomeomorph
  obtain ⟨F, hF⟩ := (LinkHomotopy.wallLoop_homotopicIn (α := ContinuousMap.const I b) hb
    (fun _ => hb.le) (w.map (e.symm.continuous.comp continuous_subtype_val)) η fun t =>
      e.symm_apply_eq.2 (hw t)).exists_homotopy
  have hm : ∀ z, e (F z) ∈ (link γ).complement := fun z =>
    ((link γ).mem_complement _).2 fun i θ h => by
      obtain ⟨t, ht⟩ := hF z
      have h1 := norm_shadow_link_lt γ i θ
      rw [h, Homeomorph.symm_apply_apply, ← ht] at h1
      exact h1.ne hb
  exact ⟨{  toFun := fun z => ⟨e (F z), hm z⟩
            continuous_toFun := (e.continuous.comp F.continuous).subtype_mk _
            map_zero_left := fun t => Subtype.ext ((congrArg e (F.apply_zero t)).trans
              (e.apply_symm_apply _))
            map_one_left := fun t => Subtype.ext ((congrArg e (F.apply_one t)).trans
              (e.apply_symm_apply _))
            prop' := fun s t ht => Subtype.ext ((congrArg e (F.eq_fst s ht)).trans
              (e.apply_symm_apply _)) }⟩

end Checks.StringLinkClosure
