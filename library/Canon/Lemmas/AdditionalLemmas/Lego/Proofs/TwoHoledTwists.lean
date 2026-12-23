/-
What the twists about the two curves of a torus with two holes do to paths.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.HalfTwistPaths
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.BoundaryPaths
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.PantsTwists
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TwoHoledIdentity
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.UniqueTwist

/-!
# Twists in a torus with two holes

Two pairs of pants are glued along their holes by the mirror.  The left-handed Dehn twist about the
right hole of one of them changes the paths which pass through this hole by a loop around it, and no
other paths between the outer circles.

## Main results

* `AdditionalLemmas.Lego.IsGluing.mapClass_twist`: the paths through the hole.
* `AdditionalLemmas.Lego.IsGluing.isKept_twist`: the other paths.
* `AdditionalLemmas.Lego.IsGluing.act_twist_true`, `AdditionalLemmas.Lego.IsGluing.act_twist_false`: the three
  classes of paths which decide about a mapping class.
-/

open Metric Set Surface Surface.Planar StableMappingClass
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → classOf
open Path.Homotopic.Quotient (mk_symm symm_trans_eq symm_symm_eq trans_assoc trans_symm_trans
  symm_trans_trans)
open BordismPresentation BordismPresentation.Markings
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas.Lego

open PantsPaths hiding mem_closedPants

/-- The class of the image of a path under a map which comes from a map of the pair of pants. -/
theorem mapClass_of_comm {S : Type*} [TopologicalSpace S] {k : C(S, S)} {F : C(closedPants, S)}
    {κ : C(closedPants, closedPants)} (hk : ∀ p, k (F p) = F (κ p)) {p q : closedPants} {x y : S}
    (hp : F p = x) (hq : F q = y) (hx : k x = x) (hy : k y = y) (κp : κ p = p) (κq : κ q = q)
    (P : Quotient p q) :
    mapClass k hx hy (mapClass F hp hq P) = mapClass F hp hq (mapClass κ κp κq P) := by
  induction P using Path.Homotopic.Quotient.ind with | mk γ => ?_
  exact congrArg classOf (Path.ext (funext fun t => hk (γ t)))

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {X : ESurface (𝓡∂ 2) S} {D : Set (Set S)} {V : Set S}
  {f : Bool → ℂ → S} {g n : ℕ} {i : Bool}

/-- The turn of the collar of the right hole. -/
def rightTurn : C(closedPants, closedPants) :=
  PantsPaths.holeTurn (a := 1) (.inl rfl) (-(2 * Real.pi))

/-- The turn fixes the circle of the hole. -/
theorem rightTurn_of_le {z : closedPants} (hz : ‖(z : ℂ) - 1‖ ≤ 1 / 2) : rightTurn z = z :=
  Subtype.ext (by
    change turn 1 (-(2 * Real.pi)) (1 / 2) (3 / 5) z = z
    rw [turn_of_le (by norm_num) hz, exp_neg_two_pi]
    ring)

/-- The turn is the identity off the collar. -/
theorem rightTurn_of_ge {z : closedPants} (hz : 3 / 5 ≤ ‖(z : ℂ) - 1‖) : rightTurn z = z :=
  Subtype.ext (turn_of_ge (by norm_num) hz)

/-- The outer circle is not in the collar. -/
theorem le_norm_sub_one {z : closedPants} (hz : ‖(z : ℂ)‖ = 2) : 3 / 5 ≤ ‖(z : ℂ) - 1‖ := by
  have := norm_sub_norm_le (z : ℂ) 1
  rw [hz, norm_one] at this
  linarith

/-- The turn puts a loop before the seam of the right hole. -/
theorem mapClass_rightTurn : mapClass rightTurn (rightTurn_of_le norm_right.le)
    (rightTurn_of_ge (le_norm_sub_one norm_outer)) (classOf rightOuter) =
      (classOf rightLoop).trans (classOf rightOuter) := by
  have h := mapClass_holeTurn (.inl rfl) norm_right.le (le_norm_sub_one norm_outer)
    (sphere_subset (.inl rfl) norm_right) (by rw [exp_neg_two_pi]; ring)
    (rightTurn_of_le norm_right.le) (rightTurn_of_ge (le_norm_sub_one norm_outer))
    (classOf rightOuter)
  rwa [arc_neg 1 (2 * Real.pi) _ (by rw [exp_two_pi]; ring), mk_symm, symm_symm_eq] at h

namespace IsGluing

variable (hf : IsGluing X D V (!·) f)
include hf

/-- The twist about the right hole of a chart, as the turn of a collar. -/
theorem exists_rightTwist [T2Space S] (i : Bool) : ∃ t : homeoGroup X.orientation (∅ : Set S),
    IsLeftDehnTwist X.orientation (f i '' holeCircle 1) (HomeoMod.mk t) ∧
      (∀ p, (t : S ≃ₜ S) (hf.map i p) = hf.map i (rightTurn p)) ∧
        ∀ p, (t : S ≃ₜ S) (hf.map (!i) p) = hf.map (!i) p := by
  have hd : Disjoint (f i '' sphere 1 (1 / 2)) ((𝓡∂ 2).boundary S) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hf.hole_notMem i z (.inl (mem_sphere_iff_norm.1 hz))
  obtain ⟨t, ht, -, hfix, c, hc, h⟩ := exists_collarTwist (hf.isPieceChart i) (a := 1) (r := 1 / 2)
    (s := 3 / 5) (ρ := 1 / 2) (by norm_num) (by norm_num) (.inl rfl) right_mem_circles
    (collar_subset (.inr rfl)) (.inl hd)
  refine ⟨t, ?_, fun p => ?_, fun p => hfix _ ?_⟩
  · rcases h with ⟨rfl, -⟩ | ⟨⟨x, hx, e⟩, -⟩
    · exact hc
    · exact (disjoint_left.1 hd (e ▸ mem_connectedComponentIn hx) hx).elim
  · have := ht p p.2
    rwa [neg_mul] at this
  · rintro ⟨w, hw, e⟩
    have hw' := collar_subset (.inr rfl) hw
    rcases (hf.apply_eq_iff (openHoledDisc_subset _ _ hw') p.2).1 e with ⟨h, -⟩ | ⟨-, h, -⟩
    · simp at h
    · obtain ⟨-, h1, h2⟩ := mem_openHoledDisc_pants.1 hw'
      rcases h with h | h
      exacts [h2.ne' h, h1.ne' h]

/-- The outer circles lie in the boundary. -/
theorem map_outer_mem (i : Bool) : hf.map i outer ∈ (𝓡∂ 2).boundary S :=
  hf.outer_mem i _ norm_outer

variable [T2Space S] (hS : IsOfType S g (n + 1) 0) {A : homeoGroup X.orientation (∅ : Set S)}
  (hA : IsLeftDehnTwist X.orientation (f i '' holeCircle 1) (HomeoMod.mk A))
include hS hA

/-- **The paths through the hole.**  The twist about the right hole of a chart puts a loop around
this hole before them. -/
theorem mapClass_twist :
    mapClass ((A : S ≃ₜ S) : C(S, S)) (A.2.2.1 _ (hf.map_outer_mem i))
      (A.2.2.1 _ (hf.map_outer_mem !i)) (crossing (hf.map i) (hf.map !i) (hf.isNext i).right_eq) =
      (rightTail (hf.map i)).symm.trans
        (crossing (hf.map i) (hf.map !i) (hf.isNext i).right_eq) := by
  obtain ⟨t, ht, h1, h2⟩ := hf.exists_rightTwist i
  have hr := (hf.isNext i).right_eq
  have ho := le_norm_sub_one norm_outer
  have hm : (t : S ≃ₜ S) (hf.map (!i) left) = hf.map (!i) left := h2 left
  have hx := t.2.2.1 _ (hf.map_outer_mem i)
  have hy := t.2.2.1 _ (hf.map_outer_mem !i)
  rw [mapClass_eq_of_mk_eq (eq_of_isLeftDehnTwist hS hA ht) (hf.map_outer_mem i)
    (hf.map_outer_mem !i) _ _ hx hy, crossing, mapClass_trans _ _ hm, mapClass_symm _ hm hx,
    mapClass_of_comm (k := ((t : S ≃ₜ S) : C(S, S))) h1 hr rfl hm hx
      (rightTurn_of_le norm_right.le) (rightTurn_of_ge ho), mapClass_rightTurn,
    mapClass_map ((t : S ≃ₜ S) : C(S, S)) h2 rfl rfl hm hy rfl rfl, rightTail,
    mapClass_trans _ hr hr, mapClass_trans _ rfl hr, mapClass_trans _ hr hr, mapClass_symm _ hr rfl]
  simp only [symm_trans_eq, symm_symm_eq, trans_assoc, trans_symm_trans]

/-- **The other paths** between the outer circles are kept by the twist. -/
theorem isKept_twist (e : hf.map (!i) right = hf.map i left) :
    IsKept ((A : S ≃ₜ S) : C(S, S)) (crossing (hf.map !i) (hf.map i) e) ∧
      ∀ j, IsKept ((A : S ≃ₜ S) : C(S, S)) (rightTail (hf.map j)) := by
  obtain ⟨t, ht, h1, h2⟩ := hf.exists_rightTwist i
  have hAt := eq_of_isLeftDehnTwist hS hA ht
  have ho := le_norm_sub_one norm_outer
  have hx := t.2.2.1 _ (hf.map_outer_mem i)
  have hy := t.2.2.1 _ (hf.map_outer_mem !i)
  refine ⟨isKept_of_mk_eq hAt (hf.map_outer_mem !i) (hf.map_outer_mem i) ⟨hy, hx, ?_⟩, fun j =>
    isKept_of_mk_eq hAt (hf.map_outer_mem j) (hf.map_outer_mem j)
      ⟨t.2.2.1 _ (hf.map_outer_mem j), t.2.2.1 _ (hf.map_outer_mem j), ?_⟩⟩
  · have hm : (t : S ≃ₜ S) (hf.map i left) = hf.map i left := e ▸ h2 right
    have hl : rightTurn left = left := by simpa using rightTurn_of_ge (le_norm_leftOuter_sub_one 0)
    rw [crossing, mapClass_trans _ _ hm, mapClass_symm _ hm hy,
      mapClass_map ((t : S ≃ₜ S) : C(S, S)) h2 e rfl hm hy e rfl,
      mapClass_of_comm (k := ((t : S ≃ₜ S) : C(S, S))) h1 rfl rfl hm hx hl (rightTurn_of_ge ho),
      mapClass_eq_self _ leftOuter fun s => rightTurn_of_ge (le_norm_leftOuter_sub_one s)]
  · obtain rfl | rfl := Bool.eq_or_eq_not j i
    · have hr := rightTurn_of_le norm_right.le
      have ho' := rightTurn_of_ge ho
      have hl : mapClass rightTurn hr hr (classOf rightLoop) = classOf rightLoop :=
        mapClass_eq_self _ _ (fun s => rightTurn_of_le (by
          rw [rightLoop, arc_apply, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I,
            mul_one, norm_right])) _ _
      rw [rightTail, mapClass_of_comm (k := ((t : S ≃ₜ S) : C(S, S))) h1 rfl rfl _ _ ho' ho',
        mapClass_trans _ _ hr, mapClass_trans _ hr hr, mapClass_symm _ hr ho', mapClass_rightTurn,
        hl]
      simp only [symm_trans_eq, trans_assoc, symm_trans_trans]
    · exact mapClass_map ((t : S ≃ₜ S) : C(S, S)) h2 rfl rfl _ _ rfl rfl _

omit hA in
/-- **The twist about the right hole of the first pair of pants.** -/
theorem act_twist_true
    (hA : IsLeftDehnTwist X.orientation (f true '' holeCircle 1) (HomeoMod.mk A)) :
    hf.act A hf.there = (rightTail (hf.map true)).symm.trans hf.there ∧
      hf.act A hf.back = hf.back ∧
        hf.act A (rightTail (hf.map true)) = rightTail (hf.map true) := by
  obtain ⟨⟨_, _, h1⟩, h2⟩ := hf.isKept_twist hS hA (hf.isNext false).right_eq
  obtain ⟨_, _, h3⟩ := h2 true
  exact ⟨hf.mapClass_twist hS hA, h1, h3⟩

omit hA in
/-- **The twist about the right hole of the second pair of pants.** -/
theorem act_twist_false
    (hA : IsLeftDehnTwist X.orientation (f false '' holeCircle 1) (HomeoMod.mk A)) :
    hf.act A hf.back = (rightTail (hf.map false)).symm.trans hf.back ∧
      hf.act A hf.there = hf.there ∧
        hf.act A (rightTail (hf.map true)) = rightTail (hf.map true) := by
  obtain ⟨⟨_, _, h1⟩, h2⟩ := hf.isKept_twist hS hA (hf.isNext true).right_eq
  obtain ⟨_, _, h3⟩ := h2 true
  exact ⟨hf.mapClass_twist hS hA, h1, h3⟩

end IsGluing

end AdditionalLemmas.Lego
