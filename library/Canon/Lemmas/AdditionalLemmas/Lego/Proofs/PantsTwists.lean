/-
The numbers of turns of the seams of the pair of pants under isotopies and twists.
-/
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.CurveTwist
import Canon.Lemmas.Braid.SphereMotion.Follow
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.BoundaryTwists
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.PantsNumbers
import Canon.Lemmas.Surface.PantsType
import Canon.Lemmas.Topology.IsotopyClassesConj

/-!
# Numbers of turns under twists

Isotopies relative to the boundary keep the three numbers of turns of a system of arcs in the pair
of pants.  A left-handed twist about a parallel of a boundary circle adds one turn to the two arcs
which end on this circle.

## Main results

* `AdditionalLemmas.Lego.HasTurns.image`: isotopies.
* `AdditionalLemmas.Lego.exists_twist`: twists.
-/

open scoped Manifold
open Metric Set Complex Surface Surface.Planar Surface.PantsModel FurtherNotions.LegoGraph
open BordismPresentation BordismPresentation.SeamOrientation BordismPresentation.PantsParity
open BordismPresentation.Markings

noncomputable section

namespace AdditionalLemmas.Lego

variable {R g : Pants ≃ₜ Pants} {v : Fin 3 → ℤ} {𝒜 : Set (Set Pants)}

/-- A symmetry keeps the boundary. -/
theorem IsSymmetry.apply_mem_boundary_iff (h : IsSymmetry R) {x : Pants} :
    R x ∈ (𝓡∂ 2).boundary Pants ↔ x ∈ (𝓡∂ 2).boundary Pants := by
  have key : ∀ y : Pants, y ∈ (𝓡∂ 2).boundary Pants ↔ (y : ℂ) ∉ openHoledDisc 2 pantsHoles :=
    fun y => by
      rw [boundary_eq, mem_preimage, ← inner_eq]
      exact ⟨fun h => h.2, fun h => ⟨y.2, h⟩⟩
  rw [key, key, h.mem_open_iff]

/-- Conjugation by a symmetry keeps the homeomorphisms which fix the boundary. -/
theorem IsSymmetry.conj_mem_fixing (h : IsSymmetry R)
    (hg : g ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants)) :
    R * g * R⁻¹ ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants) := fun x hx =>
  (congrArg R (hg _ (h.inv.apply_mem_boundary_iff.2 hx))).trans (R.apply_symm_apply x)

/-- Isotopies keep the number of turns of an arc in every frame. -/
theorem isSeamTurn_frame_image {k : Fin 3} {A : Set Pants} {n : ℤ}
    (hn : IsSeamTurn (frame k '' A) n)
    (hg : Homeomorph.IsotopicThrough (Homeomorph.fixing ((𝓡∂ 2).boundary Pants)) 1 g) :
    IsSeamTurn (frame k '' (g '' A)) n := by
  have h := hg.conj_of_forall (frame k) fun _ hm => (isSymmetry_frame k).conj_mem_fixing hm
  rw [mul_one, mul_inv_cancel] at h
  convert isSeamTurn_image_of_isotopicThrough hn h using 1
  rw [image_image, image_image]
  exact image_congr fun x _ => congrArg (fun y => frame k (g y))
    ((frame k).symm_apply_apply x).symm

/-- **Isotopies keep the numbers of turns.** -/
theorem HasTurns.image (hv : HasTurns 𝒜 v)
    (hg : Homeomorph.IsotopicThrough (Homeomorph.fixing ((𝓡∂ 2).boundary Pants)) 1 g) :
    HasTurns ((fun A => g '' A) '' 𝒜) v := fun k => by
  obtain ⟨A, hA, hn⟩ := hv k
  exact ⟨_, mem_image_of_mem _ hA, isSeamTurn_frame_image hn hg⟩

/-- The collar of a hole lies in the pair of pants. -/
theorem collar_subset {a : ℂ} (ha : a = -1 ∨ a = 1) :
    Twist.annulus a (1 / 2) (3 / 5) \ sphere a (1 / 2) ⊆ openHoledDisc 2 pantsHoles := by
  intro z ⟨⟨h1, h2⟩, h3⟩
  replace h1 : 1 / 2 < ‖z - a‖ := lt_of_le_of_ne h1 fun h => h3 (mem_sphere_iff_norm.2 h.symm)
  have h4 := norm_add_le (z - a) a
  have h5 := norm_sub_norm_le (2 * a) (-(z - a))
  rw [sub_add_cancel] at h4
  rw [norm_neg, norm_mul, Complex.norm_ofNat, show 2 * a - -(z - a) = z + a by ring] at h5
  rw [mem_openHoledDisc_pants]
  rcases ha with rfl | rfl <;> simp only [norm_neg, norm_one, sub_neg_eq_add] at *
  · rw [← sub_eq_add_neg] at h5
    exact ⟨by linarith, h1, by linarith⟩
  · exact ⟨by linarith, by linarith, h1⟩

/-- The collars of the three circles: the full turn of a collar adds a turn to an arc between the
holes if it is the collar of a hole. -/
theorem exists_collar (i : Fin 3) : ∃ (a : ℂ) (r s ρ : ℝ), 0 < r ∧ r < s ∧ (ρ = r ∨ ρ = s) ∧
    sphere a ρ ∈ circles 2 pantsHoles ∧
    Twist.annulus a r s \ sphere a ρ ⊆ openHoledDisc 2 pantsHoles ∧ corner i ∈ sphere a ρ ∧
    ∀ {g : Pants ≃ₜ Pants} {A : Set Pants} {n : ℤ},
      (∀ x : Pants, (g x : ℂ) = turn a (-2 * Real.pi) r s x) → IsSeamTurn A n →
        IsSeamTurn (g '' A) (n + if i = 1 then 0 else 1) := by
  have hv : ∀ {a : ℂ}, a - I / 2 ∈ sphere a (1 / 2) := fun {a} => by
    simp [mem_sphere_iff_norm]
  fin_cases i
  · exact ⟨-1, 1 / 2, 3 / 5, 1 / 2, by norm_num, by norm_num, .inl rfl,
      by simp [circles, pantsHoles], collar_subset (.inl rfl), hv, fun hg h =>
        isSeamTurn_image_holeTurn h (.inl rfl) fun x => by rw [hg, neg_mul]⟩
  · refine ⟨0, 8 / 5, 2, 2, by norm_num, by norm_num, .inr rfl, by simp [circles], ?_, ?_,
      fun hg h => ?_⟩
    · rintro z ⟨⟨h1, h2⟩, h3⟩
      have h4 := norm_sub_norm_le z (-1)
      have h5 := norm_sub_norm_le z 1
      rw [mem_sphere_iff_norm] at h3
      rw [norm_neg, norm_one, sub_neg_eq_add] at h4
      rw [norm_one] at h5
      rw [sub_zero] at h1 h2 h3
      exact mem_openHoledDisc_pants.2 ⟨lt_of_le_of_ne h2 h3, by linarith, by linarith⟩
    · simp [corner, outerPoint]
    · simpa using isSeamTurn_image_outerTurn h fun x => by rw [hg, neg_mul]
  · exact ⟨1, 1 / 2, 3 / 5, 1 / 2, by norm_num, by norm_num, .inl rfl,
      by simp [circles, pantsHoles], collar_subset (.inr rfl), hv, fun hg h =>
        isSeamTurn_image_holeTurn h (.inr rfl) fun x => by rw [hg, neg_mul]⟩

/-- **Twists.**  About a parallel of the circle with the lowest point `j` there is a left-handed
twist which adds a turn to an arc off the circle `k` exactly if `j` is not `k`. -/
theorem exists_twist {d : Set Pants} (hd : IsBoundaryCircle (𝓡∂ 2) d) {j : Fin 3}
    (hj : lift (corner j) ∈ d) (k : Fin 3) :
    ∃ (t : homeoGroup eSurface.orientation (∅ : Set Pants)) (c : Set Pants), CoboundAnnulus c d ∧
      IsLeftDehnTwist eSurface.orientation c (HomeoMod.mk t) ∧
      ∀ {A : Set Pants} {n : ℤ}, IsSeamTurn (frame k '' A) n →
        IsSeamTurn (frame k '' ((t : Pants ≃ₜ Pants) '' A)) (n + if j = k then 0 else 1) := by
  obtain ⟨a, r, s, ρ, hr, hrs, hρ, hC, hO, hi, hturn⟩ := exists_collar (j + 1 - k)
  have hχ : IsPantsChart ((frame k).symm ∘ lift) := (isSymmetry_frame k).inv.isPantsChart
  have hb := (hχ.2.2.2.2.1 _ hC).2.resolve_left (notMem_empty _)
  have he : ((frame k).symm ∘ lift) (corner (j + 1 - k)) = lift (corner j) :=
    (frame k).symm_apply_eq.2 (frame_corner k j).symm
  have hdb : d = ((frame k).symm ∘ lift) '' sphere a ρ := by
    obtain ⟨x, hx, rfl⟩ := hd
    obtain ⟨y, hy, hy'⟩ := hb
    rw [hy']
    exact (connectedComponentIn_eq hj).trans
      (connectedComponentIn_eq (hy' ▸ ⟨_, hi, he⟩ : lift (corner j) ∈ _)).symm
  obtain ⟨t, ht, -, -, c, hc, hcase⟩ := exists_collarTwist hχ hr hrs hρ hC hO (.inr hb)
  refine ⟨t, c, ?_, hc, fun {A n} hn => ?_⟩
  · rcases hcase with ⟨rfl, h⟩ | h
    · obtain ⟨x, hx, e⟩ := hb
      exact (disjoint_left.1 h (e ▸ mem_connectedComponentIn hx) hx).elim
    · exact hdb ▸ h.2
  · rw [show frame k '' ((t : Pants ≃ₜ Pants) '' A) =
        (frame k * (t : Pants ≃ₜ Pants) * (frame k)⁻¹) '' (frame k '' A) by
      rw [image_image, image_image]
      exact image_congr fun x _ => congrArg (fun y => frame k ((t : Pants ≃ₜ Pants) y))
        ((frame k).symm_apply_apply x).symm]
    convert hturn (fun x => ?_) hn using 3
    · exact ⟨fun h => by rw [h, add_sub_cancel_left], fun h => by omega⟩
    · have hK : Twist.annulus a r s ⊆ holedDisc 2 pantsHoles := fun z hz => by
        by_cases h : z ∈ sphere a ρ
        · rw [circles_eq] at hC
          obtain ⟨m, hm⟩ := hC
          exact mem_carrier_iff.1 (pants.sphere_subset_carrier m (hm.superset h))
        · exact openHoledDisc_subset _ _ (hO ⟨hz, h⟩)
      have hx := mem_carrier_iff.1 x.2
      have h1 := congrArg (fun y => (frame k y : ℂ)) (ht x hx)
      simp only [Function.comp_apply, lift_val, (frame k).apply_symm_apply] at h1
      refine h1.trans (val_lift (mem_carrier_iff.2 (turn_mem_holedDisc hrs ?_ hK hx)))
      rw [neg_mul, Circle.exp_neg, Circle.exp_two_pi, inv_one]

/-- **Twists change the numbers of turns** of the two arcs which end on the circle. -/
theorem HasTurns.image_twist {c d : Set Pants} (hd : IsBoundaryCircle (𝓡∂ 2) d)
    {j : Fin 3} (hj : lift (corner j) ∈ d) (hcd : CoboundAnnulus c d)
    {h : homeoGroup eSurface.orientation (∅ : Set Pants)}
    (hc : IsLeftDehnTwist eSurface.orientation c (HomeoMod.mk h)) (hv : HasTurns 𝒜 v) :
    HasTurns ((fun A => (h : Pants ≃ₜ Pants) '' A) '' 𝒜) (v + (1 - Pi.single j 1)) := fun k => by
  obtain ⟨A, hA, hn⟩ := hv k
  obtain ⟨t, c', hcd', ht, hturn⟩ := exists_twist hd hj k
  have hiso := HomeoMod.mk_eq_mk_iff.1
    (eq_of_isBoundaryCircle isOfType_pantsSurface hd hcd' hcd ht hc)
  have h1 := (Homeomorph.IsotopicThrough.refl (inv_mem t.2)).mul hiso
  rw [inv_mul_cancel] at h1
  have h2 := hturn (isSeamTurn_frame_image hn
    (Homeomorph.IsotopicThrough.mono_group h1 fun f hf => hf.2.1))
  refine ⟨_, mem_image_of_mem _ hA, ?_⟩
  convert h2 using 2
  · rw [image_image]
    exact image_congr fun x _ =>
      ((t : Pants ≃ₜ Pants).apply_symm_apply ((h : Pants ≃ₜ Pants) x)).symm
  · rcases eq_or_ne j k with rfl | hjk
    · simp
    · simp [hjk, hjk.symm]

end AdditionalLemmas.Lego
