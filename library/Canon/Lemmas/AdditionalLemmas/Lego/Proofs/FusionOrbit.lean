/-
The turn of the four-holed sphere permutes its four circles cyclically.
-/
import Canon.BordismPresentation.GenusZero.Witnesses.FusionChart
import Canon.BordismPresentation.GenusZero.Witnesses.NonAdjacent
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.FourHoledChart

/-!
# The orbit of the outer circle

The turn of the standard four-holed sphere carries the standard marking to its mirror image and
back, up to isotopy, and preserves orientation.  So it brings the outer circle to every other
circle.

## Main results

* `AdditionalLemmas.Lego.exists_iterate_turn`: the lowest points of the circles form one orbit.
-/

open Set Metric Surface Surface.Planar Surface.FusionWitness
open BordismPresentation BordismPresentation.SeamOrientation BordismPresentation.PantsParity
open Complex (I)

noncomputable section

namespace AdditionalLemmas.Lego

/-- The seams of the standard marking of the four-holed sphere. -/
def seamOf : Fin 6 → Set ℂ :=
  ![segment ℝ (-2 - I / 2) (-I / 2), segment ℝ (-2 - I / 2) fusionPoint,
    segment ℝ (-I / 2) fusionPoint, bent, segment ℝ fusionPoint (-4 * I),
    segment ℝ (2 - I / 2) (-4 * I)]

/-- The ends of the seams: the lowest points of the four circles and the point of the curve. -/
def pointOf : Fin 5 → ℂ :=
  ![-4 * I, -2 - I / 2, -I / 2, 2 - I / 2, fusionPoint]

/-- The seams are those of the standard marking. -/
theorem range_seamOf : range seamOf = fusionSeams := by
  ext s
  simp only [seamOf, fusionSeams, bent, Matrix.range_cons, Matrix.range_empty, mem_union,
    mem_singleton_iff, mem_empty_iff_false, mem_insert_iff]
  tauto

/-- Which seams end where. -/
def Ends (i : Fin 6) (k : Fin 5) : Prop :=
  k ∈ (![{1, 2}, {1, 4}, {2, 4}, {4, 3}, {4, 0}, {3, 0}] : Fin 6 → Finset (Fin 5)) i

instance : DecidableRel Ends := fun _ _ => inferInstanceAs (Decidable (_ ∈ _))

/-- Only the ends of a seam lie on it. -/
theorem pointOf_mem_seamOf {i : Fin 6} {k : Fin 5} : pointOf k ∈ seamOf i ↔ Ends i k := by
  have key : ∀ {p q z : ℂ}, z ∈ segment ℝ p q → ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧
      s * p.re + t * q.re = z.re ∧ s * p.im + t * q.im = z.im := by
    rintro p q z ⟨s, t, hs, ht, hst, rfl⟩
    exact ⟨s, t, hs, ht, hst, by simp, by simp⟩
  fin_cases i <;> fin_cases k <;>
    first
    | exact iff_of_true (left_mem_segment _ _ _) (by decide)
    | exact iff_of_true (right_mem_segment _ _ _) (by decide)
    | exact iff_of_true (.inl (left_mem_segment _ _ _)) (by decide)
    | exact iff_of_true (.inr (right_mem_segment _ _ _)) (by decide)
    | refine iff_of_false (fun h => ?_) (by decide)
      first
      | rcases h with h | h <;> obtain ⟨s, t, hs, ht, hst, h1, h2⟩ := key h <;>
          simp [fusionPoint, pointOf] at h1 h2 <;> linarith
      | obtain ⟨s, t, hs, ht, hst, h1, h2⟩ := key h
        simp [fusionPoint, pointOf] at h1 h2
        linarith

/-- The first four ends are the lowest points of the circles. -/
theorem pointOf_castSucc (k : Fin 4) : pointOf k.castSucc = vertex k := by
  fin_cases k <;> rfl

/-- The mirror in coordinates. -/
theorem mirror_eq (z : ℂ) : mirror z = ⟨-z.re, z.im⟩ := by
  apply Complex.ext <;> simp [mirror]

/-- The mirror exchanges the lowest points of the outer two of the three holes. -/
theorem mirror_vertex (k : Fin 4) : mirror (vertex k) = vertex (Equiv.swap 1 3 k) := by
  rw [mirror_eq]
  fin_cases k <;> apply Complex.ext <;> simp [vertex, Equiv.swap_apply_def]

/-- The mirror is its own inverse. -/
theorem mirror_mirror (z : ℂ) : mirror (mirror z) = z := by simp [mirror]

/-- What the pairs of circles that the turn and its square keep together leave possible. -/
theorem permutation_cases : ∀ τ : Equiv.Perm (Fin 4),
    (∃ j, Ends j (τ 1).castSucc ∧ Ends j (τ 2).castSucc) →
    (∃ j, Ends j (Equiv.swap 1 3 (τ 3)).castSucc ∧ Ends j (Equiv.swap 1 3 (τ 2)).castSucc) →
    τ = 1 ∨ τ = Equiv.swap 1 3 * Equiv.swap 0 2 ∨
      ∀ k : Fin 4, ∃ n : Fin 4, ((Equiv.swap (1 : Fin 4) 3 * τ) ^ (n : ℕ)) 0 = k := by
  decide

/-- A seam of the inner piece is known by its ends. -/
theorem eq_of_ends : ∀ (k : Fin 3) (j : Fin 6),
    (∀ m : Fin 4, Ends (![2, 0, 1] k) m.castSucc → Ends j m.castSucc) ∧
      (Ends (![2, 0, 1] k) 4 → Ends j 4) → j = ![2, 0, 1] k := by
  decide

/-- Exchanging the two pairs of opposite circles carries the ends of a seam of the outer piece to
those of a seam of the inner one. -/
theorem exists_of_ends : ∀ i j : Fin 6, 3 ≤ i →
    (∀ m : Fin 4, Ends i m.castSucc →
      Ends j ((Equiv.swap 1 3 * Equiv.swap 0 2 : Equiv.Perm (Fin 4)) m).castSucc) ∧
      (Ends i 4 → Ends j 4) → ∃ k : Fin 3, j = ![2, 0, 1] k := by
  decide

/-- The lowest points of the four circles are different. -/
theorem vertex_injective : Function.Injective vertex := by
  intro i j h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  fin_cases i <;> fin_cases j <;> simp [vertex] at h1 h2 ⊢
  all_goals linarith

/-- The seams of the inner piece are the standard ones, shifted. -/
theorem image_sub_edge (k : Fin 3) : (fun z : ℂ => z - 1) '' edge k = seamOf (![2, 0, 1] k) := by
  have h : ∀ a b : ℂ, (fun z : ℂ => z - 1) '' segment ℝ a b = segment ℝ (a - 1) (b - 1) :=
    fun a b => by simpa [sub_eq_neg_add] using segment_translate_image ℝ (-1) a b
  rw [edge, h]
  fin_cases k
  · rw [segment_symm]
    simp [seamOf, corner, outerPoint, rightPoint, fusionPoint]
    ring_nf
  · rw [segment_symm]
    simp [seamOf, corner, leftPoint, rightPoint]
    ring_nf
  · simp [seamOf, corner, outerPoint, leftPoint, fusionPoint]
    ring_nf

/-- The mirror images of the seams of the inner piece. -/
theorem mirror_image_seamOf (k : Fin 3) : mirror '' seamOf (![2, 0, 1] k) =
    (fun z : ℂ => z + 1) '' edge (Equiv.swap 0 2 k) := by
  have h : ∀ a b : ℂ, mirror '' segment ℝ a b = segment ℝ (mirror a) (mirror b) := fun a b =>
    image_segment ℝ (-Complex.conjCLE.toLinearEquiv.toLinearMap).toAffineMap a b
  have h' : ∀ a b : ℂ, (fun z : ℂ => z + 1) '' segment ℝ a b = segment ℝ (a + 1) (b + 1) :=
    fun a b => by simpa [add_comm] using segment_translate_image ℝ (1 : ℂ) a b
  have hc : ∀ k, mirror (corner k) = corner (Equiv.swap 0 2 k) := fun k => by
    rw [mirror_eq]
    fin_cases k <;> apply Complex.ext <;>
      simp [corner, leftPoint, rightPoint, outerPoint, Equiv.swap_apply_def]
  have hm : ∀ z : ℂ, mirror (z - 1) = mirror z + 1 := fun z => by simp [mirror]; ring
  rw [← image_sub_edge, image_image]
  simp only [hm]
  rw [← image_image (fun z => z + 1) mirror, edge, h, hc, hc, edge]
  fin_cases k
  · exact congrArg _ (segment_symm _ _ _)
  · exact congrArg _ (segment_symm _ _ _)
  · exact congrArg _ (segment_symm _ _ _)

/-- **The turn brings the outer circle to every other circle.** -/
theorem exists_iterate_turn {r : ℂ → ℂ} {g : ℂ ≃ₜ ℂ} (hc : ContinuousOn r (holedDisc 4 fourHoles))
    (hb : InjOn r (holedDisc 4 fourHoles))
    (ho : ∀ z ∈ openHoledDisc 4 fourHoles, IsOrientationPreservingAt r z)
    (hv : MapsTo r (vertices 4 fourHoles) (vertices 4 fourHoles))
    (hp : r fusionPoint = mirror fusionPoint)
    (hs : (fun s => r '' s) '' fusionSeams = (fun s => mirror '' s) '' fusionSeams)
    (hg : g ∈ Homeomorph.fixing (openHoledDisc 4 fourHoles)ᶜ)
    (hgs : (fun s => g '' s) '' fusionSeams = (fun s => r '' (mirror '' s)) '' fusionSeams)
    (k : Fin 4) : ∃ n, r^[n] (vertex 0) = vertex k := by
  have hinj : Function.Injective mirror := Function.LeftInverse.injective mirror_mirror
  have hD : ∀ k, vertex k ∈ holedDisc 4 fourHoles := fun k =>
    FusionWitness.carrier_eq ▸ vertex_mem_carrier k
  have hO : ∀ k, vertex k ∉ openHoledDisc 4 fourHoles := fun k h =>
    (sphere4.mem_sdiff_inner.2 ⟨k, vertex_mem_sphere k⟩).2 (FusionWitness.inner_eq ▸ h)
  have hex : ∀ k, ∃ m, r (vertex k) = mirror (vertex m) := fun k => by
    obtain ⟨m, hm⟩ := vertices_eq ▸ hv (vertices_eq ▸ mem_range_self k)
    exact ⟨Equiv.swap 1 3 m, by rw [mirror_vertex, Equiv.swap_apply_self, hm]⟩
  choose t ht using hex
  have hti : Function.Injective t := fun i j h => vertex_injective
    (hb (hD i) (hD j) (by rw [ht, ht, h]))
  let τ : Equiv.Perm (Fin 4) := Equiv.ofBijective t (Finite.injective_iff_bijective.1 hti)
  have hτ : ∀ k, r (vertex k) = mirror (vertex (τ k)) := ht
  have hρ : ∀ k, r (vertex k) = vertex ((Equiv.swap (1 : Fin 4) 3 * τ) k) := fun k => by
    rw [hτ, mirror_vertex, Equiv.Perm.mul_apply]
  have hseam : ∀ i, ∃ j, r '' seamOf i = mirror '' seamOf j := fun i => by
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := range_seamOf ▸ hs ▸ mem_image_of_mem (fun s => r '' s)
      (range_seamOf ▸ mem_range_self i)
    exact ⟨j, hj.symm⟩
  have hend : ∀ {i j}, r '' seamOf i = mirror '' seamOf j →
      (∀ m : Fin 4, Ends i m.castSucc → Ends j (τ m).castSucc) ∧ (Ends i 4 → Ends j 4) := by
    intro i j h
    refine ⟨fun m hm => ?_, fun hm => ?_⟩
    · rw [← pointOf_mem_seamOf, pointOf_castSucc] at hm ⊢
      obtain ⟨q, hq, e⟩ := h ▸ mem_image_of_mem r hm
      rw [hτ] at e
      exact hinj e ▸ hq
    · rw [← pointOf_mem_seamOf] at hm ⊢
      obtain ⟨q, hq, e⟩ := h ▸ mem_image_of_mem r hm
      rwa [hinj (e.trans hp)] at hq
  have h1 : ∃ j, Ends j (τ 1).castSucc ∧ Ends j (τ 2).castSucc := by
    obtain ⟨j, hj⟩ := hseam 0
    exact ⟨j, (hend hj).1 1 (by decide), (hend hj).1 2 (by decide)⟩
  have h2 : ∃ j, Ends j (Equiv.swap 1 3 (τ 3)).castSucc ∧
      Ends j (Equiv.swap 1 3 (τ 2)).castSucc := by
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := range_seamOf ▸ hgs.symm ▸
      mem_image_of_mem (fun s => r '' (mirror '' s)) (range_seamOf ▸ mem_range_self (0 : Fin 6))
    have key : ∀ m : Fin 4, Ends 0 (Equiv.swap 1 3 m).castSucc →
        Ends j (Equiv.swap 1 3 (τ m)).castSucc := by
      intro m hm
      rw [← pointOf_mem_seamOf, pointOf_castSucc] at hm ⊢
      obtain ⟨q, hq, e⟩ := hj.symm ▸ mem_image_of_mem r (mem_image_of_mem mirror hm)
      rw [mirror_vertex, Equiv.swap_apply_self, hτ, mirror_vertex] at e
      rwa [← g.injective (e.trans (hg _ (hO _)).symm)]
    exact ⟨j, key 3 (by decide), key 2 (by decide)⟩
  have hpos : ∀ ψ : ℂ ≃ₜ ℂ, (∀ z, IsOrientationPreservingAt ψ z) →
      MapsTo ψ (openHoledDisc 2 pantsHoles) (openHoledDisc 4 fourHoles) →
      (∀ k, ψ (corner k) ∈ holedDisc 4 fourHoles) → Positive (r ∘ ψ) := by
    intro ψ hψ hm hψc
    have hmt : MapsTo ψ triangle (holedDisc 4 fourHoles) := fun z hz => by
      rcases triangle_subset hz with h | ⟨k, rfl⟩
      · exact openHoledDisc_subset _ _ (hm h)
      · exact hψc k
    have hcentre : centre ∈ openHoledDisc 2 pantsHoles :=
      (triangle_subset centre_mem).resolve_right fun ⟨k, hk⟩ => centre_notMem_edge (k + 1)
        (hk ▸ corner_mem_edge_iff.2 (by fin_cases k <;> decide))
    exact positive_of_isOrientationPreservingAt (hc.comp ψ.continuous.continuousOn hmt)
      (hb.comp ψ.injective.injOn hmt) ((ho _ (hm hcentre)).comp (hψ _))
  have hmir : Positive fun z : ℂ => z + 1 :=
    positive_of_isOrientationPreservingAt (by fun_prop) (fun _ _ _ _ h => add_right_cancel h)
      (isOrientationPreservingAt_add_right _ _)
  have hfp : fusionPoint ∈ openHoledDisc 4 fourHoles :=
    FusionWitness.inner_eq ▸ fusionCurve_subset_inner fusionPoint_mem
  have hmc : ∀ k : Fin 3, corner k + 1 = ![vertex 2, mirror fusionPoint, vertex 3] k := fun k => by
    rw [mirror_eq]
    fin_cases k <;> apply Complex.ext <;>
      simp [corner, vertex, fusionPoint, leftPoint, rightPoint, outerPoint]
    all_goals norm_num
  obtain e | e | e := permutation_cases τ h1 h2
  · exfalso
    have hcor : ∀ k : Fin 3, innerChart (corner k) =
        ![vertex 1, fusionPoint, vertex 2] k := fun k => by
      fin_cases k <;> apply Complex.ext <;>
        simp [innerChart, corner, vertex, fusionPoint, leftPoint, rightPoint, outerPoint]
      all_goals norm_num
    refine NonAdjacent.false_of_swap hmir (hpos innerChart isPiece_inner.1 (fun z hz => ?_)
      fun k => ?_) (i := 0) (j := 2) (by decide) (fun k => ?_) fun k => ?_
    · obtain ⟨h1, h2, h3⟩ := (isPiece_inner.2.1 z).2 hz
      have n := norm_sub_le (innerChart z + 1) 1
      have n' := norm_sub_norm_le (3 : ℂ) (innerChart z + 1)
      rw [add_sub_cancel_right, norm_one] at n
      rw [norm_sub_rev, show innerChart z + 1 - 3 = innerChart z - 2 by ring,
        Complex.norm_ofNat] at n'
      exact mem_openHoledDisc_iff.2 ⟨by linarith, h2, h3, by linarith⟩
    · rw [hcor]
      fin_cases k
      exacts [hD 1, openHoledDisc_subset _ _ hfp, hD 2]
    · rw [Function.comp_apply, hcor, hmc]
      fin_cases k
      · exact (hτ 1).trans (e ▸ mirror_vertex 1)
      · exact hp
      · exact (hτ 2).trans (e ▸ mirror_vertex 2)
    · obtain ⟨j, hj⟩ := hseam (![2, 0, 1] k)
      have h := hend hj
      rw [e] at h
      obtain rfl : j = ![2, 0, 1] k := eq_of_ends k j h
      refine ⟨Equiv.swap 0 2 k, ?_⟩
      rw [image_comp, ← mirror_image_seamOf, ← hj, ← image_sub_edge]
      rfl
  · exfalso
    obtain ⟨ω, hωo, -, -, hωl, hωr, hωout, hωs⟩ := GenusZero.exists_fusionChart
    have hcor : ∀ k : Fin 3, ω (corner k) = ![fusionPoint, vertex 0, vertex 3] k := fun k => by
      fin_cases k
      · refine (hωl _ ?_).trans ?_
        · change ‖(-1 - I / 2 : ℂ) + 1‖ ≤ 1 / 2
          rw [show (-1 - I / 2 : ℂ) + 1 = -(I / 2) by ring]
          simp
        · apply Complex.ext <;> simp [corner, leftPoint, fusionPoint]
          all_goals norm_num
      · refine (hωout _ ?_).trans ?_
        · simp [corner, outerPoint]
        · apply Complex.ext <;> simp [corner, outerPoint, vertex]
          all_goals norm_num
      · refine (hωr _ ?_).trans ?_
        · simp [corner, rightPoint]
        · apply Complex.ext <;> simp [corner, rightPoint, vertex]
          all_goals norm_num
    refine NonAdjacent.false_of_swap hmir (hpos ω hωo (fun z hz => ?_) fun k => ?_)
      (i := 0) (j := 1) (by decide) (fun k => ?_) fun k => ?_
    · have h := (Markings.fusionChart_sides hωl hωr hωout (ω z)).1.2
      rw [ω.symm_apply_apply] at h
      obtain ⟨h1, h2, h3⟩ := h.1 hz
      have n := norm_sub_norm_le (ω z + 1) 1
      have n' := norm_sub_norm_le (ω z + 1) (-1)
      rw [add_sub_cancel_right, norm_one] at n
      rw [norm_neg, norm_one, show ω z + 1 - -1 = ω z + 2 by ring] at n'
      exact mem_openHoledDisc_iff.2 ⟨h1, by linarith, by linarith, h3⟩
    · rw [hcor]
      fin_cases k
      exacts [openHoledDisc_subset _ _ hfp, hD 0, hD 3]
    · rw [Function.comp_apply, hcor, hmc]
      fin_cases k
      · exact hp
      · exact (hτ 0).trans (e ▸ mirror_vertex 2)
      · exact (hτ 3).trans (e ▸ mirror_vertex 1)
    · obtain ⟨i, hi3, hi⟩ : ∃ i, 3 ≤ i ∧ ω '' edge k = seamOf i := by
        have h : ω '' edge k ∈ (fun A => ω '' A) '' standardSeams :=
          mem_image_of_mem _ (range_edge ▸ mem_range_self k)
        rw [hωs] at h
        rcases h with h | h | h
        exacts [⟨3, le_rfl, h⟩, ⟨4, by decide, h⟩, ⟨5, by decide, h⟩]
      obtain ⟨j, hj⟩ := hseam i
      have h := hend hj
      rw [e] at h
      obtain ⟨m, rfl⟩ := exists_of_ends i j hi3 h
      refine ⟨Equiv.swap 0 2 m, ?_⟩
      rw [image_comp, ← mirror_image_seamOf, ← hj, hi]
  · obtain ⟨n, hn⟩ := e k
    refine ⟨n, ?_⟩
    rw [← hn]
    generalize (n : ℕ) = n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hρ, pow_succ',
        Equiv.Perm.mul_apply (Equiv.swap 1 3 * τ)]

end AdditionalLemmas.Lego
