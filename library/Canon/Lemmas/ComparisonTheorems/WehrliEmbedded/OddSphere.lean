/-
A sphere that keeps pairs of dots.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.ThreeDots

/-!
# Pairs of dots

In a local theory of dotted surfaces on a connected open set, a pair of dots on one component of a
surface may be moved to any other component.  So a sphere with an odd number of dots may be added
to a surface anywhere, and it takes pairs of dots from the rest of the surface.

## Main results

* `ComparisonTheorems.WehrliEmbedded.LocalTheory.cls_eq_of_pairs`: pairs of dots move anywhere.
* `ComparisonTheorems.WehrliEmbedded.LocalTheory.AddsSphere.cls_eq_of_pair`: the sphere takes a pair.
* `ComparisonTheorems.WehrliEmbedded.LocalTheory.AddsSphere.cls_eq_of_odd`: the place of a sphere with an
  odd number of dots does not matter.
-/

open Set Function FurtherNotions.AnnularCobordism

namespace ComparisonTheorems.WehrliEmbedded.LocalTheory

variable {Ω : Set (ℂ × ℝ)} {S V : Type*} [AddCommGroup V] {L : LocalTheory Ω S V}
  {W W' U U' X Y : S} {e f : ℂ × ℝ → ℂ × ℝ} {n m : ℕ}

/-- **Pairs of dots move anywhere.**  Two dots on one component of a surface may be replaced by two
dots on another component. -/
theorem cls_eq_of_pairs (hΩ : IsPreconnected Ω) (hXY : L.carrier X = L.carrier Y)
    {D T T' : Set (ℂ × ℝ)} (hT : IsPreconnected T) (hTX : T ⊆ L.carrier X ∩ Ω)
    (hT' : IsPreconnected T') (hTX' : T' ⊆ L.carrier X ∩ Ω) {x y x' y' : ℂ × ℝ} (hx : x ∈ T)
    (hy : y ∈ T) (hxy : x ≠ y) (hx' : x' ∈ T') (hy' : y' ∈ T') (hxy' : x' ≠ y') (hxD : x ∉ D)
    (hyD : y ∉ D) (hxD' : x' ∉ D) (hyD' : y' ∉ D) (hX : L.dots X = insert y (insert x D))
    (hY : L.dots Y = insert y' (insert x' D)) : L.cls X = L.cls Y := by
  have hD : D ⊆ L.dots X := hX ▸ (subset_insert _ _).trans (subset_insert _ _)
  obtain ⟨W, hW, rfl⟩ := L.exists_dots X ((L.finite_dots X).subset hD) (hD.trans (L.dots_subset X))
  obtain ⟨f, hf, -, hfW⟩ := L.exists_window_off W (hTX hx).2 Filter.univ_mem
  obtain ⟨W', hW'⟩ := exists_addsSphere hf hfW 3
  rw [← hW'.cls_eq_of_two_dots hΩ hW.symm hT (hW ▸ hTX) hx hy hxy hxD hyD hX,
    hW'.cls_eq_of_two_dots hΩ (hW.trans hXY).symm hT' (hW ▸ hTX') hx' hy' hxy' hxD' hyD' hY]

/-- **A sphere takes a pair of dots** from the rest of the surface. -/
theorem AddsSphere.cls_eq_of_pair (hΩ : IsPreconnected Ω) (h : L.AddsSphere W e n U)
    (h' : L.AddsSphere W' e (n + 2) U') (hWW' : L.carrier W = L.carrier W') {T : Set (ℂ × ℝ)}
    (hT : IsPreconnected T) (hTW : T ⊆ L.carrier W ∩ Ω) {x y : ℂ × ℝ} (hx : x ∈ T) (hy : y ∈ T)
    (hxy : x ≠ y) (hxW : x ∉ L.dots W') (hyW : y ∉ L.dots W')
    (hW : L.dots W = insert y (insert x (L.dots W'))) : L.cls U = L.cls U' := by
  obtain ⟨P, hP, hn, hU⟩ := h.exists_dots
  have he := h.isWindow
  have hf : P.Finite := Finite.of_finite_image ((L.finite_dots U).subset (hU ▸ subset_union_right))
    he.injective.injOn
  -- two more places on the sphere
  obtain ⟨Q, hQ, -, hQ2⟩ := (infinite_sphere.sdiff hf).exists_subset_ncard_eq 2
  obtain ⟨a, b, hab, rfl⟩ := ncard_eq_two.1 hQ2
  have ha := hQ (mem_insert a {b})
  have hb := hQ (mem_insert_of_mem a rfl)
  have hU's : e '' sphere ⊆ L.carrier U' ∩ Ω := subset_inter (h'.carrier_eq ▸ subset_union_right)
    ((image_subset_range _ _).trans he.range_subset)
  have hUU' : L.carrier U = L.carrier U' := by rw [h.carrier_eq, h'.carrier_eq, hWW']
  obtain ⟨U'', hU'', hUd''⟩ := L.exists_dots U' (P := insert (e b) (insert (e a)
    (L.dots W' ∪ e '' P))) ((((L.finite_dots W').union (hf.image e)).insert _).insert _)
    (insert_subset (hU's (mem_image_of_mem e hb.1)) (insert_subset (hU's (mem_image_of_mem e ha.1))
      (union_subset ((L.dots_subset W').trans (inter_subset_inter_left _
        (h'.carrier_eq ▸ subset_union_left))) ((image_mono hP).trans hU's))))
  have h1 : L.AddsSphere W' e (n + 2) U'' := by
    refine ⟨he, h'.disjoint, hU''.trans h'.carrier_eq, insert b (insert a P),
      insert_subset hb.1 (insert_subset ha.1 hP), ?_, ?_⟩
    · rw [ncard_insert_of_notMem (fun h2 => h2.elim (fun h3 => hab h3.symm) hb.2) (hf.insert a),
        ncard_insert_of_notMem ha.2 hf, hn]
    · rw [hUd'', image_insert_eq, image_insert_eq, union_insert, union_insert]
  have hd : ∀ q, e q ∉ L.dots W' := fun q hq =>
    disjoint_left.1 (disjoint_dots h'.disjoint) hq (mem_range_self q)
  have hTe : ∀ z ∈ T, z ∉ e '' P := fun z hz hze =>
    disjoint_left.1 h.disjoint (hTW hz).1 (image_subset_range _ _ hze)
  have hP' : ∀ q ∉ P, e q ∉ L.dots W' ∪ e '' P := fun q hq h2 =>
    h2.elim (hd q) fun h3 => hq ((he.injective.mem_set_image).1 h3)
  rw [h'.cls_eq_cls h1]
  refine cls_eq_of_pairs hΩ (hUU'.trans hU''.symm) (D := L.dots W' ∪ e '' P) hT
    (hTW.trans (inter_subset_inter_left _ (h.carrier_eq ▸ subset_union_left)))
    (isConnected_sphere.isPreconnected.image e he.contDiff.continuous.continuousOn)
    (hUU' ▸ hU's) hx hy hxy (mem_image_of_mem e ha.1) (mem_image_of_mem e hb.1)
    (he.injective.ne hab) (fun h2 => h2.elim hxW (hTe x hx)) (fun h2 => h2.elim hyW (hTe y hy))
    (hP' a ha.2) (hP' b hb.2) ?_ hUd''
  rw [hU, hW, insert_union, insert_union]

/-- Spheres in disjoint windows may be added in either order. -/
theorem AddsSphere.exists_comm (h : L.AddsSphere W e n X) (h' : L.AddsSphere X f m Y)
    (hef : Disjoint (range e) (range f)) : ∃ Z, L.AddsSphere W f m Z ∧ L.AddsSphere Z e n Y := by
  obtain ⟨P, hP, hn, hX⟩ := h.exists_dots
  obtain ⟨Q, hQ, hm, hY⟩ := h'.exists_dots
  have hWf : Disjoint (L.carrier W) (range f) :=
    h'.disjoint.mono_left (h.carrier_eq ▸ subset_union_left)
  obtain ⟨Z, hZ, hZd⟩ := exists_addSphere h'.isWindow hWf hQ (Finite.of_finite_image
    ((L.finite_dots Y).subset (hY ▸ subset_union_right)) h'.isWindow.injective.injOn)
  refine ⟨Z, ⟨h'.isWindow, hWf, hZ, Q, hQ, hm, hZd⟩, h.isWindow, ?_, ?_, P, hP, hn, ?_⟩
  · rw [hZ]
    exact h.disjoint.union_left (hef.symm.mono_left (image_subset_range _ _))
  · rw [h'.carrier_eq, h.carrier_eq, hZ, union_right_comm]
  · rw [hY, hX, hZd, union_right_comm]

/-- Pairs of dots may be moved from one sphere to another. -/
theorem AddsSphere.exists_cls_eq (hΩ : IsPreconnected Ω) (k : ℕ)
    (h : L.AddsSphere W e (n + 2 * k) X) (h' : L.AddsSphere X f m Y) :
    ∃ X' Y', L.AddsSphere W e n X' ∧ L.AddsSphere X' f (m + 2 * k) Y' ∧ L.cls Y = L.cls Y' := by
  induction k generalizing m X Y with
  | zero => exact ⟨X, Y, h, h', rfl⟩
  | succ k ih =>
    obtain ⟨P, hP, hn, hX⟩ := h.exists_dots
    obtain ⟨b, P₁, hb, rfl, hn₁⟩ := eq_insert_of_ncard_eq_succ (n := n + 2 * k + 1) (hn.trans rfl)
    obtain ⟨a, P₂, ha, rfl, hn₂⟩ := eq_insert_of_ncard_eq_succ (n := n + 2 * k) (hn₁.trans rfl)
    rw [image_insert_eq, image_insert_eq, union_insert, union_insert] at hX
    have he := h.isWindow
    obtain ⟨hbs, has, hPs⟩ : b ∈ sphere ∧ a ∈ sphere ∧ P₂ ⊆ sphere := by
      simpa [insert_subset_iff] using hP
    have hsub : L.dots W ∪ e '' P₂ ⊆ L.dots X :=
      hX ▸ (subset_insert _ _).trans (subset_insert _ _)
    obtain ⟨X₁, hX₁, hX₁d⟩ := L.exists_dots X ((L.finite_dots X).subset hsub)
      (hsub.trans (L.dots_subset X))
    have h₁ : L.AddsSphere W e (n + 2 * k) X₁ :=
      ⟨he, h.disjoint, hX₁.trans h.carrier_eq, P₂, hPs, hn₂, hX₁d⟩
    obtain ⟨Y₁, hY₁⟩ := exists_addsSphere (L := L) (W := X₁) h'.isWindow (hX₁ ▸ h'.disjoint) (m + 2)
    have hnot : ∀ q ∉ P₂, e q ∉ L.dots X₁ := fun q hq h2 => by
      rw [hX₁d] at h2
      exact h2.elim (fun h3 => disjoint_left.1 (disjoint_dots h.disjoint) h3 (mem_range_self q))
        fun h3 => hq (he.injective.mem_set_image.1 h3)
    rw [h'.cls_eq_of_pair hΩ hY₁ hX₁.symm (T := e '' sphere)
      (isConnected_sphere.isPreconnected.image e he.contDiff.continuous.continuousOn)
      (subset_inter (h.carrier_eq ▸ subset_union_right)
        ((image_subset_range _ _).trans he.range_subset)) (mem_image_of_mem e has)
      (mem_image_of_mem e hbs) (he.injective.ne fun h2 => hb (h2 ▸ mem_insert a P₂)) (hnot a ha)
      (hnot b fun h2 => hb (mem_insert_of_mem a h2)) (hX₁d ▸ hX)]
    obtain ⟨X', Y', h₂, h₃, h₄⟩ := ih h₁ hY₁
    exact ⟨X', Y', h₂, by rwa [show m + 2 * (k + 1) = m + 2 + 2 * k by ring], h₄⟩

/-- **The place of a sphere with an odd number of dots does not matter.** -/
theorem AddsSphere.cls_eq_of_odd (hΩ : IsPreconnected Ω) {k : ℕ}
    (h : L.AddsSphere W e (1 + 2 * k) U) (h' : L.AddsSphere W f (1 + 2 * k) U') :
    L.cls U = L.cls U' := by
  by_cases hef : (range e ∩ range f).Nonempty
  · exact h.cls_eq_of_inter h' hef
  have hef : Disjoint (range e) (range f) := disjoint_iff_inter_eq_empty.2
    (not_nonempty_iff_eq_empty.1 hef)
  obtain ⟨Y, hY⟩ := exists_addsSphere (L := L) (W := U) h'.isWindow (by
    rw [h.carrier_eq]
    exact h'.disjoint.union_left (hef.mono_left (image_subset_range _ _))) 1
  obtain ⟨X', Y', h₁, h₂, h₃⟩ := h.exists_cls_eq hΩ k hY
  obtain ⟨Z, hZ, hZY⟩ := h₁.exists_comm h₂ hef
  rw [← hY.cls_eq, h₃, hZY.cls_eq, hZ.cls_eq_cls h']

end ComparisonTheorems.WehrliEmbedded.LocalTheory
