/-
The moving polygons in the gap of a box.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.MovingPolygons
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Sections.Box
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Sections.LevelRim
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Sections.Parity
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Sections.PlainGap
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Sections.RimGraph

/-!
# The gap of a box

Round a box the slices outside the window and the rim intervals that the polygons above enclose
oddly make moving polygons.  They enclose the middle of the window evenly at every height.

## Main results

* `LowDimensionalTopology.Tower.exists_boxGap`: the moving polygons with their properties.

This file contains auxiliary lemmas only.
-/

open Set Jordan Filter Topology Canon.TriangleSurface

namespace LowDimensionalTopology.Tower

/-- Parity is kept by a renumbering of the curves. -/
theorem oddInside_map {ι κ : Type*} (s : Finset ι) (f : ι ↪ κ) (J : κ → Set ℂ) :
    oddInside (s.map f) J = oddInside s (J ∘ f) := by
  classical
  ext z
  rw [mem_oddInside, mem_oddInside, Finset.filter_map, Finset.card_map]
  simp only [Function.comp_def]

/-- The union of renumbered curves. -/
theorem biUnion_map {ι κ : Type*} (s : Finset ι) (f : ι ↪ κ) (J : κ → Set ℂ) :
    ⋃ i ∈ s.map f, J i = ⋃ i ∈ s, J (f i) := by
  ext z
  simp

/-- A slice of a compact set is closed. -/
theorem isClosed_sliceSet {S : Set Space3} (hS : IsCompact S) (s : ℝ) : IsClosed (sliceSet S s) :=
  hS.isClosed.preimage (continuous_atLevel.comp (continuous_const.prodMk continuous_id))

variable {T : Finset (Finset Space3)} {c : ℂ} {ρ η : ℝ} {S : Set Space3}

/-- **The gap of a box.** -/
theorem exists_boxGap (hind : ∀ t ∈ T, AffineIndependent ℝ ((↑) : t → Space3))
    (hint : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (s : Set Space3) ∩ convexHull ℝ (t : Set Space3) ⊆
      convexHull ℝ ((s : Set Space3) ∩ t))
    (hS : IsSurface T) (hb : boundary T = ∅)
    (hheight : InjOn (fun x : Space3 => x 2) (vertices T : Set Space3))
    (hR : IsRounding T c ρ η) (hU : S = ⋃ t ∈ T, convexHull ℝ (t : Set Space3))
    {v : Space3} (hv : v ∈ vertices T) {n : ℕ} {m : Fin n → ℕ} {p : Fin n → ℕ → ℝ →ᵃ[ℝ] ℂ}
    (hp : ∀ i, Plane.IsSimple (m i) fun j => p i j (v 2 + η))
    (hdis : ∀ i j, i ≠ j → Disjoint (Plane.chain (fun l => p i l (v 2 + η)) 0 (m i))
      (Plane.chain (fun l => p j l (v 2 + η)) 0 (m j)))
    (hup : ⋃ i, Plane.chain (fun l => p i l (v 2 + η)) 0 (m i) = sliceSet S (v 2 + η)) :
    ∃ (n' : ℕ) (m' : Fin n' → ℕ) (q : Fin n' → ℕ → ℝ →ᵃ[ℝ] ℂ),
      n' ≤ 2 * T.card + 9 ∧ ∑ i, m' i ≤ 2 * T.card + 9 ∧
      (∀ i, ∀ t ∈ Icc (v 2 - η) (v 2 + η), Plane.IsSimple (m' i) fun j => q i j t) ∧
      (∀ i j, ∃ d : ℂ, ∀ t, ∃ r : ℝ, q i (j + 1) t - q i j t = r • d) ∧
      (∀ i j, i ≠ j → ∀ t ∈ Icc (v 2 - η) (v 2 + η),
        Disjoint (Plane.chain (fun l => q i l t) 0 (m' i))
          (Plane.chain (fun l => q j l t) 0 (m' j))) ∧
      ∀ t ∈ Icc (v 2 - η) (v 2 + η),
        (∀ z ∉ window c ρ v,
          (z ∈ ⋃ i, Plane.chain (fun l => q i l t) 0 (m' i)) ↔ z ∈ sliceSet S t) ∧
        Disjoint (⋃ i, Plane.chain (fun l => q i l t) 0 (m' i)) (interior (window c ρ v)) ∧
        sliceSet S t ∩ frontier (window c ρ v) ⊆
          (⋃ i, Plane.chain (fun l => q i l t) 0 (m' i)) ∩ closure (frontier (window c ρ v) \
            ⋃ i, Plane.chain (fun l => q i l t) 0 (m' i)) ∧
        (∃ F : Set ℂ, F.Finite ∧ ∀ z ∈ ⋃ i, Plane.chain (fun l => q i l t) 0 (m' i), z ∉ F →
          ∃ d : ℂ, d ≠ 0 ∧ ∀ᶠ y in 𝓝 z,
            (y ∈ ⋃ i, Plane.chain (fun l => q i l t) 0 (m' i)) ↔ ∃ r : ℝ, y - z = r • d) ∧
        (planeProj v ∉ oddInside Finset.univ fun i => Plane.chain (fun l => q i l t) 0 (m' i)) ∧
        ∀ z ∈ frontier (window c ρ v), (z ∈ ⋃ i, Plane.chain (fun l => q i l t) 0 (m' i)) →
          z ∉ sliceSet S t → ∀ᶠ a in 𝓝 (t, z), a.1 ∈ Icc (v 2 - η) (v 2 + η) →
            a.2 ∈ frontier (window c ρ v) →
              a.2 ∈ ⋃ i, Plane.chain (fun l => q i l a.1) 0 (m' i) := by
  classical
  set top := v 2 + η
  set I := Icc (v 2 - η) top
  set W := window c ρ v
  set Jp : Fin n → Set ℂ := fun i => Plane.chain (fun l => p i l top) 0 (m i) with hJp
  set C := oddInside Finset.univ Jp with hCdef
  have hJpJ : ∀ i, IsJordanCurve (Jp i) := fun i => (hp i).isJordanCurve
  have hupu : (⋃ i ∈ (Finset.univ : Finset (Fin n)), Jp i) = sliceSet S top := by
    rw [← hup]; simp [hJp]
  have hSc : IsCompact S := hU ▸ T.isCompact_biUnion fun t _ =>
    t.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨Z, U, hUdef, hZcard, h2, hdeg, hpar, hinj, hmeet, hoff, hint', hrim, hcons, hopen⟩ :=
    exists_rimGraph hind hint hS hb hheight hR hU hv (C := C)
      (fun z hz => eventually_mem_oddInside_iff (fun i _ => (hJpJ i).isCompact.isClosed)
        fun i _ h => hz (hupu ▸ mem_iUnion₂.2 ⟨i, Finset.mem_univ i, h⟩))
      fun z d hd hline => eventually_oddInside_flips (fun i _ => hJpJ i)
        (fun i _ j _ h => hdis i j h) hd (by rwa [hupu])
  obtain ⟨n', m', q, hn, hm, hsimple, hparq, hdq, huq⟩ :=
    exists_movingPolygons (pos := gapPos c ρ v) (a := v 2 - η) (c := top) h2 hdeg hpar hinj hmeet
  have hUq : ∀ t ∈ I, (⋃ i, Plane.chain (fun l => q i l t) 0 (m' i)) = U t := fun t ht => by
    rw [huq t ht, hUdef t]
  have hflat : ∀ t ∈ I, ∃ F : Set ℂ, F.Finite ∧ ∀ z ∈ U t, z ∉ F → ∃ d : ℂ, d ≠ 0 ∧
      ∀ᶠ y in 𝓝 z, (y ∈ U t) ↔ ∃ r : ℝ, y - z = r • d := fun t ht =>
    ⟨_, (vertices Z).finite_toSet.image (fun a => gapPos c ρ v a t), fun z hz hzF => by
      rw [hUdef t] at hz ⊢
      exact exists_flat_of_graph h2 (hinj t ht) (hmeet t ht) hz hzF⟩
  have htop : top ∈ I := right_mem_Icc.2 (by linarith [hR.height_pos])
  have hW := isCompact_window (ρ := ρ) (v := v) hR.ne_zero
  have hvW : planeProj v ∈ interior W := planeProj_mem_interior_window hR.ne_zero hR.width_pos
  -- the middle is enclosed evenly at the top
  have hevenTop : planeProj v ∉ oddInside Finset.univ
      fun i => Plane.chain (fun l => q i l top) 0 (m' i) := by
    obtain ⟨F, hF, hFflat⟩ := hflat top htop
    obtain ⟨z₀, hz₀, hz₀S⟩ : (frontier W \ sliceSet S top).Nonempty := by
      obtain ⟨x, hx⟩ : (frontier W).Nonempty := nonempty_frontier_iff.2
        ⟨⟨_, interior_subset hvW⟩, fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ hW.isBounded)⟩
      by_contra hne
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hne
      have hsub : frontier W ⊆ U top := fun y hy => (hrim top htop ⟨hne hy, hy⟩).1
      have := (hrim top htop ⟨hne hx, hx⟩).2
      rw [sdiff_eq_empty.2 hsub, closure_empty] at this
      exact this
    obtain ⟨z, hzS, hz, hzF⟩ := mem_closure_iff_nhds.1
      (mem_closure_frontier_window_diff hR.ne_zero hR.width_pos hz₀ hF) _
      ((isClosed_sliceSet hSc top).isOpen_compl.mem_nhds hz₀S)
    let J : Fin n' ⊕ Fin n → Set ℂ :=
      Sum.elim (fun i => Plane.chain (fun l => q i l top) 0 (m' i)) Jp
    have hmidU : (⋃ i ∈ (Finset.univ : Finset (Fin n')).map .inl, J i) = U top := by
      rw [biUnion_map, ← hUq top htop]
      simp [J]
    have houtU : (⋃ i ∈ (Finset.univ : Finset (Fin n)).map .inr, J i) = sliceSet S top := by
      rw [biUnion_map, ← hupu]
      rfl
    have h := mem_oddInside_iff_rim (mid := (Finset.univ : Finset (Fin n')).map .inl)
      (out := (Finset.univ : Finset (Fin n)).map .inr) (J := J) (K := W) (w := planeProj v) (z := z)
      (F := F)
      (fun i _ => i.rec (fun i => (hsimple i top htop).isJordanCurve) hJpJ)
      (fun i hi j hj hne => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hi
        obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hj
        exact hdq i j (fun h => hne (h ▸ rfl)) top htop)
      (fun i hi j hj hne => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hi
        obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hj
        exact hdis i j fun h => hne (h ▸ rfl))
      hW convex_window hvW (by rw [hmidU, houtU]; exact hoff top htop)
      (by rw [hmidU]; exact hint' top htop) hF (by rw [hmidU]; exact hFflat)
      hz (by rw [houtU]; exact hzS) hzF
    rw [hmidU, oddInside_map, oddInside_map, hcons z hz hzS] at h
    simp only [J, Function.Embedding.inl_apply,
      Function.Embedding.inr_apply, Function.comp_def, Sum.elim_inl, Sum.elim_inr, ← hCdef] at h
    tauto
  refine ⟨n', m', q, hn.trans hZcard, hm.le.trans hZcard, hsimple, hparq, hdq, fun t ht => ?_⟩
  refine ⟨by rw [hUq t ht]; exact hoff t ht, by rw [hUq t ht]; exact hint' t ht,
    by rw [hUq t ht]; exact hrim t ht, by rw [hUq t ht]; exact hflat t ht, ?_,
    fun z hz hzU hzS => ?_⟩
  · rw [mem_oddInside_iff_of_moving (a := t) (c := top) ht.2
      (fun i _ s hs => hsimple i s ⟨ht.1.trans hs.1, hs.2⟩) fun i _ s hs h => ?_]
    · exact hevenTop
    · have hsI : s ∈ I := ⟨ht.1.trans hs.1, hs.2⟩
      exact (hint' s hsI).le_bot ⟨hUq s hsI ▸ mem_iUnion.2 ⟨i, h⟩, hvW⟩
  · rw [hUq t ht] at hzU
    filter_upwards [hopen t ht z hz hzU hzS] with a ha h1 h2
    rw [hUq a.1 h1]
    exact ha h1 h2

end LowDimensionalTopology.Tower
