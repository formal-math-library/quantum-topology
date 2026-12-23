import Canon.Lemmas.Disproofs.FactorizationHomology.Telescope
import Canon.Lemmas.Disproofs.FactorizationHomology.TrochoidTube

/-!
# The sectors of the solid torus

The solid torus is covered by three sectors.  All non-empty intersections of sectors are open cells.
Hence the telescope of an open embedding of the solid torus that maps each sector into itself is a
finitary manifold.

## Main results

* `Disproofs.Trochoid.isFinitaryManifold_telescope`
-/

open Set Topology

namespace Disproofs.Trochoid

theorem iUnion_arc : ⋃ i, arc i = univ := eq_univ_of_forall fun θ => by
  obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico θ
  rcases lt_or_ge t 10 with h | h
  · exact mem_iUnion.2 ⟨0, t, ⟨by norm_num; linarith [ht.1], by norm_num; linarith⟩, rfl⟩
  rcases lt_or_ge t 20 with h' | h'
  · exact mem_iUnion.2 ⟨1, t, ⟨by norm_num; linarith, by norm_num; linarith⟩, rfl⟩
  · exact mem_iUnion.2 ⟨2, t, ⟨by norm_num; linarith, by norm_num; linarith [ht.2]⟩, rfl⟩

/-- Numbers at distance less than `30` with the same image in the circle are equal. -/
theorem eq_of_coe_eq {x y : ℝ} (h : (x : AddCircle (30 : ℝ)) = y) (h₁ : x < y + 30)
    (h₂ : y < x + 30) : x = y := by
  obtain ⟨n, rfl⟩ := coe_addCircle_eq_iff.1 h
  have h₃ : (n : ℝ) < 1 := by linarith
  have h₄ : (-1 : ℝ) < n := by linarith
  obtain rfl : n = 0 := by
    have h₅ : n < 1 := by exact_mod_cast h₃
    have h₆ : -1 < n := by exact_mod_cast h₄
    omega
  simp

/-- The part of the solid torus over a short open arc is an open cell. -/
theorem nonempty_homeomorph_sector {a b : ℝ} (hab : a < b) (hb : b ≤ a + 30) :
    Nonempty ((univ ×ˢ ((fun t : ℝ => (t : AddCircle (30 : ℝ))) '' Ioo a b) : Set SolidTorus) ≃ₜ
      EuclideanSpace ℝ (Fin 3)) := by
  let φ := OpenPartialHomeomorph.univBall ((a + b) / 2) ((b - a) / 2)
  have hφ : IsOpenEmbedding φ := φ.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have hr : range φ = Ioo a b := by
    rw [← image_univ, ← OpenPartialHomeomorph.univBall_source ((a + b) / 2) ((b - a) / 2),
      φ.image_source_eq_target, OpenPartialHomeomorph.univBall_target _ (by linarith),
      Real.ball_eq_Ioo]
    congr 1 <;> ring
  have hj : IsOpenEmbedding (cover ∘ Prod.map id φ) :=
    (isLocalHomeomorph_cover.comp (IsOpenEmbedding.id.prodMap hφ).isLocalHomeomorph)
      |>.isOpenEmbedding_of_injective fun x y h => by
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
        have hx : φ x.2 ∈ Ioo a b := hr ▸ mem_range_self _
        have hy : φ y.2 ∈ Ioo a b := hr ▸ mem_range_self _
        exact Prod.ext h₁ (hφ.injective
          (eq_of_coe_eq h₂ (by linarith [hx.2, hy.1]) (by linarith [hx.1, hy.2])))
  have hrj : range (cover ∘ Prod.map id φ) =
      univ ×ˢ ((fun t : ℝ => (t : AddCircle (30 : ℝ))) '' Ioo a b) := by
    rw [cover, Prod.map_comp_map, range_prodMap, Function.comp_id, range_id, range_comp, hr]
  rw [← hrj]
  exact ⟨hj.isEmbedding.toHomeomorph.symm.trans
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (by simp)).toHomeomorph⟩

/-- Each arc through a point is the image of an interval around any given preimage. -/
theorem exists_arc_eq {i : Fin 3} {t : ℝ} (ht : (t : AddCircle (30 : ℝ)) ∈ arc i) :
    ∃ a : ℝ, t ∈ Ioo a (a + 15) ∧
      arc i = (fun t : ℝ => (t : AddCircle (30 : ℝ))) '' Ioo a (a + 15) := by
  obtain ⟨u, hu, hut⟩ := ht
  obtain ⟨n, hn⟩ := coe_addCircle_eq_iff.1 hut
  refine ⟨10 * i - 5 / 2 - n * 30, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
  ext θ
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v - n * 30, ⟨by linarith [hv.1], by linarith [hv.2]⟩,
      coe_addCircle_eq_iff.2 ⟨-n, by push_cast; ring⟩⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v + n * 30, ⟨by linarith [hv.1], by linarith [hv.2]⟩, coe_addCircle_eq_iff.2 ⟨n, rfl⟩⟩

/-- A non-empty intersection of arcs is a short open arc. -/
theorem exists_iInter_arc_eq {s : Finset (Fin 3)} (hs : s.Nonempty)
    (h : (⋂ i ∈ s, arc i).Nonempty) : ∃ a b : ℝ, a < b ∧ b ≤ a + 30 ∧
      ⋂ i ∈ s, arc i = (fun t : ℝ => (t : AddCircle (30 : ℝ))) '' Ioo a b := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  choose! a ha ha' using fun (i : Fin 3) (hi : i ∈ s) => exists_arc_eq (mem_iInter₂.1 hθ i hi)
  obtain ⟨j, hj⟩ := hs
  have hs : s.Nonempty := ⟨j, hj⟩
  have hm {u : ℝ} : u ∈ Ioo (s.sup' hs a) (s.inf' hs fun i => a i + 15) ↔
      ∀ i ∈ s, u ∈ Ioo (a i) (a i + 15) := by
    simp only [mem_Ioo, Finset.sup'_lt_iff, Finset.lt_inf'_iff]
    exact ⟨fun h i hi => ⟨h.1 i hi, h.2 i hi⟩,
      fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩⟩
  have ht := hm.2 ha
  refine ⟨_, _, ht.1.trans ht.2, ?_, ?_⟩
  · linarith [Finset.le_sup' a hj, Finset.inf'_le (fun i => a i + 15) hj]
  · refine Subset.antisymm (fun θ hθ => ?_) ?_
    · have h (i : Fin 3) (hi : i ∈ s) := (ha' i hi).subset (mem_iInter₂.1 hθ i hi)
      obtain ⟨u, hu, rfl⟩ := h j hj
      refine ⟨u, hm.2 fun i hi => ?_, rfl⟩
      obtain ⟨v, hv, hvu⟩ := h i hi
      rwa [← eq_of_coe_eq hvu (by linarith [hv.2, hu.1, (ha i hi).1, (ha j hj).2])
        (by linarith [hv.1, hu.2, (ha i hi).2, (ha j hj).1])]
    · rintro _ ⟨u, hu, rfl⟩
      exact mem_iInter₂.2 fun i hi => ha' i hi ▸ mem_image_of_mem _ (hm.1 hu i hi)

/-- **The telescope of an open embedding that preserves the sectors is a finitary manifold.** -/
theorem isFinitaryManifold_telescope {g : SolidTorus → SolidTorus}
    (hg : ∀ i, MapsTo g (univ ×ˢ arc i) (univ ×ˢ arc i)) {M : Type*} [TopologicalSpace M]
    [T2Space M] {ι : ℕ → SolidTorus → M} (hι : ∀ i, IsOpenEmbedding (ι i))
    (hs : ∀ i x, ι (i + 1) (g x) = ι i x) (hu : ⋃ i, range (ι i) = univ) :
    FactorizationHomology.IsFinitaryManifold 3 M := by
  refine isFinitaryManifold_of_telescope hι hs hu (A := fun i => univ ×ˢ arc i)
    (fun i => isOpen_univ.prod (isOpen_arc i)) ?_ hg fun s hs' hne => ?_
  · rw [← prod_iUnion, iUnion_arc, univ_prod_univ]
  · have hA : ⋂ i ∈ s, (univ ×ˢ arc i : Set SolidTorus) = univ ×ˢ ⋂ i ∈ s, arc i := by
      ext x
      simp
    rw [hA] at hne ⊢
    obtain ⟨a, b, hab, hb, h⟩ := exists_iInter_arc_eq hs' hne.snd
    refine ⟨_, subset_rfl, isOpen_univ.prod (isOpen_biInter_finset fun i _ => isOpen_arc i), ?_,
      fun x hx => ⟨trivial, mem_iInter₂.2 fun i hi => (hg i ⟨trivial, mem_iInter₂.1 hx.2 i hi⟩).2⟩⟩
    rw [h]
    exact nonempty_homeomorph_sector hab hb

end Disproofs.Trochoid

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
