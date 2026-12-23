/-
The surface of a cut of a target collapses.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetComplex
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetStars
import Canon.Lemmas.LowDimensionalTopology.Tower.CollapseFilling
import Canon.Lemmas.LowDimensionalTopology.Tower.SurfaceCollapse

/-!
# Collapsing the surface of a cut

The tetrahedra around an edge are joined through faces, so where the surface of two chains of
tetrahedra joined through crossed faces meets, the chains are one.  As every component of the
surface meets the boundary, every chain has a crossed face of one tetrahedron, so every component
of the flat triangles has a free edge, and the triangles of the members collapse.

## Main definitions

* `LowDimensionalTopology.Tower.surfaceTriangles`: the triangles of all the members.

## Main results

* `LowDimensionalTopology.Tower.IsTargetCut.exists_free_side`: every chain reaches the boundary.
* `LowDimensionalTopology.Tower.IsTargetCut.exists_surfaceCollapse`: the collapse.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3

noncomputable section

namespace LowDimensionalTopology.Tower

variable {d : ℕ × List (List ℕ)}
  (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1))
  (y : Fin (tetraList d).length × Fin 10 → ℕ) (pos : Fin (d.1 + 1) → Fin (d.1 + 1) → Prop)

/-- The triangles of the members. -/
def surfaceTriangles : Finset (Finset (Fin ((d.1 + 1) * (d.1 + 1) + 1))) :=
  Finset.univ.biUnion (coneTriangles V y pos)

/-- Two tetrahedra hold the two vertices of the surface at one face. -/
def SideNeighbour (t u : Fin (tetraList d).length) : Prop :=
  ∃ x z, x ≠ z ∧ SharesEnd x z ∧ (x ∈ tetraPairs V y pos t ∧ z ∈ tetraPairs V y pos t) ∧
    x ∈ tetraPairs V y pos u ∧ z ∈ tetraPairs V y pos u

variable {V y pos}

namespace IsTargetCut

variable {s j : ℕ} (hy : IsTargetCut s j d V y) (hd : IsTetrahedronList d)
  (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
  (hanti : ∀ a b, IsCrossed V y a b → (pos b a ↔ ¬ pos a b))
  (hslide : ∀ p q, IsSlide (listFace d) (IsCrossed V y) p q → (pos p.1 p.2 ↔ pos q.1 q.2))
include hy hd hman hanti hslide

/-- The tetrahedra at a crossed edge are in one chain. -/
theorem reflTransGen_sideNeighbour {a b : Fin (d.1 + 1)} (hX : IsCrossed V y a b)
    {t u : Fin (tetraList d).length} (hat : a ∈ range (V t)) (hbt : b ∈ range (V t))
    (hau : a ∈ range (V u)) (hbu : b ∈ range (V u)) :
    Relation.ReflTransGen (SideNeighbour V y pos) t u := by
  classical
  have hab : a ≠ b := fun e => (hy.isMarking hd).irrefl b (e ▸ hX)
  refine Relation.ReflTransGen.mono ?_ _ _ (reflTransGen_around_edge hd hy.label
    hy.numbers.label_injective hy.numbers.eq_of_range_eq hman hab hat hbt hau hbu)
  rintro v v' ⟨w, h3, haw, hbw, hwv, hwv'⟩
  obtain ⟨c, hc⟩ := Finset.card_pos.1 (show 0 < ((w.erase a).erase b).card by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, hbw⟩),
      Finset.card_erase_of_mem haw, h3]
    norm_num)
  simp only [Finset.mem_erase] at hc
  have hmem : ∀ {v}, w ⊆ Finset.univ.image (V v) →
      a ∈ range (V v) ∧ b ∈ range (V v) ∧ c ∈ range (V v) := fun {v} h => by
    have := h haw
    have := h hbw
    have := h hc.2.2
    simp_all
  obtain ⟨x, z, hne, hshare, hiff⟩ := hy.exists_pairs_at_face hd hanti hslide
    ((listFace_iff_exists hd hy.label).2 ⟨v, hmem hwv⟩) hc.2.1.symm hc.1.symm hX
  exact ⟨x, z, hne, hshare, (hiff v).1 (hmem hwv), (hiff v').1 (hmem hwv')⟩

/-- **Every chain of crossed faces reaches the boundary.** -/
theorem exists_free_side {t : Fin (tetraList d).length}
    (ht : (tetraPairs V y pos t).Nonempty) :
    ∃ t', Relation.ReflTransGen (SideNeighbour V y pos) t t' ∧ ∃ x z, x ≠ z ∧ SharesEnd x z ∧
      x ∈ tetraPairs V y pos t' ∧ z ∈ tetraPairs V y pos t' ∧
      ∀ u, x ∈ tetraPairs V y pos u → z ∈ tetraPairs V y pos u → u = t' := by
  classical
  by_contra hbad
  -- the good tetrahedra
  let good : Fin (tetraList d).length → Prop := fun t => ∃ t',
    Relation.ReflTransGen (SideNeighbour V y pos) t t' ∧ ∃ x z, x ≠ z ∧ SharesEnd x z ∧
      x ∈ tetraPairs V y pos t' ∧ z ∈ tetraPairs V y pos t' ∧
      ∀ u, x ∈ tetraPairs V y pos u → z ∈ tetraPairs V y pos u → u = t'
  let D : Fin (tetraList d).length × Fin 7 → Set (Fin (d.1 + 1) → ℝ) := fun p =>
    placeMap V p.1 '' (stdSimplex ℝ (Fin 4) ∩ {w | ∑ b ∈ separatedCorners p.2, w b = 1 / 2})
  let sheet : ((Fin (tetraList d).length) → Prop) → Set (Fin (d.1 + 1) → ℝ) := fun P =>
    ⋃ p ∈ {p : Fin (tetraList d).length × Fin 7 |
      y (p.1, p.2.castLE (by norm_num)) ≠ 0 ∧ P p.1}, D p
  have hclosed : ∀ P, IsClosed (sheet P) := fun P =>
    (Set.toFinite _).isClosed_biUnion fun p _ => (((isCompact_stdSimplex ℝ (Fin 4)).inter_right
      (isClosed_eq (continuous_finsetSum _ fun b _ => continuous_apply b) continuous_const)).image
      (LinearMap.continuous_of_finiteDimensional _)).isClosed
  -- a crossed edge in the support of a point of the surface
  have hedge : ∀ p, y (Prod.fst p, (Prod.snd p).castLE (by norm_num)) ≠ 0 → ∀ z ∈ D p,
      ∃ a b, IsCrossed V y a b ∧ (z a ≠ 0 ∧ z b ≠ 0) ∧
        a ∈ range (V p.1) ∧ b ∈ range (V p.1) := by
    rintro ⟨u, k⟩ hk _ ⟨w, ⟨hw, hhalf : ∑ b ∈ separatedCorners k, w b = 1 / 2⟩, rfl⟩
    obtain ⟨a, ha, hwa⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := separatedCorners k)
      (f := w) (by rw [hhalf]; norm_num)
    obtain ⟨b, hb, hwb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := (separatedCorners k)ᶜ)
      (f := w) (by
        have := (Finset.sum_add_sum_compl (separatedCorners k) w).trans hw.2
        intro h
        linarith)
    rw [Finset.mem_compl] at hb
    refine ⟨V u a, V u b, (hy.isCrossed_disc_iff hk).2 (by tauto), ⟨?_, ?_⟩, ⟨a, rfl⟩, b, rfl⟩
    · rwa [placeMap_apply_label hy.numbers.label_injective]
    · rwa [placeMap_apply_label hy.numbers.label_injective]
  have hsupp : ∀ p, ∀ z ∈ D p, ∀ v, z v ≠ 0 → v ∈ range (V (Prod.fst p)) := by
    rintro p _ ⟨w, -, rfl⟩ v hv
    by_contra h
    exact hv (placeMap_apply_of_notMem _ _ fun b e => h ⟨b, e⟩)
  -- a point of the disc of the bad tetrahedron
  obtain ⟨x, hx⟩ := ht
  obtain ⟨⟨hX, -⟩, -, ⟨a, ha⟩, b, hb⟩ := mem_tetraPairs.1 hx
  rw [← ha, ← hb] at hX
  obtain ⟨k, hk, hsep⟩ := hy.isCrossed_iff.1 hX
  set z₀ := placeMap V t ((1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1)
  have hw₀ : (1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1 ∈
      stdSimplex ℝ (Fin 4) ∩ {w | ∑ c ∈ separatedCorners k, w c = 1 / 2} := by
    refine ⟨convex_stdSimplex ℝ _ (single_mem_stdSimplex ℝ a) (single_mem_stdSimplex ℝ b)
      (by norm_num) (by norm_num) (by norm_num), ?_⟩
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_pi_single']
    by_cases h : a ∈ separatedCorners k
    · simp [h, hsep.1 h]
    · simp [h, show b ∈ separatedCorners k by tauto]
  have hz₀ : z₀ ∈ placedBand V y {0} :=
    hy.mem_placedBand_zero.2 ⟨t, k, hk, _, hw₀.1, hw₀.2, rfl⟩
  -- its component meets the boundary
  obtain ⟨z', hz', hz'edge⟩ := hy.meets_boundary z₀ hz₀
  obtain ⟨w, h3, hone, hzw⟩ := exists_boundary_face hd hy.label hy.numbers.label_injective
    hy.numbers.eq_of_range_eq hman hz'edge
  obtain ⟨t₁, ht₁⟩ := Finset.card_eq_one.1 hone
  have hgood : z' ∈ sheet good := by
    obtain ⟨u, k', hk', w', hw', hhalf, rfl⟩ :=
      hy.mem_placedBand_zero.1 (connectedComponentIn_subset _ _ hz')
    have hD : placeMap V u w' ∈ D (u, k') := ⟨w', ⟨hw', hhalf⟩, rfl⟩
    obtain ⟨p, q, hpq, ⟨hp0, hq0⟩, hpu, hqu⟩ := hedge (u, k') hk' _ hD
    have hne : p ≠ q := fun e => (hy.isMarking hd).irrefl q (e ▸ hpq)
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (show 0 < ((w.erase p).erase q).card by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, hzw q hq0⟩),
        Finset.card_erase_of_mem (hzw p hp0), h3]
      norm_num)
    simp only [Finset.mem_erase] at hc
    have hmem₁ := Finset.mem_singleton_self t₁
    rw [← ht₁, Finset.mem_filter] at hmem₁
    have h₁ : ∀ {v}, v ∈ w → v ∈ range (V t₁) := fun {v} hv => by simpa using hmem₁.2 hv
    obtain ⟨x, z, hxz, hshare, hiff⟩ := hy.exists_pairs_at_face hd hanti hslide
      ((listFace_iff_exists hd hy.label).2
        ⟨t₁, h₁ (hzw p hp0), h₁ (hzw q hq0), h₁ hc.2.2⟩) hc.2.1.symm hc.1.symm hpq
    have hxz₁ := (hiff t₁).1 ⟨h₁ (hzw p hp0), h₁ (hzw q hq0), h₁ hc.2.2⟩
    have huniq : ∀ v, x ∈ tetraPairs V y pos v → z ∈ tetraPairs V y pos v → v = t₁ := by
      intro v hxv hzv
      have hw3 : ({p, q, c} : Finset _) = w := Finset.eq_of_subset_of_card_le
        (by simp [Finset.insert_subset_iff, hzw p hp0, hzw q hq0, hc.2.2])
        (by rw [h3, Finset.card_eq_three.2 ⟨p, q, c, hne, hc.2.1.symm, hc.1.symm, rfl⟩])
      refine Finset.mem_singleton.1 (ht₁ ▸ Finset.mem_filter.2 ⟨Finset.mem_univ v, ?_⟩)
      rw [← hw3]
      simpa [Finset.insert_subset_iff] using (hiff v).2 ⟨hxv, hzv⟩
    refine mem_iUnion₂.2 ⟨(u, k'), ⟨hk', t₁, hy.reflTransGen_sideNeighbour hd hman hanti hslide
      hpq hpu hqu (h₁ (hzw p hp0)) (h₁ (hzw q hq0)), x, z, hxz, hshare, hxz₁.1, hxz₁.2, huniq⟩,
      hD⟩
  have hcover : connectedComponentIn (placedBand V y {0}) z₀ ⊆
      sheet good ∪ sheet fun u => ¬ good u := fun z hz => by
    obtain ⟨u, k', hk', w', hw', hhalf, rfl⟩ :=
      hy.mem_placedBand_zero.1 (connectedComponentIn_subset _ _ hz)
    have hD : placeMap V u w' ∈ D (u, k') := ⟨w', ⟨hw', hhalf⟩, rfl⟩
    by_cases hg : good u
    exacts [.inl (mem_iUnion₂.2 ⟨(u, k'), ⟨hk', hg⟩, hD⟩),
      .inr (mem_iUnion₂.2 ⟨(u, k'), ⟨hk', hg⟩, hD⟩)]
  obtain ⟨z, -, hzU, hzW⟩ := isPreconnected_closed_iff.1
    (isPreconnected_connectedComponentIn (F := placedBand V y {0}) (x := z₀)) _ _
    (hclosed good) (hclosed fun u => ¬ good u) hcover ⟨z', hz', hgood⟩
    ⟨z₀, mem_connectedComponentIn hz₀, mem_iUnion₂.2 ⟨(t, k), ⟨hk, hbad⟩, _, hw₀, rfl⟩⟩
  obtain ⟨p, ⟨hp, t', hchain, hfree⟩, hzp⟩ := mem_iUnion₂.1 hzU
  obtain ⟨q, ⟨-, hq⟩, hzq⟩ := mem_iUnion₂.1 hzW
  obtain ⟨a, b, hX, ⟨ha0, hb0⟩, hap, hbp⟩ := hedge p hp z hzp
  exact hq ⟨t', (hy.reflTransGen_sideNeighbour hd hman hanti hslide hX
    (hsupp q z hzq a ha0) (hsupp q z hzq b hb0) hap hbp).trans hchain, hfree⟩

open Classical in
/-- **The triangles of the members collapse.** -/
theorem exists_surfaceCollapse : ∃ rank free, IsCollapse (surfaceTriangles V y pos) rank free := by
  set flatK := Finset.univ.biUnion fun t =>
    (coneTriangles V y pos t).filter (IsFlatTriangle V y pos t) with hflatK
  have hmemF : ∀ {τ}, τ ∈ flatK ↔
      ∃ t, τ ∈ coneTriangles V y pos t ∧ IsFlatTriangle V y pos t τ := fun {τ} => by
    simp [hflatK]
  have hmem3 : ∀ {τ}, τ ∈ surfaceTriangles V y pos ↔ ∃ t, τ ∈ coneTriangles V y pos t :=
    fun {τ} => by simp [surfaceTriangles]
  have hsub : flatK ⊆ surfaceTriangles V y pos := fun τ h =>
    hmem3.2 ((hmemF.1 h).imp fun t => And.left)
  have hin : ∀ {τ t} {x}, τ ∈ coneTriangles V y pos t → x ∈ τ → x ∈ tetraPairs V y pos t :=
    fun h hx => (mem_coneTriangles.1 h).1 hx
  -- an edge lies in two flat triangles at most
  have htwo : ∀ e : Finset (Fin ((d.1 + 1) * (d.1 + 1) + 1)), e.card = 2 →
      ({σ ∈ flatK | e ⊆ σ} : Finset _).card ≤ 2 := by
    intro e he
    obtain ⟨x, z, hxz, rfl⟩ := Finset.card_eq_two.1 he
    set T := Finset.univ.filter fun t => x ∈ tetraPairs V y pos t ∧ z ∈ tetraPairs V y pos t
    let here : Fin (tetraList d).length →
        Finset (Finset (Fin ((d.1 + 1) * (d.1 + 1) + 1))) := fun t =>
      (coneTriangles V y pos t).filter fun τ => IsFlatTriangle V y pos t τ ∧ x ∈ τ ∧ z ∈ τ
    have hsubT : {σ ∈ flatK | {x, z} ⊆ σ} ⊆ T.biUnion here := by
      intro σ hσ
      obtain ⟨hσ, hxzσ⟩ := Finset.mem_filter.1 hσ
      obtain ⟨t, ht, hflat⟩ := hmemF.1 hσ
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hxzσ
      exact Finset.mem_biUnion.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ t,
        hin ht hxzσ.1, hin ht hxzσ.2⟩, Finset.mem_filter.2 ⟨ht, hflat, hxzσ⟩⟩
    refine (Finset.card_le_card hsubT).trans ?_
    by_cases hshare : SharesEnd x z
    · refine (Finset.card_biUnion_le_card_mul _ _ 1 fun t ht => ?_).trans ?_
      · obtain ⟨-, hxt, hzt⟩ := Finset.mem_filter.1 ht
        exact (hy.card_flat_at_edge hd hanti hslide hxt hzt hxz hshare).le
      · rcases T.eq_empty_or_nonempty with hT | ⟨t, ht⟩
        · simp [hT]
        obtain ⟨-, hxt, hzt⟩ := Finset.mem_filter.1 ht
        obtain ⟨⟨hX, -⟩, hx', -, -⟩ := mem_tetraPairs.1 hxt
        obtain ⟨⟨hZ, -⟩, hz', -, -⟩ := mem_tetraPairs.1 hzt
        set p := crossingPair x
        set q := crossingPair z
        have hp : p.1 ≠ p.2 := fun h => (hy.isMarking hd).irrefl p.2 (h ▸ hX)
        have hq : q.1 ≠ q.2 := fun h => (hy.isMarking hd).irrefl q.2 (h ▸ hZ)
        have hpq : p ≠ q := fun h => hxz (hx'.symm.trans (congrArg crossingCode h) |>.trans hz')
        have hw : ({p.1, p.2, q.1, q.2} : Finset (Fin (d.1 + 1))).card = 3 := by
          rcases hshare with (h : p.1 = q.1) | (h : p.2 = q.2)
          · have h' : p.2 ≠ q.2 := fun h' => hpq (Prod.ext h h')
            refine Finset.card_eq_three.2 ⟨p.1, p.2, q.2, hp, h ▸ hq, h', ?_⟩
            rw [← h]
            ext v
            simp only [Finset.mem_insert, Finset.mem_singleton]
            tauto
          · have h' : p.1 ≠ q.1 := fun h' => hpq (Prod.ext h' h)
            refine Finset.card_eq_three.2 ⟨p.1, p.2, q.1, hp, h', h ▸ hq.symm, ?_⟩
            rw [← h]
            ext v
            simp only [Finset.mem_insert, Finset.mem_singleton]
            tauto
        rw [mul_one]
        refine le_trans (Finset.card_le_card fun u hu => Finset.mem_filter.2
          ⟨Finset.mem_univ u, ?_⟩) (card_tetrahedra_at_face_le hd hy.label
            hy.numbers.label_injective hy.numbers.eq_of_range_eq hman hw)
        obtain ⟨-, hxu, hzu⟩ := Finset.mem_filter.1 hu
        obtain ⟨-, -, h1, h2⟩ := mem_tetraPairs.1 hxu
        obtain ⟨-, -, h3, h4⟩ := mem_tetraPairs.1 hzu
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_image,
          Finset.mem_univ, true_and]
        exact ⟨h1, h2, h3, h4⟩
    · refine (Finset.card_biUnion_le_card_mul _ _ 2 fun t ht => ?_).trans ?_
      · obtain ⟨-, hxt, hzt⟩ := Finset.mem_filter.1 ht
        have h4 := (hy.card_tetraPairs hd hanti hslide ⟨x, hxt⟩).2
        refine le_trans (Finset.card_le_card (t := (tetraPairs V y pos t \ {x, z}).image
          fun v => insert v {x, z}) fun τ hτ => ?_) (Finset.card_image_le.trans ?_)
        · obtain ⟨hτ, -, hxτ, hzτ⟩ := Finset.mem_filter.1 hτ
          obtain ⟨hsubτ, hc, -⟩ := mem_coneTriangles.1 hτ
          have hxzτ : ({x, z} : Finset _) ⊆ τ := by simp [Finset.insert_subset_iff, hxτ, hzτ]
          obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (show (τ \ {x, z}).card = 1 by
            rw [Finset.card_sdiff_of_subset hxzτ, he, hc])
          have hvτ := Finset.mem_sdiff.1 (hv ▸ Finset.mem_singleton_self v)
          refine Finset.mem_image.2 ⟨v, Finset.mem_sdiff.2 ⟨hsubτ hvτ.1, hvτ.2⟩, ?_⟩
          rw [Finset.insert_eq, ← hv, Finset.sdiff_union_of_subset hxzτ]
        · rw [Finset.card_sdiff_of_subset (by simp [Finset.insert_subset_iff, hxt, hzt]), he]
          omega
      · have : T.card ≤ 1 := Finset.card_le_one.2 fun t ht u hu => by
          obtain ⟨-, hxt, hzt⟩ := Finset.mem_filter.1 ht
          obtain ⟨-, hxu, hzu⟩ := Finset.mem_filter.1 hu
          exact hy.eq_of_not_sharesEnd hd hanti hslide hxt hzt hxu hzu hshare
        omega
  -- flat triangles of one chain are joined
  have hwithin : ∀ {t τ σ}, τ ∈ coneTriangles V y pos t → IsFlatTriangle V y pos t τ →
      σ ∈ coneTriangles V y pos t → IsFlatTriangle V y pos t σ →
      (dualGraph flatK).Reachable τ σ := by
    intro t τ σ hτ hτf hσ hσf
    by_cases h : τ = σ
    · rw [h]
    obtain ⟨hτs, hτc, -⟩ := mem_coneTriangles.1 hτ
    obtain ⟨hσs, hσc, -⟩ := mem_coneTriangles.1 hσ
    have h4 := (hy.card_tetraPairs hd hanti hslide
      ((Finset.card_pos.1 (by omega : 0 < τ.card)).mono hτs)).2
    have h2 : 2 ≤ (τ ∩ σ).card := by
      have := Finset.card_union_add_card_inter τ σ
      have := Finset.card_le_card (Finset.union_subset hτs hσs)
      omega
    obtain ⟨e, he, hec⟩ := Finset.exists_subset_card_eq h2
    exact SimpleGraph.Adj.reachable (dualGraph_adj.2 ⟨h, hmemF.2 ⟨t, hτ, hτf⟩,
      hmemF.2 ⟨t, hσ, hσf⟩, e, hec, he.trans Finset.inter_subset_left,
      he.trans Finset.inter_subset_right⟩)
  have hflat_at : ∀ {t x z}, x ∈ tetraPairs V y pos t → z ∈ tetraPairs V y pos t → x ≠ z →
      SharesEnd x z → ∃ τ ∈ coneTriangles V y pos t,
        IsFlatTriangle V y pos t τ ∧ x ∈ τ ∧ z ∈ τ := fun {t x z} hx hz hne hs => by
    obtain ⟨τ, hτ⟩ := Finset.card_pos.1
      (hy.card_flat_at_edge hd hanti hslide hx hz hne hs ▸ Nat.one_pos)
    exact ⟨τ, (Finset.mem_filter.1 hτ).1, (Finset.mem_filter.1 hτ).2⟩
  have hchain : ∀ {t u}, Relation.ReflTransGen (SideNeighbour V y pos) t u →
      ∀ {τ σ}, τ ∈ coneTriangles V y pos t → IsFlatTriangle V y pos t τ →
        σ ∈ coneTriangles V y pos u → IsFlatTriangle V y pos u σ →
        (dualGraph flatK).Reachable τ σ := by
    intro t u h
    induction h with
    | refl => exact hwithin
    | @tail u v _ h ih =>
      intro τ σ hτ hτf hσ hσf
      obtain ⟨x, z, hne, hs, ⟨hxu, hzu⟩, hxv, hzv⟩ := h
      obtain ⟨τ₁, h₁, h₁f, hx₁, hz₁⟩ := hflat_at hxu hzu hne hs
      obtain ⟨τ₂, h₂, h₂f, hx₂, hz₂⟩ := hflat_at hxv hzv hne hs
      refine ((ih hτ hτf h₁ h₁f).trans ?_).trans (hwithin h₂ h₂f hσ hσf)
      by_cases h : τ₁ = τ₂
      · rw [h]
      · exact SimpleGraph.Adj.reachable (dualGraph_adj.2 ⟨h, hmemF.2 ⟨u, h₁, h₁f⟩,
          hmemF.2 ⟨v, h₂, h₂f⟩, {x, z}, Finset.card_pair hne,
          by simp [Finset.insert_subset_iff, hx₁, hz₁],
          by simp [Finset.insert_subset_iff, hx₂, hz₂]⟩)
  obtain ⟨rank, free, hlt, hspec⟩ := exists_collapse_of_reachable htwo fun τ hτ => by
    obtain ⟨t, hτt, hτf⟩ := hmemF.1 hτ
    obtain ⟨hτs, hτc, -⟩ := mem_coneTriangles.1 hτt
    obtain ⟨t', htt', x, z, hne, hs, hx, hz, huniq⟩ := hy.exists_free_side hd hman hanti hslide
      ((Finset.card_pos.1 (by omega : 0 < τ.card)).mono hτs)
    obtain ⟨σ, hσ, hσf, hxσ, hzσ⟩ := hflat_at hx hz hne hs
    refine ⟨σ, hmemF.2 ⟨t', hσ, hσf⟩, hchain htt' hτt hτf hσ hσf, {x, z}, Finset.card_pair hne,
      by simp [Finset.insert_subset_iff, hxσ, hzσ], ?_⟩
    obtain ⟨ρ, hρ⟩ := Finset.card_eq_one.1 (hy.card_flat_at_edge hd hanti hslide hx hz hne hs)
    refine Finset.card_eq_one.2 ⟨ρ, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun σ' hσ' => ?_⟩⟩
    · have h := Finset.mem_filter.1 (hρ ▸ Finset.mem_singleton_self ρ)
      exact Finset.mem_filter.2 ⟨hmemF.2 ⟨t', h.1, h.2.1⟩,
        by simp [Finset.insert_subset_iff, h.2.2.1, h.2.2.2]⟩
    · obtain ⟨hσ', hxz⟩ := Finset.mem_filter.1 hσ'
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hxz
      obtain ⟨u, hu, huf⟩ := hmemF.1 hσ'
      obtain rfl := huniq u (hin hu hxz.1) (hin hu hxz.2)
      exact Finset.mem_singleton.1 (hρ ▸ Finset.mem_filter.2 ⟨hu, huf, hxz⟩)
  -- the other triangles have free edges
  have hextra : ∀ τ ∈ surfaceTriangles V y pos, τ ∉ flatK → ∃ e ⊆ τ, e.card = 2 ∧
      ∀ σ ∈ surfaceTriangles V y pos, e ⊆ σ → σ = τ := by
    intro τ hτ hτF
    obtain ⟨t, hτt⟩ := hmem3.1 hτ
    obtain ⟨hτs, hτc, hcone⟩ := mem_coneTriangles.1 hτt
    have hne : (tetraPairs V y pos t).Nonempty :=
      (Finset.card_pos.1 (by omega : 0 < τ.card)).mono hτs
    set o := (tetraPairs V y pos t).min' hne
    have ho : o ∈ tetraPairs V y pos t := Finset.min'_mem _ _
    have hoτ : o ∈ τ := hcone o ho fun v hv => Finset.min'_le _ _ hv
    refine ⟨τ.erase o, Finset.erase_subset _ _, by rw [Finset.card_erase_of_mem hoτ, hτc],
      fun σ hσ hsubσ => ?_⟩
    obtain ⟨x, z, hxz, hxze⟩ := Finset.card_eq_two.1
      (show (τ.erase o).card = 2 by rw [Finset.card_erase_of_mem hoτ, hτc])
    have hx : x ∈ τ.erase o := by simp [hxze]
    have hz : z ∈ τ.erase o := by simp [hxze]
    have hns := hy.not_sharesEnd_of_not_flat hd hanti hslide hτt
      (fun h => hτF (hmemF.2 ⟨t, hτt, h⟩)) ho (fun v hv => Finset.min'_le _ _ hv) hx hz hxz
    obtain ⟨u, hσu⟩ := hmem3.1 hσ
    obtain ⟨-, hσc, hσo⟩ := mem_coneTriangles.1 hσu
    obtain rfl := hy.eq_of_not_sharesEnd hd hanti hslide (hτs (Finset.mem_of_mem_erase hx))
      (hτs (Finset.mem_of_mem_erase hz)) (hin hσu (hsubσ hx)) (hin hσu (hsubσ hz)) hns
    refine (Finset.eq_of_subset_of_card_le ?_ (by omega)).symm
    rw [← Finset.insert_erase hoτ]
    exact Finset.insert_subset (hσo o ho fun v hv => Finset.min'_le _ _ hv) hsubσ
  choose! edge he₁ he₂ he₃ using hextra
  set r := (surfaceTriangles V y pos \ flatK).card with hr
  have hcard : flatK.card + r = (surfaceTriangles V y pos).card := by
    rw [hr, Finset.card_sdiff_of_subset hsub]
    exact Nat.add_sub_cancel' (Finset.card_le_card hsub)
  refine ⟨fun τ => if τ ∈ flatK then rank τ + r else 0,
    fun τ => if τ ∈ flatK then free τ else edge τ, ⟨?_, ?_, ?_⟩⟩
  · exact fun τ hτ => (hmem3.1 hτ).elim fun t ht => (mem_coneTriangles.1 ht).2.1
  · intro τ hτ
    split_ifs with h
    · have := hlt τ h
      omega
    · exact Finset.card_pos.2 ⟨τ, hτ⟩
  · intro τ hτ
    by_cases h : τ ∈ flatK
    · obtain ⟨h1, h2, h3⟩ := hspec τ h
      simp only [if_pos h]
      refine ⟨h1, h2, fun σ hσ hne hsubσ => ?_⟩
      split_ifs with hσF
      · exact Nat.add_lt_add_right (h3 σ hσF hne hsubσ) r
      · have : 0 < r := Finset.card_pos.2 ⟨σ, Finset.mem_sdiff.2 ⟨hσ, hσF⟩⟩
        omega
    · simp only [if_neg h]
      exact ⟨he₁ τ hτ h, he₂ τ hτ h, fun σ hσ hne hsubσ => absurd (he₃ τ hτ h σ hσ hsubσ) hne⟩

end IsTargetCut

end LowDimensionalTopology.Tower
