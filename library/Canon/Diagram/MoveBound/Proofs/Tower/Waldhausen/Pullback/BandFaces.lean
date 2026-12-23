/-
The band faces of a pulled cut as placed triangles of its surface.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.TwinSigns
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Placed
import Canon.Lemmas.NormalSurfaces.Decide.ListedComplex

/-!
# Band faces

The band vertices of a member of the list of a cut are carried one to one onto points of the
surface, and on the first side they give every point of the surface one system of weights.  So
their images are placed triangles filling the surface, with a lift of each vertex on either side.

## Main results

* `LowDimensionalTopology.Tower.IsPulledCut.exists_bandFaces`: **the band faces fill the surface.**
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

variable {w : ℕ} {dY d d₁ : ℕ × List (List ℕ)}
  {V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1)}
  {y : Fin (tetraList dY).length × Fin 10 → ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
  {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
  {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
  {Vd : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {x : Fin (tetraList d).length × Fin 10 → ℕ}
  {L q : (Fin (d₁.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ}
  {f₁ : Fin (d₁.1 + 1) → Fin (dY.1 + 1)}
  {π₁ : Fin (d₁.1 + 1) → Fin (d₁.1 + 1) → List (Fin (dY.1 + 1))}
  {pos : Fin (dY.1 + 1) → Fin (dY.1 + 1) → Prop}

/-- A vertex over the surface has a twin, across a crossed edge. -/
theorem IsPulledCut.exists_twin_vertex (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁)
    {b : Fin (d₁.1 + 1)} (hb : (b : ℕ) ∈ d₁.2.flatten)
    (hq : q (Pi.single b 1) ∈ placedBand Vd x {0}) :
    ∃ b' : Fin (d₁.1 + 1), (b' : ℕ) ∈ d₁.2.flatten ∧ b ≠ b' ∧ IsTwin q b b' ∧
      IsCrossed V y (f₁ b) (f₁ b') := by
  obtain ⟨m, hm, hbm⟩ := List.mem_flatten.1 hb
  obtain ⟨m', hm', hface⟩ := hU.twin_face m hm
  obtain ⟨b', hb', hne, htw⟩ := hface b hbm hq
  exact ⟨b', List.mem_flatten.2 ⟨m', hm', hb'⟩, hne.symm, htw,
    (hU.twin b b' hb (List.mem_flatten.2 ⟨m', hm', hb'⟩) hne.symm htw).1⟩

/-- **The band faces.**  The images of the band ends of the first side are placed triangles that
fill the surface; every vertex has a lift on either side, those of one triangle lie in one member,
and every band vertex is such a lift. -/
theorem IsPulledCut.exists_bandFaces (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁)
    (hswap : ∀ a b, IsCrossed V y a b → (pos b a ↔ ¬ pos a b))
    (hside : ∀ p r, IsSlide (listFace dY) (IsCrossed V y) p r → (pos p.1 p.2 ↔ pos r.1 r.2)) :
    ∃ (T : Finset (Finset (Fin (d.1 + 1) → ℝ)))
      (a a' : (Fin (d.1 + 1) → ℝ) → Fin (d₁.1 + 1)),
      HasUniqueWeights T ∧ T.card ≤ w ∧
      (⋃ t ∈ T, convexHull ℝ (t : Set (Fin (d.1 + 1) → ℝ))) = placedBand Vd x {0} ∧
      (∀ t ∈ T, ∀ z ∈ t, q (Pi.single (a z) 1) = z ∧ q (Pi.single (a' z) 1) = z ∧
        a z ≠ a' z ∧ pos (f₁ (a z)) (f₁ (a' z)) ∧
        (a z : ℕ) ∈ d₁.2.flatten ∧ (a' z : ℕ) ∈ d₁.2.flatten) ∧
      (∀ t ∈ T, ∃ m ∈ d₁.2, ∀ z ∈ t, (a z : ℕ) ∈ m) ∧
      (∀ t ∈ T, ∃ m ∈ d₁.2, ∀ z ∈ t, (a' z : ℕ) ∈ m) ∧
      ∀ b : Fin (d₁.1 + 1), (b : ℕ) ∈ d₁.2.flatten → q (Pi.single b 1) ∈ placedBand Vd x {0} →
        ∃ t ∈ T, ∃ z ∈ t, b = a z ∨ b = a' z := by
  classical
  set U := placedBand Vd x {0} with hUdef
  set S := endSheet d₁ q U f₁ pos with hS
  -- the band vertices of the first side
  let Good : Fin (d₁.1 + 1) → Prop := fun b => (b : ℕ) ∈ d₁.2.flatten ∧
    q (Pi.single b 1) ∈ U ∧ (Pi.single b 1 : Fin (d₁.1 + 1) → ℝ) ∈ S
  have hgood : ∀ {u b}, u ∈ S → u b ≠ 0 → Good b := fun {u b} hu hb => by
    obtain ⟨hu0, hband, hpos⟩ := hu
    obtain ⟨m, hm, -, hsupp⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hu0
    have hbf : (b : ℕ) ∈ d₁.2.flatten :=
      List.mem_flatten.2 ⟨m, hm, not_not.1 fun h => hb (hsupp b h)⟩
    have hqb := hU.band_vertex hu0 hband hb
    refine ⟨hbf, hqb, single_mem_tetrahedraSpace hbf, hqb, fun c c' hc hne hc' htw => ?_⟩
    obtain rfl : c = b := by
      by_contra hcb
      exact hc (Pi.single_eq_of_ne (M := fun _ => ℝ) hcb _)
    exact hpos c c' hb hne hc' htw
  have hGinj : ∀ {b c}, Good b → Good c → q (Pi.single b 1) = q (Pi.single c 1) → b = c := by
    intro b c hb hc h
    obtain ⟨u, -, huniq⟩ := hU.existsUnique_endSheet hside hswap (z := q (Pi.single b 1)) hb.2.1
    have := (huniq _ ⟨hb.2.2, rfl⟩).trans (huniq _ ⟨hc.2.2, h.symm⟩).symm
    by_contra hne
    simpa [hne] using congrFun this b
  have hpos : ∀ {b b'}, Good b → b ≠ b' → (b' : ℕ) ∈ d₁.2.flatten → IsTwin q b b' →
      pos (f₁ b) (f₁ b') := fun {b b'} hb hne hb' htw => hb.2.2.2.2 b b' (by simp) hne hb' htw
  -- the lifts
  have hlift : ∀ z, ∃ b b' : Fin (d₁.1 + 1), (∃ c, Good c ∧ q (Pi.single c 1) = z) →
      Good b ∧ q (Pi.single b 1) = z ∧ (b' : ℕ) ∈ d₁.2.flatten ∧ b ≠ b' ∧ IsTwin q b b' := by
    intro z
    by_cases h : ∃ c, Good c ∧ q (Pi.single c 1) = z
    · obtain ⟨c, hc, hcz⟩ := h
      obtain ⟨c', hc', hne, htw, -⟩ := hU.exists_twin_vertex hc.1 hc.2.1
      exact ⟨c, c', fun _ => ⟨hc, hcz, hc', hne, htw⟩⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose a a' ha using hlift
  let face : List ℕ → Finset (Fin (d.1 + 1) → ℝ) := fun m =>
    (Finset.univ.filter fun b : Fin (d₁.1 + 1) => (b : ℕ) ∈ m ∧ Good b).image
      fun b => q (Pi.single b 1)
  let T := ((tetraList d₁).toFinset.image face).filter fun t => t.Nonempty
  have hface : ∀ m ∈ d₁.2, face (sortLabels d₁.1 m) = face m := fun m _ => by
    refine congrArg (fun F : Finset (Fin (d₁.1 + 1)) => F.image fun b => q (Pi.single b 1)) ?_
    ext b
    simp [mem_sortLabels, Nat.lt_succ_iff.1 b.2]
  have hTof : ∀ {t}, t ∈ T → ∃ m ∈ d₁.2, t = face m := fun {t} ht => by
    simp only [T, Finset.mem_filter, Finset.mem_image, List.mem_toFinset] at ht
    obtain ⟨⟨l, hl, rfl⟩, -⟩ := ht
    obtain ⟨m, hm, rfl⟩ := mem_tetraList.1 hl
    exact ⟨m, hm, hface m hm⟩
  have hofT : ∀ {m} {b : Fin (d₁.1 + 1)}, m ∈ d₁.2 → (b : ℕ) ∈ m → Good b → face m ∈ T :=
      fun {m b} hm hb hg => by
    simp only [T, Finset.mem_filter, Finset.mem_image, List.mem_toFinset]
    refine ⟨⟨_, mem_tetraList.2 ⟨m, hm, rfl⟩, hface m hm⟩, q (Pi.single b 1), ?_⟩
    simp only [face, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨b, ⟨hb, hg⟩, rfl⟩
  have hmemface : ∀ {m z}, z ∈ face m →
      ∃ b : Fin (d₁.1 + 1), (b : ℕ) ∈ m ∧ Good b ∧ q (Pi.single b 1) = z := fun {m z} hz => by
    simpa [face, and_assoc] using hz
  have haz : ∀ {m z}, z ∈ face m → (a z : ℕ) ∈ m ∧ Good (a z) ∧ q (Pi.single (a z) 1) = z ∧
      (a' z : ℕ) ∈ d₁.2.flatten ∧ a z ≠ a' z ∧ IsTwin q (a z) (a' z) := fun {m z} hz => by
    obtain ⟨b, hb, hg, hbz⟩ := hmemface hz
    obtain ⟨h1, h2, h3, h4, h5⟩ := ha z ⟨b, hg, hbz⟩
    obtain rfl : b = a z := hGinj hg h1 (hbz.trans h2.symm)
    exact ⟨hb, h1, h2, h3, h4, h5⟩
  -- weights on a face are a band end of the first side
  have hup : ∀ {m}, m ∈ d₁.2 → ∀ {u : (Fin (d.1 + 1) → ℝ) → ℝ}, IsWeight (face m) u →
      ∃ U' ∈ S, q U' = ∑ z ∈ face m, u z • z ∧
        (∀ b, Good b → (b : ℕ) ∈ m → U' b = u (q (Pi.single b 1))) ∧
        ∀ b, U' b ≠ 0 → Good b ∧ (b : ℕ) ∈ m := by
    intro m hm u hu
    set F := Finset.univ.filter fun b : Fin (d₁.1 + 1) => (b : ℕ) ∈ m ∧ Good b with hF
    set U' : Fin (d₁.1 + 1) → ℝ := fun b => if b ∈ F then u (q (Pi.single b 1)) else 0 with hU'
    have hFmem : ∀ b, b ∈ F ↔ (b : ℕ) ∈ m ∧ Good b := fun b => by simp [F]
    have hinjF : Set.InjOn (fun b => q (Pi.single b 1)) (F : Set (Fin (d₁.1 + 1))) :=
      fun b hb c hc h => hGinj ((hFmem b).1 hb).2 ((hFmem c).1 hc).2 h
    have hsum : ∑ b, U' b = 1 := by
      simp only [U', Finset.sum_ite_mem, Finset.univ_inter]
      rw [← Finset.sum_image hinjF]
      exact hu.sum
    have hU'0 : U' ∈ tetrahedraSpace d₁ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.2
      ⟨m, hm, ⟨fun b => by simp only [U']; split_ifs <;> [exact hu.nonneg _; exact le_rfl], hsum⟩,
        fun b hb => if_neg fun h => hb ((hFmem b).1 h).1⟩
    have hsupp : ∀ b, U' b ≠ 0 → Good b ∧ (b : ℕ) ∈ m := fun b hb => by
      by_cases h : b ∈ F
      · exact ⟨((hFmem b).1 h).2, ((hFmem b).1 h).1⟩
      · exact absurd (if_neg h) hb
    refine ⟨U', ⟨hU'0, (hU.band_collapse U' hU'0).2.2 fun b hb => (hsupp b hb).1.2.1,
      fun b b' hb hne hb' htw => hpos (hsupp b hb).1 hne hb' htw⟩, ?_,
      fun b hg hb => if_pos ((hFmem b).2 ⟨hb, hg⟩), hsupp⟩
    conv_lhs => rw [pi_eq_sum_univ' U']
    simp only [map_sum, map_smul, U', ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
    exact (Finset.sum_image (f := fun z => u z • z) hinjF).symm
  refine ⟨T, a, a', ?_, ?_, subset_antisymm ?_ ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs t ht u v hu hv h
    obtain ⟨m, hm, rfl⟩ := hTof hs
    obtain ⟨m', hm', rfl⟩ := hTof ht
    obtain ⟨A, hA, hqA, hAu, hAs⟩ := hup hm hu
    obtain ⟨B, hB, hqB, hBv, hBs⟩ := hup hm' hv
    obtain ⟨W, -, huniq⟩ :=
      hU.existsUnique_endSheet hside hswap (z := q A) hA.2.1
    have hAB : A = B := (huniq A ⟨hA, rfl⟩).trans
      (huniq B ⟨hB, by rw [hqA, hqB, h]⟩).symm
    subst hAB
    funext z
    by_cases hz : ∃ b, Good b ∧ q (Pi.single b 1) = z
    · obtain ⟨b, hg, rfl⟩ := hz
      have h1 : ∀ {n : List ℕ} {g : (Fin (d.1 + 1) → ℝ) → ℝ}, IsWeight (face n) g →
          (∀ b, Good b → (b : ℕ) ∈ n → A b = g (q (Pi.single b 1))) →
          (∀ b, A b ≠ 0 → Good b ∧ (b : ℕ) ∈ n) → g (q (Pi.single b 1)) = A b := by
        intro n g hg' hval hs'
        by_cases hbn : (b : ℕ) ∈ n
        · exact (hval b hg hbn).symm
        · rw [hg'.support _ fun h' => ?_, not_not.1 fun h' => hbn (hs' b (Ne.symm h')).2]
          obtain ⟨c, hc, hgc, hcz⟩ := hmemface h'
          exact hbn (hGinj hgc hg hcz ▸ hc)
      rw [h1 hu hAu hAs, h1 hv hBv hBs]
    · have h0 : ∀ n, z ∉ face n := fun n h' => by
        obtain ⟨c, -, hg, hcz⟩ := hmemface h'
        exact hz ⟨c, hg, hcz⟩
      rw [hu.support z (h0 m), hv.support z (h0 m')]
  · exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans
      ((List.toFinset_card_le _).trans hU.card_tetraList_le))
  · refine iUnion₂_subset fun t ht z hz => ?_
    obtain ⟨m, hm, rfl⟩ := hTof ht
    obtain ⟨u, hu, rfl⟩ := mem_convexHull_iff_exists_weight.1 hz
    obtain ⟨A, hA, hqA, -, -⟩ := hup hm hu
    exact hqA ▸ hA.2.1
  · intro z hz
    obtain ⟨u, ⟨huS, huz⟩, -⟩ := hU.existsUnique_endSheet hside hswap hz
    obtain ⟨m, hm, hu1, hsupp⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 huS.1
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hu1.2.trans_ne one_ne_zero)
    have hmem : ∀ b, u b ≠ 0 → (b : ℕ) ∈ m := fun b hb => not_not.1 fun h => hb (hsupp b h)
    refine mem_iUnion₂.2 ⟨face m, hofT hm (hmem b hb) (hgood huS hb), ?_⟩
    have hzsum : z = ∑ c ∈ Finset.univ.filter (fun c => u c ≠ 0), u c • q (Pi.single c 1) := by
      rw [← huz]
      conv_lhs => rw [pi_eq_sum_univ' u]
      simp only [map_sum, map_smul]
      exact (Finset.sum_filter_of_ne fun c _ h => left_ne_zero_of_smul h).symm
    rw [hzsum]
    refine (convex_convexHull ℝ _).sum_mem (fun c _ => hu1.1 c)
      (by rw [Finset.sum_filter_ne_zero]; exact hu1.2) fun c hc => subset_convexHull ℝ _ ?_
    have hc' : u c ≠ 0 := (Finset.mem_filter.1 hc).2
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨c, Finset.mem_filter.2
      ⟨Finset.mem_univ _, hmem c hc', hgood huS hc'⟩, rfl⟩)
  · intro t ht z hz
    obtain ⟨m, hm, rfl⟩ := hTof ht
    obtain ⟨-, hg, hqz, hf', hne, htw⟩ := haz hz
    exact ⟨hqz, htw.symm.trans hqz, hne, hpos hg hne hf' htw, hg.1, hf'⟩
  · intro t ht
    obtain ⟨m, hm, rfl⟩ := hTof ht
    exact ⟨m, hm, fun z hz => (haz hz).1⟩
  · intro t ht
    obtain ⟨m, hm, rfl⟩ := hTof ht
    obtain ⟨m', hm', hf⟩ := hU.twin_face m hm
    refine ⟨m', hm', fun z hz => ?_⟩
    obtain ⟨ham, hg, -, hf', hne, htw⟩ := haz hz
    obtain ⟨b', hb', hne', htw'⟩ := hf (a z) ham hg.2.1
    rwa [hU.twin_unique hg.1 hg.2.1 hf' hne htw (List.mem_flatten.2 ⟨m', hm', hb'⟩) hne'.symm htw']
  · intro b hb hqb
    obtain ⟨b', hb', hne, htw, hcr⟩ := hU.exists_twin_vertex hb hqb
    have hqb' : q (Pi.single b' 1) = q (Pi.single b 1) := htw.symm
    obtain ⟨e, he, hc⟩ : ∃ e, Good e ∧ (e = b ∨ e = b') := by
      obtain ⟨u, ⟨huS, huz⟩, -⟩ := hU.existsUnique_endSheet hside hswap hqb
      obtain ⟨p, r, -, heq⟩ := Set.ncard_eq_two.1 (hU.two_collapse _ hqb)
      have hmem : ∀ {v}, v ∈ tetrahedraSpace d₁ → q v = q (Pi.single b 1) → v = p ∨ v = r :=
        fun hv he => (Set.ext_iff.1 heq _).1 ⟨hv, he⟩
      have hsne : (Pi.single b 1 : Fin (d₁.1 + 1) → ℝ) ≠ Pi.single b' 1 := fun h => by
        simpa [hne] using congrFun h b
      have hu : u = Pi.single b 1 ∨ u = Pi.single b' 1 := by
        rcases hmem huS.1 huz with h1 | h1 <;>
          rcases hmem (single_mem_tetrahedraSpace hb) rfl with h2 | h2 <;>
          rcases hmem (single_mem_tetrahedraSpace hb') hqb' with h3 | h3 <;>
          first
          | exact Or.inl (h1.trans h2.symm)
          | exact Or.inr (h1.trans h3.symm)
          | exact absurd (h2.trans h3.symm) hsne
      rcases hu with rfl | rfl
      · exact ⟨b, hgood huS (by simp), Or.inl rfl⟩
      · exact ⟨b', hgood huS (by simp), Or.inr rfl⟩
    obtain ⟨m, hm, hem⟩ := List.mem_flatten.1 he.1
    refine ⟨face m, hofT hm hem he, q (Pi.single e 1),
      Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, hem, he⟩, rfl⟩, ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := ha (q (Pi.single e 1)) ⟨e, he, rfl⟩
    have hae : a (q (Pi.single e 1)) = e := hGinj h1 he h2
    rcases hc with rfl | rfl
    · exact Or.inl hae.symm
    · refine Or.inr ?_
      rw [hae] at h4 h5
      exact (hU.twin_unique he.1 he.2.1 h3 h4 h5 hb hne.symm htw.symm).symm

end LowDimensionalTopology.Tower
