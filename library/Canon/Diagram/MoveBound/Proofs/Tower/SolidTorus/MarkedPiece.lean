/-
A triangulated piece of space with a marked curve of its frontier.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Standard
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Triangulated
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Lemmas.Jordan.Theta
import Canon.Lemmas.Port.Topology.CircleInjective
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.AvoidedLines

/-!
# A piece of space with a marked curve

A polyhedron that is the closure of its interior and a polyhedral Jordan curve of its frontier
have a common triangulation.  A simplex in the curve is at most an edge, so in the list of the
tetrahedra the curve is the image of the marked lines of some pairs of labels.

## Main results

* `LowDimensionalTopology.Tower.not_subset_jordanCurve`: no triangle lies in a Jordan curve.
* `LowDimensionalTopology.Tower.exists_marked_piece`: **the list with the marks**.

This file contains auxiliary lemmas only.
-/

open Set Function Diagram NormalSurface NormalSurfaces NormalSurfaces.Haken
open NormalSurfaces.Retriangulate Manifold3

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **No triangle lies in a Jordan curve.** -/
theorem not_subset_jordanCurve {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {R : Set V}
    (hR : Jordan.IsJordanCurve R) {s : Finset V} (hs : AffineIndependent ℝ ((↑) : s → V))
    (h3 : s.card = 3) : ¬ convexHull ℝ (s : Set V) ⊆ R := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 h3
  intro hsub
  obtain ⟨γ, hγc, hγi, rfl⟩ := hR
  let A : ℂ → V := fun z => (1 / 3 - z.re / 6 - z.im / 6) • a + (1 / 3 + z.re / 6) • b +
    (1 / 3 + z.im / 6) • c
  have hmem : ∀ z : ℂ, ‖z‖ ≤ 1 → A z ∈ range γ := fun z hz => hsub (by
    have h1 := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
    have h2 := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
    refine Finset.mem_convexHull'.2 ⟨fun v => if v = a then 1 / 3 - z.re / 6 - z.im / 6 else
      if v = b then 1 / 3 + z.re / 6 else 1 / 3 + z.im / 6, fun v _ => ?_, ?_, ?_⟩
    · dsimp only
      split_ifs <;> linarith
    · simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
      ring
    · simp [A, hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc])
  have hinj : Injective A := fun z w he => by
    have h := weights_eq hs
      (w := fun v => if v = a then 1 / 3 - z.re / 6 - z.im / 6 else
        if v = b then 1 / 3 + z.re / 6 else 1 / 3 + z.im / 6)
      (w' := fun v => if v = a then 1 / 3 - w.re / 6 - w.im / 6 else
        if v = b then 1 / 3 + w.re / 6 else 1 / 3 + w.im / 6)
      (by simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]; ring)
      (by simpa [A, hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using he)
    have hb := h b (by simp)
    have hc := h c (by simp)
    simp [hab.symm, hac.symm, hbc.symm] at hb hc
    exact Complex.ext hb hc
  have hA : Continuous A := by fun_prop
  let e : Circle ≃ₜ range γ :=
    ((hγc.isClosedEmbedding hγi).isEmbedding).toHomeomorph
  let h : Circle → Circle := fun u => e.symm ⟨A u, hmem u (Circle.norm_coe u).le⟩
  have hh : Continuous h := e.symm.continuous.comp
    ((hA.comp continuous_subtype_val).subtype_mk _)
  obtain ⟨u, hu⟩ := Port.surjective_of_injective_circle hh
    (fun u v huv => Subtype.ext (hinj (congrArg Subtype.val (e.symm.injective huv))))
    (e.symm ⟨A 0, hmem 0 (by simp)⟩)
  have := hinj (congrArg Subtype.val (e.symm.injective hu))
  exact Circle.coe_ne_zero u this

open scoped Classical in
/-- **A piece with a marked curve.** -/
theorem exists_marked_piece {t n : ℕ} {X R : Set Space3} (hX : IsPolyhedronWith t X)
    (hreg : X ⊆ closure (interior X)) (hR : IsPolyhedronWith n R) (hRX : R ⊆ frontier X)
    (hJ : Jordan.IsJordanCurve R) :
    ∃ (d : ℕ × List (List ℕ)) (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1))
      (P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] Space3) (z : List (ℕ × ℕ)),
      IsTetrahedronList d ∧
      (tetraList d).length ≤ iteratedExp 20 (t + n + 30) ∧
      d.1 ≤ iteratedExp 20 (t + n + 30) ∧
      (∀ (s : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) s b = V s b) ∧
      (∀ s, Injective (V s)) ∧
      tetrahedraSpace d = (⋃ s, placeMap V s '' stdSimplex ℝ (Fin 4)) ∧
      InjOn P (tetrahedraSpace d) ∧ P '' tetrahedraSpace d = X ∧
      (∀ u ∈ tetrahedraSpace d, ∀ v ∈ tetrahedraSpace d,
        (∀ i, u i = 0 → v i = 0) → P u ∈ frontier X → P v ∈ frontier X) ∧
      P '' (avoidedLines (d.1 + 1) z ∩ tetrahedraSpace d) = R := by
  obtain ⟨r, hr, PX, hPX⟩ := hX
  obtain ⟨m, hm, PR, hPR⟩ := hR
  have hclosed : IsClosed X :=
    hPX ▸ isClosed_iUnion_of_finite fun i => ((finite_range _).isCompact_convexHull ℝ).isClosed
  let S : Fin r ⊕ Fin m → Finset Space3 :=
    Sum.elim (fun i => Finset.univ.image (PX i)) fun i => Finset.univ.image (PR i)
  obtain ⟨T, hcard, hT, hglue, hun, hpiece, hfr⟩ := exists_complex_of_hulls (d := 4) S
    (fun j => by rcases j with i | i <;> exact Finset.card_image_le.trans (Finset.card_fin 4).le)
    (Fin.elim0 : Fin 0 → Space3 →ᵃ[ℝ] ℝ)
  have hU : ⋃ j, convexHull ℝ (S j : Set Space3) = X := by
    rw [iUnion_sum]
    simp only [S, Sum.elim_inl, Sum.elim_inr, Finset.coe_image, Finset.coe_univ, image_univ]
    rw [← hPX, ← hPR]
    exact union_eq_left.2 (hRX.trans hclosed.frontier_subset)
  rw [hU] at hun hfr
  have hR' : ∀ x ∈ R, ∃ s ∈ T,
      convexHull ℝ (s : Set Space3) ⊆ R ∧ x ∈ convexHull ℝ (s : Set Space3) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hPR.subset hx)
    obtain ⟨s, hs, hsub, hxs⟩ := hpiece (.inr i) x (by simpa [S] using hi)
    refine ⟨s, hs, hsub.trans ?_, hxs⟩
    rw [hPR]
    simpa [S] using subset_iUnion (fun i => convexHull ℝ (range (PR i))) i
  set T₄ := T.filter fun s => s.card = 4
  have h4 : ∀ s ∈ T₄, s ∈ T ∧ s.card = 4 := fun s hs => Finset.mem_filter.1 hs
  let H : Finset Space3 → Set Space3 := fun s => convexHull ℝ (s : Set Space3)
  have hHcl : ∀ s, IsClosed (H s) := fun s => (s.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hcov : X = ⋃ s ∈ T₄, H s := by
    refine subset_antisymm (hreg.trans (closure_minimal ?_
      (T₄.finite_toSet.isClosed_biUnion fun s _ => hHcl s)))
      (iUnion₂_subset fun s hs => hun ▸ subset_iUnion₂_of_subset s (h4 s hs).1 subset_rfl)
    have hbad : interior (⋃ s ∈ T \ T₄, H s) = ∅ := interior_biUnion_eq_empty _ fun s hs =>
      ⟨hHcl s, interior_convexHull_eq_empty (by
        obtain ⟨hsT, hs4⟩ := Finset.mem_sdiff.1 hs
        have := (hT s hsT).2.1
        have : s.card ≠ 4 := fun h => hs4 (Finset.mem_filter.2 ⟨hsT, h⟩)
        simp at *
        omega)⟩
    intro z hz
    by_contra hzg
    have hopen : IsOpen (interior X \ ⋃ s ∈ T₄, H s) :=
      isOpen_interior.sdiff (T₄.finite_toSet.isClosed_biUnion fun s _ => hHcl s)
    have hsub : interior X \ ⋃ s ∈ T₄, H s ⊆ ⋃ s ∈ T \ T₄, H s := fun w hw => by
      obtain ⟨s, hs, hws⟩ := mem_iUnion₂.1 (hun.subset (interior_subset hw.1))
      exact mem_iUnion₂.2 ⟨s, Finset.mem_sdiff.2 ⟨hs, fun h =>
        hw.2 (mem_iUnion₂.2 ⟨s, h, hws⟩)⟩, hws⟩
    exact (hbad ▸ hopen.subset_interior_iff.2 hsub ⟨hz, hzg⟩ : z ∈ (∅ : Set _)).elim
  obtain ⟨d, P, lab, -, hlab, hlabP, hlist, hd1, hd2, hinj, himg, -, hkeep⟩ :=
    exists_tetrahedronList_numbered T₄ (fun s hs => (h4 s hs).2)
      (fun s hs => (hT s (h4 s hs).1).2.2.1) fun s hs u hu => hglue s (h4 s hs).1 u (h4 u hu).1
  obtain ⟨V, hcorner, hVinj, -, -, -, hplace⟩ := exists_cornerLabels hlist
  rw [iUnion_placeMap_eq] at hplace
  let W := T₄.biUnion id
  let z : List (ℕ × ℕ) := ((W ×ˢ W).filter fun p => ∃ s ∈ T₄, p.1 ∈ s ∧ p.2 ∈ s ∧
    segment ℝ p.1 p.2 ⊆ R).toList.map fun p => ((lab p.1 : ℕ), (lab p.2 : ℕ))
  have hB : T₄.card ≤ iteratedExp 4 (t + n + 30) := by
    refine ((Finset.card_filter_le _ _).trans hcard).trans ?_
    simp only [Fintype.card_sum, Fintype.card_fin, finrank_euclideanSpace]
    refine le_trans ?_ (iteratedExp_pow_le (k := 1) (by omega)
      (show 128 * (t + n) + 2 ≤ _ from ?_) (show 12 ≤ _ from ?_))
    · rw [show (12 : ℕ) = 3 * 4 from rfl, pow_mul]
      refine Nat.pow_le_pow_left ((Nat.add_le_add_right (Nat.pow_le_pow_left
        (?_ : _ ≤ 128 * (t + n) + 1) 3) 1).trans
        (Nat.pow_lt_pow_left (Nat.lt_succ_self _) three_ne_zero)) 4
      omega
    · rw [iteratedExp_succ, iteratedExp_zero]
      have key : ∀ y, 30 ≤ y → 128 * y + 2 ≤ 2 ^ y := fun y hy => by
        induction y, hy using Nat.le_induction with
        | base => norm_num
        | succ y _ ih => rw [pow_succ]; omega
      exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _).trans (key _ (by omega))
    · exact le_trans (by omega) (self_le_iteratedExp 1 _)
  refine ⟨d, V, P, z, hlist, ?_, ?_, hcorner, hVinj, hplace, hinj, himg.trans hcov.symm,
    fun u hu v hv huv hufr => ?_, subset_antisymm ?_ fun x hx => ?_⟩
  · refine le_trans ?_ (hd2.le.trans (hB.trans (iteratedExp_le_iteratedExp (by norm_num) le_rfl)))
    have : ∀ L : List (List ℕ), (L.foldr insertNew []).length ≤ L.length := fun L => by
      induction L with
      | nil => simp
      | cons a L ih =>
        simp only [List.foldr_cons, insertNew]
        cases decide ((L.foldr insertNew []).idxOf a < (L.foldr insertNew []).length) <;>
          simp only [cond_true, cond_false, List.length_cons] <;> omega
    exact (this _).trans (by simp)
  · refine hd1.trans ((iteratedExp_mul_le (k := 4) (by omega)
      (le_trans (by omega) (self_le_iteratedExp 4 _)) hB).trans
      (iteratedExp_le_iteratedExp (by norm_num) le_rfl))
  · obtain ⟨σ, hσ, hσX, huσ⟩ := hfr _ hufr
    exact hσX (hkeep σ (fun s hs => hglue s (h4 s hs).1 σ hσ) u hu v hv huv huσ)
  · rintro _ ⟨u, ⟨⟨p, hp, hsupp⟩, hu⟩, rfl⟩
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 hp
    obtain ⟨-, s, hs, ha, hb, hseg⟩ := Finset.mem_filter.1 (Finset.mem_toList.1 hab)
    apply hseg
    obtain ⟨l, hl, hul⟩ := Conjugacy.mem_tetrahedraSpace.1 hu
    have hsum : ∀ i, i ≠ lab a → i ≠ lab b → u i = 0 := fun i hia hib => by
      by_contra hne
      rcases hsupp i hne with h | h
      exacts [hia (Fin.ext h), hib (Fin.ext h)]
    have hus : u = u (lab a) • Pi.single (lab a) (1 : ℝ) +
        (1 - u (lab a)) • Pi.single (lab b) (1 : ℝ) := by
      have htot := hul.1.2
      ext i
      by_cases hab' : lab a = lab b
      · rw [Finset.sum_eq_single (lab a) (fun j _ hj => hsum j hj (hab' ▸ hj)) (by simp)] at htot
        by_cases hi : i = lab a
        · simp [hi, ← hab', htot]
        · simp [hi, ← hab', hsum i hi (hab' ▸ hi)]
      · rw [← Finset.sum_subset (Finset.subset_univ {lab a, lab b}) (fun j _ hj => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          exact hsum j hj.1 hj.2), Finset.sum_pair hab'] at htot
        by_cases hia : i = lab a
        · simp [hia, hab']
        · by_cases hib : i = lab b
          · simp [hib, Ne.symm hab']
            linarith
          · simp [hia, hib, hsum i hia hib]
    have h1 : u (lab a) ≤ 1 := by
      rw [← hul.1.2]
      exact Finset.single_le_sum (fun j _ => hul.1.1 j) (Finset.mem_univ _)
    refine ⟨u (lab a), 1 - u (lab a), hul.1.1 _, by linarith, by ring, ?_⟩
    conv_rhs => rw [hus]
    simp only [map_add, map_smul, hlabP s hs a ha, hlabP s hs b hb]
  · obtain ⟨σ, hσ, hσR, hxσ⟩ := hR' x hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (hcov.subset (hclosed.frontier_subset (hRX hx)))
    have hxu : x ∈ H (s ∩ σ) := by
      have := hglue s (h4 s hs).1 σ hσ ⟨hxs, hxσ⟩
      rwa [← Finset.coe_inter] at this
    have h2 : (s ∩ σ).card ≤ 2 := by
      by_contra h
      obtain ⟨w, hw, hw3⟩ := Finset.exists_subset_card_eq (s := s ∩ σ) (n := 3) (by omega)
      exact not_subset_jordanCurve hJ
        ((hT σ hσ).2.2.1.mono fun v hv => (Finset.mem_inter.1 (hw hv)).2) hw3
        ((convexHull_mono fun v hv => (Finset.mem_inter.1 (hw hv)).2).trans hσR)
    obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 hxu
    obtain ⟨a, b, ha, hb, p, q, hp, hq, hpq, hx'⟩ : ∃ a b, a ∈ s ∩ σ ∧ b ∈ s ∩ σ ∧ ∃ p q : ℝ,
        0 ≤ p ∧ 0 ≤ q ∧ p + q = 1 ∧ p • a + q • b = x := by
      interval_cases hc : (s ∩ σ).card
      · rw [Finset.card_eq_zero.1 hc] at hw1
        simp at hw1
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc
        rw [ha, Finset.sum_singleton] at hw1 hwx
        exact ⟨a, a, by simp [ha], by simp [ha], 1, 0, zero_le_one, le_rfl, add_zero 1, by
          rw [← hwx, hw1]; simp⟩
      · obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 hc
        rw [he, Finset.sum_pair hab] at hw1 hwx
        exact ⟨a, b, by simp [he], by simp [he], w a, w b, hw0 a (by simp [he]),
          hw0 b (by simp [he]), hw1, hwx⟩
    obtain ⟨has, haσ⟩ := Finset.mem_inter.1 ha
    obtain ⟨hbs, hbσ⟩ := Finset.mem_inter.1 hb
    have hseg : segment ℝ a b ⊆ R :=
      ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ haσ)
        (subset_convexHull ℝ _ hbσ)).trans hσR
    obtain ⟨l, hl, hls⟩ := hlab s hs
    refine ⟨p • Pi.single (lab a) (1 : ℝ) + q • Pi.single (lab b) (1 : ℝ),
      ⟨⟨(lab a, lab b), List.mem_map.2 ⟨(a, b), Finset.mem_toList.2 (Finset.mem_filter.2
        ⟨Finset.mk_mem_product (Finset.mem_biUnion.2 ⟨s, hs, has⟩)
          (Finset.mem_biUnion.2 ⟨s, hs, hbs⟩), s, hs, has, hbs, hseg⟩), rfl⟩, fun i hi => ?_⟩,
        Conjugacy.mem_tetrahedraSpace.2 ⟨l, hl, ?_, fun i hi => ?_⟩⟩,
      by simp only [map_add, map_smul, hlabP s hs a has, hlabP s hs b hbs, hx']⟩
    · by_contra hne
      simp only [not_or] at hne
      have hia : i ≠ lab a := fun h => hne.1 (congrArg Fin.val h)
      have hib : i ≠ lab b := fun h => hne.2 (congrArg Fin.val h)
      exact hi (by simp [hia, hib])
    · exact convex_stdSimplex ℝ _ (single_mem_stdSimplex ℝ _) (single_mem_stdSimplex ℝ _) hp hq hpq
    · have hia : i ≠ lab a := fun h => hi ((hls i).2 (h ▸ Finset.mem_image_of_mem _ has))
      have hib : i ≠ lab b := fun h => hi ((hls i).2 (h ▸ Finset.mem_image_of_mem _ hbs))
      simp [hia, hib]

end LowDimensionalTopology.Tower
