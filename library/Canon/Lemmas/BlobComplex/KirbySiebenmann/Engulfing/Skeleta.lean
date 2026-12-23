/-
The skeleton and the dual skeleton of a cubical model of a manifold of dimension five.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.CubicalModel
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.SkeletonComplexes
import Canon.Lemmas.BlobComplex.KirbySiebenmann.TorusGroup
import Canon.StatementNotions.PLManifold

/-!
# The skeleton and the dual skeleton

## Main results

* `KirbySiebenmann.exists_skeleta`: a compact manifold of dimension five has two small complexes of
  dimension two such that every compact set off the second can be pushed near the first.
-/

open Set Topology PLBlob

namespace KirbySiebenmann

variable {n : ℕ}

/-- Few coordinates in a closed set stay few. -/
theorem isClosed_setOf_le_ncard {Z : Set ℝ} (hZ : IsClosed Z) (p : ℕ) :
    IsClosed {y : Fin n → ℝ | p ≤ {i | y i ∈ Z}.ncard} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_)
  have h : ∀ᶠ z : Fin n → ℝ in 𝓝 y, ∀ i, y i ∉ Z → z i ∉ Z := Filter.eventually_all.2 fun i => by
    by_cases hi : y i ∈ Z
    · exact .of_forall fun z h => (h hi).elim
    · filter_upwards [(continuous_apply i).continuousAt (hZ.isOpen_compl.mem_nhds hi)] with z hz
      exact fun _ => hz
  filter_upwards [h] with z hz hp
  exact hy (hp.trans (ncard_le_ncard fun i hi => by_contra fun h => hz i h hi))

/-- A homeomorphism of the ambient space that preserves `Q` and is piecewise linear restricts to a
piecewise-linear homeomorphism of `Q`. -/
theorem exists_plHomeo_restrict {Q : Set (Fin n → ℝ)} (Φ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ))
    (hΦ : ∀ x, PL.IsAffineSelectionAt id Φ x) (hQ : ∀ x, x ∈ Q ↔ Φ x ∈ Q) :
    ∃ e : PLHomeo Q Q, ∀ x, (e x).1 = Φ x := by
  have key {Ψ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)} (hΨ : ∀ x, PL.IsAffineSelectionAt id Ψ x)
      (h : ∀ x, x ∈ Q ↔ Ψ x ∈ Q) : IsPL (Ψ.subtype h) := isPL_iff.2 ⟨(Ψ.subtype h).continuous,
    fun x => (hΨ x).comp (f' := Subtype.val) (PL.isAffineSelectionAt_of_eventually_eq_affine
      (AffineMap.id ℝ _) (.of_forall fun _ => rfl)) continuous_subtype_val.continuousAt⟩
  exact ⟨⟨Φ.subtype hQ, key hΦ hQ, key (Ψ := Φ.symm) (isAffineSelectionAt_symm hΦ) fun x => by
    simpa using (hQ (Φ.symm x)).symm⟩, fun x => rfl⟩

/-- **The skeleton and the dual skeleton.**  A compact manifold of dimension five has two small
complexes `K` and `L` of dimension two such that a compact set can be pushed into an open set that
contains the parts of `K` near its points, if it has no point in `L`. -/
theorem exists_skeleta (W : Manifold 5) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (P : Set (Fin m → ℝ)) (e : PLHomeo P W.carrier)
      (K L : Geometry.SimplicialComplex ℝ (Fin m → ℝ)),
      (∀ J ∈ ({K, L} : Set (Geometry.SimplicialComplex ℝ (Fin m → ℝ))),
        J.faces.Finite ∧ J.space ⊆ P ∧ ∀ s ∈ J.faces, s.card ≤ 3 ∧
          ∀ x y : P, x.1 ∈ convexHull ℝ (s : Set (Fin m → ℝ)) →
            y.1 ∈ convexHull ℝ (s : Set (Fin m → ℝ)) → dist (e x) (e y) < ε) ∧
      ∀ C G : Set W, IsCompact C → IsOpen G →
        (∀ x ∈ C, Metric.ball x ε ⊆ G ∨ (e.symm x).1 ∉ L.space ∧
          Disjoint (Metric.ball x ε) W.rim ∧
            ∀ y ∈ Metric.ball x ε, (e.symm y).1 ∈ K.space → y ∈ G) →
        ∃ j : W.Homeo W, j '' C ⊆ G ∧ ∃ Z : Set W, IsCompact Z ∧ Disjoint Z W.rim ∧
          ∀ x ∉ Z, j x = x := by
  obtain ⟨N, Q, e, hQ, h5, hmesh⟩ := exists_cubicalModel W (half_pos hε)
  have hZ : IsClosed (range ((↑) : ℤ → ℝ)) := Int.isClosedEmbedding_coe_real.isClosed_range
  obtain ⟨K, hK, hKW, hKe, hKs⟩ := exists_complex_of_ncard_le W e hε (p := 2)
    (isClosed_setOf_le_ncard hZ (N - 2)) fun y _ h => by
      have h1 := ncard_add_ncard_compl {i | y i ∈ range ((↑) : ℤ → ℝ)}
      have h2 : {i | ∀ j : ℤ, y i ≠ j / 2}.ncard ≤ {i | y i ∈ range ((↑) : ℤ → ℝ)}ᶜ.ncard :=
        ncard_le_ncard fun i hi ⟨j, hj⟩ => hi (2 * j) (by rw [← hj]; push_cast; ring)
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h1
      have h : N - 2 ≤ {i | y i ∈ range ((↑) : ℤ → ℝ)}.ncard := h
      omega
  obtain ⟨L, hL, hLW, hLe, hLs⟩ := exists_complex_of_ncard_le W e hε (p := 2)
    (isClosed_setOf_le_ncard (hZ.preimage (continuous_sub_right (1 / 2))) 3) fun y hy h => by
      have h1 : Disjoint {i | y i - 1 / 2 ∈ range ((↑) : ℤ → ℝ)} {i | ∀ j : ℤ, y i ≠ j / 2} :=
        disjoint_left.2 fun i ⟨j, hj⟩ hi => hi (2 * j + 1) (by push_cast; linarith)
      have h2 : {i | y i - 1 / 2 ∈ range ((↑) : ℤ → ℝ)} ∪ {i | ∀ j : ℤ, y i ≠ j / 2} ⊆
          {i | ∀ j : ℤ, y i ≠ j} := by
        rintro i (⟨j, hj⟩ | hi) l hl
        · have h3 : (2 * (l - j) : ℝ) = 1 := by linarith
          have h4 : 2 * (l - j) = 1 := by exact_mod_cast h3
          omega
        · exact hi (2 * l) (by rw [hl]; push_cast; ring)
      have h3 := (ncard_union_eq h1).symm.trans_le ((ncard_le_ncard h2).trans (h5 y hy))
      have h : 3 ≤ {i | y i - 1 / 2 ∈ range ((↑) : ℤ → ℝ)}.ncard := h
      omega
  refine ⟨_, _, .refl _, K, L, ?_, fun C G hC hG h => ?_⟩
  · rintro J (rfl | rfl)
    exacts [⟨hK, hKW, fun s hs => ⟨(hKs s hs).1, fun x y hx hy => (hKs s hs).2 _ hx _ hy⟩⟩,
      ⟨hL, hLW, fun s hs => ⟨(hLs s hs).1, fun x y hx hy => (hLs s hs).2 _ hx _ hy⟩⟩]
  have hrim : IsCompact W.rim := (isCompact_range W.isPL_incl.continuous)
  have he : Continuous fun x => (e x).1 := continuous_subtype_val.comp e.isPL.continuous
  obtain ⟨G', hG', hGe⟩ := isOpen_induced_iff.1 (hG.preimage e.symm.isPL.continuous)
  have hGe' (y : Q) : y.1 ∈ G' ↔ e.symm y ∈ G := Set.ext_iff.1 hGe y
  let D : Set W := {x | ∀ z ∈ W.rim, ε / 2 ≤ dist x z}
  have hD : IsClosed D := by
    have h : D = ⋂ z ∈ W.rim, {x | ε / 2 ≤ dist x z} := by ext; simp [D]
    exact h ▸ isClosed_biInter fun z _ =>
      isClosed_le continuous_const (continuous_id.dist continuous_const)
  obtain ⟨Φ, hΦ, hface, ⟨Z, hZc, hZR, hΦZ⟩, hCG⟩ := exists_push_latticeFace (p := 2)
    (hC.image he) hG' (hD.isCompact.image he) (hrim.image he).isClosed
    ((disjoint_image_iff (Subtype.val_injective.comp e.injective)).2 (disjoint_left.2
      fun x hx hr => by linarith [hx x hr, dist_self x])) <| by
    rintro _ ⟨x, hx, rfl⟩
    have hlf {y : Fin N → ℝ} (hy : y ∈ latticeFace (e x).1) : ∃ z, (e z).1 = y ∧ dist z x < ε := by
      refine ⟨e.symm ⟨y, hQ _ (e x).2 hy⟩, by simp, ?_⟩
      have := hmesh (e x) ⟨y, hQ _ (e x).2 hy⟩ (e x) hy (self_mem_latticeFace _)
      rw [PLHomeo.symm_apply_apply] at this
      linarith
    obtain h1 | ⟨h1, h2, h3⟩ := h x hx
    · refine .inl fun y hy => ?_
      obtain ⟨z, rfl, hz⟩ := hlf hy
      exact (hGe' _).2 (by simpa using h1 hz)
    · refine .inr ⟨?_, fun y hy hy2 => ?_, ?_⟩
      · by_contra! h4
        have h5 : {i | ∃ k : ℤ, (e x).1 i = k + 1 / 2} ⊆
          {i | (e x).1 i - 1 / 2 ∈ range ((↑) : ℤ → ℝ)} := fun i ⟨k, hk⟩ => ⟨k, by simp [hk]⟩
        exact h1 (hLe x (Nat.succ_le_of_lt (h4.trans_le (ncard_le_ncard h5))))
      · obtain ⟨z, rfl, hz⟩ := hlf hy
        refine (hGe' _).2 ?_
        rw [PLHomeo.symm_apply_apply]
        refine h3 z hz (hKe z ?_)
        have h4 := ncard_add_ncard_compl {i | (e z).1 i ∈ range ((↑) : ℤ → ℝ)}
        have h5 : {i | (e z).1 i ∈ range ((↑) : ℤ → ℝ)}ᶜ.ncard ≤ 2 :=
          hy2.trans' (ncard_le_ncard fun i hi k hk => hi ⟨k, hk.symm⟩)
        rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h4
        show N - 2 ≤ {i | (e z).1 i ∈ range ((↑) : ℤ → ℝ)}.ncard
        omega
      · rintro _ ⟨y, hy, rfl⟩ hxy z hz
        refine ⟨e.symm ⟨z, hQ _ (e y).2 hz⟩, fun r hr => ?_, by simp⟩
        have h4 := hmesh (e y) ⟨z, hQ _ (e y).2 hz⟩ (e x) hz hxy
        have h5 : ε ≤ dist r x := not_lt.1 fun h5 => disjoint_left.1 h2 (Metric.mem_ball.2 h5) hr
        have h6 := dist_triangle_left r x (e.symm ⟨z, hQ _ (e y).2 hz⟩)
        rw [PLHomeo.symm_apply_apply] at h4
        linarith
  have hΦQ (x : Fin N → ℝ) : x ∈ Q ↔ Φ x ∈ Q :=
    ⟨fun hx => hQ x hx (hface x ▸ self_mem_latticeFace _), fun hx =>
      hQ _ hx ((hface x).symm ▸ self_mem_latticeFace _)⟩
  obtain ⟨f, hf⟩ := exists_plHomeo_restrict Φ hΦ hΦQ
  refine ⟨(e.trans f).trans e.symm, ?_, {x | (e x).1 ∈ Z}, (hZc.isClosed.preimage he).isCompact,
    disjoint_left.2 fun x hx hr => disjoint_left.1 hZR hx (mem_image_of_mem _ hr), fun x hx => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hGe' _).1 ((hf (e x)).symm ▸ hCG (mem_image_of_mem _ hx))
  · have h1 : f (e x) = e x := Subtype.ext ((hf (e x)).trans (hΦZ _ hx))
    simp [h1]

end KirbySiebenmann
