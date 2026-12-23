/-
Rotations of bracketings are fusion moves.
-/
import Canon.BordismPresentation.GenusZero.Proofs.FusionModel
import Canon.BordismPresentation.GenusZero.Witnesses.FourHoles
import Canon.Lemmas.BordismPresentation.GenusZero.AxialIsotopy
import Canon.Lemmas.BordismPresentation.GenusZero.ParamIsotopy
import Canon.Lemmas.BordismPresentation.GenusZero.TreeMarking
import Canon.Lemmas.BordismPresentation.Markings.Components

/-!
# Rotations are fusion moves

In a parametrisation, the markings of two bracketings which differ by a rotation differ, up to
isotopy, by a fusion move in the four-holed sphere of the three blocks of the rotation.

## Main results

* `BordismPresentation.GenusZero.isPieceChart_four`: the chart of the four-holed sphere.
* `BordismPresentation.GenusZero.exists_isFusionMove_of_rotates`, `treeConnected_of_rotates`.
-/

open scoped Manifold ContDiff ComplexConjugate
open Metric Set Surface

noncomputable section

namespace BordismPresentation.GenusZero

variable {k s p q r : ℕ} {t t' : Bracketing Unit} {G G' : ℂ ≃ₜ ℂ}

/-- The nodes other than the root are those with fewer letters. -/
theorem mem_tail_iff (ht : size t = k) {x : ℕ × ℕ × ℕ} :
    x ∈ (pieces 0 t).tail ↔ x ∈ pieces 0 t ∧ x.2.1 + x.2.2 < k := by
  refine ⟨fun h => ⟨List.mem_of_mem_tail h, ht ▸ mem_pieces_tail h⟩, fun h => ?_⟩
  exact (eq_root_or_mem_tail h.1).resolve_left fun h' => by omega

/-- A circle of the four-holed sphere of a rotation is a boundary circle of the model or a circle
of the bracketing other than the one between the two nodes; its lowest point goes with it. -/
theorem fourCircle_cases (ht : size t = k) (hA : (s, p + q, r) ∈ pieces 0 t)
    (hB : (s, p, q) ∈ pieces 0 t) {u m : ℕ}
    (hum : u = s ∧ m = p + q + r ∨ u = s ∧ m = p ∨ u = s + p ∧ m = q ∨ u = s + p + q ∧ m = r) :
    (sphere (nodeCentre k u m) (nodeRadius m) ∈ modelCircles k ∧
        nodeCentre k u m - nodeRadius m * Complex.I ∈ modelVertices k) ∨
      ∃ y ∈ (pieces 0 t).tail, y ≠ (s, p, q) ∧
        sphere (nodeCentre k u m) (nodeRadius m) = nodeCircle k y ∧
        nodeCentre k u m - nodeRadius m * Complex.I = nodePoint k y := by
  obtain ⟨hpq, hr, -, he⟩ := mem_pieces hA
  obtain ⟨hp, hq, -, -⟩ := mem_pieces hB
  simp only at hpq hr he hp hq
  have hblock : ∀ v l : ℕ, v + l ≤ k → (v ≠ s ∨ l ≠ p + q) →
      (l = 1 ∨ ∃ y ∈ (pieces 0 t).tail, y.1 = v ∧ y.2.1 + y.2.2 = l) →
      (sphere (nodeCentre k v l) (nodeRadius l) ∈ modelCircles k ∧
          nodeCentre k v l - nodeRadius l * Complex.I ∈ modelVertices k) ∨
        ∃ y ∈ (pieces 0 t).tail, y ≠ (s, p, q) ∧
          sphere (nodeCentre k v l) (nodeRadius l) = nodeCircle k y ∧
          nodeCentre k v l - nodeRadius l * Complex.I = nodePoint k y := by
    rintro v l hv hne (rfl | ⟨y, hy, rfl, rfl⟩)
    · rw [← holeCentre_eq_nodeCentre, nodeRadius_one]
      refine Or.inl ⟨holeCircle_mem_modelCircles (by omega), Or.inr ⟨holeCentre k v,
        mem_holeCentres.2 ⟨v, by omega, rfl⟩, ?_⟩⟩
      push_cast
      ring
    · exact Or.inr ⟨y, hy, fun e => by subst e; simp only at hne; omega, rfl, rfl⟩
  obtain ⟨-, hcA⟩ := exists_child hA
  obtain ⟨haB, hbB⟩ := exists_child hB
  simp only at hcA haB hbB
  rw [show s + (p + q) = s + p + q by omega] at hcA
  rcases hum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases eq_root_or_mem_tail hA with ⟨h1, h2⟩ | h
    · simp only at h1 h2
      rw [h1, h2, ht, nodeCentre_self, zero_sub, ← neg_mul]
      exact Or.inl ⟨mem_modelCircles.2 (Or.inl rfl), Or.inl rfl⟩
    · refine Or.inr ⟨_, h, fun e => ?_, rfl, rfl⟩
      simp only [Prod.mk.injEq] at e
      omega
  · exact hblock _ _ (by omega) (Or.inr (by omega)) haB
  · exact hblock _ _ (by omega) (Or.inr (by omega)) hbB
  · exact hblock _ _ (by omega) (Or.inl (by omega)) hcA

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {Φ : ℂ → S}

omit [FiniteDimensional ℝ E] in
/-- The image of the four-holed sphere of a rotation is a piece of the surface cut along the
curves of the bracketing but one. -/
theorem isCutComponent_four (hΦ : IsParam X k Φ) (ht : size t = k) (hk : 2 ≤ k)
    (hA : (s, p + q, r) ∈ pieces 0 t) (hB : (s, p, q) ∈ pieces 0 t)
    (hG : IsFusionPair k s p q r G G') :
    IsCutComponent I ((fun C => Φ '' C) '' treeCircles t \ {Φ '' nodeCircle k (s, p, q)})
      (Φ '' fourRegion k s p q r) := by
  obtain ⟨hpq, hr, -, he⟩ := mem_pieces hA
  obtain ⟨hp, hq, -, -⟩ := mem_pieces hB
  simp only at hpq hr he hp hq
  have hBt : (s, p, q) ∈ (pieces 0 t).tail :=
    (mem_tail_iff ht).2 ⟨hB, by simp only; omega⟩
  set U := fourRegion k s p q r
  set D := (fun C => Φ '' C) '' treeCircles t \ {Φ '' nodeCircle k (s, p, q)}
  have hUm : U ⊆ modelDisc k :=
    (fourRegion_subset_modelRegion ht hA hB).trans modelRegion_subset_modelDisc
  have hsub : ∀ y ∈ pieces 0 t, nodeRegion k y ⊆ modelDisc k := fun y hy =>
    (nodeRegion_subset_modelRegion ht hy).trans modelRegion_subset_modelDisc
  have hUo : IsOpen U :=
    isOpen_ball.sdiff ((isClosed_closedBall.union isClosed_closedBall).union isClosed_closedBall)
  have hUc : IsPreconnected (Φ '' U) := by
    refine IsPreconnected.image ?_ Φ (hΦ.continuousOn.mono hUm)
    rw [show U = G '' Planar.openHoledDisc 4 Planar.fourHoles from ?_]
    · exact isPreconnected_openHoledDisc_four.image _ G.continuous.continuousOn
    · ext w
      obtain ⟨z, rfl⟩ := G.surjective w
      rw [G.injective.mem_set_image]
      exact hG.mem_fourRegion z
  -- the region of the fewer curves
  set V := ⋃ y ∈ {y | y ∈ pieces 0 t ∧ y ≠ (s, p + q, r) ∧ y ≠ (s, p, q)}, Φ '' nodeRegion k y
  have hregion : (I.boundary S ∪ ⋃₀ D)ᶜ = Φ '' U ∪ V := by
    have h0 := hΦ.region_eq ht hk
    have hBc : Φ '' nodeCircle k (s, p, q) ∈ (fun C => Φ '' C) '' treeCircles t :=
      mem_image_of_mem _ ⟨_, hBt, by rw [ht]⟩
    have hall : ⋃₀ ((fun C => Φ '' C) '' treeCircles t) =
        ⋃₀ D ∪ Φ '' nodeCircle k (s, p, q) := by
      rw [← sUnion_singleton (Φ '' nodeCircle k (s, p, q)), ← sUnion_union]
      simp only [D, union_singleton, insert_sdiff_singleton,
        insert_eq_of_mem hBc]
    have hdisj : Φ '' nodeCircle k (s, p, q) ⊆ (I.boundary S ∪ ⋃₀ D)ᶜ := by
      rintro _ ⟨z, hz, rfl⟩ (hb | ⟨_, ⟨⟨C, hC, rfl⟩, hne⟩, w, hw, e⟩)
      · exact (hΦ.apply_mem_boundary_iff hk (modelRegion_subset_modelDisc
          (nodeCircle_subset_modelRegion ht hBt hz))).1 hb
            (nodeCircle_subset_modelRegion ht hBt hz)
      · obtain ⟨y, hy, rfl⟩ := hC
        rw [ht] at hw hne
        have := hΦ.injOn (modelRegion_subset_modelDisc (nodeCircle_subset_modelRegion ht hy hw))
          (modelRegion_subset_modelDisc (nodeCircle_subset_modelRegion ht hBt hz)) e
        rcases eq_or_ne y (s, p, q) with rfl | hyB
        · exact hne rfl
        · exact disjoint_left.1 (disjoint_nodeCircle (List.mem_of_mem_tail hy) hB hyB) hw
            (this ▸ hz)
    rw [← union_sdiff_cancel hdisj]
    rw [Set.sdiff_eq, ← compl_union, union_assoc, ← hall, h0,
      show U = _ from fourRegion_eq hp hq hr, image_union, image_union]
    ext x
    simp only [V, mem_union, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro (h | ⟨y, hy, h⟩)
      · exact Or.inl (Or.inr h)
      · by_cases h1 : y = (s, p + q, r)
        · exact Or.inl (Or.inl (Or.inl (h1 ▸ h)))
        by_cases h2 : y = (s, p, q)
        · exact Or.inl (Or.inl (Or.inr (h2 ▸ h)))
        exact Or.inr ⟨y, ⟨hy, h1, h2⟩, h⟩
    · rintro (((h | h) | h) | ⟨y, ⟨hy, -⟩, h⟩)
      · exact Or.inr ⟨_, hA, h⟩
      · exact Or.inr ⟨_, hB, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨y, hy, h⟩
  have hp0 : Φ (nodePoint k (s, p, q)) ∈ Φ '' U := by
    refine mem_image_of_mem _ ?_
    rw [show U = _ from fourRegion_eq hp hq hr]
    exact Or.inr (nodePoint_mem_nodeCircle (by simp only; omega))
  refine ⟨_, by rw [hregion]; exact Or.inl hp0, ?_⟩
  rw [hregion]
  refine subset_antisymm (hUc.subset_connectedComponentIn hp0 subset_union_left) ?_
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (hΦ.isOpen_image hUo hUm)
    (isOpen_biUnion fun y hy => hΦ.isOpen_image (isOpen_nodeRegion k y) (hsub y hy.1)) ?_
    (connectedComponentIn_subset _ _) ⟨_, mem_connectedComponentIn (Or.inl hp0), hp0⟩
  simp only [disjoint_left, mem_iUnion₂, mem_ofPred_eq]
  rintro _ ⟨z, hz, rfl⟩ ⟨y, ⟨hy, hyA, hyB⟩, w, hw, e⟩
  exact disjoint_left.1 (disjoint_nodeClosure_fourRegion (k := k) hA hB hy hyA hyB)
    (nodeRegion_subset_nodeClosure (hΦ.injOn (hsub y hy hw) (hUm hz) e ▸ hw)) hz

omit [FiniteDimensional ℝ E] in
/-- The first map of a fusion pair, read in the parametrisation, is a chart of the piece of a
rotation. -/
theorem isPieceChart_four (hΦ : IsParam X k Φ) (ht : size t = k) (hk : 2 ≤ k)
    (hA : (s, p + q, r) ∈ pieces 0 t) (hB : (s, p, q) ∈ pieces 0 t)
    (hG : IsFusionPair k s p q r G G') :
    IsPieceChart X ((fun C => Φ '' C) '' treeCircles t \ {Φ '' nodeCircle k (s, p, q)})
      (Φ '' treePoints t ∪ X.markedPoints) 4 Planar.fourHoles (Φ ∘ G) := by
  obtain ⟨hpq, hr, -, he⟩ := mem_pieces hA
  obtain ⟨hp, hq, -, -⟩ := mem_pieces hB
  simp only at hpq hr he hp hq
  have hBt : (s, p, q) ∈ (pieces 0 t).tail :=
    (mem_tail_iff ht).2 ⟨hB, by simp only; omega⟩
  have hcirc : ∀ C ∈ Planar.circles 4 Planar.fourHoles, G '' C ⊆ modelDisc k ∧
      (G '' C ∈ modelCircles k ∨ ∃ y ∈ (pieces 0 t).tail, y ≠ (s, p, q) ∧
        G '' C = nodeCircle k y) := by
    intro C hC
    obtain ⟨u, m, hum, hC'⟩ : ∃ u m : ℕ, (u = s ∧ m = p + q + r ∨ u = s ∧ m = p ∨
        u = s + p ∧ m = q ∨ u = s + p + q ∧ m = r) ∧
        G '' C = sphere (nodeCentre k u m) (nodeRadius m) := by
      rcases hG.mem_circles C hC with h | h | h | h
      exacts [⟨_, _, Or.inl ⟨rfl, rfl⟩, h⟩, ⟨_, _, Or.inr (Or.inl ⟨rfl, rfl⟩), h⟩,
        ⟨_, _, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), h⟩,
        ⟨_, _, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), h⟩]
    rw [hC']
    rcases fourCircle_cases ht hA hB hum with ⟨h, -⟩ | ⟨y, hy, hne, h, -⟩
    · exact ⟨circle_subset_modelDisc hk h, Or.inl h⟩
    · exact ⟨h ▸ (nodeCircle_subset_modelRegion ht hy).trans modelRegion_subset_modelDisc,
        Or.inr ⟨y, hy, hne, h⟩⟩
  have hopen : MapsTo G (Planar.openHoledDisc 4 Planar.fourHoles) (modelRegion k) := fun z hz =>
    fourRegion_subset_modelRegion ht hA hB ((hG.mem_fourRegion z).2 hz)
  have hmaps : MapsTo G (Planar.holedDisc 4 Planar.fourHoles) (modelDisc k) := fun z hz => by
    by_cases hzo : z ∈ Planar.openHoledDisc 4 Planar.fourHoles
    · exact modelRegion_subset_modelDisc (hopen hzo)
    · obtain ⟨C, hC, hzC⟩ := exists_circle_of_notMem_open hz hzo
      exact (hcirc C hC).1 (mem_image_of_mem _ hzC)
  refine ⟨hΦ.continuousOn.comp G.continuous.continuousOn hmaps,
    hΦ.injOn.comp G.injective.injOn fun z hz => modelRegion_subset_modelDisc (hopen hz), ?_,
    fun z hz => (hΦ.preserves _ (hopen hz)).comp_right (hG.orientation z), fun C hC => ?_, ?_⟩
  · rw [image_comp, show G '' Planar.openHoledDisc 4 Planar.fourHoles = fourRegion k s p q r from
      Set.ext fun w => by
        obtain ⟨z, rfl⟩ := G.surjective w
        rw [G.injective.mem_set_image, hG.mem_fourRegion]]
    exact isCutComponent_four hΦ ht hk hA hB hG
  · obtain ⟨hsub, hC'⟩ := hcirc C hC
    refine ⟨hΦ.injOn.comp G.injective.injOn fun z hz => hsub (mem_image_of_mem _ hz), ?_⟩
    rw [image_comp]
    rcases hC' with h | ⟨y, hy, hne, h⟩
    · exact Or.inr (hΦ.isBoundaryCircle hk h)
    · rw [h]
      refine Or.inl ⟨mem_image_of_mem _ ⟨y, hy, by rw [ht]⟩, fun e => ?_⟩
      have h0 : nodePoint k y ∈ nodeCircle k y :=
        nodePoint_mem_nodeCircle (by have := mem_pieces (List.mem_of_mem_tail hy); omega)
      obtain ⟨w, hw, e'⟩ :=
        (show Φ '' nodeCircle k y = Φ '' nodeCircle k (s, p, q) from e) ▸ mem_image_of_mem Φ h0
      exact disjoint_left.1 (disjoint_nodeCircle (List.mem_of_mem_tail hy) hB hne) h0
        (hΦ.injOn (modelRegion_subset_modelDisc (nodeCircle_subset_modelRegion ht hBt hw))
          (modelRegion_subset_modelDisc (nodeCircle_subset_modelRegion ht hy h0)) e' ▸ hw)
  · intro z hz
    obtain ⟨u, m, hum, hz'⟩ : ∃ u m : ℕ, (u = s ∧ m = p + q + r ∨ u = s ∧ m = p ∨
        u = s + p ∧ m = q ∨ u = s + p + q ∧ m = r) ∧
        G z = nodeCentre k u m - nodeRadius m * Complex.I := by
      rcases hG.mapsTo_vertices hz with h | h | h | h
      exacts [⟨_, _, Or.inl ⟨rfl, rfl⟩, h⟩, ⟨_, _, Or.inr (Or.inl ⟨rfl, rfl⟩), h⟩,
        ⟨_, _, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), h⟩,
        ⟨_, _, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), h⟩]
    rw [Function.comp_apply, hz']
    rcases fourCircle_cases ht hA hB hum with ⟨-, h⟩ | ⟨y, hy, -, -, h⟩
    · exact Or.inr (hΦ.mapsTo_vertices h)
    · exact Or.inl (mem_image_of_mem _ ⟨y, hy, by rw [ht, h]⟩)

/-- The homeomorphism carrying the fused marking to that of the rotated bracketing is isotopic to
the identity. -/
theorem modelIsotopic_fusion (hG : IsFusionPair k s p q r G G') (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hr : 1 ≤ r) (hU : fourRegion k s p q r ⊆ modelRegion k) :
    ModelIsotopic k (G'.symm.trans G) 1 ∧ IsModelHomeo k (G'.symm.trans G) ∧
      ∀ w, w ∉ fourRegion k s p q r → G'.symm.trans G w = w := by
  have hfix : ∀ w, w ∉ fourRegion k s p q r → G'.symm.trans G w = w := fun w hw => by
    obtain ⟨z, rfl⟩ := G.surjective w
    rw [← hG.eq_off z fun h => hw ((hG.mem_fourRegion z).2 h), Homeomorph.trans_apply,
      G'.symm_apply_apply, hG.eq_off z fun h => hw ((hG.mem_fourRegion z).2 h)]
  obtain ⟨hc', hi'⟩ := symm_conj_im_pos hG.map_conj' hG.im_pos'
  refine ⟨?_, ⟨fun z hz => hfix z fun h => not_lt.2 hz (mem_modelRegion.1 (hU h)).1, 1,
    fun i z hz => ?_⟩, hfix⟩
  · let c : Fin 3 → ℝ := ![2 * s + p - k, 2 * (s + p) + q - k, 2 * (s + p + q) + r - k]
    let ρ : Fin 3 → ℝ := ![nodeRadius p, nodeRadius q, nodeRadius r]
    have hmem : ∀ z : ℂ,
        z ∈ fourRegion k s p q r ↔
          ‖z - ((2 * (s : ℝ) + (p + q + r : ℕ) - k : ℝ) : ℂ)‖ < nodeRadius (p + q + r) ∧
            ∀ i, ρ i < ‖z - (c i : ℂ)‖ := fun z => by
      simp [fourRegion, Fin.forall_fin_succ, c, ρ, nodeCentre, dist_eq_norm, and_assoc]
    refine modelIsotopic_one_of_axial (a := 2 * (s : ℝ) + (p + q + r : ℕ) - k)
      (R := nodeRadius (p + q + r)) (c := c) (ρ := ρ) (fun i => ?_)
      (fun z h1 h2 => hU ((hmem z).2 ⟨h1, h2⟩)) (fun z => ?_) (fun z hz => ?_) fun z hz => ?_
    · have key : ∀ u m : ℕ, 1 ≤ m → m < p + q + r → s ≤ u → u + m ≤ s + (p + q + r) →
          |(2 * (u : ℝ) + m - k) - (2 * (s : ℝ) + (p + q + r : ℕ) - k)| + nodeRadius m <
            nodeRadius (p + q + r) := fun u m h1 h2 h3 h4 => by
        have h := norm_nodeCentre_sub_add_lt (k := k) h1 h2 h3 h4
        rw [norm_nodeCentre_sub] at h
        convert h using 3
        ring
      fin_cases i
      · exact key s p hp (by omega) le_rfl (by omega)
      · simpa [c, ρ, add_assoc] using key (s + p) q hq (by omega) (by omega) (by omega)
      · simpa [c, ρ, add_assoc] using key (s + p + q) r hr (by omega) (by omega) (by omega)
    · rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hc', hG.map_conj]
    · exact hG.im_pos _ (hi' z hz)
    · refine hfix z fun h => ?_
      obtain ⟨h1, h2⟩ := (hmem z).1 h
      rcases hz with h' | ⟨i, hi⟩
      · exact absurd h1 (not_lt.2 h')
      · exact absurd (h2 i) (not_lt.2 hi)
  · rw [hfix z fun h => not_lt.2 hz ((mem_modelRegion.1 (hU h)).2 i i.2)]
    simp

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- A point of the circle of a node is not on the image of the circle of another. -/
theorem notMem_image_nodeCircle (hΦ : IsParam X k Φ) (ht : size t = k) {x y : ℕ × ℕ × ℕ}
    (hx : x ∈ (pieces 0 t).tail) (hy : y ∈ (pieces 0 t).tail) (hne : x ≠ y) {z : ℂ}
    (hz : z ∈ nodeCircle k x) : Φ z ∉ Φ '' nodeCircle k y := by
  rintro ⟨w, hw, e⟩
  exact disjoint_left.1 (disjoint_nodeCircle (List.mem_of_mem_tail hx) (List.mem_of_mem_tail hy)
    hne) hz (hΦ.injOn (modelRegion_subset_modelDisc (nodeCircle_subset_modelRegion ht hy hw))
      (modelRegion_subset_modelDisc (nodeCircle_subset_modelRegion ht hx hz)) e ▸ hw)

omit [FiniteDimensional ℝ E] in
/-- **Rotations are fusion moves.**  In one parametrisation a fusion move leads from the marking
of a bracketing to one isotopic to the marking of a bracketing which differs from it by a
rotation. -/
theorem exists_isFusionMove_of_rotates (hΦ : IsParam X k Φ) (hk : 2 ≤ k) (ht : size t = k)
    (hr : t.Rotates t') {M M' : Marking X} (hT : IsTreeMarking X Φ t M)
    (hT' : IsTreeMarking X Φ t' M') :
    ∃ N : Marking X, N.IsStandard ∧ N.toClass = M'.toClass ∧ M.IsFusionMove N := by
  have ht' : size t' = k := by rw [← ht, size, size, hr.word_eq]
  obtain ⟨s, p, q, r, hp, hq, hr', hA, hB, hpieces⟩ := exists_pieces_of_rotates hr 0
  obtain ⟨G, G', hG⟩ := exists_isFusionPair k s hp hq hr'
  obtain ⟨-, -, -, he⟩ := mem_pieces hA
  simp only at he
  have hBt : (s, p, q) ∈ (pieces 0 t).tail :=
    (mem_tail_iff ht).2 ⟨hB, by simp only; omega⟩
  have hU := fourRegion_subset_modelRegion ht hA hB
  obtain ⟨hiso, hg, hfix⟩ := modelIsotopic_fusion hG hp hq hr' hU
  set g := G'.symm.trans G
  have hgG : ∀ z, g (G' z) = G z := fun z => congrArg G (G'.symm_apply_apply z)
  obtain ⟨N, hTN, hN⟩ := exists_isTreeMarking (hΦ.comp_modelHomeo hg) ht' hk
  have hcls : N.toClass = M'.toClass :=
    toClass_eq_of_modelIsotopic hΦ IsModelHomeo.one hiso ht' hTN hT'
  -- the nodes which stay
  have hgU : ∀ A : Set ℂ, Disjoint A (fourRegion k s p q r) → (Φ ∘ g) '' A = Φ '' A :=
    fun A hd => image_congr fun z hz => congrArg Φ (hfix z (disjoint_left.1 hd hz))
  have hsame : ∀ y : ℕ × ℕ × ℕ, y = (s, p + q, r) → nodeCircle k (s, p, q + r) = nodeCircle k y ∧
      nodePoint k (s, p, q + r) = nodePoint k y := by
    rintro y rfl
    simp only [nodeCircle, nodePoint, Nat.add_assoc, and_self]
  have hdisC : ∀ y ∈ (pieces 0 t).tail, y ≠ (s, p, q) →
      Disjoint (nodeCircle k y) (fourRegion k s p q r) := by
    intro y hy hne
    rcases eq_or_ne y (s, p + q, r) with rfl | hyA
    · exact disjoint_left.2 fun z hz hz' => (mem_ball.1 hz'.1).ne hz
    · obtain ⟨hy1, hy2, -, -⟩ := mem_pieces (List.mem_of_mem_tail hy)
      exact (disjoint_nodeClosure_fourRegion hA hB (List.mem_of_mem_tail hy) hyA hne).mono_left
        (nodeCircle_subset_nodeClosure hy1 hy2)
  have hold : ∀ x ∈ (pieces 0 t').tail, x = (s + p, q, r) ∨ ∃ y ∈ (pieces 0 t).tail,
      y ≠ (s, p, q) ∧ nodeCircle k x = nodeCircle k y ∧ nodePoint k x = nodePoint k y := by
    intro x hx
    obtain ⟨hx', hlt⟩ := (mem_tail_iff ht').1 hx
    rcases (hpieces x).1 hx' with rfl | rfl | ⟨h, h1, h2⟩
    · refine Or.inr ⟨(s, p + q, r), (mem_tail_iff ht).2 ⟨hA, by simp only at hlt ⊢; omega⟩, ?_,
        hsame _ rfl⟩
      simp only [ne_eq, Prod.mk.injEq]
      omega
    · exact Or.inl rfl
    · exact Or.inr ⟨x, (mem_tail_iff ht).2 ⟨h, hlt⟩, h2, rfl, rfl⟩
  have hnew : (s + p, q, r) ∈ (pieces 0 t').tail :=
    (mem_tail_iff ht').2 ⟨(hpieces _).2 (Or.inr (Or.inl rfl)), by simp only; omega⟩
  have hkeep : ∀ y ∈ (pieces 0 t).tail, y ≠ (s, p, q) → ∃ x ∈ (pieces 0 t').tail,
      nodeCircle k x = nodeCircle k y ∧ nodePoint k x = nodePoint k y := by
    intro y hy hne
    obtain ⟨hy', hlt⟩ := (mem_tail_iff ht).1 hy
    rcases eq_or_ne y (s, p + q, r) with rfl | hyA
    · exact ⟨(s, p, q + r), (mem_tail_iff ht').2
        ⟨(hpieces _).2 (Or.inl rfl), by simp only at hlt ⊢; omega⟩, hsame _ rfl⟩
    · exact ⟨y, (mem_tail_iff ht').2 ⟨(hpieces _).2 (Or.inr (Or.inr ⟨hy', hyA, hne⟩)), hlt⟩,
        rfl, rfl⟩
  have hpt : ∀ {u : Bracketing Unit} {y}, y ∈ (pieces 0 u).tail →
      nodePoint k y ∈ nodeCircle k y := fun hy => nodePoint_mem_nodeCircle
    (by have := mem_pieces (List.mem_of_mem_tail hy); omega)
  -- the seams which meet the four-holed sphere
  have hseam : ∀ x ∈ pieces 0 t, ∀ A ∈ nodeSeams k x,
      ((Φ '' A ∩ Φ '' fourRegion k s p q r).Nonempty ↔ x = (s, p + q, r) ∨ x = (s, p, q)) := by
    intro x hx A hA'
    obtain ⟨hx1, hx2, -, -⟩ := mem_pieces hx
    have hAn := nodeSeam_subset hx1 hx2 hA'
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, w, hw, e⟩
      have hwz : w = z := hΦ.injOn (modelRegion_subset_modelDisc (hU hw))
        (nodeClosure_subset_modelDisc ht hx (hAn hz)) e
      by_contra h
      rw [not_or] at h
      exact disjoint_left.1 (disjoint_nodeClosure_fourRegion hA hB hx h.1 h.2) (hAn hz)
        (hwz ▸ hw)
    · intro h
      obtain ⟨B, hB', rfl⟩ := hA'
      obtain ⟨-, z, hzB, hz⟩ := PantsModel.seams_subset Planar.isPantsSeams_standardSeams hB'
      refine ⟨Φ (nodeMap k x.1 x.2.1 x.2.2 z), mem_image_of_mem _ (mem_image_of_mem _ hzB),
        mem_image_of_mem _ ?_⟩
      have := (nodeMap_mem_nodeRegion (k := k) (s := x.1) hx1 hx2).2 (PantsModel.inner_eq ▸ hz)
      rw [fourRegion_eq hp hq hr']
      rcases h with rfl | rfl
      · exact Or.inl (Or.inl this)
      · exact Or.inl (Or.inr this)
  have hφU : (Φ ∘ G) '' Planar.openHoledDisc 4 Planar.fourHoles = Φ '' fourRegion k s p q r := by
    rw [image_comp]
    refine congrArg _ (Set.ext fun w => ?_)
    obtain ⟨z, rfl⟩ := G.surjective w
    rw [G.injective.mem_set_image, hG.mem_fourRegion]
  have hmove : M.IsFusionMove N := by
    refine ⟨Φ '' nodeCircle k (s, p, q), ?_, Φ ∘ G, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hT.curves_eq]
      exact mem_image_of_mem _ ⟨_, hBt, by rw [ht]⟩
    · rw [hT.curves_eq, hT.points_eq]
      exact isPieceChart_four hΦ ht hk hA hB hG
    · rw [image_comp, hG.curve]
    · rw [hT.points_eq, Function.comp_apply, hG.point]
      exact mem_image_of_mem _ ⟨_, hBt, by rw [ht]⟩
    · rw [hφU]
      ext A
      simp only [seamsIn, hT.seams_eq, treeSeams, ht, mem_ofPred_eq, mem_image, mem_iUnion₂]
      constructor
      · rintro ⟨⟨A, ⟨x, hx, hA'⟩, rfl⟩, hne⟩
        have hA'' : A ∈ (fun A => G '' A) '' Planar.fusionSeams := by
          rw [hG.seams]
          rcases (hseam x hx A hA').1 hne with rfl | rfl
          · exact Or.inl hA'
          · exact Or.inr hA'
        obtain ⟨σ, hσ, rfl⟩ := hA''
        exact ⟨σ, hσ, image_comp _ _ _⟩
      · rintro ⟨σ, hσ, rfl⟩
        have hA' : G '' σ ∈ nodeSeams k (s, p + q, r) ∪ nodeSeams k (s, p, q) :=
          hG.seams ▸ mem_image_of_mem _ hσ
        rw [image_comp]
        rcases hA' with h | h
        · exact ⟨⟨_, ⟨_, hA, h⟩, rfl⟩, (hseam _ hA _ h).2 (Or.inl rfl)⟩
        · exact ⟨⟨_, ⟨_, hB, h⟩, rfl⟩, (hseam _ hB _ h).2 (Or.inr rfl)⟩
    · rw [hTN.curves_eq, hT.curves_eq, image_comp]
      simp only [treeCircles, ht, ht']
      have hB' : (Φ ∘ g) '' nodeCircle k (s + p, q, r) =
          Φ '' (G '' (Planar.mirror '' Planar.fusionCurve)) := by
        rw [← hG.mirror_curve]
        simp only [image_image, Function.comp_apply, hgG]
      ext C
      simp only [mem_image, mem_insert_iff, mem_sdiff, mem_singleton_iff, mem_ofPred_eq,
        exists_exists_and_eq_and]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases hold x hx with rfl | ⟨y, hy, hne, hc, -⟩
        · exact Or.inl hB'
        · rw [hc, hgU _ (hdisC y hy hne)]
          exact Or.inr ⟨⟨y, hy, rfl⟩, fun e => notMem_image_nodeCircle hΦ ht hy hBt hne (hpt hy)
            (e ▸ mem_image_of_mem _ (hpt hy))⟩
      · rintro (rfl | ⟨⟨y, hy, rfl⟩, hne⟩)
        · exact ⟨_, hnew, hB'⟩
        · have hne' : y ≠ (s, p, q) := fun e => hne (by rw [e])
          obtain ⟨x, hx, hc, -⟩ := hkeep y hy hne'
          exact ⟨x, hx, by rw [hc, hgU _ (hdisC y hy hne')]⟩
    · rw [hTN.points_eq, hT.points_eq]
      simp only [treePoints, ht, ht']
      have hB' : (Φ ∘ g) (nodePoint k (s + p, q, r)) =
          (Φ ∘ G) (Planar.mirror Planar.fusionPoint) := by
        rw [← hG.mirror_point, Function.comp_apply, Function.comp_apply, hgG]
      ext P
      simp only [mem_image, mem_insert_iff, mem_sdiff, mem_ofPred_eq, exists_exists_and_eq_and]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases hold x hx with rfl | ⟨y, hy, hne, -, hc⟩
        · exact Or.inl hB'
        · rw [hc, Function.comp_apply, hfix _ (disjoint_left.1 (hdisC y hy hne) (hpt hy))]
          exact Or.inr ⟨⟨y, hy, rfl⟩, notMem_image_nodeCircle hΦ ht hy hBt hne (hpt hy)⟩
      · rintro (rfl | ⟨⟨y, hy, rfl⟩, hne⟩)
        · exact ⟨_, hnew, hB'⟩
        · have hne' : y ≠ (s, p, q) := fun e =>
            hne (mem_image_of_mem _ (by subst e; exact hpt hy))
          obtain ⟨x, hx, -, hc⟩ := hkeep y hy hne'
          exact ⟨x, hx, by
            rw [hc, Function.comp_apply, hfix _ (disjoint_left.1 (hdisC y hy hne') (hpt hy))]⟩
    · rw [hφU]
      have hdis : ∀ x ∈ pieces 0 t, x ≠ (s, p + q, r) → x ≠ (s, p, q) → ∀ A ∈ nodeSeams k x,
          (Φ ∘ g) '' A = Φ '' A := fun x hx h1 h2 A hA' => by
        obtain ⟨hx1, hx2, -, -⟩ := mem_pieces hx
        exact hgU A ((disjoint_nodeClosure_fourRegion hA hB hx h1 h2).mono_left
          (nodeSeam_subset hx1 hx2 hA'))
      have hmir : ∀ σ : Set ℂ, (Φ ∘ g) '' (G' '' (Planar.mirror '' σ)) =
          (Φ ∘ G) '' (Planar.mirror '' σ) := fun σ => by
        simp only [image_image, Function.comp_apply, hgG]
      ext A
      simp only [seamsIn, hTN.seams_eq, hT.seams_eq, treeSeams, ht, ht', mem_union, mem_sdiff,
        mem_image, mem_iUnion₂, mem_ofPred_eq]
      constructor
      · rintro ⟨A, ⟨x, hx, hA'⟩, rfl⟩
        have hM2 : A ∈ nodeSeams k (s, p, q + r) ∪ nodeSeams k (s + p, q, r) →
            ∃ σ ∈ Planar.fusionSeams, (Φ ∘ G) '' (Planar.mirror '' σ) = (Φ ∘ g) '' A := fun h => by
          rw [← hG.mirror_seams] at h
          obtain ⟨σ, hσ, rfl⟩ := h
          exact ⟨σ, hσ, (hmir σ).symm⟩
        rcases (hpieces x).1 hx with rfl | rfl | ⟨h, h1, h2⟩
        · exact Or.inr (hM2 (Or.inl hA'))
        · exact Or.inr (hM2 (Or.inr hA'))
        · rw [hdis x h h1 h2 A hA']
          exact Or.inl ⟨⟨A, ⟨x, h, hA'⟩, rfl⟩,
            fun h3 => ((hseam x h A hA').1 h3.2).elim h1 h2⟩
      · rintro (⟨⟨A, ⟨x, hx, hA'⟩, rfl⟩, hnot⟩ | ⟨σ, hσ, rfl⟩)
        · have h : x ≠ (s, p + q, r) ∧ x ≠ (s, p, q) := not_or.1 fun h =>
            hnot ⟨⟨A, ⟨x, hx, hA'⟩, rfl⟩, (hseam x hx A hA').2 h⟩
          exact ⟨A, ⟨x, (hpieces x).2 (Or.inr (Or.inr ⟨hx, h⟩)), hA'⟩, hdis x hx h.1 h.2 A hA'⟩
        · have h : G' '' (Planar.mirror '' σ) ∈
              nodeSeams k (s, p, q + r) ∪ nodeSeams k (s + p, q, r) :=
            hG.mirror_seams ▸ mem_image_of_mem (fun A => G' '' (Planar.mirror '' A)) hσ
          rcases h with h | h
          · exact ⟨_, ⟨_, (hpieces _).2 (Or.inl rfl), h⟩, hmir σ⟩
          · exact ⟨_, ⟨_, (hpieces _).2 (Or.inr (Or.inl rfl)), h⟩, hmir σ⟩
  exact ⟨N, hN, hcls, hmove⟩

/-- In one parametrisation the markings of two bracketings which differ by a rotation lie in one
component of the graph of moves. -/
theorem treeConnected_of_rotates (hΦ : IsParam X k Φ) (hk : 2 ≤ k) (ht : size t = k)
    (hr : t.Rotates t') : TreeConnected X Φ t Φ t' := by
  intro M M' hM hM' hT hT'
  obtain ⟨N, -, hcls, hmove⟩ := exists_isFusionMove_of_rotates hΦ hk ht hr hT hT'
  by_cases e : stdVertex M hM = stdVertex M' hM'
  · rw [e]
  · refine SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨e, Or.inl ?_⟩)
    exact ⟨M, N, rfl, hcls, Or.inr (Or.inr hmove)⟩

end BordismPresentation.GenusZero
