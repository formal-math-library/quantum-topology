/-
Moves between markings of bracketings inside pieces.
-/
import Canon.BordismPresentation.GenusZero.Proofs.HoleTwist
import Canon.Lemmas.AdditionalLemmas.Lego.BlockWords
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Edges
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.ModelCharts
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Transport
import Canon.Lemmas.AdditionalLemmas.Lego.SmallTrees

/-!
# Moves between markings of bracketings

Rotations of a bracketing are moves inside a sphere with four holes, and half twists and twists of two
neighbouring holes which form a node are moves inside this node.

## Main results

* `AdditionalLemmas.Lego.IsFlip.joins`: rotations.
* `AdditionalLemmas.Lego.joins_letter`: half twists and twists.
-/

open scoped Manifold ContDiff Topology
open Metric Set BordismPresentation BordismPresentation.GenusZero BordismPresentation.Markings
  BordismPresentation.FlagWalks Surface

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {k s p q r : ℕ} {Ψ : ℂ → S} {t t' : Bracketing Unit} {M M' : Marking X}

/-- In one parametrisation the class of the marking determines the bracketing. -/
theorem bracketing_eq (hΨ : IsParam X k Ψ) (hk : 2 ≤ k) (ht : size t = k) (ht' : size t' = k)
    (e : cls (treeStd hΨ hk ht) = cls (treeStd hΨ hk ht')) : t = t' := by
  have h {u} (hu : size u = k) : IsTreeMarking X (Ψ ∘ wordHomeo k 1) u (treeStd hΨ hk hu).1 := by
    rw [map_one]
    exact isTreeMarking_treeStd hΨ hk hu
  exact bracketing_eq_of_toClass_eq hΨ hk ht ht' (h ht) (h ht') (congrArg Subtype.val e)

/-- Rotations are fusions. -/
theorem leads_of_rotates (hΨ : IsParam X k Ψ) (hk : 2 ≤ k) (ht : size t = k) (ht' : size t' = k)
    (h : t.Rotates t') :
    (Letter.fwd .fusion).Leads (cls (treeStd hΨ hk ht)) (cls (treeStd hΨ hk ht')) :=
  let ⟨N, _, hN, h⟩ := exists_isFusionMove_of_rotates hΨ hk ht h (isTreeMarking_treeStd hΨ hk ht)
    (isTreeMarking_treeStd hΨ hk ht')
  ⟨_, N, rfl, hN, h⟩

/-- Rotations change the bracketing. -/
theorem IsFlip.ne (h : IsFlip k t t' s p q r) : t ≠ t' := by
  rintro rfl
  obtain ⟨hp, hq, hr, -⟩ := h.one_le
  rcases (h.mem_iff _).1 h.lower with e | e | ⟨-, -, e⟩
  · simp only [Prod.mk.injEq] at e
    omega
  · simp only [Prod.mk.injEq] at e
    omega
  · exact e rfl

/-- The standard sphere with four holes. -/
theorem isOfType_sphere4 : IsOfType FusionWitness.Sphere4 0 4 0 := by
  have hc : Planar.fourHoles.card = 3 := by
    norm_num [Planar.fourHoles, Finset.card_insert_of_notMem]
  have h := isOfType_holedDisc (R := 4) (a := Planar.fourHoles) (by norm_num) (fun z hz => ?_)
    fun z hz w hw hne => ?_
  · rwa [← FusionWitness.carrier_eq, hc] at h
  · simp only [Planar.fourHoles, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> norm_num
  · simp only [Planar.fourHoles, Finset.mem_insert, Finset.mem_singleton] at hz hw
    rcases hz with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
      first | exact absurd rfl hne | norm_num

/-- **Parametrisations of the model of a rotation.** -/
theorem IsFlip.exists_param (h : IsFlip k t t' s p q r) (hΨ : IsParam X k Ψ) (hk : 2 ≤ k)
    (hM : IsTreeMarking X Ψ t M) {π : FusionWitness.Sphere4 → S}
    (hπ : IsInnerModel FusionWitness.eSurface M (Ψ '' fourRegion k s p q r) π) :
    ∃ (e : ℂ ≃ₜ ℂ) (Φ : ℂ → FusionWitness.Sphere4), IsModelChart k 3 (fourRegion k s p q r) e ∧
      IsParam FusionWitness.eSurface 3 Φ ∧ ∀ z ∈ modelDisc 3, π (Φ z) = Ψ (e z) := by
  obtain ⟨hp, hq, hr, -⟩ := h.one_le
  obtain ⟨G, G', hG⟩ := exists_isFusionPair k s hp hq hr
  obtain ⟨e, he, hv⟩ := exists_isModelChart_four hG (fourRegion_subset_modelRegion h.size_eq h.upper
    h.lower)
  obtain ⟨Φ, hΦ, hΦe⟩ := he.exists_isParam hΨ hπ isOfType_sphere4 (by norm_num) fun v hv' => by
    obtain ⟨w, hw, e'⟩ := hv hv'
    exact e' ▸ hM.points_eq ▸ (isPieceChart_four hΨ h.size_eq hk h.upper h.lower hG).2.2.2.2.2 hw
  exact ⟨e, Φ, he, hΦ, hΦe⟩

/-- **The model of a rotation.** -/
theorem IsFlip.exists_model (h : IsFlip k t t' s p q r) (hΨ : IsParam X k Ψ) (hk : 2 ≤ k)
    (hM : IsTreeMarking X Ψ t M) :
    ∃ (e : ℂ ≃ₜ ℂ) (π : FusionWitness.Sphere4 → S) (Φ : ℂ → FusionWitness.Sphere4),
      IsModelChart k 3 (fourRegion k s p q r) e ∧
        IsInnerModel FusionWitness.eSurface M (Ψ '' fourRegion k s p q r) π ∧
          IsParam FusionWitness.eSurface 3 Φ ∧ ∀ z ∈ modelDisc 3, π (Φ z) = Ψ (e z) := by
  obtain ⟨hp, hq, hr, -⟩ := h.one_le
  obtain ⟨G, G', hG⟩ := exists_isFusionPair k s hp hq hr
  have hφ := isPieceChart_four hΨ h.size_eq hk h.upper h.lower hG
  rw [← hM.curves_eq, ← hM.points_eq, ← outer_of_isPieceChart (h.isCutComponent hΨ hk hM)
    h.curve_subset] at hφ
  have hπ := isInnerModel_of_pieceChart hφ (U := Ψ '' fourRegion k s p q r) (by
    rw [image_comp, show G '' Planar.openHoledDisc 4 Planar.fourHoles = fourRegion k s p q r from
      Set.ext fun w => by
        obtain ⟨z, rfl⟩ := G.surjective w
        rw [G.injective.mem_set_image, hG.mem_fourRegion]])
  obtain ⟨e, Φ, he, hΦ, hΦe⟩ := h.exists_param hΨ hk hM hπ
  exact ⟨e, _, Φ, he, hπ, hΦ, hΦe⟩

/-- **Lifts of rotations.**  In a model of the sphere with four holes the two markings are those of
two bracketings of three letters, up to isotopy. -/
theorem IsFlip.exists_lifts (h : IsFlip k t t' s p q r) (hΨ : IsParam X k Ψ) (hk : 2 ≤ k)
    {e : ℂ ≃ₜ ℂ} (he : IsModelChart k 3 (fourRegion k s p q r) e)
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y] [IsManifold (𝓡∂ 2) ∞ Y]
    [T2Space Y] {Z : ESurface (𝓡∂ 2) Y} {π : Y → S} {Φ : ℂ → Y} (hΦ : IsParam Z 3 Φ)
    (hΦe : ∀ z ∈ modelDisc 3, π (Φ z) = Ψ (e z)) {M : StandardMarking X}
    (hπ : IsInnerModel Z M.1 (Ψ '' fourRegion k s p q r) π)
    (hM : Marking.AgreeOutside (Ψ '' fourRegion k s p q r) M.1 (treeStd hΨ hk h.size_eq).1) :
    ∃ (R R' : StandardMarking Z) (u u' : Bracketing Unit) (hu : size u = 3) (hu' : size u' = 3),
      u ≠ u' ∧ pushStd hπ M.2 R = treeStd hΨ hk h.size_eq ∧
        pushStd hπ M.2 R' = treeStd hΨ hk h.size_eq' ∧
          cls R = cls (treeStd hΦ (by norm_num) hu) ∧ cls R' = cls (treeStd hΦ (by norm_num) hu') := by
  have hag := h.agreeOutside hΨ hk (isTreeMarking_treeStd hΨ hk h.size_eq)
    (isTreeMarking_treeStd hΨ hk h.size_eq')
  obtain ⟨R, u, hu, h1, h2⟩ := he.exists_lift (by norm_num) hΨ hΦ hΦe hπ hk h.size_eq hM
  obtain ⟨R', u', hu', h1', h2'⟩ := he.exists_lift (by norm_num) hΨ hΦ hΦe hπ hk h.size_eq'
    (agreeOutside_trans hM hag)
  refine ⟨R, R', u, u', hu, hu', ?_, h1, h1', h2, h2'⟩
  rintro rfl
  refine h.ne (bracketing_eq hΨ hk h.size_eq h.size_eq' ?_)
  rw [← h1, ← h1']
  exact congrArg (pushClass hπ M.2) (h2.trans h2'.symm)

/-- **Rotations are moves** inside the sphere with four holes. -/
theorem IsFlip.joins {Γ : Type*} [Group Γ] {θ : StandardMarkingClass X → StandardMarkingClass X → Γ}
    (hθ : IsFlat θ) (h : IsFlip k t t' s p q r) (hΨ : IsParam X k Ψ) (hk : 2 ≤ k) :
    Joins θ (Ψ '' fourRegion k s p q r) (treeStd hΨ hk h.size_eq) (treeStd hΨ hk h.size_eq')
      (θ (cls (treeStd hΨ hk h.size_eq)) (cls (treeStd hΨ hk h.size_eq'))) := by
  obtain ⟨e, π, Φ, he, hπ, hΦ, hΦe⟩ := h.exists_model hΨ hk (isTreeMarking_treeStd hΨ hk h.size_eq)
  obtain ⟨R, R', u, u', hu, hu', hne, h1, h1', h2, h2'⟩ := h.exists_lifts hΨ hk he hΦ hΦe
    (M := treeStd hΨ hk h.size_eq) hπ (agreeOutside_refl hπ.isAdapted)
  rw [← h1, ← h1']
  refine .of_near hθ (h.isMovePiece hΨ hk) hπ _ ?_
  rw [h2, h2']
  exact (rotates_of_ne hu hu' hne).elim (fun h => near_of_leads (leads_of_rotates hΦ _ hu hu' h))
    fun h => (near_of_leads (leads_of_rotates hΦ _ hu' hu h)).imp Eq.symm SimpleGraph.Adj.symm

/-! ### Letters -/

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- Homeomorphisms of the surface carry markings of bracketings to such. -/
theorem isImage_of_eqOn {Ψ' : ℂ → S} (ht : size t = k) {h : S ≃ₜ S}
    (hh : ∀ z ∈ modelDisc k, h (Ψ' z) = Ψ z) (hM : IsTreeMarking X Ψ' t M)
    (hM' : IsTreeMarking X Ψ t M') : Marking.IsImage h M M' := by
  obtain ⟨hC, hp⟩ := treeCircles_points_subset ht
  have himg {A : Set ℂ} (hA : A ⊆ modelDisc k) : Ψ '' A = h '' (Ψ' '' A) := by
    rw [image_image]
    exact image_congr fun z hz => (hh z (hA hz)).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hM'.curves_eq, hM.curves_eq, image_image]
    exact image_congr fun C h => himg (hC C h)
  · rw [hM'.points_eq, hM.points_eq, himg hp]
  · rw [hM'.seams_eq, hM.seams_eq, image_image]
    exact image_congr fun A hA => himg (ht ▸ treeSeam_subset hA)

/-- **Half twists and twists of the holes are moves.** -/
theorem near_letter (hΨ : IsParam X k Ψ) (hk : 2 ≤ k) (ht : size t = k) (a : Fin (k - 1) ⊕ Fin k)
    (ha : ∀ i, a = .inl i → ((i : ℕ), 1, 1) ∈ pieces 0 t) :
    Near (Surface.legoGraph X)
      (cls (treeStd (hΨ.comp_modelHomeo (isModelHomeo_wordHomeo hk (.of a))) hk ht))
      (cls (treeStd hΨ hk ht)) := by
  have hM := isTreeMarking_treeStd hΨ hk ht
  have hM' := isTreeMarking_treeStd (hΨ.comp_modelHomeo (isModelHomeo_wordHomeo hk (.of a))) hk ht
  rcases a with i | j
  · have hi : (i : ℕ) + 1 < k := by omega
    obtain ⟨M₁, hT₁, -⟩ := exists_isTreeMarking (hΨ.comp_modelHomeo (isModelHomeo_nodeTwist hi)) ht hk
    refine near_of_leads (l := .fwd .braiding) ⟨M₁, _, ?_, rfl, hM.isBraidingMove hT₁ hΨ hk ht (ha i rfl)⟩
    refine toClass_eq_of_modelIsotopic hΨ (isModelHomeo_wordHomeo hk _) ?_ ht hT₁ hM'
    rw [show wordHomeo k (.of (.inl i)) = adjacentTwist k i from FreeGroup.lift_apply_of]
    exact modelIsotopic_nodeTwist hi ht (ha i rfl)
  · obtain ⟨h, hh, c, d, hd, hcd, htw⟩ := exists_isLeftDehnTwist_holeTwist hΨ hk j.2
    refine near_of_leads (l := .fwd .twist) ⟨_, _, rfl, rfl, c, h, .inr ⟨d, hd, hcd⟩, htw,
      isImage_of_eqOn ht (fun z hz => ?_) hM' hM⟩
    rw [show wordHomeo k (.of (.inr j)) = holeTwist k j from FreeGroup.lift_apply_of]
    exact (hh _ (turn_mem_modelDisc hk j.2 _ hz)).trans (congrArg Ψ ((holeTwist k j).symm_apply_apply z))

/-- The marking of a bracketing in the parametrisation changed by a word. -/
def wordStd (hΨ : IsParam X k Ψ) (hk : 2 ≤ k) (w : FreeGroup (Fin (k - 1) ⊕ Fin k))
    (ht : size t = k) : StandardMarking X :=
  treeStd (hΨ.comp_modelHomeo (isModelHomeo_wordHomeo hk w)) hk ht

omit [FiniteDimensional ℝ E] in
/-- Equal parametrisations give equal markings. -/
theorem treeStd_congr {Ψ' : ℂ → S} (hΨ : IsParam X k Ψ) (hΨ' : IsParam X k Ψ') (hk : 2 ≤ k)
    (ht : size t = k) (h : Ψ = Ψ') : treeStd hΨ hk ht = treeStd hΨ' hk ht := by
  subst h
  rfl

omit [FiniteDimensional ℝ E] in
/-- The empty word changes nothing. -/
theorem wordStd_one (hΨ : IsParam X k Ψ) (hk : 2 ≤ k) (ht : size t = k) :
    wordStd hΨ hk 1 ht = treeStd hΨ hk ht :=
  treeStd_congr _ _ _ _ (by rw [map_one]; rfl)

omit [FiniteDimensional ℝ E] in
/-- Words in succession. -/
theorem wordStd_mul (hΨ : IsParam X k Ψ) (hk : 2 ≤ k) (v w : FreeGroup (Fin (k - 1) ⊕ Fin k))
    (ht : size t = k) : wordStd hΨ hk (v * w) ht =
      wordStd (hΨ.comp_modelHomeo (isModelHomeo_wordHomeo hk v)) hk w ht :=
  treeStd_congr _ _ _ _ (by rw [map_mul]; rfl)

/-- **The classes of markings of bracketings** are given by a framed braid and a bracketing. -/
theorem cls_wordStd_eq_iff (hΨ : IsParam X k Ψ) (hk : 2 ≤ k) {v w : FreeGroup (Fin (k - 1) ⊕ Fin k)}
    (ht : size t = k) (ht' : size t' = k) : cls (wordStd hΨ hk v ht) = cls (wordStd hΨ hk w ht') ↔
      framedBraid k v = framedBraid k w ∧ t = t' := by
  have h (u) {r} (hr : size r = k) := isTreeMarking_treeStd
    (hΨ.comp_modelHomeo (isModelHomeo_wordHomeo hk u)) hk hr
  refine ⟨fun e => ⟨framedBraid_eq_of_toClass_eq hΨ hk ht ht' (h v ht) (h w ht')
    (congrArg Subtype.val e), bracketing_eq_of_toClass_eq hΨ hk ht ht' (h v ht) (h w ht')
      (congrArg Subtype.val e)⟩, ?_⟩
  rintro ⟨e, rfl⟩
  exact Subtype.ext (toClass_eq_of_modelIsotopic hΨ (isModelHomeo_wordHomeo hk w)
    ((modelIsotopic_wordHomeo_iff hk).2 e) ht (h v ht) (h w ht))

/-! ### Blocks of holes -/

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
  [IsManifold (𝓡∂ 2) ∞ Y] [T2Space Y] {Z : ESurface (𝓡∂ 2) Y} {π : Y → S} {Φ : ℂ → Y}

omit [T2Space S] in
/-- **Models of blocks of holes.** -/
theorem exists_blockParam (hΨ : IsParam X k Ψ) (ht : size t = k) (hx : (s, p, q) ∈ pieces 0 t)
    (hm : p + q = m) (hM : IsTreeMarking X Ψ t M) (hs : s + m ≤ k)
    (hπ : IsInnerModel Z M (Ψ '' blockRegion k s m) π) (hY : IsOfType Y 0 (m + 1) 0) :
    ∃ Φ : ℂ → Y, IsParam Z m Φ ∧ ∀ z ∈ modelDisc m, π (Φ z) = Ψ (nodeCentre k s m + z) := by
  obtain ⟨hp, hq, -⟩ := mem_pieces hx
  simp only at hp hq
  refine (isModelChart_add (by omega) hs).exists_isParam hΨ hπ hY (by omega) ?_
  subst hm ht
  rintro _ (rfl | ⟨a, ha, rfl⟩)
  · rcases eq_root_or_mem_tail hx with ⟨rfl, h⟩ | h
    · refine .inr (hΨ.mapsTo_vertices (.inl ?_))
      simp only at h
      rw [h, nodeCentre_self]
      exact zero_add _
    · refine .inl (hM.points_eq.symm.subset (mem_image_of_mem _ ⟨_, h, ?_⟩))
      rw [neg_mul, nodePoint, sub_eq_add_neg]
      rfl
  · obtain ⟨i, hi, rfl⟩ := mem_holeCentres.1 ha
    refine .inr (hΨ.mapsTo_vertices (.inr ⟨_, mem_holeCentres.2 ⟨s + i, by omega, rfl⟩, ?_⟩))
    simp only [Homeomorph.coe_addLeft, GenusZero.holeCentre, nodeCentre]
    push_cast
    ring

/-- Markings changed by a word in the half twists and twists of the block come from markings of the
model which are changed by this word. -/
theorem exists_lift_word (hΨ : IsParam X k Ψ) (hk : 2 ≤ k) (hm : 2 ≤ m) (hs : s + m ≤ k)
    (hΦ : IsParam Z m Φ) (hΦe : ∀ z ∈ modelDisc m, π (Φ z) = Ψ (nodeCentre k s m + z)) {U : Set S}
    {M : StandardMarking X} (hπ : IsInnerModel Z M.1 U π) (ht : size t = k)
    (w : FreeGroup (Fin (m - 1) ⊕ Fin m))
    (hM : Marking.AgreeOutside U M.1 (wordStd hΨ hk (blockWord hs w) ht).1) :
    ∃ (R : StandardMarking Z) (u : Bracketing Unit) (hu : size u = m),
      pushStd hπ M.2 R = wordStd hΨ hk (blockWord hs w) ht ∧ cls R = cls (wordStd hΦ hm w hu) := by
  refine (isModelChart_add (by omega) hs).exists_lift hm _
    (hΦ.comp_modelHomeo (isModelHomeo_wordHomeo hm w)) (fun z hz => ?_) hπ hk ht hM
  refine (hΦe _ (((isModelHomeo_wordHomeo hm w).mem_modelDisc_iff z).2 hz)).trans (congrArg Ψ ?_)
  exact (wordHomeo_blockWord hs w z).symm

/-- The bracketing of two letters. -/
def pairTree : Bracketing Unit :=
  .join (.leaf ()) (.leaf ())

theorem size_pairTree : size pairTree = 2 :=
  rfl

omit [FiniteDimensional ℝ E] in
/-- Words in two neighbouring holes change a marking only in their node. -/
theorem agreeOutside_wordPair {i : ℕ} (hΨ : IsParam X k Ψ) (hk : 2 ≤ k) (ht : size t = k)
    (hi : (i, 1, 1) ∈ pieces 0 t) (hik : i + 2 ≤ k) (w : FreeGroup (Fin (2 - 1) ⊕ Fin 2)) :
    Marking.AgreeOutside (Ψ '' nodeRegion k (i, 1, 1)) (treeStd hΨ hk ht).1
      (wordStd hΨ hk (blockWord hik w) ht).1 :=
  agreeOutside_pair hΨ hk ht hi (isModelHomeo_wordHomeo hk (blockWord hik w))
    (fun _ hz => wordHomeo_blockWord_of_notMem le_rfl hik w hz) (isTreeMarking_treeStd hΨ hk ht)
      (isTreeMarking_treeStd _ hk ht)

/-- **The model of two neighbouring holes** which form a node. -/
theorem exists_pairModel {g n i : ℕ} (hS : IsOfType S g n 0) (hΨ : IsParam X k Ψ) (hk : 2 ≤ k)
    (ht : size t = k) (hi : (i, 1, 1) ∈ pieces 0 t) (hik : i + 2 ≤ k) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanHalfSpace 2) Y)
      (_ : IsManifold (𝓡∂ 2) ∞ Y) (_ : T2Space Y) (Z : ESurface (𝓡∂ 2) Y) (π : Y → S) (Φ : ℂ → Y)
      (hπ : IsInnerModel Z (treeStd hΨ hk ht).1 (Ψ '' nodeRegion k (i, 1, 1)) π)
      (hΦ : IsParam Z 2 Φ), Marking.IsMovePiece (Ψ '' nodeRegion k (i, 1, 1)) ∧
        ∀ w, ∃ R : StandardMarking Z,
          pushStd hπ (treeStd hΨ hk ht).2 R = wordStd hΨ hk (blockWord hik w) ht ∧
            cls R = cls (wordStd hΦ le_rfl w size_pairTree) := by
  have hM := isTreeMarking_treeStd hΨ hk ht
  have hP := isPants_node hΨ hk ht hi
  obtain ⟨Y, _, _, _, Z, π, hπ, hY⟩ := exists_isInnerModel hS hP.isAdapted
  have := Z.t2Space
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_blockParam hΨ ht hi rfl hM hik
    (by rwa [← nodeRegion_eq_blockRegion hik]) (hY _ _ hP.isOfType)
  refine ⟨Y, _, _, _, ‹_›, Z, π, Φ, hπ, hΦ, .inl hP.isOfType, fun w => ?_⟩
  obtain ⟨R, u, hu, h⟩ := exists_lift_word hΨ hk le_rfl hik hΦ hΦe hπ ht w
    (agreeOutside_wordPair hΨ hk ht hi hik w)
  obtain rfl := eq_of_size_eq_two hu
  exact ⟨R, h⟩

/-- **Half twists and twists of the holes are moves** inside a node of two neighbouring holes. -/
theorem joins_letter {Γ : Type*} [Group Γ] {θ : StandardMarkingClass X → StandardMarkingClass X → Γ}
    {g n i : ℕ} (hθ : IsFlat θ) (hS : IsOfType S g n 0) (hΨ : IsParam X k Ψ) (hk : 2 ≤ k)
    (ht : size t = k) (hi : (i, 1, 1) ∈ pieces 0 t) (hik : i + 2 ≤ k) (a : Fin (2 - 1) ⊕ Fin 2) :
    Joins θ (Ψ '' nodeRegion k (i, 1, 1)) (treeStd hΨ hk ht) (wordStd hΨ hk (blockWord hik (.of a)) ht)
      (θ (cls (treeStd hΨ hk ht)) (cls (wordStd hΨ hk (blockWord hik (.of a)) ht))) := by
  obtain ⟨Y, _, _, _, _, Z, π, Φ, hπ, hΦ, hP, h⟩ := exists_pairModel hS hΨ hk ht hi hik
  obtain ⟨R, h1, h2⟩ := h 1
  obtain ⟨R', h1', h2'⟩ := h (.of a)
  rw [map_one, wordStd_one] at h1
  rw [wordStd_one] at h2
  have hn := near_letter hΦ le_rfl size_pairTree a fun j _ => by
    rw [show (j : ℕ) = 0 by omega]
    exact List.mem_cons_self
  have key := Joins.of_near hθ hP hπ (treeStd hΨ hk ht).2 (R := R) (R' := R')
    (by rw [h2, h2']; exact hn.imp Eq.symm SimpleGraph.Adj.symm)
  rwa [h1, h1'] at key

end AdditionalLemmas.Lego
