/-
Fusion moves between markings of bracketings of a surface of genus zero.
-/
import Canon.BordismPresentation.GenusZero.Witnesses.FusionEdge
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.FusionParam
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.NodeLabels
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TreeSteps

/-!
# Fusion moves and rotations

A standard marking of a surface of genus zero is that of a bracketing in some parametrisation.  A
fusion move from it leads to the marking of a bracketing which differs by a rotation, in the same
parametrisation, up to isotopy.  So labels of moves need to be known only along rotations.

## Main results

* `AdditionalLemmas.Lego.exists_isFlip_node`: a rotation at every node but the root.
* `AdditionalLemmas.Lego.exists_rotates_of_isFusionMove`: fusion moves are rotations.
* `AdditionalLemmas.Lego.IsFlat.isDifference_of_rotates`: labels of fusion moves.
-/

open scoped Manifold ContDiff
open Metric Set Surface
open BordismPresentation BordismPresentation.GenusZero BordismPresentation.Markings

noncomputable section

namespace AdditionalLemmas.Lego

variable {k : ℕ} {t : Bracketing Unit}

/-- At every node but the root a bracketing can be rotated, one way or the other, such that the
interval of the node is no longer one of a node. -/
theorem exists_rotates (t : Bracketing Unit) : ∀ (s : ℕ) (y), y ∈ (pieces s t).tail →
    ∃ t', (t.Rotates t' ∨ t'.Rotates t) ∧
      ∀ x ∈ pieces s t', x.1 = y.1 → x.2.1 + x.2.2 ≠ y.2.1 + y.2.2 := by
  induction t with
  | leaf a => simp [pieces]
  | join l r hl hr =>
    intro s y hy
    have h1 := one_le_size l
    have h2 := one_le_size r
    simp only [pieces, List.tail_cons, List.mem_append] at hy
    rcases hy with hy | hy
    · obtain ⟨hy1, hy2, hy3, hy4⟩ := mem_pieces hy
      rcases l with a | ⟨a, b⟩
      · simp [pieces] at hy
      rcases eq_root_or_mem_tail hy with ⟨h3, h4⟩ | h
      · refine ⟨_, .inl (.root a b r), fun x hx e => ?_⟩
        have := one_le_size a
        have := one_le_size b
        rw [size_join] at h4 hy4
        simp only [pieces, List.mem_cons, List.mem_append] at hx
        rcases hx with rfl | hx | rfl | hx | hx
        · simp only [size_join]
          omega
        · have := mem_pieces hx
          omega
        · simp only at e
          omega
        all_goals
          have := mem_pieces hx
          omega
      · obtain ⟨l', h5, h6⟩ := hl s y h
        have h7 : size l' = size (Bracketing.join a b) := by
          rcases h5 with h | h <;> rw [size, size, h.word_eq]
        refine ⟨.join l' r, h5.imp (.left r) (.left r), fun x hx e => ?_⟩
        simp only [pieces, List.mem_cons, List.mem_append] at hx
        rcases hx with rfl | hx | hx
        · simp only at e ⊢
          omega
        · exact h6 x hx e
        · have := mem_pieces hx
          omega
    · obtain ⟨hy1, hy2, hy3, hy4⟩ := mem_pieces hy
      rcases r with a | ⟨b, c⟩
      · simp [pieces] at hy
      rcases eq_root_or_mem_tail hy with ⟨h3, h4⟩ | h
      · refine ⟨_, .inr (.root l b c), fun x hx e => ?_⟩
        have := one_le_size b
        have := one_le_size c
        rw [size_join] at h4 hy4
        simp only [pieces, List.mem_cons, List.mem_append, size_join] at hx
        rcases hx with rfl | (rfl | hx | hx) | hx
        · simp only at e
          omega
        · simp only at e
          omega
        all_goals
          have := mem_pieces hx
          omega
      · obtain ⟨r', h5, h6⟩ := hr _ y h
        have h7 : size r' = size (Bracketing.join b c) := by
          rcases h5 with h | h <;> rw [size, size, h.word_eq]
        refine ⟨.join l r', h5.imp (.right l) (.right l), fun x hx e => ?_⟩
        simp only [pieces, List.mem_cons, List.mem_append] at hx
        rcases hx with rfl | hx | hx
        · simp only at e ⊢
          omega
        · have := mem_pieces hx
          omega
        · exact h6 x hx e

/-- **At every node but the root there is a rotation.** -/
theorem exists_isFlip_node (ht : size t = k) {y : ℕ × ℕ × ℕ} (hy : y ∈ (pieces 0 t).tail) :
    ∃ t' s p q r, IsFlip k t t' s p q r ∧ y = (s, p, q) ∨
      IsFlip k t' t s p q r ∧ y = (s + p, q, r) := by
  obtain ⟨t', h, hn⟩ := exists_rotates t 0 y hy
  have hy' := List.mem_of_mem_tail hy
  rcases h with h | h
  · obtain ⟨s, p, q, r, -, -, -, hA, hB, hiff⟩ := exists_pieces_of_rotates h 0
    refine ⟨t', s, p, q, r, .inl ⟨⟨h, ht, hA, hB, hiff⟩, ?_⟩⟩
    by_contra hne
    have h1 : y ∉ pieces 0 t' := fun h => hn y h rfl rfl
    rw [hiff] at h1
    push Not at h1
    obtain rfl : y = (s, p + q, r) := by_contra fun h => hne (h1.2.2 hy' h)
    exact hn _ ((hiff _).2 (.inl rfl)) rfl (Nat.add_assoc _ _ _).symm
  · obtain ⟨s, p, q, r, -, -, -, hA, hB, hiff⟩ := exists_pieces_of_rotates h 0
    refine ⟨t', s, p, q, r, .inr ⟨⟨h, ?_, hA, hB, hiff⟩, ?_⟩⟩
    · rw [← ht, size, size, h.word_eq]
    · rcases (hiff y).1 hy' with rfl | h | h
      · exact absurd (Nat.add_assoc _ _ _) (hn _ hA rfl)
      · exact h
      · exact absurd rfl (hn y h.1 rfl)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {s p q r : ℕ} {Φ Ψ : ℂ → S} {t' u u' : Bracketing Unit} {M N : Marking X}

/-- **Fusions in a surface of type `(0, 4)`** lead from the marking of a bracketing to that of the
other one. -/
theorem toClass_eq_of_isFusionMove (hS : IsOfType S 0 4 0) (hΦ : IsParam X 3 Φ) (hM : M.IsStandard)
    (h : M.IsFusionMove N) (hu : size u = 3) (hu' : size u' = 3) (hne : u ≠ u')
    (e : M.toClass = (treeStd hΦ (by norm_num) hu).1.toClass) :
    N.toClass = (treeStd hΦ (by norm_num) hu').1.toClass := by
  obtain ⟨Ψ, hΨ, ho, h⟩ := exists_isParam_of_isFusionMove hS hΦ hM h
  have hT {v : Bracketing Unit} (hv : size v = 3) := isTreeMarking_treeStd hΨ (by norm_num) hv
  obtain ⟨v, v', hv, hv', hvv, h1, h2⟩ : ∃ (v v' : Bracketing Unit) (hv : size v = 3)
      (hv' : size v' = 3), v ≠ v' ∧ (treeStd hΨ (by norm_num) hv).1.toClass = M.toClass ∧
        (treeStd hΨ (by norm_num) hv').1.toClass = N.toClass := by
    have hne : leftTree ≠ rightTree := by simp [leftTree, rightTree]
    rcases h with h | h
    exacts [⟨_, _, rfl, rfl, hne, h.1 _ (hT rfl), h.2 _ (hT rfl)⟩,
      ⟨_, _, rfl, rfl, hne.symm, h.2 _ (hT rfl), h.1 _ (hT rfl)⟩]
  have key {w : Bracketing Unit} (hw : size w = 3) :
      (treeStd hΦ (by norm_num) hw).1.toClass = (treeStd hΨ (by norm_num) hw).1.toClass :=
    toClass_eq_of_toClass_eq hΦ hΨ (by norm_num) ho hu hv (isTreeMarking_treeStd hΦ _ hu) (hT hv)
      (e.symm.trans h1.symm) hw (isTreeMarking_treeStd hΦ _ hw) (hT hw)
  obtain rfl : u = v := bracketing_eq hΦ (by norm_num) hu hv
    (Subtype.ext (e.symm.trans (h1.symm.trans (key hv).symm)))
  obtain rfl : u' = v' := (eq_or_eq_of_ne hu hv' hvv hu').resolve_left hne.symm
  exact h2.symm.trans (key hu').symm

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- A four-holed piece is known by the curve inside. -/
theorem eq_of_isMovePiece {V W c : Set S} (hc : c ∈ M.curves)
    (hV : IsCutComponent I (M.curves \ {c}) V) (hcV : c ⊆ V) (hW : M.IsAdapted W)
    (hWm : Marking.IsMovePiece W) (hcW : c ⊆ W) : V = W := by
  have h1 {a b : Set S} : a ∈ inner M W → b ∈ inner M W → a = b :=
    (ncard_le_one_iff (finite_inner M W)).1 (((isPieceCount X).movePiece_iff M W hW).1 hWm)
  have h2 : outer M W = M.curves \ {c} := by
    ext d
    refine and_congr_right fun hd => not_congr ⟨fun h => h1 ⟨hd, h⟩ ⟨hc, hcW⟩, ?_⟩
    rintro rfl
    exact hcW
  obtain ⟨x, hx⟩ := curve_nonempty M hc
  have h3 := isCutComponent_outer hW
  rw [h2] at h3
  exact (eq_or_disjoint h3 hV).resolve_right fun h => disjoint_left.1 h (hcV hx) (hcW hx)

/-- Fusions in the four-holed sphere of a rotation, read in a model. -/
theorem IsFlip.toClass_push (h : IsFlip k t t' s p q r) (hΨ : IsParam X k Ψ) (hk : 2 ≤ k)
    {M : StandardMarking X} {π : FusionWitness.Sphere4 → S}
    (hπ : IsInnerModel FusionWitness.eSurface M.1 (Ψ '' fourRegion k s p q r) π)
    (hag : Marking.AgreeOutside (Ψ '' fourRegion k s p q r) M.1 (treeStd hΨ hk h.size_eq).1)
    {F F' : Marking FusionWitness.eSurface} (hF : F.IsStandard) (hFF' : F.IsFusionMove F') :
    (hπ.push F = (treeStd hΨ hk h.size_eq).1 →
        (hπ.push F').toClass = (treeStd hΨ hk h.size_eq').1.toClass) ∧
      (hπ.push F = (treeStd hΨ hk h.size_eq').1 →
        (hπ.push F').toClass = (treeStd hΨ hk h.size_eq).1.toClass) := by
  obtain ⟨hp, hq, hr, -⟩ := h.one_le
  obtain ⟨G, G', hG⟩ := exists_isFusionPair k s hp hq hr
  have hT := isTreeMarking_treeStd hΨ hk h.size_eq
  obtain ⟨e, he, hv⟩ := exists_isModelChart_four hG (fourRegion_subset_modelRegion h.size_eq h.upper
    h.lower)
  obtain ⟨Φ, hΦ, hΦe⟩ := he.exists_isParam hΨ (isInnerModel_of_agreeOutside hπ hag) isOfType_sphere4
    (by norm_num) fun v hv' => by
      obtain ⟨w, hw, e'⟩ := hv hv'
      rw [hT.points_eq]
      exact e' ▸ (isPieceChart_four hΨ h.size_eq hk h.upper h.lower hG).2.2.2.2.2 hw
  obtain ⟨R, R', u, u', hu, hu', hne, h1, h1', h2, h2'⟩ := h.exists_lifts hΨ hk he hΦ hΦe hπ hag
  have hR := congrArg Subtype.val h1
  have hR' := congrArg Subtype.val h1'
  refine ⟨fun e => ?_, fun e => ?_⟩
  · obtain rfl : F = R.1 := push_injective hπ (e.trans hR.symm)
    rw [← hR']
    exact hπ.toClass_push ((toClass_eq_of_isFusionMove isOfType_sphere4 hΦ hF hFF' hu hu' hne
      (congrArg Subtype.val h2)).trans (congrArg Subtype.val h2').symm)
  · obtain rfl : F = R'.1 := push_injective hπ (e.trans hR'.symm)
    rw [← hR]
    exact hπ.toClass_push ((toClass_eq_of_isFusionMove isOfType_sphere4 hΦ hF hFF' hu' hu hne.symm
      (congrArg Subtype.val h2')).trans (congrArg Subtype.val h2).symm)

/-- **Fusion moves are rotations.**  In a parametrisation a fusion move leads from the marking of a
bracketing to that of one which differs from it by a rotation, up to isotopy. -/
theorem exists_rotates_of_isFusionMove (hΨ : IsParam X k Ψ) (hk : 2 ≤ k) (ht : size t = k)
    (h : (treeStd hΨ hk ht).1.IsFusionMove N) :
    ∃ (t' : Bracketing Unit) (ht' : size t' = k), (t.Rotates t' ∨ t'.Rotates t) ∧
      N.toClass = (treeStd hΨ hk ht').1.toClass := by
  obtain ⟨c, V, π, hπ, hc, hV, hcV, e, rfl⟩ : ∃ (c V : Set S) (π : FusionWitness.Sphere4 → S)
      (hπ : IsInnerModel FusionWitness.eSurface (treeStd hΨ hk ht).1 V π),
      c ∈ (treeStd hΨ hk ht).1.curves ∧ IsCutComponent I ((treeStd hΨ hk ht).1.curves \ {c}) V ∧
        c ⊆ V ∧ hπ.push FusionWitness.fusionMarking = (treeStd hΨ hk ht).1 ∧
          hπ.push FusionWitness.mirrorMarking = N := by
    obtain ⟨c, hc, φ, hφ, rfl, hpt, hs, hc', hp', hs'⟩ := h
    obtain ⟨hπ, e, h₁, h₂, h₃⟩ := exists_push_fusion hc hφ rfl hpt hs
    refine ⟨_, _, _, hπ, hc, hφ.2.2.1, ?_, e,
      Marking.ext (h₁.trans hc'.symm) (h₂.trans hp'.symm) (h₃.trans hs'.symm)⟩
    rw [← FusionWitness.inner_eq]
    exact image_mono FusionWitness.fusionCurve_subset_inner
  have hT := isTreeMarking_treeStd hΨ hk ht
  have hc₀ := hc
  rw [hT.curves_eq] at hc₀
  obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hc₀
  rw [ht] at hc hV hcV
  have key {W : Set S} (hag : (treeStd hΨ hk ht).1.IsAdapted W) (hW : Marking.IsMovePiece W)
      (hcW : Ψ '' nodeCircle k y ⊆ W) : V = W := eq_of_isMovePiece hc hV hcV hag hW hcW
  obtain ⟨t', s, p, q, r, ⟨hf, rfl⟩ | ⟨hf, rfl⟩⟩ := exists_isFlip_node ht hy
  · have hag := hf.agreeOutside hΨ hk hT (isTreeMarking_treeStd hΨ hk hf.size_eq')
    obtain rfl := key hag.1 (hf.isMovePiece hΨ hk) hf.curve_subset
    exact ⟨t', hf.size_eq', .inl hf.rotates, (hf.toClass_push hΨ hk hπ (agreeOutside_refl hag.1)
      FusionEdge.isStandard_fusionMarking FusionWitness.isFusionMove).1 e⟩
  · have hag := hf.agreeOutside hΨ hk (isTreeMarking_treeStd hΨ hk hf.size_eq) hT
    obtain rfl := key hag.2.1 (hf.isMovePiece hΨ hk) (image_mono hf.subset_fourRegion.2.2)
    exact ⟨t', hf.size_eq, .inr hf.rotates, (hf.toClass_push hΨ hk hπ (agreeOutside_symm hag)
      FusionEdge.isStandard_fusionMarking FusionWitness.isFusionMove).2 e⟩

/-- **Labels of fusion moves.**  Flat labels are the differences of a function along all fusion
moves if they are so along the rotations of bracketings. -/
theorem IsFlat.isDifference_of_rotates {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]
    {X : ESurface (𝓡∂ 2) S} {Γ : Type*} [Group Γ]
    {θ : StandardMarkingClass X → StandardMarkingClass X → Γ} {f : StandardMarkingClass X → Γ}
    (hθ : IsFlat θ) {Φ : ℂ → S} (hΦ : IsParam X k Φ) (hk : 2 ≤ k)
    (hr : ∀ g, IsModelHomeo k g → ∀ t t', size t = k → t.Rotates t' →
      ∀ M N : StandardMarking X, IsTreeMarking X (Φ ∘ g) t M.1 →
        IsTreeMarking X (Φ ∘ g) t' N.1 → IsDifference θ f (cls M) (cls N))
    {M N : StandardMarking X} (h : M.1.IsFusionMove N.1) : IsDifference θ f (cls M) (cls N) := by
  obtain ⟨g, t, hg, ht, hT⟩ := exists_isTreeMarking_comp hΦ hk M.2
  have hΨ := hΦ.comp_modelHomeo hg
  obtain rfl : M = treeStd hΨ hk ht := Subtype.ext (hT.unique (isTreeMarking_treeStd hΨ hk ht))
  obtain ⟨t', ht', h', e⟩ := exists_rotates_of_isFusionMove hΨ hk ht h
  have hT' := isTreeMarking_treeStd hΨ hk ht'
  rw [show cls N = cls (treeStd hΨ hk ht') from Subtype.ext e]
  exact h'.elim (fun h' => hr g hg t t' ht h' _ _ hT hT') fun h' =>
    hθ.isDifference_symm (hr g hg t' t ht' h' _ _ hT' hT)

end AdditionalLemmas.Lego
