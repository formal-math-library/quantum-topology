/-
Drawings of normal strips with the same linking have the same value.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.StripSplit

/-!
# The values of drawn strips

Two normal strips with the same fields, places, colours and linking of the places on top are drawn
by diagrams with the same value.

## Main results

* `DefectTQFT.FRS.presentedVal_eq_of_normalStrip`: the same linking, the same value.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj Set RibbonGraphB Autonomous Function
open TangleB.RibbonCat (signedObj)
open DefectTQFT.FrobeniusNetwork (planarTrace edgePoints tailTrace)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {Γ : ColumnChart X}
  {N : Network X} {n m : ℕ} {a : Fin n → ℝ} {b : Fin m → ℝ} {ℓ : ℝ} {src tgt : Mod C A}
  {cola : Fin n → C} {εa : Fin n → Bool} {colb : Fin m → C} {εb : Fin m → Bool}

/-- The row at the bottom of a strip starts with its source, run upwards. -/
theorem IsHalfStrip.exists_colWord_eq (h : IsHalfStrip Γ N a b ℓ src tgt)
    (hb : IsEdgeHeading Γ N 0 b colb εb) :
    ∃ u, (placeBoundary h.strip.strictMono_bottom.injective h.strip.mem_Ioo_bottom
        colb εb).colWord =
      (src.X, true) :: u := by
  have hm : 0 < m := by
    by_cases hf : ∀ c β, N.kind c = .boundaryField β → ¬ N.plaque c '' unitSquare ⊆ Γ '' openSquare
    · have := (h.no_field hf).1
      omega
    · push Not at hf
      obtain ⟨c, β, hk, hin⟩ := hf
      have := (h.field c β hk hin).2.2.1
      omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨r, s, hs, x, hx, hpos, hvel, hcol⟩ := hb 0
  have hb0 : b 0 = ℓ := (h.bottom_line 0).1 rfl
  rw [hb0] at hpos hvel
  have hq : ((ℓ, (0 : ℝ)) : ℝ × ℝ) ∈ columnRect :=
    ⟨Ioo_subset_Icc_self h.mem_line, by norm_num, by norm_num⟩
  have hinv := Γ.inv_apply (Γ.rect_subset hq)
  have hmem : (N.strand r s).1 ∈ Γ '' columnRect := by
    rw [hpos]
    exact mem_image_of_mem _ hq
  obtain ⟨h1, h2⟩ := h.line r s hs hmem
  obtain ⟨d, hd, hv⟩ := h2 (h1.2 (by rw [hpos, hinv]))
  rw [hvel, hpos, hinv] at hv
  have hε : εb 0 = true := by
    have hxe : x * outward (εb 0) = d.2 :=
      congrArg Prod.snd ((Γ.bijective_diff (Γ.rect_subset hq)).1 (congrArg Prod.fst hv))
    cases hε' : εb 0
    · simp only [hε', outward, Bool.false_eq_true, if_false, mul_neg] at hxe
      linarith
    · rfl
  have hnb : ¬ FieldBelow Γ N ℓ 0 := by
    rintro ⟨c, β, t', -, ⟨hin, p, hp, hpe⟩, ht'⟩
    obtain ⟨q, hqo, rfl⟩ := hin hp
    rw [Γ.inv_apply (Γ.rect_subset (openSquare_subset_columnRect hqo))] at hpe
    rw [hpe] at hqo
    exact lt_asymm ht' hqo.2.1
  have hc0 : colb 0 = src.X := hcol.symm.trans ((h.line_colour r s hs 0
    (left_mem_Icc.2 zero_le_one) (by rw [hpos])).2 hnb)
  exact ⟨List.ofFn fun i : Fin m => (colb i.succ, εb i.succ), by
    rw [colWord_placeBoundary _ _ _ _ h.strip.strictMono_bottom, List.ofFn_succ, hc0, hε]⟩

/-- What a drawing of a normal strip gives to the comparison of values. -/
theorem IsStripDrawing.line_facts (h : IsNormalStrip Γ N a b ℓ src tgt)
    {T : Diagram
      (placeBoundary h.strip.strictMono_bottom.injective h.strip.mem_Ioo_bottom colb εb)
      (placeBoundary h.strip.strictMono.injective h.strip.mem_Ioo cola εa)}
    (hT : IsStripDrawing Γ N T) :
    FrobeniusNetwork.IsLineSplit A T (fun r => ℓ ≤ (T.strand r 0).2.1)
        (StripAbsorbs X (HasFieldIn Γ N) src (placeBoundary h.strip.strictMono_bottom.injective
          h.strip.mem_Ioo_bottom colb εb).colWord) ℓ ∧
      (∀ i, edgePoints (placeBoundary h.strip.strictMono_bottom.injective h.strip.mem_Ioo_bottom
          colb εb) false i ∈ tailTrace T (fun r => ℓ ≤ (T.strand r 0).2.1)) ∧
      (∀ i, edgePoints (placeBoundary h.strip.strictMono.injective h.strip.mem_Ioo cola εa) true i ∈
          tailTrace T (fun r => ℓ ≤ (T.strand r 0).2.1) ↔ i.1 + 1 =
            (placeBoundary h.strip.strictMono.injective h.strip.mem_Ioo cola εa).colWord.length) ∧
      ∀ x ∈ planarTrace T, ∃ i, x ∈ connectedComponentIn (planarTrace T)
        (edgePoints (placeBoundary h.strip.strictMono.injective h.strip.mem_Ioo cola εa)
            true i) := by
  have hh := h.toIsHalfStrip
  have hlen := colWord_placeBoundary h.strip.strictMono.injective h.strip.mem_Ioo cola εa
    h.strip.strictMono
  refine ⟨hT.isLineSplit h ?_ ?_ ?_, fun i => ?_, fun i => ?_, fun x hx => ?_⟩
  · rw [colWord_placeBoundary _ _ _ _ h.strip.strictMono_bottom, List.length_ofFn]
  · rintro _ ⟨i, rfl⟩
    rcases h.top_line i with h' | ⟨h', -⟩
    exacts [h'.le, h'.le]
  · rintro rfl
    exact ⟨_, mem_range_self (1 : Fin 2), (h.bottom_line 1).2 (by simp)⟩
  · obtain ⟨hi, e⟩ := edgePoints_placeBoundary h.strip.strictMono_bottom.injective
      h.strip.mem_Ioo_bottom colb εb h.strip.strictMono_bottom false i
    rw [e]
    refine (hT.mem_tailTrace_iff_le hh false (p := ((1 / 2, b ⟨i.1, hi⟩), _, _, _))
      (mem_range_self _)).2 ?_
    by_cases h0 : i.1 = 0
    · exact ((h.bottom_line ⟨i.1, hi⟩).1 h0).ge
    · exact ((h.bottom_line ⟨i.1, hi⟩).2 h0).le
  · obtain ⟨hi, e⟩ := edgePoints_placeBoundary h.strip.strictMono.injective h.strip.mem_Ioo cola εa
      h.strip.strictMono true i
    rw [e, hT.mem_tailTrace_iff_le hh true (p := ((1 / 2, a ⟨i.1, hi⟩), _, _, _))
      (mem_range_self _)]
    have hn := (congrArg List.length hlen).trans List.length_ofFn
    -- the vertical is the last place
    obtain ⟨δ, hδ, hstr⟩ := h.strip.straight
    obtain ⟨j, hj⟩ := ((hstr (ℓ, 1) ⟨Ioo_subset_Icc_self h.mem_line, by norm_num, by norm_num⟩).1
      (by linarith)).1 (h.covered 1 ⟨by norm_num, by norm_num⟩)
    rcases h.top_line j with h' | ⟨-, hjn⟩
    · exact absurd hj h'.ne
    constructor
    · intro hle
      rcases h.top_line ⟨i.1, hi⟩ with h' | ⟨-, h'⟩
      exacts [absurd hle (not_le.2 h'), h'.trans hn.symm]
    · intro hin
      rw [show (⟨i.1, hi⟩ : Fin n) = j from Fin.ext (show i.1 = j.1 by omega)]
      exact hj.ge
  · rw [hT.trace_eq] at hx ⊢
    obtain ⟨i, hi⟩ := h.linked x hx
    refine ⟨i.cast (by rw [hlen, List.length_ofFn]), ?_⟩
    obtain ⟨_, e⟩ := edgePoints_placeBoundary h.strip.strictMono.injective h.strip.mem_Ioo cola εa
      h.strip.strictMono true (i.cast (by rw [hlen, List.length_ofFn]))
    rw [e]
    exact hi

/-- **Drawings of normal strips with the same linking have the same value.** -/
theorem presentedVal_eq_of_normalStrip {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
    (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A)
    {N' : Network X} (h : IsNormalStrip Γ N a b ℓ src tgt)
    (h' : IsNormalStrip Γ N' a b ℓ src tgt)
    (hfield : ∀ β, HasFieldIn Γ N β ↔ HasFieldIn Γ N' β)
    (hb : IsEdgeHeading Γ N 0 b colb εb)
    (hlink : ∀ i j,
      ((a j, (1 : ℝ)) ∈ connectedComponentIn (Γ ⁻¹' N.trace ∩ unitSquare) (a i, 1) ↔
        (a j, (1 : ℝ)) ∈ connectedComponentIn (Γ ⁻¹' N'.trace ∩ unitSquare) (a i, 1)))
    {T T' : Diagram
        (placeBoundary h.strip.strictMono_bottom.injective h.strip.mem_Ioo_bottom colb εb)
      (placeBoundary h.strip.strictMono.injective h.strip.mem_Ioo cola εa)}
    (hT : IsStripDrawing Γ N T) (hT' : IsStripDrawing Γ N' T') :
    T.presentedVal hθ (isCentred_placeBoundary _ _ colb εb) (isCentred_placeBoundary _ _ cola εa) =
      T'.presentedVal hθ (isCentred_placeBoundary _ _ colb εb)
        (isCentred_placeBoundary _ _ cola εa) := by
  obtain ⟨hD, hbot, htop, hl⟩ := hT.line_facts h
  obtain ⟨hD', hbot', htop', hl'⟩ := IsStripDrawing.line_facts h' hT'
  rw [show HasFieldIn Γ N' = HasFieldIn Γ N from funext fun β => propext (hfield β).symm] at hD'
  obtain ⟨u, hu⟩ := h.exists_colWord_eq hb
  obtain ⟨φ, hφ, hunit⟩ := StripAbsorbs.exists_start (HasFieldIn Γ N) hu
  have huniq : ∀ β β', HasFieldIn Γ N β → HasFieldIn Γ N β' → β = β' := by
    rintro β β' ⟨c, hk, hin⟩ ⟨c', hk', hin'⟩
    obtain rfl := (h.field c β hk hin).2.2.2 c' β' hk' hin'
    exact CouponKind.boundaryField.inj (hk.symm.trans hk')
  refine FrobeniusNetwork.presentedVal_eq_of_same_linking_line hθ hs hμΔ
    (fun τ φ φ' h₁ h₂ => h₁.unique huniq h₂) hφ hunit hD hD'
    (isCentred_placeBoundary _ _ colb εb) (isCentred_placeBoundary _ _ cola εa)
    (by rw [hu]; exact List.cons_ne_nil _ _) hbot hbot' htop htop' hl hl' ?_
  intro i j
  obtain ⟨hi, ei⟩ := edgePoints_placeBoundary h.strip.strictMono.injective h.strip.mem_Ioo cola εa
    h.strip.strictMono true i
  obtain ⟨hj, ej⟩ := edgePoints_placeBoundary h.strip.strictMono.injective h.strip.mem_Ioo cola εa
    h.strip.strictMono true j
  rw [ei, ej, hT.trace_eq, hT'.trace_eq]
  exact hlink ⟨i.1, hi⟩ ⟨j.1, hj⟩

end DefectTQFT.FRS

end
