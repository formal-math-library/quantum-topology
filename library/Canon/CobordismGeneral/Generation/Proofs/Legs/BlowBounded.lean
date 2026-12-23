import Canon.CobordismGeneral.Generation.Proofs.Legs.StarScaleConfined
import Canon.CobordismGeneral.Generation.Proofs.Legs.StarShrink

/-!
# The positions of the stages of a blow-up are bounded

Over squeezed intervals and compact parameters the blown positions are bounded: at small scales
the coordinates are confined, so the points lie in a compact set through scale zero on which the
blown difference is continuous, and at the other scales it is a difference of bounded values
divided by the scale.

## Main results

* `CobordismGeneral.Generation.IsAxisPatch.isBounded_blowParam`: the positions are bounded.
-/

open Set Filter Function Canon.Bordism CobordismLow CobordismLow.Sites
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {j N : ℕ} {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {k : Fin (j + 2) → ℕ}

namespace IsAxisPatch

variable {p : Fin (j + 2)} {B D : MovingGrid P k} {dom : Set (Coord (j + 2) × P)}
  {φ : Coord (j + 2) × P → (Fin N → ℝ) × Coord (j + 2)} {F : Coord (j + 2) × P → ℝ}
  (h : IsAxisPatch p B dom (fun q ↦ (φ q).2) F)
include h

/-- Over compact parameters the times of a patch are bounded. -/
theorem exists_norm_time_le [CompactSpace P] : ∃ M, ∀ q ∈ dom, ‖(φ q).2‖ ≤ M := by
  obtain ⟨b, hb⟩ := (isCompact_range (show Continuous fun s ↦ ∑ r,
    (|B.lo r 0 s| + |B.hi r (Fin.last _) s|) by fun_prop)).bddAbove
  refine ⟨b, fun q hq ↦ ?_⟩
  have h₀ := hb ⟨q.2, rfl⟩
  refine (pi_norm_le_iff_of_nonneg (le_trans (Finset.sum_nonneg fun r _ ↦ by positivity) h₀)).2
    fun r ↦ le_trans ?_ h₀
  refine le_trans ?_ (Finset.single_le_sum (f := fun r ↦ |B.lo r 0 q.2| +
    |B.hi r (Fin.last _) q.2|) (fun r _ ↦ by positivity) (Finset.mem_univ r))
  have h₁ : (φ q).2 r ∈ Ioo (B.lo r 0 q.2) (B.hi r (Fin.last _) q.2) := h.mem_span q hq r
  rw [Real.norm_eq_abs, abs_le]
  constructor <;>
    linarith [h₁.1, h₁.2, neg_abs_le (B.lo r 0 q.2), le_abs_self (B.hi r (Fin.last _) q.2),
      abs_nonneg (B.lo r 0 q.2), abs_nonneg (B.hi r (Fin.last _) q.2)]

variable [CompactSpace P]

/-- **The positions of the stages are bounded** over squeezed intervals. -/
theorem isBounded_blowParam (hD : IsAxisSqueeze p B D dom F) (hφ : IsSmoothAlongFibres φ dom)
    (hbd : Bornology.IsBounded ((fun q ↦ (φ q).1) '' dom)) (S : BlowStage P Q) :
    Bornology.IsBounded ((fun z ↦ (blowParam p φ F S z).1) '' blowSpan p φ F S D dom) := by
  obtain ⟨M₁, hM₁⟩ := h.exists_norm_time_le
  obtain ⟨M₀, hM₀⟩ := hbd.exists_norm_le
  set M := max M₀ M₁
  have hM : ∀ q ∈ dom, ‖φ q‖ ≤ M := fun q hq ↦ (Prod.norm_def (φ q)).trans_le
    (max_le_max (hM₀ _ (mem_image_of_mem _ hq)) (hM₁ q hq))
  obtain ⟨ε, hε, R, hR'⟩ := h.exists_confined hD
  have hR : ∀ q ∈ scaledDom p dom, q.2.2.1 ∈ Icc 0 ε → 1 ≤ q.2.2.2 →
      scaledTimes p (fun q ↦ (φ q).2) F q ∈ D.span q.2.1 → ‖q.1‖ ≤ R := fun q hq hl hc ht ↦ by
    refine hR' q.1 q.2.1 q.2.2.1 q.2.2.2 hl hc ?_ (fun r hr hr' ↦ ?_) ?_
    · rw [← h.scaledTimes_pen hq]
      exact Ioo_subset_Icc_self (ht _)
    · rw [← h.scaledTimes_row hq hr hr']
      exact Ioo_subset_Icc_self (ht _)
    · have hlast := ht (Fin.last (j + 1))
      rw [IsAxisPatch.scaledTimes_last] at hlast
      exact Ioo_subset_Icc_self hlast
  -- the axis over the closed span, with bounded coordinates across it
  set pen := (Fin.last j).castSucc
  set K : Set (Coord (j + 2) × P) := {q | ‖q.1‖ ≤ R ∧
    q.1 p ∈ Icc (D.lo pen 0 q.2) (D.hi pen (Fin.last _) q.2)}
  have hK : IsCompact K := by
    refine ((isCompact_closedBall (0 : Coord (j + 2)) R).prod
      (isCompact_univ (X := P))).of_isClosed_subset ?_
        fun q hq ↦ ⟨mem_closedBall_zero_iff.2 hq.1, trivial⟩
    have h₁ : Continuous fun q : Coord (j + 2) × P ↦ q.1 p := by fun_prop
    exact (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isClosed_le ((D.lo pen 0).continuous.comp continuous_snd) h₁).inter
        (isClosed_le h₁ ((D.hi pen (Fin.last _)).continuous.comp continuous_snd)))
  set W : Set ((Coord (j + 2) × P) × ℝ) :=
    (fun x ↦ (x.1.1, x.1.2, x.2)) ⁻¹' blowDom p dom
  have hW : IsOpen W := (isOpen_blowDom p h.isOpen).preimage (by fun_prop)
  obtain ⟨U, V, -, hV, hKU, hV₀, hUV⟩ := generalized_tube_lemma hK
    (isCompact_singleton (x := (0 : ℝ))) hW fun x hx ↦ by
      obtain ⟨⟨u, s⟩, r⟩ := x
      obtain ⟨hu, rfl⟩ := hx
      exact ⟨hD.axis_mem s _ hu.2, by simpa using hD.axis_mem s _ hu.2⟩
  obtain ⟨δ, hδ, hδV⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hV.mem_nhds (hV₀ (mem_singleton 0)))
  set ε' := min ε δ
  have hε' : 0 < ε' := lt_min hε hδ
  -- the blown difference there and elsewhere
  set e := fun x : (Coord (j + 2) × P) × ℝ ↦ (x.1.1, x.1.2, x.2)
  have hmem : MapsTo e (K ×ˢ Icc 0 ε') (blowDom p dom) := fun x hx ↦
    hUV ⟨hKU hx.1, hδV (by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hx.2.1]
      exact hx.2.2.trans (min_le_right _ _))⟩
  obtain ⟨M₂, hM₂⟩ :=
    (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := ε'))).exists_bound_of_continuousOn
    ((isSmoothAlongFibres_axisBlow p h.isOpen hφ).continuousOn.comp
      (by fun_prop : Continuous e).continuousOn hmem)
  have hblow : ∀ z ∈ blowSpan p φ F S D dom,
      ‖axisBlow p φ (z.1, S.base z.2, S.scale z.2)‖ ≤ max M₂ (ε'⁻¹ * (2 * M)) := fun z hz ↦ by
    obtain ⟨⟨hax, hsc⟩, hspan⟩ := hz
    rcases le_or_gt (S.scale z.2) ε' with hle | hgt
    · refine le_max_of_le_left (hM₂ ((z.1, S.base z.2), S.scale z.2)
        ⟨⟨hR _ ⟨hax, hsc⟩ ⟨(S.scale_mem z.2).1, hle.trans (min_le_left _ _)⟩
          (S.one_le_factor z.2) hspan, ?_⟩, (S.scale_mem z.2).1, hle⟩)
      have hpen : scaledTimes p (fun q ↦ (φ q).2) F (S.lift z) pen = z.1 p :=
        h.scaledTimes_pen ⟨hax, hsc⟩
      exact ⟨(hspan pen).1.le.trans_eq hpen, hpen.symm.trans_le (hspan pen).2.le⟩
    · refine le_max_of_le_right ?_
      have h0 : 0 < S.scale z.2 := hε'.trans hgt
      rw [axisBlow_of_ne p h0.ne', norm_smul, norm_inv, Real.norm_of_nonneg h0.le, two_mul]
      exact mul_le_mul (inv_anti₀ hε' hgt.le)
        ((norm_sub_le _ _).trans (add_le_add (hM _ hsc) (hM _ hax))) (norm_nonneg _)
        (inv_nonneg.2 hε'.le)
  refine (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod ((isCompact_closedBall
    (0 : (Fin N → ℝ) × Coord (j + 2)) (max M₂ (ε'⁻¹ * (2 * M)))).prod (isCompact_closedBall
      (0 : Fin N → ℝ) M))).image contDiff_blowPosition.continuous).isBounded.subset ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨(S.shift z.2, axisBlow p φ (z.1, S.base z.2, S.scale z.2),
      (φ (Pi.single p (z.1 p), S.base z.2)).1),
    ⟨S.shift_mem z.2, mem_closedBall_zero_iff.2 (hblow z hz),
      mem_closedBall_zero_iff.2 ((norm_fst_le _).trans (hM _ hz.1.1))⟩, rfl⟩

end IsAxisPatch

end CobordismGeneral.Generation
