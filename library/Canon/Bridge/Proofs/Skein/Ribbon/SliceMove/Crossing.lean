import Canon.Bridge.Proofs.Skein.Ribbon.SliceMove.Graphs
import Canon.Bridge.Proofs.Skein.Ribbon.HeightMaps

/-!
# Moving a crossing

A graph that shows a crossing between straight ends is moved to every picture of the same crossing
with the same ends: the height of the crossing is moved to that of the target, and then the strands
are in the same order at every height, from left to right or, at the crossing, in depth.

## Main results

* `RibbonSkein.OtherBridge.SliceTarget.exists_isMovedIn_crossing`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph ManifoldOrientation SlicedTangle)
open Canon.Skein (SpacePicture IsPositiveEmbedding IsElementary IsStrands columnBox)

universe u v w

/-- The strands `γ` between the heights `a` and `b` change places once, at the height `m`, the
first being nearer to the viewer exactly if the flag says so. -/
def CrossesAt (o : Bool) (a b m : ℝ) (γ : Fin 2 → ℝ → (EuclideanSpace ℝ (Fin 3))) : Prop :=
  m ∈ Ioo a b ∧ (∀ t ∈ Ico a m, γ 0 t 0 < γ 1 t 0) ∧ (∀ t ∈ Ioc m b, γ 1 t 0 < γ 0 t 0) ∧
    γ 0 m 0 = γ 1 m 0 ∧ bif o then γ 1 m 2 < γ 0 m 2 else γ 0 m 2 < γ 1 m 2

/-- Two crossings of the same kind differ at corresponding heights in the same coordinate. -/
theorem CrossesAt.apart {o : Bool} {a b m m' : ℝ} {γ δ : Fin 2 → ℝ → (EuclideanSpace ℝ (Fin 3))}
    (hγ : CrossesAt o a b m γ) (hδ : CrossesAt o a b m' δ) {g : ℝ → ℝ} (hg : StrictMono g)
    (hgm : g m = m') (hga : g a = a) (hgb : g b = b) {h : ℝ} (hh : h ∈ Icc a b) :
    ∃ j : Fin 3, 0 < (γ 0 h j - γ 1 h j) * (δ 0 (g h) j - δ 1 (g h) j) ∧ (h ≠ m → j = 0) := by
  obtain ⟨-, hl, hr, -, hz⟩ := hγ
  obtain ⟨-, hl', hr', -, hz'⟩ := hδ
  rcases lt_trichotomy h m with h1 | rfl | h1
  · exact ⟨0, mul_pos_of_neg_of_neg (sub_neg.2 (hl h ⟨hh.1, h1⟩))
      (sub_neg.2 (hl' (g h) ⟨hga ▸ hg.monotone hh.1, hgm ▸ hg h1⟩)), fun _ => rfl⟩
  · refine ⟨2, ?_, fun hne => absurd rfl hne⟩
    rw [hgm]
    cases o <;> simp only [cond_true, cond_false] at hz hz'
    exacts [mul_pos_of_neg_of_neg (sub_neg.2 hz) (sub_neg.2 hz'),
      mul_pos (sub_pos.2 hz) (sub_pos.2 hz')]
  · exact ⟨0, mul_pos (sub_pos.2 (hr h ⟨h1, hh.2⟩))
      (sub_pos.2 (hr' (g h) ⟨hgm ▸ hg h1, hgb ▸ hg.monotone hh.2⟩)), fun _ => rfl⟩

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : (EuclideanSpace ℝ (Fin 3)) → M} {T : ClosedEmbeddedRibbonGraph
      κ Coupon I M}
  {x : SlicedTangle.Slice κ Coupon} {a b η : ℝ} {Q : SpacePicture κ Coupon}

/-- **Crossings.** A straight crossing is moved onto every target of the same crossing. -/
theorem SliceTarget.exists_isMovedIn_crossing [T2Space M] (hφ : IsPositiveEmbedding o φ)
    (S : SliceTarget φ T x a b η Q) {e₀ e₁ : TangleEnd κ} {c : Bool}
    (hgen : x.gen = .crossing e₀ e₁ c) :
    ∃ T', IsMovedIn φ (columnBox a b) T T' ∧ (slabPicture φ T' a b).ribbonSet = Q.ribbonSet ∧
      (slabPicture φ T' a b).coupons = Q.coupons ∧ IsStraightSlice φ T' x a b := by
  have hmid : ∀ R : SpacePicture κ Coupon, IsElementary R a b x.gen →
      ∃ lo hi γ, IsStrands R ![e₀, e₁] lo hi γ ∧ R.coupons = ∅ ∧
        (lo = fun _ => a) ∧ (hi = fun _ => b) ∧ ∃ m, CrossesAt c a b m γ := by
    intro R hR
    rw [hgen] at hR
    obtain ⟨h0, γ, m, hm, hγ, hrest⟩ := hR
    exact ⟨_, _, γ, hγ, h0, rfl, rfl, m, hm, hrest⟩
  obtain ⟨lo, hi, γ, ⟨hc, rfl, rfl, m, hm⟩, hγ⟩ := exists_isSliceCurves
    (S := fun C lo hi γ => C = ∅ ∧ (lo = fun _ => a) ∧ (hi = fun _ => b) ∧
      ∃ m, CrossesAt c a b m γ)
    S.shown.slice (fun z hz => (S.shown.inside z hz).2.2) hmid
  obtain ⟨lo', hi', δ, ⟨hc', rfl, rfl, m', hm'⟩, hδ⟩ := exists_isSliceCurves
    (S := fun C lo hi γ => C = ∅ ∧ (lo = fun _ => a) ∧ (hi = fun _ => b) ∧
      ∃ m, CrossesAt c a b m γ)
    S.slice (fun z hz => (S.inside z hz).2.2) hmid
  obtain ⟨g, η₁, β, hg, hg', hη₁, -, hgl, hgr, -, hgm, -⟩ := exists_height hm.1.1 le_rfl hm.1.2
    hm'.1.1 le_rfl hm'.1.2 (iff_of_true rfl rfl)
  obtain ⟨η', hη', hle, hle₁, hηa, hηb⟩ : ∃ η' > 0, η' ≤ η ∧ η' ≤ η₁ ∧ η' < m - a ∧ η' < b - m := by
    refine ⟨min (min η η₁) (min ((m - a) / 2) ((b - m) / 2)), ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min S.eta_pos hη₁)
        (lt_min (by linarith [hm.1.1]) (by linarith [hm.1.2]))
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith [hm.1.1])
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith [hm.1.2])
  have S' := S.mono hη' hle
  have hga : g a = a := hgl (show a ≤ a + η₁ by linarith)
  have hgb : g b = b := hgr (show b - η₁ ≤ b by linarith)
  have hapart := fun {h : ℝ} (hh : h ∈ Icc a b) =>
    hm.apart hm' (strictMono_of_deriv_pos hg') hgm hga hgb hh
  have hcoup : ((spacePicture φ T).restrict (columnBox a b)).coupons = ∅ := hc
  refine S'.exists_isMovedIn_graphs hφ hγ hδ hg hg'
    (fun t ht => hgl (show t ≤ a + η₁ by linarith [mem_Iic.1 ht]))
    (fun t ht => hgr (show b - η₁ ≤ t by linarith [mem_Ici.1 ht]))
    (fun _ => by linarith [hm.1.1, hm.1.2]) (fun _ => hga) (fun _ => hgb)
    (fun _ => ⟨Or.inl rfl, by linarith [hm.1.2], Or.inl rfl, by linarith [hm.1.1]⟩)
    (fun u y hy hy' => ?_) (fun u v huv h hh _ => ?_) (fun u v huv h hb hh _ => ?_)
    (body := ∅) (bodyDisp := fun _ => 0) (widen := 0) (heighten := 0) isCompact_empty
    (empty_subset _) contDiff_const (fun q hq => ?_) (fun q hq => hq.elim) (by norm_num)
    (by norm_num) (fun q hq => hq.elim) (fun _ _ => injOn_empty _) (fun _ _ _ q hq => hq.elim)
    (fun k p q hq hb => ?_) ?_
  · rcases hy with rfl | rfl
    exacts [absurd hy'.1 (lt_irrefl _), absurd hy'.2 (lt_irrefl _)]
  · obtain ⟨j, hj, -⟩ := hapart hh
    fin_cases u <;> fin_cases v
    · exact absurd rfl huv
    · exact ⟨j, hj⟩
    · exact ⟨j, by simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta] at hj ⊢; linear_combination hj⟩
    · exact absurd rfl huv
  · obtain ⟨j, hj, hj0⟩ := hapart hh
    have hne : h ≠ m := fun e => by
      rcases hb with hb | hb
      · linarith [hb.2]
      · linarith [hb.1]
    have hgh : g h = h := by
      rcases hb with hb | hb
      · exact hgl (show h ≤ a + η₁ by linarith [hb.2])
      · exact hgr (show b - η₁ ≤ h by linarith [hb.1])
    rw [hj0 hne, hgh] at hj
    fin_cases u <;> fin_cases v
    · exact absurd rfl huv
    · exact hj
    · simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta] at hj ⊢; linear_combination hj
    · exact absurd rfl huv
  · obtain ⟨c', hc', -⟩ := S.coupons_shown.exists_coupon hφ.1.injective hq.1 hq.2
    rw [hcoup] at hc'
    exact hc'.elim
  · have hq' : q ∈ couponSet φ T :=
      mem_iUnion.2 ⟨k, _, (T.1.label k).portPoint_mem p, hq.symm⟩
    obtain ⟨c', hc', -⟩ := S.coupons_shown.exists_coupon hφ.1.injective hq' hb
    rw [hcoup] at hc'
    exact hc'.elim
  · rw [show (slabPicture φ T a b).coupons = ∅ from hc, hc', image_empty]

end RibbonSkein.OtherBridge
