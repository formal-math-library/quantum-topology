import Canon.Bridge.Proofs.Skein.Ribbon.SliceMove.Setup
import Canon.Bridge.Proofs.Skein.Ribbon.SliceMove.TurningArms

/-!
# The strands of a slice with a turning point

The two middle curves of a cup or a cap meet at one height, near which they are one graph over the
horizontal coordinate. In the straight ends of a slice and of its target the directions are
vertical and agree in colour and sign.

## Main results

* `RibbonSkein.OtherBridge.IsSliceCurves.exists_isTurn`.
* `RibbonSkein.OtherBridge.IsSliceCurves.exists_turning`.
* `RibbonSkein.OtherBridge.SliceTarget.sign_of_band`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph ManifoldOrientation SlicedTangle)
open Canon.Skein (RibbonPicture RibbonPoint SpacePicture IsPositiveEmbedding columnBox IsFramedLeft
  coord openColumn IsSlice IsStraightRow IsElementary)
open Canon.Skein.RibbonTangle (restrict_ribbonSet IsEnd)
open SliceIndex

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {x : SlicedTangle.Slice κ Coupon} {a b : ℝ}

/-- The index of a strand of the elementary tangle among those of the slice. -/
abbrev midIndex {k : ℕ} (j : Fin k) : SliceIndex x k := .inr (.inl j)

/-- In a unit orientation the heights of an interval from the turning value are those between. -/
theorem mem_uIcc_iff_of_sign {σ m f u : ℝ} (hσ : σ = 1 ∨ σ = -1) (hf : σ * m < σ * f) :
    u ∈ uIcc m f ↔ σ * m ≤ σ * u ∧ σ * u ≤ σ * f := by
  rcases hσ with rfl | rfl
  · simp only [one_mul] at hf ⊢
    rw [uIcc_of_le hf.le]
    rfl
  · simp only [neg_one_mul, neg_le_neg_iff, neg_lt_neg_iff] at hf ⊢
    rw [uIcc_of_ge hf.le]
    exact and_comm

namespace IsSliceCurves

/-- **The turning point.** The two middle curves are near their common end one graph over the
horizontal coordinate, along which the ribbons run. -/
theorem exists_isTurn {W : SpacePicture κ Coupon} {σ f m : ℝ} {e : Fin 2 → TangleEnd κ}
    {γ : SliceIndex x 2 → ℝ → (EuclideanSpace ℝ (Fin 3))}
    (h : IsSliceCurves (W.restrict (columnBox a b)) x a b (fun _ => min m f) (fun _ => max m f) e γ)
    (hW : HasArcs W univ)
    (hin : ∀ z ∈ (W.restrict (columnBox a b)).ribbonSet, |z 0| < 1 ∧ |z 2| < 1)
    (hσ : σ = 1 ∧ f = b ∨ σ = -1 ∧ f = a) (hm : m ∈ Ioo a b)
    (hmeet : γ (midIndex 0) m = γ (midIndex 1) m)
    (hlt : ∀ y ∈ uIcc m f, y ≠ m → γ (midIndex 0) y 0 < γ (midIndex 1) y 0) :
    ∃ (x₀ ε : ℝ) (H Z : ℝ → ℝ), IsTurn (fun j => γ (midIndex j)) σ m x₀ ε H Z ∧
      (∀ y ∈ Icc (x₀ - ε) (x₀ + ε), H y ∈ uIcc m f) ∧
      ∀ d ∈ (W.restrict (columnBox a b)).ribbons, ∀ y ∈ Icc (x₀ - ε) (x₀ + ε),
        d.framed.proj = turnPath H Z y →
          ∃ r : ℝ, r ≠ 0 ∧ (d.direction.2 : (EuclideanSpace ℝ (Fin 3))) = r •
              (((EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : (EuclideanSpace ℝ (Fin 3)))) + deriv H
                  y • ((EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : (EuclideanSpace ℝ (Fin 3)))) +
                      deriv Z y • ((EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :
                          (EuclideanSpace ℝ (Fin 3))))) := by
  set q := γ (midIndex 0) m
  have hfm : f ≠ m := by
    rcases hσ with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [hm.2.ne', hm.1.ne]
  have hσf : 0 < σ * (f - m) := by
    rcases hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [hm.1, hm.2]
  have hsub : uIcc m f ⊆ Icc a b := by
    rcases hσ with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [uIcc_subset_Icc (Ioo_subset_Icc_self hm) ⟨by linarith [hm.1, hm.2], le_rfl⟩,
      uIcc_subset_Icc (Ioo_subset_Icc_self hm) ⟨le_rfl, by linarith [hm.1, hm.2]⟩]
  have hset : (W.restrict (columnBox a b)).ribbonSet = W.ribbonSet ∩ columnBox a b :=
    restrict_ribbonSet _
  have hmem : ∀ i, ∀ y ∈ Icc (bound a (fun _ : Fin 2 => min m f) i)
      (bound b (fun _ : Fin 2 => max m f) i),
      γ i y ∈ (W.restrict (columnBox a b)).ribbonSet := fun i y hy =>
    h.covered ▸ mem_iUnion.2 ⟨i, y, hy, rfl⟩
  have hheight : ∀ j : Fin 2, ∀ y ∈ uIcc m f, γ (midIndex j) y 1 = y := fun j y hy =>
    h.height (midIndex j) y hy
  set S : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ i : Fin x.left.length ⊕ Fin x.right.length,
    γ (Sum.elim .inl (fun r => .inr (.inr r)) i) '' Icc a b
  have hS : IsClosed S := isClosed_iUnion_of_finite fun i => by
    rcases i with i | i
    · exact (isCompact_Icc.image_of_continuousOn (h.continuousOn (.inl i))).isClosed
    · exact (isCompact_Icc.image_of_continuousOn (h.continuousOn (.inr (.inr i)))).isClosed
  set U := openColumn 1 a b \ S
  have hqU : q ∈ U := by
    have hq := hmem (midIndex 0) m left_mem_uIcc
    have hq1 := hheight 0 m left_mem_uIcc
    refine ⟨⟨(hin q hq).1, (hin q hq).2, by rw [hq1]; exact hm⟩, fun hqS => ?_⟩
    obtain ⟨i, y, hy, hye⟩ := mem_iUnion.1 hqS
    rcases i with i | i
    · have hy1 := h.height (.inl i) y hy
      simp only [Sum.elim_inl] at hye
      rw [hye, hq1] at hy1
      subst hy1
      exact (h.ordered (.inl i) (midIndex 0) trivial _ hy left_mem_uIcc).ne
        (congrArg (fun z : (EuclideanSpace ℝ (Fin 3)) => z 0) hye)
    · have hy1 := h.height (.inr (.inr i)) y hy
      simp only [Sum.elim_inr] at hye
      rw [hye, hq1] at hy1
      subst hy1
      exact (h.ordered (midIndex 0) (.inr (.inr i)) trivial _ left_mem_uIcc hy).ne'
        (congrArg (fun z : (EuclideanSpace ℝ (Fin 3)) => z 0) hye)
  have hUsub : W.ribbonSet ∩ U ⊆ ⋃ j, γ (midIndex j) '' uIcc m f := fun z ⟨hz, hzU, hzS⟩ => by
    have hz' : z ∈ (W.restrict (columnBox a b)).ribbonSet :=
      hset ▸ ⟨hz, openColumn_subset_columnBox hzU⟩
    rw [h.covered] at hz'
    obtain ⟨i | j | i, y, hy, rfl⟩ := mem_iUnion.1 hz'
    · exact (hzS (mem_iUnion.2 ⟨.inl i, y, hy, rfl⟩)).elim
    · exact mem_iUnion.2 ⟨j, y, hy, rfl⟩
    · exact (hzS (mem_iUnion.2 ⟨.inr i, y, hy, rfl⟩)).elim
  have hcol : ∀ d ∈ W.ribbons, ∀ j : Fin 2, ∀ y ∈ uIcc m f,
      d.framed.proj = γ (midIndex j) y → d ∈ (W.restrict (columnBox a b)).ribbons :=
    fun d hd j y hy he => ⟨hd, he ▸ (hset.subset (hmem (midIndex j) y hy)).2⟩
  have hq : ∀ j : Fin 2, γ (midIndex j) m = q := Fin.forall_fin_two.2 ⟨rfl, hmeet.symm⟩
  obtain ⟨H, Z, ε, hH, hZ, hε, hHq, hZq, hx, hdir⟩ :=
    exists_turning_graph (γ := fun j => γ (midIndex j)) hW hfm
      (fun j => h.continuousOn (midIndex j)) hheight
      (fun j y hy => (hset.subset (hmem (midIndex j) y hy)).1) (q := q)
      hq hlt
      (isOpen_openColumn.sdiff hS) hqU hUsub
      (fun d hd he => (h.framed_left d (hcol d hd 0 m left_mem_uIcc he)).2.ne')
      (fun d hd j y hy he => by
        have hd' := (h.ends d (hcol d hd j y (uIoo_subset_uIcc_self hy) he) (midIndex j) y hy he).2
        cases hb : (endAt e (midIndex (x := x) j)).2 <;>
          simp only [hb, cond_true, cond_false] at hd'
        exacts [hd'.ne, hd'.ne'])
  refine ⟨q 0, ε, H, Z, ⟨hH, hZ, hε, hHq, fun y hy hne => ?_, fun j t ht => ?_⟩, fun y hy => ?_,
    fun d hd y hy he => ?_⟩
  · have h1 := mul_pos hσf (hx y hy hne).1
    have h2 : 0 < (f - m) ^ 2 * (σ * (y - q 0) * deriv H y) := by linarith
    exact pos_of_mul_pos_right h2 (sq_nonneg _)
  · rcases ht.1.eq_or_lt with rfl | h0
    · simp only [mul_zero, add_zero, hHq]
      rw [turnPath_eq, hHq, hZq]
      have hq' : q = !₂[q 0, m, q 2] := by
        ext i
        fin_cases i
        exacts [rfl, hheight 0 m left_mem_uIcc, rfl]
      rw [← hq']
      exact hq j
    · have hy := IsTurn.mem_interval (x₀ := q 0) (j := j) ht
      obtain ⟨-, -, hg⟩ := hx _ hy (fun e => by fin_cases j <;> simp [armSign, h0.ne'] at e)
      rw [turnPath_eq]
      fin_cases j
      · rwa [if_pos (by simp [armSign, h0])] at hg
      · rwa [if_neg (by simp [armSign, h0.le])] at hg
  · rcases eq_or_ne y (q 0) with rfl | hne
    · rw [hHq]
      exact left_mem_uIcc
    · exact uIoo_subset_uIcc_self (hx y hy hne).2.1
  · rw [turnPath_eq] at he
    obtain ⟨r, hr, hd'⟩ := hdir d hd.1 y hy he
    refine ⟨r, hr, hd'.trans (congrArg (r • ·) ?_)⟩
    ext i
    fin_cases i <;> simp

end IsSliceCurves

/-- **The curves of a cup or a cap.** A picture of such a slice has no coupons and two middle
curves from a turning value to the upper or to the lower face, which meet there. -/
theorem exists_turning {P : SpacePicture κ Coupon} {e : TangleEnd κ}
    (h : IsSlice P x a b) (hin : ∀ z ∈ P.points, z 1 ∈ Icc a b)
    (hg : x.gen = .cup e ∨ x.gen = .cap e) :
    ∃ (f m : ℝ) (γ : SliceIndex x 2 → ℝ → (EuclideanSpace ℝ (Fin 3))),
      (x.gen = .cup e ∧ f = b ∨ x.gen = .cap e ∧ f = a) ∧ m ∈ Ioo a b ∧ P.coupons = ∅ ∧
        IsSliceCurves P x a b (fun _ => min m f) (fun _ => max m f) ![e, e.flip] γ ∧
        γ (midIndex 0) m = γ (midIndex 1) m ∧
        ∀ y ∈ uIcc m f, y ≠ m → γ (midIndex 0) y 0 < γ (midIndex 1) y 0 := by
  rcases hg with hg | hg
  · obtain ⟨lo, hi, γ, ⟨hC, m, hm, hlo, hhi, hmeet, hlt⟩, hγ⟩ := exists_isSliceCurves h hin
      (e := ![e, e.flip]) (S := fun C lo hi γ => C = ∅ ∧
        ∃ m ∈ Ioo a b, lo = (fun _ => min m b) ∧ hi = (fun _ => max m b) ∧
        γ 0 m = γ 1 m ∧ ∀ y ∈ uIcc m b, y ≠ m → γ 0 y 0 < γ 1 y 0)
      fun R hR => by
        rw [hg] at hR
        obtain ⟨h0, γ, m, hm, hγ, hmeet, hlt⟩ := hR
        refine ⟨_, _, γ, hγ, h0, m, hm, by simp [min_eq_left hm.2.le],
          by simp [max_eq_right hm.2.le], hmeet, fun y hy hne => hlt y ?_⟩
        rw [uIcc_of_le hm.2.le] at hy
        exact ⟨lt_of_le_of_ne hy.1 hne.symm, hy.2⟩
    exact ⟨b, m, γ, Or.inl ⟨hg, rfl⟩, hm, hC, hlo ▸ hhi ▸ hγ, hmeet, hlt⟩
  · obtain ⟨lo, hi, γ, ⟨hC, m, hm, hlo, hhi, hmeet, hlt⟩, hγ⟩ := exists_isSliceCurves h hin
      (e := ![e, e.flip]) (S := fun C lo hi γ => C = ∅ ∧
        ∃ m ∈ Ioo a b, lo = (fun _ => min m a) ∧ hi = (fun _ => max m a) ∧
        γ 0 m = γ 1 m ∧ ∀ y ∈ uIcc m a, y ≠ m → γ 0 y 0 < γ 1 y 0)
      fun R hR => by
        rw [hg] at hR
        obtain ⟨h0, γ, m, hm, hγ, hmeet, hlt⟩ := hR
        refine ⟨_, _, γ, hγ, h0, m, hm, by simp [min_eq_right hm.1.le],
          by simp [max_eq_left hm.1.le], hmeet, fun y hy hne => hlt y ?_⟩
        rw [uIcc_of_ge hm.1.le] at hy
        exact ⟨hy.1, lt_of_le_of_ne hy.2 hne⟩
    exact ⟨a, m, γ, Or.inr ⟨hg, rfl⟩, hm, hC, hlo ▸ hhi ▸ hγ, hmeet, hlt⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {φ : (EuclideanSpace ℝ (Fin 3)) → M} {T : ClosedEmbeddedRibbonGraph κ Coupon I M} {η : ℝ} {Q :
      SpacePicture κ Coupon}

/-- In the straight ends a point of the graph and one of the target at the same place have one
colour and vertical directions of the same sign. -/
theorem SliceTarget.sign_of_band (S : SliceTarget φ T x a b η Q) {d d' : RibbonPoint κ (𝓡 3)
    (EuclideanSpace ℝ (Fin 3))}
    (hd : d ∈ (slabPicture φ T a b).ribbons) (hd' : d' ∈ Q.ribbons)
    (he : d.framed.proj = d'.framed.proj)
    (hb : d.framed.proj 1 ∈ Icc a (a + η) ∪ Icc (b - η) b) :
    d.colour = d'.colour ∧ 0 < coord 1 d.direction * coord 1 d'.direction := by
  have hz := S.shown.inside _ (Or.inl ⟨d, hd, rfl⟩)
  have key : ∀ (s : List (TangleEnd κ)) (a' b' : ℝ),
      IsStraightRow (slabPicture φ T a b) s (fun j => nestPlace j) a' b' →
      IsStraightRow Q s (fun j => nestPlace j) a' b' → d.framed.proj 1 ∈ Icc a' b' →
      d.colour = d'.colour ∧ 0 < coord 1 d.direction * coord 1 d'.direction := by
    intro s a' b' hT hQ hy
    obtain ⟨j, hj, -, -, ⟨hc, hs⟩, -⟩ := hT.straight d hd ⟨hz.1.le, hz.2.1.le, hy⟩
    obtain ⟨j', hj', -, -, ⟨hc', hs'⟩, -⟩ := hQ.straight d' hd' (he ▸ ⟨hz.1.le, hz.2.1.le, hy⟩)
    obtain rfl : j = j' := hQ.strictMono.injective (by rw [← hj, ← hj', he])
    refine ⟨hc.trans hc'.symm, ?_⟩
    cases hb : (s.get j).2 <;> simp only [hb, cond_true, cond_false] at hs hs'
    exacts [mul_pos_of_neg_of_neg hs hs', mul_pos hs hs']
  rcases hb with hb | hb
  · exact key _ a (a + η) ((isNestRow_iff_slab le_rfl (by linarith [S.eta_pos, S.eta_lt])).1 S.low')
      S.low hb
  · exact key _ (b - η) b ((isNestRow_iff_slab (by linarith [S.eta_pos, S.eta_lt]) le_rfl).1
      S.high')
      S.high hb

/-- At the faces neither picture has a horizontal direction. -/
theorem SliceTarget.coord_ne_zero_of_face (S : SliceTarget φ T x a b η Q)
    {d : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hd : d ∈ (slabPicture φ T a b).ribbons ∨ d ∈ Q.ribbons)
    (hy : d.framed.proj 1 = a ∨ d.framed.proj 1 = b) : coord 1 d.direction ≠ 0 := by
  have h₁ : a + η ≤ b := by linarith [S.eta_pos, S.eta_lt]
  have h₂ : a ≤ b - η := by linarith [S.eta_pos, S.eta_lt]
  rcases hd with hd | hd
  · have hz := S.shown.inside _ (Or.inl ⟨d, hd, rfl⟩)
    rcases hy with hy | hy
    · exact coord_one_ne_zero_of_row ((isNestRow_iff_slab le_rfl h₁).1 S.low') hd
        ⟨hz.1.le, hz.2.1.le, hy.ge, by linarith [S.eta_pos]⟩
    · exact coord_one_ne_zero_of_row ((isNestRow_iff_slab h₂ le_rfl).1 S.high') hd
        ⟨hz.1.le, hz.2.1.le, by linarith [S.eta_pos], hy.le⟩
  · have hz := S.inside _ (Or.inl ⟨d, hd, rfl⟩)
    rcases hy with hy | hy
    · exact coord_one_ne_zero_of_row S.low hd
        ⟨hz.1.le, hz.2.1.le, hy.ge, by linarith [S.eta_pos]⟩
    · exact coord_one_ne_zero_of_row S.high hd
        ⟨hz.1.le, hz.2.1.le, by linarith [S.eta_pos], hy.le⟩

end RibbonSkein.OtherBridge
