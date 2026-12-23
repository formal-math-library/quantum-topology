import Canon.Bridge.Proofs.Skein.Ribbon.ArcShown
import Canon.Bridge.Proofs.Skein.Ribbon.FigureRows

/-!
# Arcs in rows

Arcs in the cube may consist, over an interval of heights, of vertical segments at consecutive
places of a nested row, with given ends. Seen in a slab they then show a straight row. Arcs that
are graphs over the height in a fixed order show vertical strands.

## Main definitions and results

* `RibbonSkein.OtherBridge.IsRowBand`, `IsRowBand.append`, `IsRowBand.isStraightRow`.
* `RibbonSkein.OtherBridge.isRowBand_graphs`.
* `RibbonSkein.OtherBridge.isVertical_graphs`.
* `RibbonSkein.OtherBridge.restrict_arcPicture`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd)
open Canon.Skein (RibbonPoint SpacePicture coord columnBox IsStraightRow IsVertical IsStrands)
open RibbonGraphB (outward)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {ι ι' : Type*} {a b : ℝ}

theorem rowPos_eq (k : ℕ) : rowPos k = 1 - 3 / 4 * (1 / 2) ^ k := by
  rw [rowPos, div_pow, one_pow, pow_add]
  field_simp
  ring

theorem rowPos_strictMono : StrictMono rowPos := fun i j h => by
  have := pow_lt_pow_right_of_lt_one₀ (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num) h
  rw [rowPos_eq, rowPos_eq]
  linarith

theorem rowPos_mem (k : ℕ) : rowPos k ∈ Ioo (0 : ℝ) 1 := by
  have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : (0 : ℝ) < (1 / 2) ^ k := by positivity
  rw [rowPos_eq]
  exact ⟨by linarith, by linarith⟩

theorem nestPlace_eq (k : ℕ) : nestPlace k = 2 * rowPos k - 1 := by
  rw [nestPlace, rowPos_eq, div_pow, one_pow]
  field_simp
  ring

/-- Over the heights in `I` the arcs are vertical segments at the places `o, o + 1, …` of a nested
row with the ends `s`. -/
structure IsRowBand (c : ι → ℝ → ℝ × ℝ × ℝ) (J : ι → Set ℝ) (σ : ι → ℝ) (k : ι → κ) (o : ℕ)
    (s : List (TangleEnd κ)) (I : Set ℝ) : Prop where
  places : ∀ i, ∀ u ∈ J i, (c i u).2.2 ∈ I → ∃ j e, s[j]? = some e ∧ k i = e.1 ∧
    c i u = (1 / 2, rowPos (o + j), (c i u).2.2) ∧
      ∃ r : ℝ, deriv (c i) u = (0, 0, r) ∧ 0 < r * σ i * outward e.2
  covered : ∀ j e, s[j]? = some e → ∀ t ∈ I, ∃ i, ∃ u ∈ J i, c i u = (1 / 2, rowPos (o + j), t)

/-- Bands side by side make a band. -/
theorem IsRowBand.append {c : ι → ℝ → ℝ × ℝ × ℝ} {c' : ι' → ℝ → ℝ × ℝ × ℝ} {J : ι → Set ℝ}
    {J' : ι' → Set ℝ} {σ : ι → ℝ} {σ' : ι' → ℝ} {k : ι → κ} {k' : ι' → κ} {o : ℕ}
    {s s' : List (TangleEnd κ)} {I : Set ℝ} (h : IsRowBand c J σ k o s I)
    (h' : IsRowBand c' J' σ' k' (o + s.length) s' I) :
    IsRowBand (Sum.elim c c') (Sum.elim J J') (Sum.elim σ σ') (Sum.elim k k') o (s ++ s') I where
  places := by
    rintro (i | i) u hu hI
    · obtain ⟨j, e, hj, hrest⟩ := h.places i u hu hI
      refine ⟨j, e, ?_, hrest⟩
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1, hj]
    · obtain ⟨j, e, hj, hk, hc, hrest⟩ := h'.places i u hu hI
      refine ⟨s.length + j, e, ?_, hk, ?_, hrest⟩
      · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hj]
      · simpa [Nat.add_assoc] using hc
  covered j e hj t ht := by
    rcases lt_or_ge j s.length with hlt | hge
    · obtain ⟨i, u, hu, he⟩ := h.covered j e
        (by rwa [List.getElem?_append_left hlt] at hj) t ht
      exact ⟨.inl i, u, hu, he⟩
    · obtain ⟨i, u, hu, he⟩ := h'.covered (j - s.length) e
        (by rwa [List.getElem?_append_right hge] at hj) t ht
      refine ⟨.inr i, u, hu, ?_⟩
      rw [show o + j = o + s.length + (j - s.length) by omega]
      exact he

/-- No arc makes a band of no place. -/
theorem isRowBand_nil {c : ι → ℝ → ℝ × ℝ × ℝ} {J : ι → Set ℝ} {σ : ι → ℝ} {k : ι → κ} {o : ℕ}
    {I : Set ℝ} (h : ∀ i, ∀ u ∈ J i, (c i u).2.2 ∉ I) : IsRowBand c J σ k o [] I where
  places i u hu hI := absurd hI (h i u hu)
  covered j e he := by simp at he

/-- The velocity of a graph that is vertical below a height. -/
theorem deriv_graphCurve_of_eqOn {X Y : ℝ → ℝ} {x y t : ℝ} {S : Set ℝ} (hX : Differentiable ℝ X)
    (hY : Differentiable ℝ Y) (hXS : EqOn X (fun _ => x) S) (hYS : EqOn Y (fun _ => y) S)
    (hS : UniqueDiffWithinAt ℝ S t) (ht : t ∈ S) :
    deriv (graphCurve X Y) t = (0, 0, 1) := by
  have h0 : ∀ {Z : ℝ → ℝ} {z : ℝ}, Differentiable ℝ Z → EqOn Z (fun _ => z) S → deriv Z t = 0 :=
    fun {Z z} hZ hZS => hS.eq_deriv _ (hZ t).hasDerivAt.hasDerivWithinAt
      ((hasDerivWithinAt_const t S z).congr hZS (hZS ht))
  rw [(hasDerivAt_graphCurve (hX t) (hY t)).deriv, h0 hX hXS, h0 hY hYS]

/-- Graphs over the height that rest at the places of a row over an interval make a band there. -/
theorem isRowBand_graphs {s : List (TangleEnd κ)} {n : ℕ} {X Y : Fin n → ℝ → ℝ}
    {e : Fin n → TangleEnd κ} (π : Fin n ≃ Fin s.length) (he : ∀ i, s.get (π i) = e i)
    (hX : ∀ i, Differentiable ℝ (X i)) (hY : ∀ i, Differentiable ℝ (Y i)) {o : ℕ} {I : Set ℝ}
    (hI : I ⊆ Icc 0 1) (hU : UniqueDiffOn ℝ I)
    (hXI : ∀ i, EqOn (X i) (fun _ => 1 / 2) I)
    (hYI : ∀ i, EqOn (Y i) (fun _ => rowPos (o + π i)) I) :
    IsRowBand (fun i => graphCurve (X i) (Y i)) (fun _ => Icc 0 1) (fun i => outward (e i).2)
      (fun i => (e i).1) o s I where
  places i u _ hu := by
    have hu' : u ∈ I := hu
    refine ⟨π i, e i, by rw [List.getElem?_eq_getElem (π i).2, ← he i]; rfl, rfl, ?_, 1,
      deriv_graphCurve_of_eqOn (hX i) (hY i) (hXI i) (hYI i) (hU u hu') hu', ?_⟩
    · simp only [graphCurve, hXI i hu', hYI i hu']
    · cases (e i).2 <;> simp [outward]
  covered j e' hj t ht := by
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hj
    refine ⟨π.symm ⟨j, hlt⟩, t, hI ht, ?_⟩
    simp only [graphCurve, hXI _ ht, hYI _ ht, Equiv.apply_symm_apply]

variable {c : ι → ℝ → ℝ × ℝ × ℝ} {J : ι → Set ℝ} {σ : ι → ℝ} {k : ι → κ}
  {K : Set ((Icc (0 : ℝ × ℝ) 1 → (EuclideanSpace ℝ (Fin 3))) × Canon.CouponLabel κ Coupon)}

/-- A band shows a straight row in the slab. -/
theorem IsRowBand.isStraightRow {s : List (TangleEnd κ)} {α β : ℝ} (hab : a < b)
    (h : IsRowBand c J σ k 0 s (Icc α β)) (hc : ∀ i, Differentiable ℝ (c i))
    (hγ : IsArcFamily (fun i => slabChart a b ∘ c i) J σ)
    (hK : ∀ e ∈ K, ∀ p, e.1 p 1 ∉ Icc (a + α * (b - a)) (a + β * (b - a))) :
    IsStraightRow (arcPicture (fun i => slabChart a b ∘ c i) J σ k K) s (fun j => nestPlace j)
      (a + α * (b - a)) (a + β * (b - a)) where
  strictMono i j hij := by
    simp only [nestPlace_eq]
    linarith [rowPos_strictMono (show (i : ℕ) < j from hij)]
  abs_lt j := by
    rw [nestPlace_eq, abs_lt]
    constructor <;> linarith [(rowPos_mem j).1, (rowPos_mem j).2]
  coupons := eq_empty_iff_forall_notMem.2 fun e ⟨he, p, hp⟩ => hK e he p hp.2.2
  covered j y hy := by
    have hba : 0 < b - a := sub_pos.2 hab
    obtain ⟨i, u, hu, he⟩ := h.covered j _ (List.getElem?_eq_getElem j.2) ((y - a) / (b - a))
      ⟨by rw [le_div_iff₀ hba]; linarith [hy.1], by rw [div_le_iff₀ hba]; linarith [hy.2]⟩
    rw [ribbonSet_arcPicture]
    refine mem_iUnion.2 ⟨i, u, hu, ?_⟩
    rw [comp_apply, he, nestPlace_eq]
    ext l
    fin_cases l <;> simp [slabChart, div_mul_cancel₀ _ hba.ne']
  straight := by
    rintro d hd hbox
    have hleft := hγ.isFramedLeft hd
    obtain ⟨i, u, hu, r, hr, rfl⟩ := hd
    have hba : 0 < b - a := sub_pos.2 hab
    have hh : (c i u).2.2 ∈ Icc α β := by
      have h1 : a + α * (b - a) ≤ a + (c i u).2.2 * (b - a) := hbox.2.2.1
      have h2 : a + (c i u).2.2 * (b - a) ≤ a + β * (b - a) := hbox.2.2.2
      exact ⟨le_of_mul_le_mul_right (by linarith) hba, le_of_mul_le_mul_right (by linarith) hba⟩
    obtain ⟨j, e, hj, hk, he, q, hq, hpos⟩ := h.places i u hu hh
    obtain ⟨hlt, hje⟩ := List.getElem?_eq_some_iff.1 hj
    have hd : (leftPoint (slabChart a b (c i u))
        ((r * σ i) • deriv (slabChart a b ∘ c i) u) (k i)).direction.2 =
        (!₂[0, r * σ i * ((b - a) * q), 0] : (EuclideanSpace ℝ (Fin 3))) := by
      show (r * σ i) • deriv (slabChart a b ∘ c i) u = _
      rw [deriv_slabChart_comp a b (hc i u), hq, slabLinear_apply]
      ext l
      fin_cases l <;> simp
    refine ⟨⟨j, hlt⟩, ?_, ?_, hleft, ⟨by rw [List.get_eq_getElem, hje]; exact hk, ?_⟩, ?_, ?_⟩
    · show slabChart a b (c i u) 0 = nestPlace j
      rw [he, nestPlace_eq]
      simp [slabChart]
    · show slabChart a b (c i u) 2 = 0
      rw [he]
      simp [slabChart]
    · rw [List.get_eq_getElem, hje]
      simp only [coord, comp_apply, hd]
      have := mul_pos (mul_pos hr hba) hpos
      cases he2 : e.2 <;> simp [he2, outward] at this ⊢ <;> nlinarith
    · simp [coord, hd]
    · simp [coord, hd]

/-- A part of the arcs in a region is seen there as their picture. -/
theorem restrict_arcPicture {γ : ι → ℝ → (EuclideanSpace ℝ (Fin 3))} (f : ι' → ι) {U : Set
    (EuclideanSpace ℝ (Fin 3))}
    (hin : ∀ j, ∀ t ∈ J (f j), γ (f j) t ∈ U) (hout : ∀ i ∉ range f, ∀ t ∈ J i, γ i t ∉ U)
    {K' : Set ((Icc (0 : ℝ × ℝ) 1 → (EuclideanSpace ℝ (Fin 3))) × Canon.CouponLabel κ Coupon)}
    (hK : {e ∈ K | ∃ p, e.1 p ∈ U} = K') :
    (arcPicture γ J σ k K).restrict U =
      arcPicture (fun j => γ (f j)) (fun j => J (f j)) (fun j => σ (f j)) (fun j => k (f j)) K' :=
          by
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) hK
  · rintro ⟨⟨i, t, ht, r, hr, rfl⟩, hU⟩
    obtain ⟨j, rfl⟩ : i ∈ range f := by_contra fun hi => hout i hi t ht hU
    exact ⟨j, t, ht, r, hr, rfl⟩
  · rintro ⟨j, t, ht, r, hr, rfl⟩
    exact ⟨⟨f j, t, ht, r, hr, rfl⟩, hin j t ht⟩

/-- The curve over the heights of a graph seen in the slab. -/
def heightCurve (a b : ℝ) (X Y : ℝ → ℝ) (y : ℝ) : (EuclideanSpace ℝ (Fin 3)) :=
  slabChart a b (graphCurve X Y ((y - a) / (b - a)))

/-- Graphs seen in the slab are strands. -/
theorem isStrands_graphs (hab : a < b) {n : ℕ} {e : Fin n → TangleEnd κ} {X Y : Fin n → ℝ → ℝ}
    (hX : ∀ i, Differentiable ℝ (X i)) (hY : ∀ i, Differentiable ℝ (Y i))
    (hγ : IsArcFamily (fun i => slabChart a b ∘ graphCurve (X i) (Y i)) (fun _ => Icc 0 1)
      fun i => outward (e i).2) :
    IsStrands (arcPicture (Coupon := Coupon) (fun i => slabChart a b ∘ graphCurve (X i) (Y i))
      (fun _ => Icc 0 1) (fun i => outward (e i).2) (fun i => (e i).1) ∅) e (fun _ => a) (fun _ =>
          b)
      fun i => heightCurve a b (X i) (Y i) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hmem : ∀ y ∈ Icc a b, (y - a) / (b - a) ∈ Icc (0 : ℝ) 1 := fun y hy =>
    ⟨div_nonneg (by linarith [hy.1]) hba.le, (div_le_one hba).2 (by linarith [hy.2])⟩
  refine ⟨fun i => ?_, fun i y _ => ?_, ?_, fun d hd => ⟨hγ.isFramedLeft hd, ?_⟩⟩
  · exact ((contDiff_slabChart (a := a) (b := b)).continuous.comp (((hX i).continuous.prodMk
      ((hY i).continuous.prodMk continuous_id)).comp (by fun_prop))).continuousOn
  · simp [heightCurve, slabChart, graphCurve, div_mul_cancel₀ _ hba.ne']
  · rw [ribbonSet_arcPicture]
    refine iUnion_congr fun i => Set.ext fun q => ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨a + t * (b - a), ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩,
        by simp [heightCurve, mul_div_cancel_right₀ _ hba.ne']⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, hmem y hy, rfl⟩
  · intro i y hy he
    obtain ⟨j, t, ht, r, hr, rfl⟩ := hd
    obtain ⟨rfl, -⟩ := hγ.injective j i t ht _ (hmem y (Ioo_subset_Icc_self hy)) he
    refine ⟨rfl, ?_⟩
    have hd : coord 1 (leftPoint ((slabChart a b ∘ graphCurve (X j) (Y j)) t)
        ((r * outward (e j).2) • deriv (slabChart a b ∘ graphCurve (X j) (Y j)) t)
        (e j).1).direction = r * outward (e j).2 * (b - a) := by
      show ((r * outward (e j).2) • deriv (slabChart a b ∘ graphCurve (X j) (Y j)) t :
          (EuclideanSpace ℝ (Fin 3))) 1 = _
      rw [deriv_slabChart_comp a b (hasDerivAt_graphCurve (hX j t) (hY j t)).differentiableAt,
        (hasDerivAt_graphCurve (hX j t) (hY j t)).deriv, slabLinear_apply]
      simp
    simp only [comp_apply] at hd ⊢
    rw [hd]
    cases (e j).2 <;> simp only [outward, cond_true, cond_false] <;>
      norm_num <;> nlinarith [mul_pos hr hba]

/-- Graphs in a fixed order show vertical strands. -/
theorem isVertical_graphs (hab : a < b) {s : List (TangleEnd κ)} {X Y : Fin s.length → ℝ → ℝ}
    (hX : ∀ i, Differentiable ℝ (X i)) (hY : ∀ i, Differentiable ℝ (Y i))
    (hγ : IsArcFamily (fun i => slabChart a b ∘ graphCurve (X i) (Y i)) (fun _ => Icc 0 1)
      fun i => outward (s.get i).2)
    (hlt : ∀ i j, i < j → ∀ t ∈ Icc (0 : ℝ) 1, Y i t < Y j t) :
    IsVertical (arcPicture (Coupon := Coupon) (fun i => slabChart a b ∘ graphCurve (X i) (Y i))
      (fun _ => Icc 0 1) (fun i => outward (s.get i).2) (fun i => (s.get i).1) ∅) s a b := by
  refine ⟨rfl, _, isStrands_graphs hab hX hY hγ, fun i j hij y hy => ?_⟩
  have hba : 0 < b - a := sub_pos.2 hab
  have := hlt i j hij ((y - a) / (b - a))
    ⟨div_nonneg (by linarith [hy.1]) hba.le, (div_le_one hba).2 (by linarith [hy.2])⟩
  simp [heightCurve, slabChart, graphCurve]
  linarith

end RibbonSkein.OtherBridge
