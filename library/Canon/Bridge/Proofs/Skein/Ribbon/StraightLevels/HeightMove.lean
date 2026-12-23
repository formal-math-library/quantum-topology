import Canon.Bridge.Proofs.Skein.Ribbon.StraightLevels.MovedPicture
import Canon.Bridge.Proofs.Skein.Ribbon.StraightLevels.OrderedMove
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Compact
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.SqueezeMaps
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.HeightChange

/-!
# Changing the heights inside a column

An increasing change of the heights, the identity near and beyond the two ends of a column that
holds what the graph has in it away from its sides, is a move of the graph in the column. It
carries the slices shown there to slices and straight rows to straight rows.

## Main results

* `RibbonSkein.OtherBridge.exists_height_move`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph ManifoldOrientation)
open Canon.Skein (RibbonPicture RibbonPoint SpacePicture IsPositiveEmbedding coord columnBox
  IsFramedLeft flatCoupon heightChange heightChange_apply_one contDiff_heightChange
  fderiv_heightChange evenCutoff contDiff_evenCutoff evenCutoff_of_le_abs evenCutoff_of_abs_le)

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : (EuclideanSpace ℝ (Fin 3)) → M}

/-- An increasing map of the line that is the identity outside an interval is an increasing
bijection. -/
theorem exists_orderIso_eq {g : ℝ → ℝ} (hg : Continuous g) (hm : StrictMono g) {a b : ℝ}
    (hlow : ∀ t ≤ a, g t = t) (hhigh : ∀ t, b ≤ t → g t = t) : ∃ h : ℝ ≃o ℝ, ⇑h = g :=
  ⟨hm.orderIsoOfSurjective g (hg.surjective
    ((tendsto_congr' ((eventually_ge_atTop b).mono hhigh)).2 tendsto_id)
    ((tendsto_congr' ((eventually_le_atBot a).mono hlow)).2 tendsto_id)), rfl⟩

/-- The coordinates of a vector under a change of the heights. -/
theorem coord_tangentMap_heightChange {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (b : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    coord 0 (tangentMap (𝓡 3) (𝓡 3) (heightChange g) b) = coord 0 b ∧
      coord 1 (tangentMap (𝓡 3) (𝓡 3) (heightChange g) b) = deriv g (b.proj 1) * coord 1 b ∧
      coord 2 (tangentMap (𝓡 3) (𝓡 3) (heightChange g) b) = coord 2 b := by
  obtain ⟨x, v⟩ := b
  have e := fun i : Fin 3 => congrArg (fun z : (EuclideanSpace ℝ (Fin 3)) => z i)
      (fderiv_heightChange hg x (v : (EuclideanSpace ℝ (Fin 3))))
  simp only [coord_tangentMap]
  exact ⟨(e 0).trans rfl, (e 1).trans rfl, (e 2).trans rfl⟩

/-- **Changing the heights.** If inside the column the graph stays away from the sides and the
framings turn the directions anticlockwise, an increasing change of the heights that is the
identity near the ends, affine on flat coupons, moves the graph in the column; slices and straight
rows there go to slices and straight rows, and a slab without coupons at which the change is the
identity keeps its picture. -/
theorem exists_height_move [T2Space M] (hφ : IsPositiveEmbedding o φ)
    (T : ClosedEmbeddedRibbonGraph κ Coupon I M) {a a₁ b₁ b : ℝ} (ha : a < a₁) (hb : b₁ < b)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ∀ t, 0 < deriv g t) (hlow : ∀ t ≤ a₁, g t = t)
    (hhigh : ∀ t, b₁ ≤ t → g t = t)
    (hstrand : ∀ q ∈ strandSet φ T, q ∈ columnBox a b → |q 0| < 1 ∧ |q 2| < 1)
    (hcoupon : ∀ c, (∃ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c p ∈ φ '' columnBox a b) →
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c p ∈ φ '' {z | |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 ∈ Ioo a b})
    (hleft : ∀ d ∈ (slabPicture φ T a b).ribbons, IsFramedLeft d)
    (hflat : ∀ (c : (EuclideanSpace ℝ (Fin 3))) (r k : ℝ) (l : Canon.CouponLabel κ Coupon), 0 < r →
        0 < k →
      ((fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon c r k p), l) ∈ (slabPicture φ T a b).coupons →
      ∀ t ∈ Icc (c 1) (c 1 + k), g t = g (c 1) + (t - c 1) * ((g (c 1 + k) - g (c 1)) / k)) :
    ∃ (h : ℝ ≃o ℝ) (T' : ClosedEmbeddedRibbonGraph κ Coupon I M), ⇑h = g ∧
      IsMovedIn φ (columnBox a b) T T' ∧
      IsOrderedMove (heightChange g) h (slabPicture φ T a b) (slabPicture φ T' a b) a b ∧
      (∀ q ∈ strandSet φ T', q ∈ columnBox a b → |q 0| < 1 ∧ |q 2| < 1) ∧
      (∀ c, (∃ p ∈ Icc (0 : ℝ × ℝ) 1, T'.1.coupon c p ∈ φ '' columnBox a b) →
        ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
          T'.1.coupon c p ∈ φ '' {z | |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 ∈ Ioo a b}) ∧
      (∀ a' b', a ≤ a' → b' ≤ b → b' < a₁ ∨ b₁ < a' →
        (∀ c ∈ (spacePicture φ T).coupons, ∀ p, c.1 p ∉ columnBox a' b') →
        (spacePicture φ T').restrict (columnBox a' b') =
          (spacePicture φ T).restrict (columnBox a' b')) ∧
      ∀ (s : List (TangleEnd κ)) (a' b' : ℝ), a ≤ a' → a' ≤ b' → b' ≤ b →
        IsNestRow φ T s a' b' → IsNestRow φ T' s (g a') (g b') := by
  classical
  have hm : StrictMono g := strictMono_of_deriv_pos hg'
  obtain ⟨h, hh⟩ := exists_orderIso_eq hg.continuous hm hlow hhigh
  have hga : g a = a := hlow a ha.le
  have hgb : g b = b := hhigh b hb.le
  have hproj : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : (EuclideanSpace ℝ (Fin 3)) => q i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  -- what the graph has in the column
  have hclosed : IsClosed (columnBox a b) :=
    ((isClosed_le (hproj 0).continuous.abs continuous_const).inter
      ((isClosed_le (hproj 2).continuous.abs continuous_const).inter
        (isClosed_Icc.preimage (hproj 1).continuous)))
  set K := (strandSet φ T ∪ couponSet φ T) ∩ columnBox a b
  have hK : IsCompact K := by
    refine (Canon.Skein.isCompact_columnBox a b).inter_left ?_
    rw [strandSet, couponSet, ← preimage_union]
    exact T.1.isCompact_image.isClosed.preimage hφ.1.continuous
  have hK1 : ∀ q ∈ K, |q 0| < 1 ∧ |q 2| < 1 := by
    rintro q ⟨hq | hq, hqC⟩
    · exact hstrand q hq hqC
    · obtain ⟨c, p, hp, he⟩ := mem_iUnion.1 hq
      obtain ⟨z, hz, hze⟩ := hcoupon c ⟨p, hp, q, hqC, he.symm⟩ p hp
      obtain rfl := hφ.1.injective (hze.trans he)
      exact ⟨hz.1, hz.2.1⟩
  obtain ⟨ρ, hρ, hρK⟩ := hK.exists_forall_le' (a := 0)
    (f := fun q => 1 - max |q 0| |q 2|) (by fun_prop) fun q hq => by
      simpa using sub_pos.2 (max_lt (hK1 q hq).1 (hK1 q hq).2)
  set ρ' := min ρ 1
  have hρ' : 0 < ρ' ∧ ρ' ≤ 1 ∧ ρ' ≤ ρ :=
    ⟨lt_min hρ one_pos, min_le_right _ _, min_le_left _ _⟩
  set χ : (EuclideanSpace ℝ (Fin 3)) → ℝ := fun q =>
    evenCutoff (1 - ρ' / 2) (1 - ρ' / 4) (q 0) * evenCutoff (1 - ρ' / 2) (1 - ρ' / 4) (q 2)
  have hχ : ContDiff ℝ ∞ χ :=
    ((contDiff_evenCutoff _ _).comp (hproj 0)).mul ((contDiff_evenCutoff _ _).comp (hproj 2))
  have hχ0 : ∀ q, ¬(|q 0| ≤ 1 ∧ |q 2| ≤ 1) → χ q = 0 := fun q hq => by
    rcases not_and_or.1 hq with h | h
    · simp [χ, evenCutoff_of_le_abs (c := 1 - ρ' / 2) (d := 1 - ρ' / 4) (by linarith)
        (by linarith) (show 1 - ρ' / 4 ≤ |q 0| by linarith)]
    · simp [χ, evenCutoff_of_le_abs (c := 1 - ρ' / 2) (d := 1 - ρ' / 4) (by linarith)
        (by linarith) (show 1 - ρ' / 4 ≤ |q 2| by linarith)]
  have hχ1 : ∀ q ∈ K, ∀ᶠ p in 𝓝 q, χ p = 1 := fun q hq => by
    have h0 : |q 0| < 1 - ρ' / 2 ∧ |q 2| < 1 - ρ' / 2 := by
      have := hρK q hq
      constructor <;> linarith [le_max_left |q 0| |q 2|, le_max_right |q 0| |q 2|]
    filter_upwards [(isOpen_lt (hproj 0).continuous.abs continuous_const).mem_nhds h0.1,
      (isOpen_lt (hproj 2).continuous.abs continuous_const).mem_nhds h0.2] with p hp hp'
    simp [χ, evenCutoff_of_abs_le (c := 1 - ρ' / 2) (d := 1 - ρ' / 4) (by linarith)
      (by linarith) (show |p 0| ≤ 1 - ρ' / 2 from le_of_lt hp),
      evenCutoff_of_abs_le (c := 1 - ρ' / 2) (d := 1 - ρ' / 4) (by linarith)
      (by linarith) (show |p 2| ≤ 1 - ρ' / 2 from le_of_lt hp')]
  -- the family
  set G : ℝ → ℝ → ℝ := fun s y => y + s * (g y - y)
  set f : ℝ → (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) := fun s q => q + (s * χ q *
      (g (q 1) - q 1)) • EuclideanSpace.single 1 1
  have hf : ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3)) => f p.1 p.2 :=
    contDiff_snd.add (((contDiff_fst.mul (hχ.comp contDiff_snd)).mul
      ((hg.comp ((hproj 1).comp contDiff_snd)).sub ((hproj 1).comp contDiff_snd))).smul
        contDiff_const)
  have hfC : ∀ s q, q ∉ columnBox a b → f s q = q := fun s q hq => by
    by_cases h : |q 0| ≤ 1 ∧ |q 2| ≤ 1
    · have : g (q 1) = q 1 := by
        rcases not_and_or.1 (fun hy : a ≤ q 1 ∧ q 1 ≤ b => hq ⟨h.1, h.2, hy⟩) with h | h
        exacts [hlow _ (by linarith [not_le.1 h]), hhigh _ (by linarith [not_le.1 h])]
      simp [f, this]
    · simp [f, hχ0 q h]
  have hG : ∀ s ∈ Icc (0 : ℝ) 1, StrictMono (G s) ∧ ∀ y, 0 < 1 + s * (deriv g y - 1) := by
    intro s hs
    have hd : ∀ y, 0 < 1 + s * (deriv g y - 1) := fun y => by
      rcases hs.1.eq_or_lt with h | h
      · subst h; simp
      · nlinarith [mul_pos h (hg' y), hs.2]
    refine ⟨strictMono_of_deriv_pos fun y => ?_, hd⟩
    have : HasDerivAt (G s) (1 + s * (deriv g y - 1)) y := (hasDerivAt_id' y).fun_add
      ((((hg.differentiable (by simp)) y).hasDerivAt.fun_sub (hasDerivAt_id' y)).const_mul s)
    rw [this.deriv]
    exact hd y
  have hfG : ∀ s, ∀ q ∈ K, f s q = heightChange (G s) q := fun s q hq => by
    have := (hχ1 q hq).self_of_nhds
    ext i
    fin_cases i <;> simp [f, heightChange, G, this]
  have hfbox : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ K, f s q ∈ columnBox a b := fun s hs q hq => by
    rw [hfG s q hq]
    obtain ⟨-, h0, h2, h1⟩ := hq
    refine ⟨by simpa [heightChange] using h0, by simpa [heightChange] using h2, ?_⟩
    rw [heightChange_apply_one]
    have e1 : G s a = a := by simp [G, hga]
    have e2 : G s b = b := by simp [G, hgb]
    exact ⟨e1.symm.trans_le ((hG s hs).1.monotone h1.1), ((hG s hs).1.monotone h1.2).trans_eq e2⟩
  have hcase : ∀ q ∈ strandSet φ T ∪ couponSet φ T, q ∈ K ∨ q ∉ columnBox a b := fun q hq =>
    or_iff_not_imp_right.2 fun h => ⟨hq, not_not.1 h⟩
  have heq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ strandSet φ T ∪ couponSet φ T,
      ∀ q' ∈ strandSet φ T ∪ couponSet φ T, f s q = f s q' → q = q' := by
    intro s hs q hq q' hq' he
    rcases hcase q hq with hb | hb <;> rcases hcase q' hq' with hb' | hb'
    · rw [hfG s q hb, hfG s q' hb'] at he
      have hk := fun i : Fin 3 => congrArg (fun z : (EuclideanSpace ℝ (Fin 3)) => z i) he
      ext i
      fin_cases i
      · simpa [heightChange] using hk 0
      · exact (hG s hs).1.injective (by simpa [heightChange] using hk 1)
      · simpa [heightChange] using hk 2
    · rw [hfC s q' hb'] at he
      exact absurd (he ▸ hfbox s hs q hb) hb'
    · rw [hfC s q hb] at he
      exact absurd (he ▸ hfbox s hs q' hb') hb
    · rwa [hfC s q hb, hfC s q' hb'] at he
  have himm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ strandSet φ T ∪ couponSet φ T,
      Injective (fderiv ℝ (f s) q) := by
    intro s hs q hq
    rcases hcase q hq with hb | hb
    · have he : f s =ᶠ[𝓝 q] heightChange (G s) := by
        filter_upwards [hχ1 q hb] with p hp
        ext i
        fin_cases i <;> simp [f, heightChange, G, hp]
      have hGs : ContDiff ℝ ∞ (G s) := by simp only [G]; fun_prop
      rw [he.fderiv_eq]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      rw [fderiv_heightChange hGs] at hv
      have hd : deriv (G s) (q 1) = 1 + s * (deriv g (q 1) - 1) :=
        ((hasDerivAt_id' (q 1)).fun_add ((((hg.differentiable (by simp)) _).hasDerivAt.fun_sub
          (hasDerivAt_id' _)).const_mul s)).deriv
      have hk := fun i : Fin 3 => congrArg (fun z : (EuclideanSpace ℝ (Fin 3)) => z i) hv
      have h1 := hk 1
      simp [hd, ((hG s hs).2 (q 1)).ne'] at h1
      ext i
      fin_cases i
      · simpa using hk 0
      · simpa using h1
      · simpa using hk 2
    · have : f s =ᶠ[𝓝 q] id := by
        filter_upwards [hclosed.isOpen_compl.mem_nhds hb] with p hp using hfC s p hp
      rw [this.fderiv_eq, fderiv_id]
      exact fun _ _ h => h
  let m : SpaceMove φ T :=
    { strandFamily := f
      couponFamily := f
      supp := columnBox a b
      isCompact_supp := Canon.Skein.isCompact_columnBox a b
      smooth_strandFamily := hf
      smooth_couponFamily := hf
      strandFamily_zero := fun q => by simp [f]
      couponFamily_zero := fun q => by simp [f]
      strandFamily_of_notMem := hfC
      couponFamily_of_notMem := hfC
      immersed_strand := fun s hs q hq => himm s hs q (Or.inl hq)
      immersed_coupon := fun s hs q hq => himm s hs q (Or.inr hq)
      injOn_strand := fun s hs q hq q' hq' => heq s hs q (Or.inl hq) q' (Or.inl hq')
      injOn_coupon := fun s hs q hq q' hq' => heq s hs q (Or.inr hq) q' (Or.inr hq')
      eq_of_eq := fun s hs q hq q' hq' => heq s hs q (Or.inl hq) q' (Or.inr hq')
      agree := fun s _ q c p _ => ⟨rfl, fun w _ => ⟨1, one_pos, (one_smul ℝ _).symm⟩⟩ }
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨T', hmv, hpic, hres⟩ := m.exists_isMovedIn hφ (C := columnBox a b) subset_rfl
    (fun q hq hqC => hfbox 1 h1 q ⟨Or.inl hq, hqC⟩) fun c hc p hp => by
      obtain ⟨z, hz, he⟩ := hcoupon c hc p hp
      have hzC : z ∈ columnBox a b := ⟨hz.1.le, hz.2.1.le, Ioo_subset_Icc_self hz.2.2⟩
      exact ⟨z, hzC, he.symm, hfbox 1 h1 z ⟨Or.inr (mem_iUnion.2 ⟨c, p, hp, he.symm⟩), hzC⟩⟩
  -- the picture of the moved graph in the column
  set P := (spacePicture φ T).restrict (columnBox a b)
  have hdir : ∀ d ∈ (spacePicture φ T).ribbons, d.direction.proj = d.framed.proj := fun d hd =>
    direction_proj_of_mem_ribbons hφ.1.injective hd
  have hPK : ∀ d ∈ P.ribbons, d.framed.proj ∈ K := fun d hd => by
    refine ⟨Or.inl ?_, hd.2⟩
    rw [← ribbonSet_spacePicture hφ]
    exact ⟨d, hd.1, rfl⟩
  have hPcK : ∀ c ∈ P.coupons, ∀ p, c.1 p ∈ K ∧ c.1 p 1 ∈ Ioo a b ∧ |c.1 p 0| < 1 ∧
      |c.1 p 2| < 1 := fun c hc p => by
    obtain ⟨⟨i, hi⟩, p₀, hp₀⟩ := hc
    have hi' : ∀ p' : Icc (0 : ℝ × ℝ) 1, T.1.coupon i p' = φ (c.1 p') := fun p' =>
      congrFun (congrArg Prod.fst hi) p'
    obtain ⟨z, hz, he⟩ := hcoupon i ⟨p₀, p₀.2, hi' p₀ ▸ ⟨_, hp₀, rfl⟩⟩ p p.2
    obtain rfl : z = c.1 p := hφ.1.injective (he.trans (hi' p))
    exact ⟨⟨Or.inr (mem_iUnion.2 ⟨i, p, p.2, hi' p⟩),
      hz.1.le, hz.2.1.le, Ioo_subset_Icc_self hz.2.2⟩, hz.2.2, hz.1, hz.2.1⟩
  have hnear : ∀ q ∈ K, f 1 =ᶠ[𝓝 q] heightChange g := fun q hq => by
    filter_upwards [hχ1 q hq] with p hp
    ext i
    fin_cases i <;> simp [f, heightChange, hp]
  have hrib : ((spacePicture φ T').restrict (columnBox a b)).ribbons =
      movePoint (heightChange g) '' P.ribbons := by
    rw [hres]
    exact image_congr fun d hd => movePoint_congr (hnear _ (hPK d hd)) (hdir d hd.1)
  have hcpn : ((spacePicture φ T').restrict (columnBox a b)).coupons =
      (fun c => (heightChange g ∘ c.1, c.2)) '' P.coupons := by
    rw [hres]
    exact image_congr fun c hc =>
      Prod.ext (funext fun p => (hnear _ (hPcK c hc p).1).self_of_nhds) rfl
  have hdet : ∀ d ∈ P.ribbons,
      planeDet (movePoint (heightChange g) d) = deriv g (d.framed.proj 1) * planeDet d := by
    intro d hd
    rw [planeDet_movePoint (a := 1) (b := 0) (c := deriv g (d.framed.proj 1)) (e := 0)
      (hdir d hd.1) fun v => by rw [fderiv_heightChange hg]; simp]
    ring
  have hframed : ∀ d ∈ P.ribbons, 0 < planeDet (movePoint (heightChange g) d) := fun d hd => by
    rw [hdet d hd]
    exact mul_pos (hg' _) (isFramedLeft_flattenPoint.1 (hleft _ (mem_image_of_mem _ hd)))
  have hsign : ∀ d ∈ P.ribbons,
      (0 < coord 1 (movePoint (heightChange g) d).direction ↔ 0 < coord 1 d.direction) ∧
      (coord 1 (movePoint (heightChange g) d).direction < 0 ↔ coord 1 d.direction < 0) := by
    intro d _
    show (0 < coord 1 (tangentMap (𝓡 3) (𝓡 3) (heightChange g) d.direction) ↔ _) ∧
      (coord 1 (tangentMap (𝓡 3) (𝓡 3) (heightChange g) d.direction) < 0 ↔ _)
    rw [(coord_tangentMap_heightChange hg d.direction).2.1]
    exact ⟨⟨fun h => pos_of_mul_pos_right h (hg' _).le, fun h => mul_pos (hg' _) h⟩,
      ⟨fun h => neg_of_mul_neg_right h (hg' _).le, fun h => mul_neg_of_pos_of_neg (hg' _) h⟩⟩
  have hslab : ∀ {Q : SpacePicture κ Coupon},
      (∀ d ∈ Q.ribbons, d.framed.proj 1 ∈ Icc a b) →
      (∀ c ∈ Q.coupons, ∃ p, c.1 p 1 ∈ Icc a b) →
      Q.restrict {z | z 1 ∈ Icc a b} = Q := fun {Q} h1 h2 =>
    Prod.ext (Set.ext fun d => ⟨And.left, fun hd => ⟨hd, h1 d hd⟩⟩)
      (Set.ext fun c => ⟨And.left, fun hc => ⟨hc, h2 c hc⟩⟩)
  have eP : (slabPicture φ T a b).restrict {z | z 1 ∈ Icc a b} = slabPicture φ T a b :=
    hslab (by rintro _ ⟨d, hd, rfl⟩; exact hd.2.2.2) fun c hc => hc.2.imp fun _ hp => hp.2.2
  have eQ : (slabPicture φ T' a b).restrict {z | z 1 ∈ Icc (h a) (h b)} =
      slabPicture φ T' a b := by
    rw [hh, hga, hgb]
    exact hslab (by rintro _ ⟨d, hd, rfl⟩; exact hd.2.2.2) fun c hc => hc.2.imp fun _ hp => hp.2.2
  refine ⟨h, T', hh, hmv, ?_, ?_, ?_, ?_, ?_⟩
  · -- slices go to slices
    refine ⟨(contDiff_heightChange hg).continuous, fun z _ => by simp [heightChange, hh],
      fun z _ z' _ _ h0 => by simpa [heightChange] using h0,
      fun z _ z' _ _ h0 => ⟨by simpa [heightChange] using h0,
        fun h2 => by simpa [heightChange] using h2⟩, ?_, ?_, ?_, ?_⟩
    · rw [eP, eQ, slabPicture, slabPicture]
      simp only [RibbonPicture.ribbonSet, flatten, RibbonPicture.ribbons, image_image]
      rw [show ((spacePicture φ T').restrict (columnBox a b)).1 = _ from hrib, image_image]
      rfl
    · rw [eQ, eP]
      rintro _ ⟨d', hd', rfl⟩
      obtain ⟨d, hd, rfl⟩ := hrib.subset hd'
      exact ⟨isFramedLeft_flattenPoint.2 (hframed d hd), flattenPoint d, ⟨d, hd, rfl⟩, rfl, rfl,
        hsign d hd⟩
    · rw [eP, eQ]
      exact hcpn
    · intro c r k l hr hk hc
      rw [eP] at hc
      have haff := hflat c r k l hr hk hc
      have hgt : g (c 1) < g (c 1 + k) := hm (by linarith)
      refine ⟨!₂[c 0, g (c 1), c 2], r, g (c 1 + k) - g (c 1), hr, by linarith, fun p => ?_⟩
      obtain ⟨⟨-, h1⟩, -, h2⟩ := p.2
      simp only [Prod.snd_zero, Prod.snd_one] at h1 h2
      ext i
      fin_cases i <;> simp [heightChange, flatCoupon]
      rw [haff _ ⟨by nlinarith [mul_nonneg hk.le h1],
        by nlinarith [mul_le_mul_of_nonneg_left h2 hk.le]⟩]
      field_simp
      ring
  · intro q hq hqC
    rw [← ribbonSet_spacePicture hφ] at hq
    obtain ⟨d', hd', rfl⟩ := hq
    obtain ⟨d, hd, rfl⟩ := hrib.subset ⟨hd', hqC⟩
    have := hK1 _ (hPK d hd)
    show |heightChange g d.framed.proj 0| < 1 ∧ |heightChange g d.framed.proj 2| < 1
    simpa [heightChange] using this
  · rintro c' ⟨p₀, hp₀, z₀, hz₀, he₀⟩ p hp
    -- a coupon that meets the column comes from one
    have hc' : ((fun p : Icc (0 : ℝ × ℝ) 1 => T'.1.coupon c' p), T'.1.label c') ∈
        ((RibbonPicture.ofGraph T'.1)).coupons := ⟨c', rfl⟩
    by_cases hall : ∀ p : Icc (0 : ℝ × ℝ) 1, T'.1.coupon c' p ∈ φ '' columnBox a b
    · choose z hz hze using hall
      have hzc : (z, T'.1.label c') ∈ ((spacePicture φ T').restrict (columnBox a b)).coupons := by
        refine ⟨?_, ⟨p₀, hp₀⟩, hz _⟩
        show (φ ∘ z, T'.1.label c') ∈ (RibbonPicture.ofGraph T'.1).coupons
        rw [show φ ∘ z = fun p : Icc (0 : ℝ × ℝ) 1 => T'.1.coupon c' p from funext hze]
        exact hc'
      obtain ⟨c, hc, he⟩ := hcpn.subset hzc
      obtain ⟨-, hy, h0, h2⟩ := hPcK c hc ⟨p, hp⟩
      refine ⟨z ⟨p, hp⟩, ?_, hze ⟨p, hp⟩⟩
      have e : heightChange g (c.1 ⟨p, hp⟩) = z ⟨p, hp⟩ := congrFun (congrArg Prod.fst he) ⟨p, hp⟩
      rw [← e]
      refine ⟨by simpa [heightChange] using h0, by simpa [heightChange] using h2, ?_⟩
      rw [heightChange_apply_one]
      exact ⟨hga.symm.trans_lt (hm hy.1), (hm hy.2).trans_eq hgb⟩
    · obtain ⟨p₁, hp₁⟩ := not_forall.1 hall
      have hT : ((fun p : Icc (0 : ℝ × ℝ) 1 => T'.1.coupon c' p), T'.1.label c') ∈
          ((RibbonPicture.ofGraph T.1).restrict (φ '' columnBox a b)ᶜ).coupons :=
        (congrArg RibbonPicture.coupons hmv.2).subset ⟨hc', p₁, hp₁⟩
      obtain ⟨⟨c, hce⟩, -⟩ := hT
      have hce' : ∀ p' : Icc (0 : ℝ × ℝ) 1, T.1.coupon c p' = T'.1.coupon c' p' := fun p' =>
        congrFun (congrArg Prod.fst hce) p'
      obtain ⟨w, hw, hwe⟩ := hcoupon c ⟨p₀, hp₀, z₀, hz₀, he₀.trans (hce' ⟨p₀, hp₀⟩).symm⟩ p₁ p₁.2
      exact absurd ⟨w, ⟨hw.1.le, hw.2.1.le, Ioo_subset_Icc_self hw.2.2⟩, hwe.trans (hce' p₁)⟩ hp₁
  · -- slabs that keep their heights
    intro a' b' ha' hb' hout hnone
    have hsub : columnBox a' b' ⊆ columnBox a b := Canon.Skein.columnBox_subset ha' hb'
    have hfix : ∀ y ∈ Icc a' b', g y = y := fun y hy => hout.elim
      (fun h' => hlow y (hy.2.trans h'.le)) fun h' => hhigh y (h'.le.trans hy.1)
    have hback : ∀ y, g y ∈ Icc a' b' → g y = y := fun y hy => hm.injective (hfix _ hy)
    have hid : ∀ d ∈ P.ribbons, d.framed.proj 1 ∈ Icc a' b' →
        movePoint (heightChange g) d = d := fun d hd hy => by
      refine (movePoint_congr (g := id) ?_ (hdir d hd.1)).trans (movePoint_id d)
      have hU : d.framed.proj 1 ∈ Iio a₁ ∪ Ioi b₁ :=
        hout.imp (fun h' => hy.2.trans_lt h') fun h' => h'.trans_le hy.1
      filter_upwards [((hproj 1).continuous.tendsto _).eventually
        ((isOpen_Iio.union isOpen_Ioi).mem_nhds hU)] with z hz
      have hgz : g (z 1) = z 1 :=
        hz.elim (fun h' => hlow _ (le_of_lt h')) fun h' => hhigh _ (le_of_lt h')
      ext i
      fin_cases i <;> simp [heightChange, hgz]
    refine Prod.ext (Set.ext fun d => ⟨fun hd => ?_, fun hd => ?_⟩)
      ((eq_empty_of_forall_notMem fun c hc => ?_).trans
        (eq_empty_of_forall_notMem fun c hc => hc.2.elim fun q hq => hnone c hc.1 q hq).symm)
    · obtain ⟨d₀, hd₀, rfl⟩ := hrib.subset ⟨hd.1, hsub hd.2⟩
      have hy : g (d₀.framed.proj 1) ∈ Icc a' b' := by
        have h' : heightChange g d₀.framed.proj 1 ∈ Icc a' b' := hd.2.2.2
        simpa [heightChange] using h'
      have hy' : d₀.framed.proj 1 ∈ Icc a' b' := by rwa [hback _ hy] at hy
      rw [hid d₀ hd₀ hy']
      exact ⟨hd₀.1, hd₀.2.1, hd₀.2.2.1, hy'⟩
    · have hd' : d ∈ P.ribbons := ⟨hd.1, hsub hd.2⟩
      have := hrib.superset (mem_image_of_mem _ hd')
      rw [hid d hd' hd.2.2.2] at this
      exact ⟨this.1, hd.2⟩
    · obtain ⟨hc₁, q, hq⟩ := hc
      obtain ⟨c₀, hc₀, rfl⟩ := hcpn.subset ⟨hc₁, q, hsub hq⟩
      have hy : g (c₀.1 q 1) ∈ Icc a' b' := by
        simpa [heightChange] using (hq.2.2 : heightChange g (c₀.1 q) 1 ∈ Icc a' b')
      refine hnone c₀ hc₀.1 q ⟨by simpa [heightChange] using hq.1,
        by simpa [heightChange] using hq.2.1, ?_⟩
      rwa [hback _ hy] at hy
  · -- straight rows
    intro s a' b' ha' hab' hb' hrow
    have hsub : columnBox a' b' ⊆ columnBox a b := Canon.Skein.columnBox_subset ha' hb'
    have hga' : a ≤ g a' := hga.symm.trans_le (hm.monotone ha')
    have hgb' : g b' ≤ b := (hm.monotone hb').trans_eq hgb
    have hsub' : columnBox (g a') (g b') ⊆ columnBox a b := Canon.Skein.columnBox_subset hga' hgb'
    have hpre : ∀ z, heightChange g z ∈ columnBox (g a') (g b') ↔ z ∈ columnBox a' b' := fun z => by
      simp [columnBox, heightChange, hm.le_iff_le]
    refine ⟨hrow.strictMono, hrow.abs_lt, ?_, fun j y hy => ?_, ?_⟩
    · refine eq_empty_of_forall_notMem ?_
      rintro q ⟨⟨hq, p, hp⟩, -⟩
      obtain ⟨c, hc, rfl⟩ := hcpn.subset ⟨hq, p, hsub' hp⟩
      exact eq_empty_iff_forall_notMem.1 hrow.coupons c
        ⟨⟨hc.1, p, (hpre _).1 hp⟩, p, (hpre _).1 hp⟩
    · obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hab' hg.continuous.continuousOn hy
      obtain ⟨_, ⟨d, hd, rfl⟩, he⟩ := hrow.covered j t ht
      have hd' : d ∈ P.ribbons := ⟨hd.1, hsub hd.2⟩
      refine ⟨flattenPoint (movePoint (heightChange g) d),
        mem_image_of_mem _ ⟨(hrib.superset (mem_image_of_mem _ hd')).1, (hpre _).2 hd.2⟩, ?_⟩
      show heightChange g d.framed.proj = _
      rw [show d.framed.proj = _ from he]
      simp [heightChange]
    · rintro _ ⟨d', ⟨hd', hd'2⟩, rfl⟩ -
      obtain ⟨d, hd, rfl⟩ := hrib.subset ⟨hd', hsub' hd'2⟩
      have hd2 : d.framed.proj ∈ columnBox a' b' := (hpre _).1 hd'2
      obtain ⟨j, h0, h2, -, ⟨hcol, hs⟩, hd0, hd2'⟩ :=
        hrow.straight _ ⟨d, ⟨hd.1, hd2⟩, rfl⟩ hd2
      refine ⟨j, (show heightChange g d.framed.proj 0 = _ from
          (by simp [heightChange] : heightChange g d.framed.proj 0 = d.framed.proj 0).trans h0),
        (show heightChange g d.framed.proj 2 = _ from
          (by simp [heightChange] : heightChange g d.framed.proj 2 = d.framed.proj 2).trans h2),
        isFramedLeft_flattenPoint.2 (hframed d hd), ⟨hcol, ?_⟩, ?_, ?_⟩
      · revert hs
        show (bif (s.get j).2 then 0 < coord 1 d.direction else coord 1 d.direction < 0) →
          bif (s.get j).2 then 0 < coord 1 (movePoint (heightChange g) d).direction
            else coord 1 (movePoint (heightChange g) d).direction < 0
        cases (s.get j).2
        exacts [(hsign d hd).2.2, (hsign d hd).1.2]
      · exact (coord_tangentMap_heightChange hg d.direction).1.trans hd0
      · exact (coord_tangentMap_heightChange hg d.direction).2.2.trans hd2'

end RibbonSkein.OtherBridge
