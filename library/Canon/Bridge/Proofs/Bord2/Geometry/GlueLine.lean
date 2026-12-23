/-
Seams across the first coordinate of boxes.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.GlueDomain
import Canon.Bridge.Proofs.Bord2.Geometry.GlueSeams

/-!
# Seams across a line

Two maps of the line of a seam at the time `L` act on the first coordinate of `ℝ × V`.  They carry
boxes `[0, 1] × B` onto the two sides of the image of `L`, and the collars of the two faces become
the halves of the lines `s ↦ (E (L + s), v)`.  This serves slabs, cylinders and, vertically,
squares.

## Main definitions

* `Bridge.Bord2.IsSeamPair hE L w a b`: `a` and `b` are the maps of a seam at `L`, standard on
  intervals of width `w`.
* `Bridge.Bord2.seamLine hE L V`: the lines of the seam.

## Main results

* `Bridge.Bord2.IsSeamPair.isSeamSplit`: such maps split a seam.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon BordismB

variable {r : ℝ} {E : ℝ → ℝ}

/-- The lines `s ↦ (E (L + s), v)` of a seam at the time `L`. -/
def seamLine (hE : IsNormaliser r E) (L : ℝ) (V : Type*) [TopologicalSpace V] :
    ℝ × V ≃ₜ ℝ × V :=
  ((Homeomorph.addLeft L).prodCongr (Homeomorph.refl V)).trans (hE.lineMap V)

/-- The lines of a seam are smooth, and so are their inverses. -/
theorem contDiff_seamLine (hE : IsNormaliser r E) (L : ℝ) (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] :
    ContDiff ℝ ∞ (seamLine hE L V) ∧ ContDiff ℝ ∞ (seamLine hE L V).symm :=
  ⟨hE.contDiff_lineMap.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd),
    ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).comp hE.contDiff_lineMap_symm⟩

/-- The maps `a` and `b` carry `[0, 1]` onto the times before and after the image of `L`, on an
interval of width `w` beside the seam they undo the collar profile, and they fix such intervals
at `0` and at `1`. -/
structure IsSeamPair (hE : IsNormaliser r E) (L w : ℝ) (a b : ℝ → ℝ) : Prop where
  left : IsNormaliser (-1) a
  right : IsNormaliser (-1) b
  width_pos : 0 < w
  image_mem : E L ∈ Icc (0 : ℝ) 1
  left_end : ∀ x ∈ Icc 0 w, a (1 - x) = E (L - collarProfileInv x)
  right_start : ∀ x ∈ Icc 0 w, b x = E (L + collarProfileInv x)
  left_fix : ∀ x ∈ Icc 0 w, a x = x
  right_fix : ∀ x ∈ Icc 0 w, b (1 - x) = 1 - x

/-- The profile of collars at a small parameter. -/
theorem collarProfile_mem {t w : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ w) :
    collarProfile t ∈ Icc 0 w ∧ collarProfileInv (collarProfile t) = t :=
  ⟨⟨collarProfile_nonneg h0, (div_le_self h0 (by linarith)).trans h1⟩,
    collarProfileInv_collarProfile (by linarith)⟩

namespace IsSeamPair

variable {hE : IsNormaliser r E} {L w : ℝ} {a b : ℝ → ℝ} (h : IsSeamPair hE L w a b)

include h

/-- Narrower intervals serve too. -/
theorem mono {w' : ℝ} (hw : 0 < w') (hle : w' ≤ w) : IsSeamPair hE L w' a b :=
  ⟨h.left, h.right, hw, h.image_mem, fun x hx => h.left_end x ⟨hx.1, hx.2.trans hle⟩,
    fun x hx => h.right_start x ⟨hx.1, hx.2.trans hle⟩,
    fun x hx => h.left_fix x ⟨hx.1, hx.2.trans hle⟩,
    fun x hx => h.right_fix x ⟨hx.1, hx.2.trans hle⟩⟩

/-- The four values at the ends. -/
theorem apply_ends : a 0 = 0 ∧ a 1 = E L ∧ b 0 = E L ∧ b 1 = 1 := by
  have h0 : collarProfileInv 0 = 0 := by simp [collarProfileInv]
  have hm : (0 : ℝ) ∈ Icc 0 w := ⟨le_rfl, h.width_pos.le⟩
  exact ⟨h.left_fix 0 hm, by simpa [h0] using h.left_end 0 hm,
    by simpa [h0] using h.right_start 0 hm, by simpa using h.right_fix 0 hm⟩

/-- The first map carries `[0, 1]` into the times before the seam. -/
theorem left_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : a t ∈ Icc 0 (E L) := by
  obtain ⟨h0, h1, -, -⟩ := h.apply_ends
  exact ⟨h0.ge.trans (h.left.strictMono.monotone ht.1),
    (h.left.strictMono.monotone ht.2).trans h1.le⟩

/-- The second map carries `[0, 1]` into the times after the seam. -/
theorem right_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : b t ∈ Icc (E L) 1 := by
  obtain ⟨-, -, h0, h1⟩ := h.apply_ends
  exact ⟨h0.ge.trans (h.right.strictMono.monotone ht.1),
    (h.right.strictMono.monotone ht.2).trans h1.le⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ} {ε : Type*}
  [InvolutiveNeg ε] {A B C : SignedSubmanifold ε (d + 1) (ℝ × V)} {S : Set V}

/-- The first map embeds a box into a submanifold which agrees with the image over the times up to
beyond the seam. -/
theorem isBoxEmbedding_left {U : Set ℝ} (hUo : IsOpen U) (hU : Icc 0 (E L) ⊆ U)
    (hag : SignedSubmanifold.AgreeOn (U ×ˢ univ) C
      (A.transport (h.left.lineMap V) h.left.contDiff_lineMap h.left.contDiff_lineMap_symm)) :
    IsBoxEmbedding A C (Icc (0 : ℝ) 1 ×ˢ S) (h.left.lineMap V) := by
  refine ⟨h.left.contDiff_lineMap, h.left.contDiff_lineMap_symm,
    fun q hq => ⟨⟨(h.left_mem hq.1).1, (h.left_mem hq.1).2.trans h.image_mem.2⟩, hq.2⟩,
    U ×ˢ univ, hUo.prod isOpen_univ, ?_, hag⟩
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨hU (h.left_mem hq.1), trivial⟩

/-- The second map embeds a box into a submanifold which agrees with the image over the times
from before the seam on. -/
theorem isBoxEmbedding_right {U : Set ℝ} (hUo : IsOpen U) (hU : Icc (E L) 1 ⊆ U)
    (hag : SignedSubmanifold.AgreeOn (U ×ˢ univ) C
      (B.transport (h.right.lineMap V) h.right.contDiff_lineMap h.right.contDiff_lineMap_symm)) :
    IsBoxEmbedding B C (Icc (0 : ℝ) 1 ×ˢ S) (h.right.lineMap V) := by
  refine ⟨h.right.contDiff_lineMap, h.right.contDiff_lineMap_symm,
    fun q hq => ⟨⟨h.image_mem.1.trans (h.right_mem hq.1).1, (h.right_mem hq.1).2⟩, hq.2⟩,
    U ×ˢ univ, hUo.prod isOpen_univ, ?_, hag⟩
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨hU (h.right_mem hq.1), trivial⟩

/-- The maps of the parts over boxes given by a seam split the seam, when the collars of the two
faces are standard and the submanifold is a cylinder near the seam. -/
theorem isSeamSplit {K₁ K₂ X Q : Type} [TopologicalSpace K₁] [TopologicalSpace K₂]
    {E₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E₁ H} [ChartedSpace H K₁] [ChartedSpace H K₂]
    {E₂ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H' : Type} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E₂ H'} [TopologicalSpace Q] [ChartedSpace H' Q]
    [TopologicalSpace X] [ChartedSpace H X] {ι₁ : K₁ → ℝ × V} {ι₂ : K₂ → ℝ × V}
    {ι : X → ℝ × V} {j : Q → V} {P : SignedSubmanifold ε d V}
    {c₁ : EuclideanHalfSpace 1 × Q → K₁} {c₂ : EuclideanHalfSpace 1 × Q → K₂}
    (hA : IsBoxEmbedding A C (Icc (0 : ℝ) 1 ×ˢ S) (h.left.lineMap V))
    (hB : IsBoxEmbedding B C (Icc (0 : ℝ) 1 ×ˢ S) (h.right.lineMap V))
    (hι₁ : IsSmoothDomain I ι₁) (hι₂ : IsSmoothDomain I ι₂) (hι : IsSmoothDomain I ι)
    (hj : IsSmoothDomain J j) (hK₁ : range ι₁ = A.carrier ∩ Icc (0 : ℝ) 1 ×ˢ S)
    (hK₂ : range ι₂ = B.carrier ∩ Icc (0 : ℝ) 1 ×ˢ S)
    (hX : range ι = C.carrier ∩ Icc (0 : ℝ) 1 ×ˢ S) (hQ : range j = P.carrier ∩ S)
    {c : ℝ} (hc : 0 < c) (hcw : c ≤ w)
    (hc₁ : ∀ p, halfLineCoord p.1 < c →
      ι₁ (c₁ p) = (1 - collarProfile (halfLineCoord p.1), j p.2))
    (hc₂ : ∀ p, halfLineCoord p.1 < c → ι₂ (c₂ p) = (collarProfile (halfLineCoord p.1), j p.2))
    (hC : SignedSubmanifold.AgreeOn ((hE.homeo.symm ⁻¹' Ioo (L - c) (L + c)) ×ˢ univ) C
      P.cylinder) :
    IsSeamSplit I J ι j (seamLine hE L V) c (hA.map hK₁ hX) (hB.map hK₂ hX) c₁ c₂ := by
  obtain ⟨ha0, ha1, hb0, hb1⟩ := h.apply_ends
  refine ⟨hι, hj, (contDiff_seamLine hE L V).1, (contDiff_seamLine hE L V).2, hc,
    hA.injective_map hK₁ hX hι₁, hB.injective_map hK₂ hX hι₂, ?_, ?_,
    fun t y ht htc => ?_, fun t y ht htc => ?_, fun k hk => ?_⟩
  · rw [hA.range_map hK₁ hX hι.injective]
    refine Set.ext fun k => ?_
    obtain ⟨-, hk, hkS⟩ := hX.le (mem_range_self k)
    have htime : a ((h.left.lineMap V).symm (ι k)).1 = (ι k).1 :=
      h.left.homeo.apply_symm_apply _
    show ((h.left.lineMap V).symm (ι k)).1 ∈ Icc (0 : ℝ) 1 ∧ (ι k).2 ∈ S ↔
      -L + hE.homeo.symm (ι k).1 ≤ 0
    rw [neg_add_le_iff_le_add, add_zero, ← hE.strictMono.le_iff_le,
      ← hE.homeo_apply (hE.homeo.symm _), Homeomorph.apply_symm_apply, mem_Icc,
      ← h.left.strictMono.le_iff_le (a := (0 : ℝ)),
      ← h.left.strictMono.le_iff_le (b := (1 : ℝ)), htime, ha0, ha1]
    exact ⟨fun h => h.1.2, fun h => ⟨⟨hk.1, h⟩, hkS⟩⟩
  · rw [hB.range_map hK₂ hX hι.injective]
    refine Set.ext fun k => ?_
    obtain ⟨-, hk, hkS⟩ := hX.le (mem_range_self k)
    have htime : b ((h.right.lineMap V).symm (ι k)).1 = (ι k).1 :=
      h.right.homeo.apply_symm_apply _
    show ((h.right.lineMap V).symm (ι k)).1 ∈ Icc (0 : ℝ) 1 ∧ (ι k).2 ∈ S ↔
      0 ≤ -L + hE.homeo.symm (ι k).1
    rw [le_neg_add_iff_add_le, add_zero, ← hE.strictMono.le_iff_le,
      ← hE.homeo_apply (hE.homeo.symm _), Homeomorph.apply_symm_apply, mem_Icc,
      ← h.right.strictMono.le_iff_le (a := (0 : ℝ)),
      ← h.right.strictMono.le_iff_le (b := (1 : ℝ)), htime, hb0, hb1]
    exact ⟨fun h => h.1.1, fun h => ⟨⟨h, hk.2⟩, hkS⟩⟩
  · rw [hA.val_map hK₁ hX, hc₁ _ (by rwa [halfLineCoord_mk_of_nonneg ht]),
      halfLineCoord_mk_of_nonneg ht]
    obtain ⟨hm, hinv⟩ := collarProfile_mem ht (htc.le.trans hcw)
    refine Prod.ext ?_ rfl
    show a (1 - collarProfile t) = E (L + -t)
    rw [h.left_end _ hm, hinv, sub_eq_add_neg]
  · rw [hB.val_map hK₂ hX, hc₂ _ (by rwa [halfLineCoord_mk_of_nonneg ht]),
      halfLineCoord_mk_of_nonneg ht]
    obtain ⟨hm, hinv⟩ := collarProfile_mem ht (htc.le.trans hcw)
    refine Prod.ext ?_ rfl
    show b (collarProfile t) = E (L + t)
    rw [h.right_start _ hm, hinv]
  · have hk' : -L + hE.homeo.symm (ι k).1 ∈ Ioo (-c) c := hk
    show (ι k).2 ∈ range j
    obtain ⟨hkC, -, hkS⟩ := hX.le (mem_range_self k)
    rw [hQ]
    exact ⟨(((hC (ι k) ⟨⟨show L - c < _ by linarith [hk'.1],
      show _ < L + c by linarith [hk'.2]⟩, trivial⟩).1).1 hkC).2, hkS⟩

end IsSeamPair

/-- Smooth families of seam pairs at the times `L` with `|L| ≤ D`, with a second piece which
begins at its time `s₀` and is translated up to its time `R`. -/
theorem exists_isSeamPair (s₀ D : ℝ) {R η : ℝ} (hη : 0 < η) (hR : s₀ + η ≤ R) :
    ∃ (r : ℝ) (E : ℝ → ℝ) (α β : ℝ × ℝ → ℝ) (C : ℝ) (hE : IsNormaliser r E),
      |D| + |s₀| + |R| + 1 ≤ r ∧ ContDiff ℝ ∞ α ∧ ContDiff ℝ ∞ β ∧ ∃ w > 0, ∀ L, |L| ≤ D →
        IsSeamPair hE L w (fun x => α (L, x)) (fun x => β (L, x)) ∧
        (∀ x, |α (L, x) - x| ≤ C ∧ |β (L, x) - x| ≤ C) ∧
        (∀ x ≤ Real.sigmoid (L - η), α (L, x) = x) ∧
        ∀ s ∈ Icc (s₀ + η) R, β (L, Real.sigmoid s) = Real.sigmoid (s + (L - s₀)) := by
  obtain ⟨r, E, α, β, C, hr, hE, hα, hβ, ρ, hρ, -, hspec⟩ := exists_glueSeams s₀ D hη hR
  have hw : 0 < min ρ (Real.sigmoid (-|D| - η)) := lt_min hρ (Real.sigmoid_pos _)
  refine ⟨r, E, α, β, C, hE, hr, hα, hβ, _, hw, fun L hL => ?_⟩
  obtain ⟨ha, hb, hC, hfix, hshift, heq⟩ := hspec L hL
  obtain ⟨hL₁, hL₂⟩ := abs_le.1 (hL.trans (le_abs_self D))
  have hle : ∀ x ∈ Icc 0 (min ρ (Real.sigmoid (-|D| - η))), x ∈ Icc 0 ρ :=
    fun x hx => ⟨hx.1, hx.2.trans (min_le_left _ _)⟩
  refine ⟨⟨ha, hb, hw, ?_, fun x hx => (heq x (hle x hx)).1, fun x hx => (heq x (hle x hx)).2.1,
    fun x hx => hfix x (hx.2.trans ((min_le_right _ _).trans (Real.sigmoid_le (by linarith)))),
    fun x hx => (heq x (hle x hx)).2.2⟩, hC, hfix, hshift⟩
  rw [hE.eq_sigmoid L ⟨by linarith [abs_nonneg s₀, abs_nonneg R],
    by linarith [abs_nonneg s₀, abs_nonneg R]⟩]
  exact ⟨(Real.sigmoid_pos L).le, (Real.sigmoid_lt_one L).le⟩

end Bridge.Bord2
