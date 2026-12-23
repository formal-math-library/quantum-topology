/-
The side with the band moved from the loops of the shelf.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.ArchMovedGroup
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.BandMovedGroup
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.CoreCurves

/-!
# The rims on the side with the band moved

The two shelf rectangles round the bores slide down their sheet to planes of constant `y` just
below the bores, and shrink there to the rims of the two rectangles through which the group of the
cores was killed.  On the way they stay a unit off the sheet, where no placement moves anything,
and in boxes that the cores avoid.

## Main results

* `FarFloer.HaydenSundberg.eq_one_of_shelf_killed_bandMoved`.
-/

open Set Knot Knot.PolygonChain PolyLink
open scoped Real Manifold ContDiff

noncomputable section

namespace FarFloer.HaydenSundberg

open ArchMoved

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

namespace BandMoved

/-- The boxes that hold the shelf rectangles on their way to the rims. -/
def slideBoxes : List (Point × Point) :=
  [((-10000000, 648400000, 300000), (110400000, 711000000, 400000)),
    ((-10000000, 648400000, -400000), (110400000, 711000000, -300000)),
    ((-10000000, 708400000, -400000), (-7400000, 711000000, 400000)),
    ((107800000, 708400000, -400000), (110400000, 711000000, 400000)),
    ((66800000, 648400000, -400000), (73800000, 651000000, 400000)),
    ((87200000, 648400000, -400000), (94200000, 651000000, 400000))]

/-- The polygons of the cores lie beside these boxes. -/
theorem clear_slideBoxes : ∀ j : Fin 2, ∀ k < (pairCorePolygons j).length, ∀ b ∈ slideBoxes,
    Clear b.1 b.2 ((pairCorePolygons j).getD (k % (pairCorePolygons j).length) (0, 0, 0))
      ((pairCorePolygons j).getD ((k + 1) % (pairCorePolygons j).length) (0, 0, 0)) := by
  have h : ∀ j : Fin 2, slideBoxes.all (fun b =>
      ((pairCorePolygons j).zip ((pairCorePolygons j).rotate 1)).zipIdx.all fun e =>
        false || clearB b.1 b.2 e.1.1 e.1.2) = true := by decide +kernel
  exact fun j k hk b hb => clear_of_clearB (skip := fun _ => false)
    (List.all_eq_true.1 (h j) b hb) hk rfl

/-- The points of the boxes a unit off the sheet are off the placed cores. -/
theorem mem_complementOf_of_slideBox {L : Link (𝓡 3) E3 2}
    (hL : ∀ i t, L i t = pairPlacement 0 (pairCore i t)) {J : Finset (Fin 2)} {p : E3}
    (hu : 1 ≤ pairSheet.across p ^ 2) (hb : ∃ b ∈ slideBoxes, p ∈ intBox b) :
    p ∈ (L.complementOf J : Set E3) := by
  obtain ⟨b, hb, hpb⟩ := hb
  rw [SetLike.mem_coe, Link.mem_complementOf]
  intro j _ t ht
  obtain ⟨e, -, hper, hnear, -⟩ := exists_pairCore_natBreaks
  have he : L j t = pairCore j t := (hL j t).trans <| pairPlacement_eq_self
    (by simpa using pairCore_mem_region j t (s := 0) (by simp)) (by rwa [← hL, ht])
  obtain ⟨k, hk, s, hs, hst⟩ := exists_break_interval (periodic_pairCore j)
    (e := e j) (m := (pairCorePolygons j).length) (by simpa using hper j 0) t
  obtain ⟨x, hx, hd⟩ := hnear j k s hs
  exact notMem_intBox_of_clear (clear_slideBoxes j k hk b hb) hx (hd.trans (by norm_num))
    (by rwa [hst, ← he, ht])

/-- **A shelf rectangle moves to a rim**: a homomorphism that kills the contractible loops of the
shelf kills the loop round the rim of a rectangle below a bore. -/
theorem killsLoop_rim {L : Link (𝓡 3) E3 2}
    (hL : ∀ i t, L i t = pairPlacement 0 (pairCore i t)) {p₀ : L.complementOf Finset.univ}
    {G : Type*} [Group G] {φ : FundamentalGroup (L.complementOf Finset.univ) p₀ →* G}
    (hφ : ∀ γ : C(Circle, L.complementOf Finset.univ), (∀ z, (γ z : E3) ∈ pairSheet.shelf) →
      ∀ γ' : C(Circle, {p : E3 | 1 ≤ pairSheet.colFun p}), (∀ z, (γ' z : E3) = γ z) →
        γ'.Nullhomotopic → FundamentalGroup.KillsLoop φ γ)
    {c Y l₀ l₁ r₀ r₁ x₀ x₁ : ℝ} (hc : c = 3250 ∨ c = 3550) (hY : Y ≤ c - 4)
    (hY' : pairX Y + 1 ≤ l₀) (hmono : MonotoneOn pairX (Icc Y (c + 4)))
    (hlr : l₁ ≤ r₀) (hl : pairX (c - 4) + 1 ∈ Icc l₀ l₁) (hx₀ : x₀ ∈ Icc l₀ l₁)
    (hr : pairX (c + 4) + 1 ∈ Icc r₀ r₁) (hx₁ : x₁ ∈ Icc r₀ r₁)
    (hbox : ∀ p : E3, p 0 ∈ Icc l₀ r₁ → p 1 ∈ Icc Y (c + 4) → p 2 ∈ Icc (-2 : ℝ) 2 →
      (p 0 ≤ l₁ ∨ r₀ ≤ p 0 ∨ p 2 ≤ -3/2 ∨ 3/2 ≤ p 2) → ∃ b ∈ slideBoxes, p ∈ intBox b) :
    ∃ h : rectBoundary x₀ x₁ Y (-3/2) (3/2) ⊆ (L.complementOf Finset.univ : Set E3),
      FundamentalGroup.KillsLoop φ (rectLoopIn h) := by
  have off : ∀ p : E3, l₀ ≤ p 0 → p 1 = Y → 1 ≤ pairSheet.across p ^ 2 := fun p h₀ h₁ => by
    refine one_le_pow₀ ?_
    show 1 ≤ (p 0 - pairX (p 1)) / 1
    rw [h₁]
    linarith
  obtain ⟨h₀, h, hhom⟩ := shelfRect_homotopic (X := (L.complementOf Finset.univ : Set E3))
    hY hmono fun p e₀ e₁ e₂ hside hu => by
      refine mem_complementOf_of_slideBox hL (hu.elim id (off p (hl.1.trans e₀.1)))
        (hbox p ⟨hl.1.trans e₀.1, e₀.2.trans hr.2⟩ e₁ e₂ ?_)
      rcases hside with e | e | e | e
      · exact Or.inl (e.trans_le hl.2)
      · exact Or.inr (Or.inl (hr.1.trans_eq e.symm))
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
      · exact Or.inr (Or.inr (Or.inr (by linarith)))
  have key : ∀ a ∈ Icc l₀ l₁, ∀ b ∈ Icc r₀ r₁, ∀ d ∈ Icc (-2 : ℝ) (-3/2),
      ∀ u ∈ Icc (3/2 : ℝ) 2,
      rectBoundary a b Y d u ⊆ (L.complementOf Finset.univ : Set E3) := by
    rintro a ha b hb d hd u hu p ⟨e₁, e₀, e₂, hside⟩
    rw [uIcc_of_le (by linarith [ha.2, hb.1])] at e₀
    rw [uIcc_of_le (by linarith [hd.2, hu.1])] at e₂
    have hp₂ : p 2 ∈ Icc (-2 : ℝ) 2 := ⟨hd.1.trans e₂.1, e₂.2.trans hu.2⟩
    refine mem_complementOf_of_slideBox hL (off p (ha.1.trans e₀.1) e₁)
      (hbox p ⟨ha.1.trans e₀.1, e₀.2.trans hb.2⟩ (e₁ ▸ ⟨le_rfl, by linarith⟩) hp₂ ?_)
    rcases hside with e | e | e | e
    · exact Or.inl (e.trans_le ha.2)
    · exact Or.inr (Or.inl (hb.1.trans_eq e.symm))
    · exact Or.inr (Or.inr (Or.inl (e.trans_le hd.2)))
    · exact Or.inr (Or.inr (Or.inr (hu.1.trans_eq e.symm)))
  have hend := key x₀ hx₀ x₁ hx₁ (-3/2) ⟨by norm_num, le_rfl⟩ (3/2) ⟨le_rfl, by norm_num⟩
  obtain ⟨γ', hγ', hnull⟩ := shelfRect_nullhomotopic hc
  refine ⟨hend, ((hφ _ (fun z => shelfRect_mem_shelf hc z) γ' hγ' hnull).of_homotopic
    hhom).of_homotopic (rectLoopIn_homotopic (fun s hs => ?_) h hend)⟩
  have mix : ∀ {a b l u : ℝ}, a ∈ Icc l u → b ∈ Icc l u → (1 - s) * a + s * b ∈ Icc l u :=
    fun ha hb => convex_Icc _ _ ha hb (sub_nonneg.2 hs.2) hs.1 (by ring)
  rw [show (1 - s) * Y + s * Y = Y by ring]
  exact key _ (mix hl hx₀) _ (mix hr hx₁) _
    (mix ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩) _
    (mix ⟨by norm_num, le_rfl⟩ ⟨le_rfl, by norm_num⟩)

end BandMoved

open BandMoved

/-- **The side with the band moved, for the cores**: a homomorphism of the group of the placed
cores, rounded off the rims, that kills the loops of the shelf contractible in the thick sheet is
trivial. -/
theorem eq_one_of_shelf_killed_bandMoved {L : Link (𝓡 3) E3 2}
    (hL : ∀ i t, L i t = pairPlacement 0 (pairCore i t))
    (hround : IsRoundedWithin pairRimsᶜ (polyLink 2 (200000 : ℝ)⁻¹ bandMovedCores) L)
    {G : Type*} [Group G] {p₀ : L.complementOf Finset.univ}
    (φ : FundamentalGroup (L.complementOf Finset.univ) p₀ →* G)
    (hφ : ∀ γ : C(Circle, L.complementOf Finset.univ), (∀ z, (γ z : E3) ∈ pairSheet.shelf) →
      ∀ γ' : C(Circle, {p : E3 | 1 ≤ pairSheet.colFun p}), (∀ z, (γ' z : E3) = γ z) →
        γ'.Nullhomotopic → FundamentalGroup.KillsLoop φ γ) :
    φ = 1 := by
  obtain ⟨⟨hxl₁, hxl₂⟩, hxr₁, hxr₂⟩ := pairX_archEnds
  obtain ⟨⟨hbl₁, hbl₂⟩, hbr₁, hbr₂⟩ := pairX_bandEnds
  obtain ⟨hH, hkH⟩ := killsLoop_rim hL hφ (c := 3550) (Y := 7085/2) (l₀ := -49) (l₁ := -37)
    (r₀ := 539) (r₁ := 551) (x₀ := -48) (x₁ := 551) (Or.inr rfl) (by norm_num)
    (by
      rw [pairX_arch (by norm_num), rise_eq_zero (by norm_num) (by norm_num)]
      norm_num)
    (fun u hu v hv huv => by
      rw [pairX_arch (by linarith [hu.1]), pairX_arch (by linarith [hv.1])]
      linarith [rise_mono (a := (3545 : ℝ)) (b := 3555) (by norm_num) huv])
    (by norm_num) (by norm_num; exact ⟨hxl₁, hxl₂⟩) (by norm_num)
    (by norm_num; exact ⟨hxr₁, hxr₂⟩) (by norm_num) fun p e₀ e₁ e₂ hside => by
      norm_num [slideBoxes, intBox] at e₀ e₁ e₂ hside ⊢
      rcases hside with h | h | h | h
      · exact Or.inr (Or.inr (Or.inl (by and_intros <;> linarith)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by and_intros <;> linarith))))
      · exact Or.inr (Or.inl (by and_intros <;> linarith))
      · exact Or.inl (by and_intros <;> linarith)
  obtain ⟨hb, hkb⟩ := killsLoop_rim hL hφ (c := 3250) (Y := 6485/2) (l₀ := 334) (l₁ := 369)
    (r₀ := 436) (r₁ := 471) (x₀ := 669/2) (x₁ := 471) (Or.inl rfl) (by norm_num)
    (by
      rw [pairX_band (by norm_num) (by norm_num), rise_eq_zero (by norm_num) (by norm_num)]
      norm_num)
    (fun u hu v hv huv => by
      rw [pairX_band (by linarith [hu.1]) (by linarith [hu.2]),
        pairX_band (by linarith [hv.1]) (by linarith [hv.2])]
      linarith [rise_mono (a := (3245 : ℝ)) (b := 3255) (by norm_num) huv])
    (by norm_num) (by norm_num; exact ⟨hbl₁, hbl₂⟩) (by norm_num)
    (by norm_num; exact ⟨hbr₁, hbr₂⟩) (by norm_num) fun p e₀ e₁ e₂ hside => by
      norm_num [slideBoxes, intBox] at e₀ e₁ e₂ hside ⊢
      rcases hside with h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by and_intros <;> linarith)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by and_intros <;> linarith)))))
      · exact Or.inr (Or.inl (by and_intros <;> linarith))
      · exact Or.inl (by and_intros <;> linarith)
  exact eq_one_of_bandMoved hround hH hb φ hkH hkb

end FarFloer.HaydenSundberg

end
