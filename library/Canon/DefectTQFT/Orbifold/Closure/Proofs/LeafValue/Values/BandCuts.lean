/-
Levels about the coupon of a band.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Values.BandPiece
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Values.BandRestrict
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Values.GermAbsorb
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.RunPiece

/-!
# Levels about a coupon

In a band with a coupon four levels can be chosen, about the coupon and about the turns of the
bent legs, at which nothing is horizontal and no coupon lies.  Between an edge of the band and
the nearest of them there is no event, so the band has in every piece over it the value that its
middle has.

## Main definitions

* `FurtherProofs.Orbifold.IsQuietSet`: levels without horizontal points, coupons and windows.

## Main results

* `FurtherProofs.Orbifold.deriv_height_ne_zero`: a band is horizontal only at its turns.
* `FurtherProofs.Orbifold.exists_quietSet_band`: the value of a band from that of its middle.
-/

open CategoryTheory MonoidalCategory Set Autonomous RibbonGraphB RibbonGraphB.Diagram
open FieldTheoryResults.Orbifold
open DefectTQFT.FrobeniusNetwork (IsPiece stretchLevel stretchLevel_strictMono stretchLevel_left
  stretchLevel_right stretchLevel_mem_Icc)
open TangleB.RibbonCat (signedObj)

universe z v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {A B : Boundary V}

/-- **Levels in a slab** at which a diagram has no horizontal point and no coupon, off the
windows. -/
structure IsQuietSet (E : Diagram A B) (W : Finset (ℝ × ℝ)) (p q : ℝ) (M : Set ℝ) : Prop where
  finite : M.Finite
  subset : M ⊆ Ioo p q
  windows : ∀ z ∈ M, ∀ w ∈ W, z ∉ Icc w.1 w.2
  regular : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (E.strand r s).2.2 ∈ M → (deriv (E.strand r) s).2.2 ≠ 0
  coupons : ∀ c, ∀ x ∈ unitSquare, (E.plaque c x).2.2 ∉ M

variable {E : Diagram A B} {p q : ℝ} {bent : Bool × Bool → Bool}

/-- **A band is horizontal only at its turns.** -/
theorem deriv_height_ne_zero (S : CrossingBand E p q bent) {z : ℝ} (hz : z ∈ Icc p q)
    (hne : ∀ k, bent k = true → (E.strand (S.ribbon k) (S.turn k)).2.2 ≠ z)
    {r : Fin E.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (e : (E.strand r s).2.2 = z) :
    (deriv (E.strand r) s).2.2 ≠ 0 := by
  rcases S.covered r s hs (e ▸ hz) with ⟨β, hβ, rfl, hm⟩ | ⟨k, rfl, hm⟩
  · have hc : β.Crosses z := β.crosses_of_mem
      ⟨(S.through β hβ).1.trans_le hz.1, hz.2.trans_lt (S.through β hβ).2⟩
    exact right_ne_zero_of_mul (hc.2 s hm e).ne'
  · cases hb : bent k
    · exact (S.straight k hb s hm).ne'
    · have hst : s ≠ S.turn k := fun h => hne k hb (h ▸ e)
      by_cases hi : s ∈ legSpan k (S.turn k)
      · exact (S.rises k hb s hi hst).ne'
      · exact (S.falls k hb s hm hi).ne

/-- **Cuts about the coupon and the turns.** -/
theorem exists_bandCuts (S : CrossingBand E p q bent) :
    ∃ p' q', p < p' ∧ p' < S.below ∧ S.above < q' ∧ q' < q ∧
      ∀ k, bent k = true → (E.strand (S.ribbon k) (S.turn k)).2.2 ∈ Ioo p' q' := by
  set f : Bool × Bool → ℝ := fun k =>
    if bent k = true then (E.strand (S.ribbon k) (S.turn k)).2.2 else S.below with hf
  have hband : ∀ k, f k ∈ Ioo p q := fun k => by
    simp only [hf]
    split_ifs with hk
    · have h := S.turn_level k hk
      have := S.lo_lt_below
      have := S.above_lt_up
      have := S.below_lt_above
      cases hk' : k.1 <;> simp [hk'] at h <;> constructor <;> linarith [h.1, h.2]
    · exact ⟨S.lo_lt_below, S.below_lt_above.trans S.above_lt_up⟩
  obtain ⟨p', hp, hp'⟩ := exists_between
    (lt_min S.lo_lt_below ((Finset.lt_inf'_iff Finset.univ_nonempty).2 fun k _ => (hband k).1))
  obtain ⟨q', hq', hq⟩ := exists_between
    (max_lt S.above_lt_up ((Finset.sup'_lt_iff Finset.univ_nonempty).2 fun k _ => (hband k).2))
  refine ⟨p', q', hp, hp'.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hq', hq,
    fun k hk => ?_⟩
  have e : f k = (E.strand (S.ribbon k) (S.turn k)).2.2 := if_pos hk
  exact ⟨e ▸ hp'.trans_le ((min_le_right _ _).trans (Finset.inf'_le f (Finset.mem_univ k))),
    e ▸ ((Finset.le_sup' f (Finset.mem_univ k)).trans (le_max_right _ _)).trans_lt hq'⟩

variable [BraidedCategory V] [Preadditive V] [MonoidalPreadditive V] {θ : 𝟭 V ≅ 𝟭 V}
  {hθ : TensorCat.IsRibbon θ} {a b : ℝ} {W : Finset (ℝ × ℝ)} {L : Set ℝ} {ι : Type z}
  {u v : List (V × Bool)}

/-- **A part of a band without turns and coupon has no event.** -/
theorem hasPieceMorphism_stillBand (S : CrossingBand E p q bent) (G : Germ E p q ι)
    (es : List ι) {x x' : ℝ} (hx : p ≤ x) (hxx : x < x') (hx' : x' ≤ q) (ha : a ≤ p) (hb : q ≤ b)
    (hmeet : ∀ k, (G.branch k).bottom < q ∧ p < (G.branch k).top)
    (hrow : ∀ y ∈ Icc x x', G.IsRow y es)
    (hside : x' < S.below ∨ S.above < x)
    (hturn : ∀ k, bent k = true → (E.strand (S.ribbon k) (S.turn k)).2.2 ∉ Icc x x')
    (hu : u = G.leftWord ++ (es.map G.letter ++ G.rightWord)) :
    HasPieceMorphism hθ E a b W L x x' u u (𝟙 _) := by
  have hIcc : Icc x x' ⊆ Icc p q := Icc_subset_Icc hx hx'
  refine hasPieceMorphism_still (G := absorbGerm G hx hx') (es := absorbRow G es)
    ((ha.trans hx).trans_lt (hxx.trans_le (hx'.trans hb))) (ha.trans hx) hxx (hx'.trans hb)
    (absorb_meet hx hxx hx' (ha.trans hx) (hx'.trans hb)
      fun k => ⟨(hmeet k).1.trans_le hb, ha.trans_lt (hmeet k).2⟩)
    (Or.inl rfl) (absorbRow_isRow hx hx' (left_mem_Icc.2 hxx.le) (hrow x (left_mem_Icc.2 hxx.le)))
    (absorbRow_isRow hx hx' (right_mem_Icc.2 hxx.le) (hrow x' (right_mem_Icc.2 hxx.le)))
    (fun c y hy hm => ?_) (fun k s hs hm => ?_) ?_ ?_
  · obtain rfl := S.only c y hy (hIcc hm)
    obtain ⟨h₀, h₁⟩ := S.plaque_mem y hy
    rcases hside with h | h
    · exact (h₀.trans_le hm.2).not_gt h
    · exact (hm.1.trans_lt h₁).not_gt h
  · rcases k with k | k
    · refine deriv_height_ne_zero S (hIcc hm) (fun k' hk' e => hturn k' hk' (e ▸ hm))
        ((G.branch k).subset ?_) rfl
      rcases hs with rfl | rfl
      exacts [left_mem_Icc.2 (G.branch k).start_lt_stop.le,
        right_mem_Icc.2 (G.branch k).start_lt_stop.le]
    · exact absurd hm (absorb_end_notMem hx hx' hs)
  · refine pairwise_absorbRow hx hx' (R := Branch.LeftOn (Icc x x'))
      (fun _ _ h => h.mono hIcc) ?_
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij t ht t' ht' hm e
    exact List.pairwise_iff_getElem.1 (hrow _ hm).ordered i j hi hj hij t ht t' ht'
      (mem_singleton _) e
  · have e₀ : (absorbRow G es).map (absorbGerm G hx hx').letter =
        (G.rowList es).map Branch.letter := by
      rw [← map_branch_absorbRow hx hx', List.map_map]
      rfl
    rw [hu]
    simp only [Germ.leftWord, Germ.rightWord, e₀]
    simp [absorbGerm, Germ.rowList, Germ.letter, Function.comp_def]

/-- **The value of a band is that of its middle**, at levels where nothing happens. -/
theorem exists_quietSet_band (S : CrossingBand E p q bent) (G : Germ E p q ι) (es es' : List ι)
    (ha : a ≤ p) (hb : q ≤ b) (hW : ∀ x ∈ Icc p q, ∀ w ∈ W, x ∉ Icc w.1 w.2)
    (hmeet : ∀ k, (G.branch k).bottom < q ∧ p < (G.branch k).top)
    (hrow : ∀ y, p ≤ y → y < S.below →
      (∀ k, bent k = true → y < (E.strand (S.ribbon k) (S.turn k)).2.2) → G.IsRow y es)
    (hrow' : ∀ y, S.above < y → y ≤ q →
      (∀ k, bent k = true → (E.strand (S.ribbon k) (S.turn k)).2.2 < y) → G.IsRow y es')
    (hu : u = G.leftWord ++ (es.map G.letter ++ G.rightWord))
    (hv : v = G.leftWord ++ (es'.map G.letter ++ G.rightWord))
    {f : listObj signedObj u ⟶ listObj signedObj v}
    (hmid : ∀ p' q' L, p < p' → p' < S.below → S.above < q' → q' < q →
      (∀ k, bent k = true → (E.strand (S.ribbon k) (S.turn k)).2.2 ∈ Ioo p' q') →
      L ⊆ Ioo a b → p' ∈ L → S.below ∈ L → S.above ∈ L → q' ∈ L →
      HasPieceMorphism hθ E a b W L p' q' u v f) :
    ∃ M, IsQuietSet E W p q M ∧ ∀ L, M ⊆ L → L ⊆ Ioo a b → p ∈ insert a L → q ∈ insert b L →
      HasPieceMorphism hθ E a b W L p q u v f := by
  obtain ⟨p', q', hp, hp', hq', hq, hturn⟩ := exists_bandCuts S
  have hba := S.below_lt_above
  have hMsub : ({p', S.below, S.above, q'} : Set ℝ) ⊆ Ioo p q := by
    rintro x (rfl | rfl | rfl | rfl) <;> constructor <;> linarith
  refine ⟨{p', S.below, S.above, q'}, ⟨by simp, hMsub,
    fun x hx => hW x (Ioo_subset_Icc_self (hMsub hx)), fun r s hs hm => ?_, fun c x hx hm => ?_⟩,
    fun L hL hLab hpa hqb => ?_⟩
  · refine deriv_height_ne_zero S (Ioo_subset_Icc_self (hMsub hm)) (fun k hk e => ?_) hs rfl
    have h₁ := hturn k hk
    have h₂ := S.turn_level k hk
    rw [← e] at hm
    rcases hm with h | h | h | h
    · exact h₁.1.ne' h
    · cases hk' : k.1 <;> simp [hk'] at h₂ <;> linarith [h₂.1, h₂.2]
    · cases hk' : k.1 <;> simp [hk'] at h₂ <;> linarith [h₂.1, h₂.2]
    · exact h₁.2.ne h
  · obtain rfl := S.only c x hx (Ioo_subset_Icc_self (hMsub hm))
    obtain ⟨h₀, h₁⟩ := S.plaque_mem x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hm
    rcases hm with h | h | h | h <;> linarith
  have m₀ : p' ∈ L := hL (by simp)
  have m₁ : q' ∈ L := hL (by simp)
  have hmid' := hmid p' q' L hp hp' hq' hq hturn hLab m₀ (hL (by simp)) (hL (by simp)) m₁
  have hlow : HasPieceMorphism hθ E a b W L p p' u u (𝟙 _) :=
    hasPieceMorphism_stillBand S G es le_rfl hp (by linarith) ha hb hmeet
      (fun y hy => hrow y hy.1 (hy.2.trans_lt hp') fun k hk => hy.2.trans_lt (hturn k hk).1)
      (Or.inl hp') (fun k hk hm => (hm.2.trans_lt (hturn k hk).1).false) hu
  have hhigh : HasPieceMorphism hθ E a b W L q' q v v (𝟙 _) :=
    hasPieceMorphism_stillBand S G es' (by linarith) hq le_rfl ha hb hmeet
      (fun y hy => hrow' y (hq'.trans_le hy.1) hy.2 fun k hk => (hturn k hk).2.trans_le hy.1)
      (Or.inr hq') (fun k hk hm => ((hturn k hk).2.trans_le hm.1).false) hv
  intro X Y T h hann hdir
  have hab : a < b := by linarith
  have hmono := stretchLevel_strictMono hab
  refine (hlow T h hann hdir).pad (hmid' T h hann hdir) (hhigh T h hann hdir)
    (mem_image_of_mem _ m₀) (mem_image_of_mem _ m₁) ?_ ?_ ?_ (hmono hp)
    (hmono (hp'.trans (hba.trans hq'))) (hmono hq)
  · rcases hpa with rfl | hm
    exacts [Or.inl stretchLevel_left, Or.inr (mem_image_of_mem _ hm)]
  · rcases hqb with rfl | hm
    exacts [Or.inl (stretchLevel_right hab), Or.inr (mem_image_of_mem _ hm)]
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(stretchLevel_left (a := a) (b := b)) ▸ hmono (hLab hx).1,
      (stretchLevel_right hab) ▸ hmono (hLab hx).2⟩

end FurtherProofs.Orbifold

end
