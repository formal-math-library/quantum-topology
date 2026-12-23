/-
The lanes of the strands of a word and their value.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.Screen
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.SlotLanes

/-!
# The lanes of a word

The strands of a word, drawn in the square by the upright copy of the page and run backwards along
any profile of the depth, are lanes.  Their value does not depend on the profile and is the braid
of the word on the slots.

## Main definitions

* `FieldTheoryResults.Orbifold.pagePlace`: the place in the square of a point of the straight page.
* `FieldTheoryResults.Orbifold.IsDepthProfile`: a profile of the depth, at rest near both ends.
* `FieldTheoryResults.Orbifold.wordLanes`: the lanes.

## Main results

* `FieldTheoryResults.Orbifold.labelVal_wordLanes`: their value is the braid on the slots.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set
open LatticeConjectures.Skein.LabelledLanes
open Braid (strand strandPerm halfTurn)
open Braid.BraidGroup (adjSwap)
open DefectTQFT.SurgeryHQFT.OpenBook
open scoped ContDiff Real

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ}

/-- The place in the square of a point of the straight page. -/
def pagePlace (n : ℕ) (z : ℂ) : ℝ × ℝ :=
  (1 / 2 - Coordinates.straightScale n * z.im,
    4 / 3 * (Coordinates.straightScale n * (z.re - Model.mid n)) + 1 / 2)

/-- The place of a point is read from its upright copy. -/
theorem pagePlace_eq (z : ℂ) : pagePlace n z = (1 / 2 - (Coordinates.straightPos n z).im,
    4 / 3 * ((Coordinates.straightPos n z).re - Model.mid n) + 1 / 2) := by
  simp [pagePlace, Coordinates.straightPos_eq, Complex.real_smul]

/-- The strands of a word are in the square. -/
theorem pagePlace_strand_mem (W : List (Fin (n - 1) × Bool)) (k : Fin n) (t : ℝ) :
    pagePlace n (strand W k t) ∈ openSquare := by
  have hz : strand W k t ∈ Coordinates.openHexagon n :=
    Coordinates.mem_openHexagon_of_near (Model.isCentres_strand W t) (k := k)
      (by simp)
  obtain ⟨h₁, h₂⟩ := Coordinates.abs_slanted_le hz (r := 0) ⟨le_rfl, zero_le_one⟩
  rw [abs_le] at h₁ h₂
  rw [pagePlace_eq]
  exact ⟨⟨by dsimp only; linarith, by dsimp only; linarith⟩,
    ⟨by dsimp only; linarith, by dsimp only; linarith⟩⟩

/-- Different points have different places. -/
theorem pagePlace_injective : Function.Injective (pagePlace n) := fun z z' h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  have hs := (Coordinates.straightScale_pos n).ne'
  exact Complex.ext (by linarith [mul_left_cancel₀ hs (show Coordinates.straightScale n *
    (z.re - Model.mid n) = Coordinates.straightScale n * (z'.re - Model.mid n) by linarith)])
    (mul_left_cancel₀ hs (by linarith))

/-- The slots are drawn in their order. -/
theorem strictMono_snd_pagePlace :
    StrictMono fun k : Fin n => (pagePlace n (k.val : ℂ)).2 := fun i j h => by
  have h' : (i.val : ℝ) < j.val := Nat.cast_lt.2 h
  have := mul_lt_mul_of_pos_left h' (Coordinates.straightScale_pos n)
  simp [pagePlace, mul_sub]
  linarith

/-- A profile of the depth from `L` down to `0`, at rest near both ends. -/
def IsDepthProfile (L : ℝ) (ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ ∃ δ > 0, ∀ t, (t ≤ δ → ψ t = L) ∧ (1 - δ ≤ t → ψ t = 0)

/-- The standard profile. -/
theorem isDepthProfile_step (L : ℝ) :
    IsDepthProfile L fun t => L * (1 - smoothStep (1 / 3) (2 / 3) t) := by
  refine ⟨contDiff_const.mul (contDiff_const.sub (contDiff_smoothStep _ _)), 1 / 3, by norm_num,
    fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · dsimp only
    rw [smoothStep_of_le (by norm_num) ht]
    ring
  · dsimp only
    rw [smoothStep_of_ge (by norm_num) (by linarith)]
    ring

variable {W : List (Fin (n - 1) × Bool)} {ψ : ℝ → ℝ}

/-- At the bottom a profile has the whole depth. -/
theorem IsDepthProfile.apply_zero {L : ℝ} (h : IsDepthProfile L ψ) : ψ 0 = L := by
  obtain ⟨-, δ, hδ, h⟩ := h
  exact (h 0).1 hδ.le

/-- At the top a profile has no depth. -/
theorem IsDepthProfile.apply_one {L : ℝ} (h : IsDepthProfile L ψ) : ψ 1 = 0 := by
  obtain ⟨-, δ, hδ, h⟩ := h
  exact (h 1).2 (by linarith)

/-- **The lanes of the strands of a word**, run backwards along a profile. -/
def wordLanes (W : List (Fin (n - 1) × Bool)) (ψ : ℝ → ℝ) (h : IsDepthProfile W.length ψ) :
    Lanes n where
  pos k t := pagePlace n (strand W k (ψ t))
  contDiff_pos k := by
    have hc := (Braid.contDiff_strand W k).comp h.1
    exact (contDiff_const.sub (contDiff_const.mul (Complex.imCLM.contDiff.comp hc))).prodMk
      ((contDiff_const.mul (contDiff_const.mul ((Complex.reCLM.contDiff.comp hc).sub
        contDiff_const))).add contDiff_const)
  pos_mem k _ := pagePlace_strand_mem W k _
  pos_injective _ _ _ he := Braid.strand_injective W _ (pagePlace_injective he)
  const_near := by
    obtain ⟨-, δ, hδ, hh⟩ := h
    exact ⟨δ, hδ, fun k t => ⟨fun ht => by rw [(hh t).1 ht, (hh 0).1 hδ.le],
      fun ht => by rw [(hh t).2 ht, (hh 1).2 (by linarith)]⟩⟩
  fst_zero k := by simp [h.apply_zero, Braid.strand_length, pagePlace]
  fst_one k := by simp [h.apply_one, Braid.strand_zero, pagePlace]

/-- The place of a lane of a word. -/
theorem wordLanes_pos (h : IsDepthProfile W.length ψ) (k : Fin n) (t : ℝ) :
    (wordLanes W ψ h).pos k t = pagePlace n (strand W k (ψ t)) :=
  rfl

variable {ι : Type w}

/-- At the bottom a strand of a word stands at the slot where it ends. -/
theorem hasLabels_wordLanes_zero (h : IsDepthProfile W.length ψ) (lab : Fin n → ι) :
    HasLabels (wordLanes W ψ h) lab 0 (slotRow fun s => lab ((strandPerm W).symm s)) :=
  ⟨(strandPerm W).symm, fun i j hij => by
      simpa [wordLanes_pos, h.apply_zero, Braid.strand_length] using
        strictMono_snd_pagePlace hij,
    (labels_slotRow _).symm⟩

/-- At the top a strand of a word stands at its slot. -/
theorem hasLabels_wordLanes_one (h : IsDepthProfile W.length ψ) (lab : Fin n → ι) :
    HasLabels (wordLanes W ψ h) lab 1 (slotRow lab) :=
  ⟨Equiv.refl _, fun i j hij => by
      simpa [wordLanes_pos, h.apply_one, Braid.strand_zero] using strictMono_snd_pagePlace hij,
    (labels_slotRow _).symm⟩

/-- During a half turn only the two turning points pass each other, the left one in front exactly
for the inverse letter. -/
theorem halfTurn_front (a : Fin (n - 1) × Bool) {k l : Fin n} {s : ℝ}
    (he : (halfTurn a k s).re = (halfTurn a l s).re) (hlt : k < l) :
    k.val = a.1.val ∧ l.val = a.1.val + 1 ∧
      bif a.2 then (halfTurn a l s).im < (halfTurn a k s).im
        else (halfTurn a k s).im < (halfTurn a l s).im := by
  have hkl : k.val < l.val := hlt
  have hint : ∀ {p q : Fin n}, p.val ≠ a.1.val → p.val ≠ a.1.val + 1 →
      (q.val = a.1.val ∨ q.val = a.1.val + 1) →
      (halfTurn a p s).re ≠ (halfTurn a q s).re := by
    intro p q hp hp' hq e
    rw [Braid.halfTurn_other a hp hp', Complex.natCast_re] at e
    have hb : (a.1.val : ℝ) ≤ p.val ∧ (p.val : ℝ) ≤ (a.1.val + 1 : ℕ) := by
      push_cast
      rcases hq with hq | hq
      · rw [e]; exact Braid.halfTurn_left_re a hq s
      · rw [e]; exact Braid.halfTurn_right_re a hq s
    have h₁ : a.1.val ≤ p.val := by exact_mod_cast hb.1
    have h₂ : p.val ≤ a.1.val + 1 := by exact_mod_cast hb.2
    omega
  by_cases hk : k.val = a.1.val ∨ k.val = a.1.val + 1
  · by_cases hl : l.val = a.1.val ∨ l.val = a.1.val + 1
    · have hk' : k.val = a.1.val := by omega
      have hl' : l.val = a.1.val + 1 := by omega
      refine ⟨hk', hl', ?_⟩
      rw [Braid.halfTurn_left a hk', Braid.halfTurn_right a hl'] at he ⊢
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.sub_im, Complex.add_im,
        Complex.mul_im, Complex.natCast_re, Complex.natCast_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im] at he ⊢
      set x := Braid.turnAngle a.2 s with hx
      have hc : Real.cos x = 0 := by linarith
      have hsq : Real.sin x = 1 ∨ Real.sin x = -1 := by
        have := Real.sin_sq_add_cos_sq x
        rw [hc] at this
        exact sq_eq_one_iff.1 (by linarith)
      have hr : 0 ≤ Real.smoothTransition s ∧ Real.smoothTransition s ≤ 1 :=
        ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
      cases hb : a.2 <;> simp only [hb, cond_true, cond_false, Braid.turnAngle] at hx ⊢
      · have h0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi
          (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
        rcases hsq with h | h <;> linarith
      · have h0 : Real.sin x ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le
          (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
        rcases hsq with h | h <;> linarith
    · push Not at hl
      exact absurd he.symm (hint hl.1 hl.2 hk)
  · push Not at hk
    by_cases hl : l.val = a.1.val ∨ l.val = a.1.val + 1
    · exact absurd he (hint hk.1 hk.2 hl)
    · push Not at hl
      rw [Braid.halfTurn_other a hk.1 hk.2, Braid.halfTurn_other a hl.1 hl.2] at he
      simp only [Complex.natCast_re, Nat.cast_inj] at he
      omega

/-- The lanes of one letter are layered, the strand from the left at the top in front exactly for
the inverse letter. -/
theorem layered_wordLanes_letter (a : Fin (n - 1) × Bool) {ψ : ℝ → ℝ}
    (h : IsDepthProfile ([a] : List _).length ψ) (hψ : ∀ t, ψ t ≤ 1) :
    (wordLanes [a] ψ h).Layered fun k : Fin n =>
      bif a.2 then ((k : ℕ) : ℝ) else -((k : ℕ) : ℝ) := by
  intro t i j hy hr
  simp only [wordLanes_pos, Braid.strand_cons_of_le a [] _ (hψ t)] at hy ⊢
  have hs := Coordinates.straightScale_pos n
  have hre : (halfTurn a i (ψ t)).re = (halfTurn a j (ψ t)).re := by
    simp only [pagePlace] at hy
    exact sub_left_injective (mul_left_cancel₀ hs.ne' (by linarith))
  show 1 / 2 - _ * _ < 1 / 2 - _ * _
  refine sub_lt_sub_left (mul_lt_mul_of_pos_left ?_ hs) _
  cases hb : a.2 <;> simp only [hb, cond_true, cond_false, neg_lt_neg_iff, Nat.cast_lt] at hr
  · have := (halfTurn_front a hre.symm hr).2.2
    rwa [hb] at this
  · have := (halfTurn_front a hre hr).2.2
    rwa [hb] at this

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ) (pt : ι → V × Bool)

/-- Lanes in the same places with the same labels have the same value. -/
theorem labelVal_congr {R S : FreeMonoidalCategory ι} {L M : Lanes n} {lab lab' : Fin n → ι}
    (hL : L.pos = M.pos) (hlab : lab = lab') (h₀ : HasLabels L lab 0 R)
    (h₁ : HasLabels L lab 1 S) (h₀' : HasLabels M lab' 0 R) (h₁' : HasLabels M lab' 1 S) :
    labelVal pt hθ L lab h₀ h₁ = labelVal pt hθ M lab' h₀' h₁' := by
  obtain ⟨p, _⟩ := L
  obtain ⟨q, _⟩ := M
  obtain rfl : p = q := hL
  subst hlab
  rfl

/-- **The value of the lanes of a word does not depend on the profile.** -/
theorem labelVal_wordLanes_congr {φ : ℝ → ℝ} (h : IsDepthProfile W.length ψ)
    (h' : IsDepthProfile W.length φ) (lab : Fin n → ι) :
    labelVal pt hθ (wordLanes W ψ h) lab (hasLabels_wordLanes_zero h lab)
        (hasLabels_wordLanes_one h lab) =
      labelVal pt hθ (wordLanes W φ h') lab (hasLabels_wordLanes_zero h' lab)
        (hasLabels_wordLanes_one h' lab) := by
  set L := wordLanes W ψ h
  set M := wordLanes W φ h'
  have hb : ∀ i, L.pos i 0 = M.pos i 0 ∧ L.pos i 1 = M.pos i 1 := fun i => by
    simp [L, M, wordLanes_pos, h.apply_zero, h'.apply_zero, h.apply_one, h'.apply_one]
  obtain ⟨D, hD⟩ := (labelTracks pt M lab).exists_diagram
    ((labelTracks pt L lab).boundary 0) ((labelTracks pt L lab).boundary 1)
    (by simp [MovingPoints.boundary, labelTracks, Lanes.tracks, fun i => (hb i).1])
    (by simp [MovingPoints.boundary, labelTracks, Lanes.tracks, fun i => (hb i).2])
  have hval := presentedVal_eq_labelVal pt hθ M lab (hasLabels_wordLanes_zero h' lab)
    (hasLabels_wordLanes_one h' lab) (L.isCentred_tracks_zero _ _) (L.isCentred_tracks_one _ _)
    (by simp [MovingPoints.boundary, labelTracks, Lanes.tracks, fun i => (hb i).1])
    (by simp [MovingPoints.boundary, labelTracks, Lanes.tracks, fun i => (hb i).2])
    (hasLabels_wordLanes_zero h lab).map_ptObj (hasLabels_wordLanes_one h lab).map_ptObj hD
  obtain ⟨hψ, δ, hδ, hh⟩ := id h
  obtain ⟨hφ, δ', hδ', hh'⟩ := id h'
  conv_lhs => rw [labelVal]
  rw [Iso.inv_comp_eq, ← Iso.eq_comp_inv, Category.assoc, ← hval]
  refine Lanes.presentedVal_eq_of_homotopy hθ _ _ L M
    (fun i z => pagePlace n (strand W i ((1 - z.1) * ψ z.2 + z.1 * φ z.2)))
    (fun i => ?_) (fun i u _ t => pagePlace_strand_mem W i _)
    (fun i j u _ t e => Braid.strand_injective W _ (pagePlace_injective e))
    ⟨min δ δ', lt_min hδ hδ', fun i u _ t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    (fun i t => by simp [L, wordLanes_pos]) (fun i t => by simp [M, wordLanes_pos])
    (L.isCentred_tracks_zero _ _) (L.isCentred_tracks_one _ _) rfl rfl
    (MovingPoints.figure_diagram _) hD
  · have hp : ContDiff ℝ ∞ fun z : ℝ × ℝ => (1 - z.1) * ψ z.2 + z.1 * φ z.2 :=
      ((contDiff_const.sub contDiff_fst).mul (hψ.comp contDiff_snd)).add
        (contDiff_fst.mul (hφ.comp contDiff_snd))
    have hc := (Braid.contDiff_strand W i).comp hp
    exact (contDiff_const.sub (contDiff_const.mul (Complex.imCLM.contDiff.comp hc))).prodMk
      ((contDiff_const.mul (contDiff_const.mul ((Complex.reCLM.contDiff.comp hc).sub
        contDiff_const))).add contDiff_const)
  · rw [(hh t).1 (ht.trans (min_le_left _ _)), (hh' t).1 (ht.trans (min_le_right _ _)),
      h.apply_zero, h'.apply_zero]
    exact congrArg (fun r => pagePlace n (strand W i r)) (by ring)
  · rw [(hh t).2 (by linarith [min_le_left δ δ']), (hh' t).2 (by linarith [min_le_right δ δ']),
      h.apply_one, h'.apply_one]
    exact congrArg (fun r => pagePlace n (strand W i r)) (by ring)

/-- **The value of the lanes of a word is its braid on the slots.** -/
theorem labelVal_wordLanes : ∀ (W : List (Fin (n - 1) × Bool)) {ψ : ℝ → ℝ}
    (h : IsDepthProfile W.length ψ) (lab : Fin n → ι), Function.Injective lab →
    labelVal pt hθ (wordLanes W ψ h) lab (hasLabels_wordLanes_zero h lab)
        (hasLabels_wordLanes_one h lab) =
      eqToHom (labelObj_slotRow pt fun s => lab ((strandPerm W).symm s)) ≫
        slotBraid W (fun s => RibbonDiagramB.signedObj (pt (lab s))) ≫
        eqToHom (labelObj_slotRow pt lab).symm
  | [], ψ, h, lab, hlab => by
    let rank : ι → ℝ := Function.extend lab (fun k => ((k : ℕ) : ℝ)) 0
    have hnd : ((labels (slotRow lab)).map rank).Nodup := by
      rw [labels_slotRow, List.map_ofFn, List.nodup_ofFn]
      intro i j e
      simp only [Function.comp_apply, rank, hlab.extend_apply, Nat.cast_inj] at e
      exact Fin.ext e
    have hlay : (wordLanes [] ψ h).Layered (rank ∘ lab) := by
      intro t i j hy hr
      simp only [wordLanes_pos, Braid.strand_nil] at hy
      exact absurd hr (by rw [strictMono_snd_pagePlace.injective hy]; exact lt_irrefl _)
    have e := IsLaneValue.eq (pt := pt) (rank := rank)
      (⟨n, wordLanes [] ψ h, lab, hasLabels_wordLanes_zero h lab, hasLabels_wordLanes_one h lab,
        hlay, rfl⟩ : IsLaneValue pt hθ rank (slotRow lab) (slotRow lab) _)
      (isLaneValue_id hθ (slotRow lab)) hnd
    refine e.trans ?_
    change _ = eqToHom _ ≫ 𝟙 _ ≫ eqToHom _
    simp only [Category.id_comp]
    exact ((eqToHom_trans _ _).trans (eqToHom_refl _ _)).symm
  | a :: W, ψ, h, lab, hlab => by
    let σ := adjSwap n a.1
    let step : ℕ → ℝ → ℝ := fun L t => (L : ℝ) * (1 - smoothStep (1 / 3) (2 / 3) t)
    have hL : IsDepthProfile W.length (step W.length) := isDepthProfile_step _
    have h1 : IsDepthProfile ([a] : List (Fin (n - 1) × Bool)).length (step 1) := by
      simpa [step] using isDepthProfile_step 1
    let φ : ℝ → ℝ := fun t => step W.length (2 * t) + step 1 (2 * t - 1)
    have hφ : IsDepthProfile (a :: W).length φ := by
      obtain ⟨hc, δ, hδ, hh⟩ := hL
      obtain ⟨hc', δ', hδ', hh'⟩ := h1
      refine ⟨(hc.comp (contDiff_const.mul contDiff_id)).add
        (hc'.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)),
        min (δ / 2) (min (δ' / 2) (1 / 2)), lt_min (by linarith) (lt_min (by linarith)
          (by norm_num)), fun t => ?_⟩
      have e1 := min_le_left (δ / 2) (min (δ' / 2) (1 / 2 : ℝ))
      have e2 := (min_le_right (δ / 2) (min (δ' / 2) (1 / 2 : ℝ))).trans (min_le_left _ _)
      have e3 := (min_le_right (δ / 2) (min (δ' / 2) (1 / 2 : ℝ))).trans (min_le_right _ _)
      refine ⟨fun ht => ?_, fun ht => ?_⟩
      · simp only [φ]
        rw [(hh _).1 (by linarith), (hh' _).1 (by linarith)]
        simp
      · simp only [φ]
        rw [(hh _).2 (by linarith), (hh' _).2 (by linarith)]
        simp
    rw [labelVal_wordLanes_congr hθ pt h hφ lab]
    set M := (wordLanes W (step W.length) hL).reindex σ
    set N := wordLanes [a] (step 1) h1
    have hstep : ∀ t, 0 ≤ step 1 t ∧ step 1 t ≤ 1 := fun t => by
      have h0 := smoothStep_nonneg (1 / 3) (2 / 3) t
      have h1 := smoothStep_le_one (1 / 3) (2 / 3) t
      simp [step]
      constructor <;> linarith
    have hMN : ∀ i, M.pos i 1 = N.pos i 0 := fun i => by
      show pagePlace n (strand W (σ i) (step W.length 1)) =
        pagePlace n (strand [a] i (step 1 0))
      rw [hL.apply_one, h1.apply_zero, Braid.strand_zero, Braid.strand_length]
      simp [σ]
    have hpos : (wordLanes (a :: W) φ hφ).pos = (M.concat N hMN).pos := by
      funext i t
      rcases le_total t (1 / 2) with ht | ht
      · rw [Lanes.concat_pos_of_le _ _ _ _ ht]
        show pagePlace n (strand (a :: W) i (φ t)) = pagePlace n (strand W (σ i) _)
        have e1 : step 1 (2 * t - 1) = 1 := by
          simp only [step]
          rw [smoothStep_of_le (show (1 / 3 : ℝ) < 2 / 3 by norm_num)
            (show 2 * t - 1 ≤ 1 / 3 by linarith)]
          simp
        have e0 : 0 ≤ step W.length (2 * t) :=
          mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (smoothStep_le_one _ _ _))
        rw [show φ t = step W.length (2 * t) + 1 by simp [φ, e1],
          Braid.strand_cons_of_one_le a W i (by linarith), add_sub_cancel_right]
      · rw [Lanes.concat_pos_of_ge _ _ _ _ ht]
        show pagePlace n (strand (a :: W) i (φ t)) = pagePlace n (strand [a] i (step 1 _))
        have e1 : step W.length (2 * t) = 0 := by
          simp only [step]
          rw [smoothStep_of_ge (show (1 / 3 : ℝ) < 2 / 3 by norm_num)
            (show 2 / 3 ≤ 2 * t by linarith)]
          simp
        rw [show φ t = step 1 (2 * t - 1) by simp [φ, e1],
          Braid.strand_cons_of_le a W i (hstep _).2, Braid.strand_cons_of_le a [] i (hstep _).2]
    have hσ : (lab ∘ σ) ∘ σ = lab := funext fun i => by
      simp [σ, adjSwap, Equiv.swap_apply_self]
    -- the rows
    have hW₀ : HasLabels M lab 0 (slotRow fun s => lab ((strandPerm (a :: W)).symm s)) := by
      have := (hasLabels_wordLanes_zero hL (lab ∘ σ)).reindex σ
      rwa [hσ] at this
    have hW₁ : HasLabels M lab 1 (slotRow fun s => lab (σ s)) := by
      have := (hasLabels_wordLanes_one hL (lab ∘ σ)).reindex σ
      rwa [hσ] at this
    have hN₀ : HasLabels N lab 0 (slotRow fun s => lab (σ s)) := by
      have := hasLabels_wordLanes_zero h1 lab
      exact this
    have hN₁ : HasLabels N lab 1 (slotRow lab) := hasLabels_wordLanes_one h1 lab
    have hC₀ : HasLabels (M.concat N hMN) lab 0
        (slotRow fun s => lab ((strandPerm (a :: W)).symm s)) := by
      simpa only [HasLabels, Lanes.concat_pos_zero] using hW₀
    have hC₁ : HasLabels (M.concat N hMN) lab 1 (slotRow lab) := by
      simpa only [HasLabels, Lanes.concat_pos_one] using hN₁
    rw [labelVal_congr hθ pt hpos rfl _ _ hC₀ hC₁,
      labelVal_concat pt hθ M N lab hMN hW₀ hW₁ hN₁ hC₀ hC₁ hN₀]
    -- the rest of the word
    have hrest : labelVal pt hθ M lab hW₀ hW₁ =
        eqToHom (labelObj_slotRow pt fun s => lab ((strandPerm (a :: W)).symm s)) ≫
          slotBraid W (fun s => RibbonDiagramB.signedObj (pt (lab (σ s)))) ≫
          eqToHom (labelObj_slotRow pt fun s => lab (σ s)).symm :=
      (labelVal_congr hθ pt rfl hσ.symm hW₀ hW₁ _ _).trans
        ((labelVal_reindex pt hθ _ (lab ∘ σ) _ _ σ).trans
          (labelVal_wordLanes W hL (lab ∘ σ) (hlab.comp σ.injective)))
    -- the letter
    let r : Fin n → ℝ := fun k => bif a.2 then ((k : ℕ) : ℝ) else -((k : ℕ) : ℝ)
    let rank : ι → ℝ := Function.extend lab r 0
    have hrk : rank ∘ lab = r := funext fun k => hlab.extend_apply _ _ _
    have hrk' : ∀ k, rank (lab k) = r k := fun k => congrFun hrk k
    have hnd : ((labels (slotRow fun s => lab (σ s))).map rank).Nodup := by
      rw [labels_slotRow, List.map_ofFn, List.nodup_ofFn]
      intro i j e
      simp only [Function.comp_apply, hrk', r] at e
      refine σ.injective (Fin.ext ?_)
      cases hb : a.2 <;> simpa [hb] using e
    have hletter : labelVal pt hθ N lab hN₀ hN₁ =
        eqToHom (labelObj_slotRow pt fun s => lab (σ s)) ≫
          slotCross a.1 a.2 (a := fun s => RibbonDiagramB.signedObj (pt (lab s)))
            (b := fun s => RibbonDiagramB.signedObj (pt (lab (σ s)))) (fun _ => rfl) ≫
          eqToHom (labelObj_slotRow pt lab).symm := by
      refine IsLaneValue.eq (⟨n, N, lab, hN₀, hN₁, ?_, rfl⟩ :
        IsLaneValue pt hθ rank _ (slotRow lab) _)
        (isLaneValue_slotCross pt hθ rank a.1 a.2 (f := lab) (fun _ => rfl)
          fun p q hp hq => ?_) hnd
      · rw [hrk]
        exact layered_wordLanes_letter a h1 fun t => (hstep t).2
      · cases hb : a.2 <;> simp [hrk', r, hb, hp, hq]
    rw [hrest, hletter]
    have key : ∀ {A A' B B' D D' : V} (p : A = A') (q : B = B') (r : D = D') (f : A' ⟶ B')
        (g : B' ⟶ D'),
          (eqToHom p ≫ f ≫ eqToHom q.symm) ≫ eqToHom q ≫ g ≫ eqToHom r.symm =
          eqToHom p ≫ (f ≫ g) ≫ eqToHom r.symm := by
      intro A A' B B' D D' p q r f g
      subst p q r
      simp
    exact key (labelObj_slotRow pt _) (labelObj_slotRow pt _) (labelObj_slotRow pt lab) _ _

end FieldTheoryResults.Orbifold

end
