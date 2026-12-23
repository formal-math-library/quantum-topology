import Canon.Bridge.Proofs.Clasper.SlabCommutator.Classes
import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.Relink
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.SubBox

/-!
# Pure braids as tangles

The strands of a pure word, read by a function of the height for the depth, make a tangle; all
such readings are isotopic, words for one braid give isotopic tangles, and words written one
after the other give tangles stacked one on the other.  So pure braids map homomorphically to
the classes of tangles.

## Main definitions

* `Canon.SlabTangle.trackTangle`, `Canon.SlabTangle.braidTangle`;
* `Canon.SlabTangle.braidHom`: the homomorphism from pure braids to the classes.

## Main results

* `Canon.SlabTangle.isIsotopic_trackTangle`, `Canon.SlabTangle.isInserted_trackTangle`;
* `Canon.SlabTangle.braidHom_ofWord`: the class of a word is that of its tangle.
-/

noncomputable section

open scoped Manifold ContDiff
open Set
open Canon.BraidWord (strandX strandY strand)
open Canon.BraidGroup (ofWord toPerm pureBraidGroup)

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {m : ℕ}

theorem strandXY_append_of_le (a b : BraidWord m) (p : Fin m) {u : ℝ} (hu : u ≤ a.length) :
    strandX (a ++ b) p u = strandX a p u ∧ strandY (a ++ b) p u = strandY a p u := by
  induction a generalizing p u with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero] at hu
    exact ⟨by rw [List.nil_append, BraidWord.strandX_above b p hu, BraidWord.strandX_above [] p hu],
      by rw [List.nil_append, BraidWord.strandY_above b p hu, BraidWord.strandY_above [] p hu]⟩
  | cons l a ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hu
    simp only [List.cons_append, strandX, strandY]
    obtain ⟨h1, h2⟩ := ih (Equiv.swap (BraidGroup.left l.1) (BraidGroup.right l.1) p)
      (u := u - 1) (by linarith)
    exact ⟨by rw [h1], by rw [h2]⟩

theorem strandXY_append_of_ge (a b : BraidWord m) (p : Fin m) {u : ℝ} (hu : (a.length : ℝ) ≤ u) :
    strandX (a ++ b) p u = strandX b ((toPerm (ofWord a))⁻¹ p) (u - a.length) ∧
      strandY (a ++ b) p u = strandY b ((toPerm (ofWord a))⁻¹ p) (u - a.length) := by
  induction a generalizing p u with
  | nil => simp
  | cons l a ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hu
    have h1 : 1 ≤ u := by linarith [(Nat.cast_nonneg a.length : (0 : ℝ) ≤ _)]
    simp only [List.cons_append, strandX, strandY, Real.smoothTransition.one_of_one_le h1,
      BraidWord.layerBump_outside (Or.inr h1), sub_self, zero_div, mul_zero, add_zero,
      BraidWord.toPerm_cons, Equiv.Perm.mul_apply, List.length_cons, Nat.cast_add, Nat.cast_one]
    obtain ⟨h2, h3⟩ := ih (Equiv.swap (BraidGroup.left l.1) (BraidGroup.right l.1) p)
      (u := u - 1) (by linarith)
    exact ⟨by rw [h2, sub_sub, add_comm (1 : ℝ)], by rw [h3, sub_sub, add_comm (1 : ℝ)]⟩

/-- A depth function for a word of length `L`: below the word near the bottom, above it near the
top. -/
def IsDepth (L : ℝ) (ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ ∃ δ > (0 : ℝ), (∀ t < δ, L ≤ ψ t) ∧ ∀ t, 1 - δ < t → ψ t ≤ 0

variable {w : BraidWord m} {ψ ψ' : ℝ → ℝ}

theorem strandXY_of_outside (hw : toPerm (ofWord w) = 1) (p : Fin m) {u : ℝ}
    (hu : (w.length : ℝ) ≤ u ∨ u ≤ 0) : strandX w p u = (p : ℝ) + 1 ∧ strandY w p u = 0 := by
  rcases hu with hu | hu
  · simp [BraidWord.strandX_below w p hu, BraidWord.strandY_below w p hu, hw]
  · exact ⟨BraidWord.strandX_above w p hu, BraidWord.strandY_above w p hu⟩

/-- The strands of a pure word, at the depth `ψ t` at the height `t`. -/
def trackTangle (w : BraidWord m) (hw : toPerm (ofWord w) = 1) (ψ : ℝ → ℝ)
    (hψ : IsDepth w.length ψ) : SlabTangle m 0 where
  toFun p t := !₂[strandX w p (ψ t), strandY w p (ψ t), t]
  smooth p := contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp
    exacts [(contDiff_strandXY w p).1.comp hψ.1, (contDiff_strandXY w p).2.comp hψ.1,
      contDiff_id]
  deriv_ne_zero p t _ h0 := by
    have hs : ContDiff ℝ ∞ fun t : ℝ =>
        (!₂[strandX w p (ψ t), strandY w p (ψ t), t] : V) := contDiff_euclidean.2 fun j => by
      fin_cases j <;> simp
      exacts [(contDiff_strandXY w p).1.comp hψ.1, (contDiff_strandXY w p).2.comp hψ.1,
        contDiff_id]
    have h2 := hasDerivAt_coord (hs.differentiable (by simp) t).hasDerivAt 2
    rw [h0] at h2
    simp at h2
    exact one_ne_zero ((hasDerivAt_id t).unique h2)
  vertical := by
    obtain ⟨δ, hδ, hlo, hhi⟩ := hψ.2
    refine ⟨δ, hδ, fun p t ht => ?_⟩
    obtain ⟨h1, h2⟩ := strandXY_of_outside hw p (ht.imp (hlo t) (hhi t))
    rw [h1, h2]
  mem_slab p t ht := by simpa using ht
  injective p q s _ t _ e := by
    obtain rfl : s = t := by simpa using congrArg (fun x : V => x 2) e
    exact ⟨BraidWord.strandXY_injective w (by simpa using congrArg (fun x : V => x 0) e)
      (by simpa using congrArg (fun x : V => x 1) e), rfl⟩
  avoids p t _ := fun ⟨j, _⟩ => j.elim0

theorem trackTangle_toFun (hw : toPerm (ofWord w) = 1) (hψ : IsDepth w.length ψ) (p : Fin m)
    (t : ℝ) : (trackTangle w hw ψ hψ).toFun p t = !₂[strandX w p (ψ t), strandY w p (ψ t), t] :=
  rfl

/-- All readings of the depth give isotopic tangles. -/
theorem isIsotopic_trackTangle (hw : toPerm (ofWord w) = 1) (hψ : IsDepth w.length ψ)
    (hψ' : IsDepth w.length ψ') :
    (trackTangle w hw ψ hψ).IsIsotopic (trackTangle w hw ψ' hψ') := by
  obtain ⟨δ, hδ, hlo, hhi⟩ := hψ.2
  obtain ⟨δ', hδ', hlo', hhi'⟩ := hψ'.2
  set σ := Real.smoothTransition
  set φ : ℝ → ℝ → ℝ := fun u t => (1 - σ u) * ψ t + σ u * ψ' t with hφ
  have hs : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hφlo : ∀ u, ∀ t < min δ δ', (w.length : ℝ) ≤ φ u t := fun u t ht => by
    nlinarith [hlo t (ht.trans_le (min_le_left _ _)), hlo' t (ht.trans_le (min_le_right _ _)),
      (hs u).1, (hs u).2]
  have hφhi : ∀ u t, 1 - min δ δ' < t → φ u t ≤ 0 := fun u t ht => by
    nlinarith [hhi t (by linarith [min_le_left δ δ']), hhi' t (by linarith [min_le_right δ δ']),
      (hs u).1, (hs u).2]
  have hφs : ContDiff ℝ ∞ fun q : ℝ × ℝ => φ q.1 q.2 :=
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      (hψ.1.comp contDiff_snd)).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (hψ'.1.comp contDiff_snd))
  have hd : ∀ u, IsDepth w.length (φ u) := fun u =>
    ⟨hφs.comp (f := fun t : ℝ => (u, t)) (contDiff_const.prodMk contDiff_id),
      min δ δ', lt_min hδ hδ', hφlo u, hφhi u⟩
  refine .rel _ _ ⟨fun u => trackTangle w hw (φ u) (hd u), fun p => ?_,
    ⟨min δ δ', lt_min hδ hδ', fun u p t ht => ?_⟩, fun p t _ => ?_⟩
  · refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp [trackTangle_toFun]
    exacts [(contDiff_strandXY w p).1.comp hφs, (contDiff_strandXY w p).2.comp hφs, contDiff_snd]
  · obtain ⟨h1, h2⟩ := strandXY_of_outside hw p (ht.imp (hφlo u t) (hφhi u t))
    rw [trackTangle_toFun, h1, h2]
  · simp [trackTangle_toFun, φ, σ]

/-- The chart of the box about all the slots. -/
def braidChart : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V := heightMap (1 / 4) (3 / 8) (by norm_num)

theorem isDepth_affine (w : BraidWord m) :
    IsDepth w.length fun t => (w.length : ℝ) * (1 - (4 * t - 3 / 2)) := by
  refine ⟨by fun_prop, 1 / 4, by norm_num, fun t ht => ?_, fun t ht => ?_⟩
  · exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
  · exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)

/-- In the standard chart the strands of a pure word are inserted in the straight tangle. -/
theorem isInserted_trackTangle (hw : toPerm (ofWord w) = 1) :
    IsInserted braidChart (∅ : Finset (Fin m)) (fun p => strand w p '' Icc (-1) 2) (straight m 0)
      (trackTangle w hw _ (isDepth_affine w)) := by
  set ρ : ℝ → ℝ := fun z => 1 / 4 * z + 3 / 8 with hρ
  have hchart : ∀ x, braidChart x = !₂[x 0, x 1, ρ (x 2)] := fun x => by
    simp [braidChart, heightMap_apply, ρ]
  have hmem : ∀ (v : BraidWord m) (hv : toPerm (ofWord v) = 1) p t,
      (trackTangle v hv _ (isDepth_affine v)).toFun p t =
        braidChart (strand v p (4 * t - 3 / 2)) := fun v hv p t => by
    rw [hchart, trackTangle_toFun]
    simp [strand, ρ]
    ring_nf
  -- the points of a word's tangle in the box and outside it
  have hin : ∀ (v : BraidWord m) (hv : toPerm (ofWord v) = 1) p,
      (trackTangle v hv _ (isDepth_affine v)).toFun p '' Icc 0 1 ∩ braidChart '' slotBox m =
        braidChart '' (strand v p '' Icc (-1) 2) := fun v hv p => by
    ext y
    constructor
    · rintro ⟨⟨t, -, rfl⟩, x, hx, hxe⟩
      rw [hmem] at hxe ⊢
      obtain rfl := braidChart.injective hxe
      exact ⟨_, ⟨_, by simpa [strand] using hx.2.2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨⟨(z + 3 / 2) / 4, ⟨by linarith [hz.1], by linarith [hz.2]⟩, ?_⟩, _, ?_, rfl⟩
      · rw [hmem]
        congr 2
        ring
      · obtain ⟨⟨h0, h1⟩, h2⟩ := BraidWord.strand_mem_box v p (v.length * (1 - z))
        rw [abs_le] at h2
        refine ⟨?_, ?_, by simpa [strand] using hz⟩ <;>
          simp [strand] <;> constructor <;> linarith
  have hnil : ∀ p t, (trackTangle ([] : BraidWord m) (by simp [BraidGroup.ofWord]) _
      (isDepth_affine [])).toFun p t = (straight m 0).toFun p t := fun p t => by
    simp [trackTangle_toFun, straight, strandX, strandY]
  have himage : ∀ (v : BraidWord m) (hv : toPerm (ofWord v) = 1),
      (trackTangle v hv _ (isDepth_affine v)).image ∩ braidChart '' slotBox m =
        braidChart '' ⋃ p, strand v p '' Icc (-1) 2 := fun v hv => by
    rw [SlabTangle.image, iUnion_inter, image_iUnion]
    exact iUnion_congr (hin v hv)
  have hstr : (straight m 0).image = (trackTangle ([] : BraidWord m) (by simp [BraidGroup.ofWord])
      _ (isDepth_affine [])).image := iUnion_congr fun p => image_congr fun t _ => (hnil p t).symm
  refine ⟨?_, fun x hx => ?_, ?_, ?_, ?_, fun p => ?_⟩
  · exact isPositiveEmbedding_comp_heightMap
      (e := id) (Skein.isPositiveEmbedding_of_isOrientationPreserving contMDiff_id
        Function.injective_id (isOrientationPreserving_id _)) (by norm_num)
  · rw [hchart]
    simp [ρ]
    constructor <;> linarith [hx.2.2.1, hx.2.2.2]
  · have he : fixedLines m 0 = ∅ := eq_empty_of_forall_notMem fun _ ⟨j, _⟩ => j.elim0
    simp [he]
  · rw [hstr, himage]
    simp [slot]
  · rw [himage]
    simp
  · ext y
    have key : ∀ t, braidChart (strand w p (4 * t - 3 / 2)) ∉ braidChart '' slotBox m →
        strand w p (4 * t - 3 / 2) = strand [] p (4 * t - 3 / 2) := fun t hout => by
      refine BraidWord.strand_eq_nil w hw p fun hz => hout ⟨_, ?_, rfl⟩
      obtain ⟨⟨h0, h1⟩, h2⟩ := BraidWord.strand_mem_box w p (w.length * (1 - (4 * t - 3 / 2)))
      rw [abs_le] at h2
      refine ⟨?_, ?_, ?_⟩ <;> simp [strand] <;> constructor <;> linarith [hz.1, hz.2]
    have key' : ∀ t, braidChart (strand ([] : BraidWord m) p (4 * t - 3 / 2)) ∉
        braidChart '' slotBox m →
        strand w p (4 * t - 3 / 2) = strand [] p (4 * t - 3 / 2) := fun t hout => by
      refine BraidWord.strand_eq_nil w hw p fun hz => hout ⟨_, ?_, rfl⟩
      have h1 : (p : ℝ) + 1 ≤ m := by exact_mod_cast p.isLt
      rw [BraidWord.strand_nil]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;>
        linarith [hz.1, hz.2, (Nat.cast_nonneg (p : ℕ) : (0 : ℝ) ≤ _)]
    have e0 : ∀ t, (straight m 0).toFun p t =
        braidChart (strand ([] : BraidWord m) p (4 * t - 3 / 2)) := fun t => by
      rw [← hnil, hmem]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hout⟩
      rw [e0] at hout ⊢
      exact ⟨⟨t, ht, by rw [hmem, key' t hout]⟩, hout⟩
    · rintro ⟨⟨t, ht, rfl⟩, hout⟩
      rw [hmem] at hout ⊢
      exact ⟨⟨t, ht, by rw [e0, key t hout]⟩, hout⟩

/-- Words for one pure braid give isotopic tangles. -/
theorem isIsotopic_trackTangle_of_ofWord_eq {v : BraidWord m} (hv : toPerm (ofWord v) = 1)
    (hw : toPerm (ofWord w) = 1) (he : ofWord v = ofWord w) {φ : ℝ → ℝ}
    (hφ : IsDepth v.length φ) (hψ : IsDepth w.length ψ) :
    (trackTangle v hv φ hφ).IsIsotopic (trackTangle w hw ψ hψ) := by
  have hX : ∀ u : BraidWord m, ofWord u = ofWord w →
      IsInsertion (∅ : Finset (Fin m)) (ofWord w) fun p => strand u p '' Icc (-1) 2 := fun u hu =>
    ⟨u, Diffeomorph.refl _ _ _, hu, fun _ _ => rfl, fun p => by simp, fun p hp => by simp at hp⟩
  exact .trans _ _ _ (isIsotopic_trackTangle hv hφ (isDepth_affine v))
    (.trans _ _ _ ((isInserted_trackTangle hv).isIsotopic_of_insertions
      (isInserted_trackTangle hw) (hX v he) (hX w rfl) hw)
      (isIsotopic_trackTangle hw (isDepth_affine w) hψ))

/-- The depth that reads a word in the middle half. -/
def midDepth (w : BraidWord m) (t : ℝ) : ℝ :=
  (w.length : ℝ) * (1 - Real.smoothTransition (2 * t - 1 / 2))

theorem midDepth_mem (w : BraidWord m) (t : ℝ) : midDepth w t ∈ Icc (0 : ℝ) w.length :=
  ⟨mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (Real.smoothTransition.le_one _)),
    mul_le_of_le_one_right (Nat.cast_nonneg _)
      (by linarith [Real.smoothTransition.nonneg (2 * t - 1 / 2)])⟩

theorem midDepth_of_le (w : BraidWord m) {t : ℝ} (ht : t ≤ 1 / 4) :
    midDepth w t = w.length := by
  rw [midDepth, Real.smoothTransition.zero_of_nonpos (x := 2 * t - 1 / 2) (by linarith),
    sub_zero, mul_one]

theorem midDepth_of_ge (w : BraidWord m) {t : ℝ} (ht : 3 / 4 ≤ t) : midDepth w t = 0 := by
  rw [midDepth, Real.smoothTransition.one_of_one_le (x := 2 * t - 1 / 2) (by linarith),
    sub_self, mul_zero]

theorem isDepth_midDepth (w : BraidWord m) : IsDepth w.length (midDepth w) :=
  ⟨contDiff_const.mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 2 * t - 1 / 2))),
    1 / 4, by norm_num, fun _ ht => (midDepth_of_le w ht.le).ge,
    fun _ ht => (midDepth_of_ge w (by linarith)).le⟩

/-- The tangle of a pure word. -/
def braidTangle (w : BraidWord m) (hw : toPerm (ofWord w) = 1) : SlabTangle m 0 :=
  trackTangle w hw (midDepth w) (isDepth_midDepth w)

/-- The tangle of two words one after the other is the stack of their tangles. -/
theorem braidTangle_append {a b : BraidWord m} (ha : toPerm (ofWord a) = 1)
    (hb : toPerm (ofWord b) = 1) (hab : toPerm (ofWord (a ++ b)) = 1) :
    (braidTangle (a ++ b) hab).IsIsotopic ((braidTangle a ha).stackOn (braidTangle b hb)) := by
  set Ψ : ℝ → ℝ := fun t => midDepth a (2 * t - 1) + midDepth b (2 * t) with hΨ
  have hΨd : IsDepth (a ++ b).length Ψ := by
    refine ⟨((isDepth_midDepth a).1.comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 2 * t - 1)).add
      ((isDepth_midDepth b).1.comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 2 * t)), 1 / 8,
      by norm_num, fun t ht => ?_, fun t ht => ?_⟩
    · rw [hΨ, List.length_append, Nat.cast_add]
      show _ ≤ midDepth a _ + midDepth b _
      rw [midDepth_of_le a (by linarith), midDepth_of_le b (by linarith)]
    · show midDepth a _ + midDepth b _ ≤ 0
      rw [midDepth_of_ge a (by linarith), midDepth_of_ge b (by linarith), add_zero]
  refine .trans _ _ _ (isIsotopic_trackTangle hab (isDepth_midDepth _) hΨd) ?_
  refine isIsotopic_of_image_eq fun p => image_congr fun t ht => ?_
  rw [stackOn, stackAt_toFun, stackAtArc, trackTangle_toFun]
  split_ifs with hlt
  · have hu : Ψ t = a.length + midDepth b (2 * t) := by
      simp [Ψ, midDepth_of_le a (t := 2 * t - 1) (by linarith)]
    obtain ⟨h1, h2⟩ := strandXY_append_of_ge a b p (u := Ψ t)
      (by rw [hu]; linarith [(midDepth_mem b (2 * t)).1])
    rw [h1, h2, hu, ha, inv_one, Equiv.Perm.one_apply, add_sub_cancel_left]
    simp [squeezeArc, braidTangle, trackTangle_toFun]
    ring_nf
    simp
  · have hu : Ψ t = midDepth a (2 * t - 1) := by
      simp [Ψ, midDepth_of_ge b (t := 2 * t) (by linarith)]
    obtain ⟨h1, h2⟩ := strandXY_append_of_le a b p (u := Ψ t)
      (by rw [hu]; exact (midDepth_mem a _).2)
    rw [h1, h2, hu]
    simp [squeezeArc, braidTangle, trackTangle_toFun]
    ring_nf
    simp

/-- A word of a pure braid. -/
theorem exists_word (g : pureBraidGroup m) :
    ∃ w : BraidWord m, ofWord w = (g : BraidGroup m) ∧ toPerm (ofWord w) = 1 := by
  obtain ⟨w, hw⟩ := BraidGroup.ofWord_surjective (g : BraidGroup m)
  exact ⟨w, hw, hw ▸ g.2⟩

/-- Pure braids as classes of tangles. -/
def braidHom (N : ℕ) : pureBraidGroup m →* Classes m 0 N :=
  MonoidHom.mk' (fun g => cls N (braidTangle _ (exists_word g).choose_spec.2)) fun g g' => by
    obtain ⟨hg, hgp⟩ := (exists_word g).choose_spec
    obtain ⟨hg', hgp'⟩ := (exists_word g').choose_spec
    obtain ⟨hgg, hggp⟩ := (exists_word (g * g')).choose_spec
    have hab : toPerm (ofWord ((exists_word g).choose ++ (exists_word g').choose)) = 1 := by
      rw [BraidGroup.ofWord_append, map_mul, hgp, hgp', one_mul]
    rw [← cls_stackOn]
    refine IsIsotopic.cls_congr (.trans _ _ _ (isIsotopic_trackTangle_of_ofWord_eq hggp hab ?_
      (isDepth_midDepth _) (isDepth_midDepth _)) (braidTangle_append hgp hgp' hab))
    rw [hgg, BraidGroup.ofWord_append, hg, hg']
    rfl

theorem braidHom_ofWord (N : ℕ) (w : BraidWord m) (hw : toPerm (ofWord w) = 1) :
    braidHom N ⟨ofWord w, hw⟩ = cls N (braidTangle w hw) :=
  IsIsotopic.cls_congr (isIsotopic_trackTangle_of_ofWord_eq _ hw
    (exists_word (⟨ofWord w, hw⟩ : pureBraidGroup m)).choose_spec.1 _ _)

end Canon.SlabTangle
