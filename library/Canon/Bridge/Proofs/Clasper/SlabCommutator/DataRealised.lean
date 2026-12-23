/-
Moves of given data realised by pure braids on passes, towards Habiro's Theorem 5.12.
-/
import Canon.Bridge.Proofs.Clasper.SlabCommutator.BraidTangle
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Degree
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Plug
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.ConjChart
import Canon.Other.Proofs.Lemmas.FiniteType.Tree.Word
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Fintype

/-!
# Moves of given data realised by pure braids

When every component of a tangle passes a box up and down by turns and often enough, a move of
given data on the tangle is made by plugging into the box a conjugate of the braid of the tree,
a pure braid in the term of the lower central series of the same degree.

## Main results

* `Canon.SlabTangle.Crosses.plug_trackTangle_isIsotopic`: a plugged pure word is the insertion
  of its braid;
* `Canon.SlabTangle.exists_isDataMove_plug`: a move of given data is a plugged pure braid.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function
open Canon.BraidWord (strand strandX strandY)
open Canon.BraidGroup (ofWord toPerm pureBraidGroup)

namespace Canon

/-- Every permutation of the strands comes from a braid. -/
theorem BraidGroup.toPerm_surjective (m : ℕ) :
    Surjective (toPerm : BraidGroup m →* Equiv.Perm (Fin m)) := by
  rcases m with - | m
  · exact fun π => ⟨1, Subsingleton.elim _ _⟩
  rw [← MonoidHom.mrange_eq_top, eq_top_iff, ← Equiv.Perm.mclosure_swap_castSucc_succ,
    Submonoid.closure_le]
  rintro _ ⟨i, rfl⟩
  exact ⟨BraidGroup.σ ⟨i, by omega⟩, BraidGroup.toPerm_σ _⟩

namespace SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n m : ℕ}

/-- The depth that reads a word over the middle third. -/
theorem isDepth_box (w : BraidWord m) :
    IsDepth w.length fun t => (w.length : ℝ) * (1 - (3 * t - 1)) := by
  refine ⟨by fun_prop, 1 / 3, by norm_num, fun t ht => ?_, fun t ht => ?_⟩
  · exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
  · exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)

/-- The strands of a word, squeezed sideways part of the way onto the column of their box. -/
def squeezedStrand (w : BraidWord m) (u : ℝ) (p : Fin m) (z : ℝ) : V :=
  !₂[(1 - Real.smoothTransition u) * strand w p z 0 +
      Real.smoothTransition u * columnX m (strand w p z 0),
    (1 - Real.smoothTransition u) * strand w p z 1 +
      Real.smoothTransition u * columnY m (strand w p z 1), z]

theorem contDiff_squeezedStrand (w : BraidWord m) (p : Fin m) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => squeezedStrand w q.1 p q.2 := by
  have hσ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hc : ∀ k : Fin 3, ContDiff ℝ ∞ fun q : ℝ × ℝ => strand w p q.2 k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp
      ((BraidWord.contDiff_strand w p).comp contDiff_snd)
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k <;> simp [squeezedStrand]
  exacts [((contDiff_const.sub hσ).mul (hc 0)).add (hσ.mul ((column_spec m).1.comp (hc 0))),
    ((contDiff_const.sub hσ).mul (hc 1)).add (hσ.mul ((column_spec m).2.1.comp (hc 1))),
    contDiff_snd]

/-- A partly squeezed pure word gives arcs in the slots. -/
theorem isSlotArcs_squeezedStrand {w : BraidWord m} (hw : toPerm (ofWord w) = 1) (u : ℝ) :
    IsSlotArcs (∅ : Finset (Fin m)) (squeezedStrand w u) := by
  set σ := Real.smoothTransition u
  have h0 : 0 ≤ σ := Real.smoothTransition.nonneg u
  have h1 : σ ≤ 1 := Real.smoothTransition.le_one u
  have hmono : ∀ g : ℝ → ℝ, StrictMono g → StrictMono fun x => (1 - σ) * x + σ * g x := by
    intro g hg x y hxy
    have := hg hxy
    rcases h0.eq_or_lt with e | e
    · show (1 - σ) * x + σ * g x < (1 - σ) * y + σ * g y
      simp [← e, hxy]
    · show (1 - σ) * x + σ * g x < (1 - σ) * y + σ * g y
      nlinarith [mul_lt_mul_of_pos_left this e]
  have hX := hmono _ (strictMono_of_deriv_pos (column_spec m).2.2.1)
  have hY := hmono _ (strictMono_of_deriv_pos (column_spec m).2.2.2.1)
  have hs : ∀ p, ContDiff ℝ ∞ (squeezedStrand w u p) := fun p =>
    (contDiff_squeezedStrand w p).comp (f := fun z : ℝ => (u, z))
      (contDiff_const.prodMk contDiff_id)
  refine ⟨hs, fun p z h => ?_, fun p z hz => ?_, fun p z hz => ?_,
    fun p q z _ z' _ e => ?_, fun p _ q hq => absurd hq (Finset.notMem_empty q)⟩
  · have hd := hasDerivAt_coord ((hs p).differentiable (by simp) z).hasDerivAt 2
    rw [h] at hd
    exact one_ne_zero ((hasDerivAt_id' z).unique (by simpa [squeezedStrand] using hd))
  · have he := BraidWord.strand_eq_nil w hw p (z := z)
      fun h => hz ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [squeezedStrand, he, slotLine_eq, BraidWord.strand_nil]
    ext k
    fin_cases k <;> simp [(column_spec m).2.2.2.2.2.2.1, (column_spec m).2.2.2.2.2.2.2]
    ring
  · obtain ⟨⟨a, b⟩, c⟩ := BraidWord.strand_mem_box w p (w.length * (1 - z))
    rw [abs_le] at c
    obtain ⟨hx0, hx1⟩ := (column_spec m).2.2.2.2.1 (strand w p z 0)
    obtain ⟨hy0, hy1⟩ := (column_spec m).2.2.2.2.2.1 (strand w p z 1)
    have ex : strand w p z 0 = strandX w p (w.length * (1 - z)) := by simp [strand]
    have ey : strand w p z 1 = strandY w p (w.length * (1 - z)) := by simp [strand]
    have b1 : 0 ≤ strand w p z 0 ∧ strand w p z 0 ≤ m + 1 := by
      rw [ex]; constructor <;> linarith
    have b2 : -1 ≤ strand w p z 1 ∧ strand w p z 1 ≤ 1 := by
      rw [ey]; constructor <;> linarith
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> simp [squeezedStrand]
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) b1.1, mul_nonneg h0 hx0.le]
    · nlinarith [mul_le_mul_of_nonneg_left b1.2 (sub_nonneg.2 h1),
        mul_le_mul_of_nonneg_left hx1.le h0]
    · nlinarith [mul_le_mul_of_nonneg_left b2.1 (sub_nonneg.2 h1),
        mul_le_mul_of_nonneg_left hy0.le h0]
    · nlinarith [mul_le_mul_of_nonneg_left b2.2 (sub_nonneg.2 h1),
        mul_le_mul_of_nonneg_left hy1.le h0]
    · exact hz
  · have e0 := congrArg (fun v : V => v 0) e
    have e1 := congrArg (fun v : V => v 1) e
    have e2 := congrArg (fun v : V => v 2) e
    simp [squeezedStrand] at e0 e1 e2
    refine BraidWord.strand_injective w ?_
    ext k
    fin_cases k
    exacts [hX.injective e0, hY.injective e1,
      by simpa [BraidWord.strand_two] using e2]

/-- A plugged pure word is the tangle with the braid of the word inserted. -/
theorem Crosses.plug_trackTangle_isIsotopic {e : V → V} {Γ δ : SlabTangle n 0}
    (hc : Crosses e (∅ : Finset (Fin m)) Γ) {w : BraidWord m} (hw : toPerm (ofWord w) = 1)
    {X : Fin m → Set V} (hX : IsInsertion ∅ (ofWord w) X) (hI : IsInserted e ∅ X Γ δ) :
    (hc.plug (braidTangle w hw)).IsIsotopic δ := by
  refine .trans _ _ _ (hc.plug_isIsotopic
    (isIsotopic_trackTangle hw (isDepth_midDepth w) (isDepth_box w))) ?_
  have e1 : squeezedStrand w 1 = plugArcs (trackTangle w hw _ (isDepth_box w)) := by
    funext p z
    rw [squeezedStrand, plugArcs, trackTangle_toFun, Real.smoothTransition.one_of_one_le le_rfl]
    ext k
    fin_cases k <;> simp [columnMap, strand] <;> ring_nf
  have e0 : squeezedStrand w 0 = strand w := by
    funext p z
    rw [squeezedStrand, Real.smoothTransition.zero_of_nonpos le_rfl]
    ext k
    fin_cases k <;> simp [strand]
  have hj := hc.joined_insertArcs (A := squeezedStrand w) (contDiff_squeezedStrand w)
    (isSlotArcs_squeezedStrand hw)
  have h0 := hc.isInserted_insertArcs (isSlotArcs_squeezedStrand hw 0)
  have hS : IsInsertion (∅ : Finset (Fin m)) (ofWord w)
      fun p => squeezedStrand w 0 p '' Icc (-1) 2 := by
    rw [e0]
    exact ⟨w, Diffeomorph.refl _ _ _, rfl, fun _ _ => rfl, fun p => by simp,
      fun p hp => absurd hp (Finset.notMem_empty p)⟩
  have h1 : hc.plug (trackTangle w hw _ (isDepth_box w)) =
      hc.insertArcs (isSlotArcs_squeezedStrand hw 1) := eq_of_toFun fun i t => by
    rw [Crosses.plug_toFun, Crosses.insertArcs_toFun, e1]
  rw [h1]
  exact .trans _ _ _ (.symm _ _ (.rel _ _ hj)) (h0.isIsotopic_of_insertions hI hS hX hw)

variable {R : ℕ}

/-- The `k`-th passes of a box on the components: each runs through the slot `q i k`, at the
times `τ i k`; they come in the order of `k`, the even ones upwards, the odd ones downwards. -/
structure IsPasses (Γ : SlabTangle n 0) (e : V → V) (q : Fin n → Fin R → Fin m)
    (τ : Fin n → Fin R → ℝ → ℝ) : Prop where
  injective : ∀ i j k l, q i k = q j l → i = j ∧ k = l
  mem : ∀ i k, ∀ z ∈ Icc (-1 : ℝ) 2, τ i k z ∈ Icc (0 : ℝ) 1
  apply : ∀ i k, ∀ z ∈ Icc (-1 : ℝ) 2, Γ.toFun i (τ i k z) = e (slotLine (q i k) z)
  lt : ∀ i k l, k < l → ∀ z ∈ Icc (-1 : ℝ) 2, ∀ z' ∈ Icc (-1 : ℝ) 2, τ i k z < τ i l z'
  up : ∀ i (k : Fin R), Even (k : ℕ) → StrictMonoOn (τ i k) (Icc (-1) 2)
  down : ∀ i (k : Fin R), Odd (k : ℕ) → StrictAntiOn (τ i k) (Icc (-1) 2)

variable {M : ℕ} {d : MoveData n 0 M}

/-- Between the times of the ends of a slot a component runs through the slot. -/
theorem Crosses.mem_slot_of_between {e : V → V} {Γ : SlabTangle n 0} {p : Fin m} {i : Fin n}
    (hc : Crosses e (∅ : Finset (Fin m)) Γ) {a b t : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hea : Γ.toFun i a = e (slotLine p (-1)))
    (heb : Γ.toFun i b = e (slotLine p 2)) (ht : t ∈ uIcc a b) : Γ.toFun i t ∈ e '' slot p := by
  set F : Icc (0 : ℝ) 1 → V := fun t => Γ.toFun i t
  have hF : Topology.IsEmbedding F :=
    (((Γ.smooth i).continuous.comp continuous_subtype_val).isClosedEmbedding fun a b hab =>
      Subtype.ext (Γ.injective i i a.1 a.2 b.1 b.2 hab).2).isEmbedding
  have hA : IsPreconnected (Subtype.val '' (F ⁻¹' (e '' slot p))) := by
    refine (hF.toIsInducing.isPreconnected_image.1 ?_).image _
      continuous_subtype_val.continuousOn
    rw [image_preimage_eq_of_subset ?_]
    · exact (isPreconnected_Icc.image _ (BraidWord.contDiff_strand _
          _).continuous.continuousOn).image
        _ hc.contDiff.continuous.continuousOn
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨t', ht', hte⟩ := hc.mem_of_slot_mem (left_mem_Icc.2 (by norm_num)) hz ⟨a, ha, hea⟩
    exact ⟨⟨t', ht'⟩, hte⟩
  obtain ⟨t', ht', rfl⟩ := hA.ordConnected.uIcc_subset
    ⟨⟨a, ha⟩, show Γ.toFun i a ∈ e '' slot p from
      hea ▸ mem_image_of_mem e (mem_image_of_mem _ (by norm_num)), rfl⟩
    ⟨⟨b, hb⟩, show Γ.toFun i b ∈ e '' slot p from
      heb ▸ mem_image_of_mem e (mem_image_of_mem _ (by norm_num)), rfl⟩ ht
  exact ht'

/-- The slots of given data go to passes: in the order along each component, to upward passes
those read upwards and to downward ones the others. -/
theorem exists_pass {γ γ' : SlabTangle n 0} (hd : IsDataMove d γ γ') (hR : 2 * M + 4 ≤ R) :
    ∃ (col : Fin (M + 2) → Fin n) (k : Fin (M + 2) → Fin R),
      (∀ p, d.colour p = Sum.inl (col p)) ∧
      (Injective fun p => (col p, k p)) ∧
      ∀ a b : Fin (M + 2) × Bool, d.le a b = true ↔ col a.1 = col b.1 ∧
        (k a.1 < k b.1 ∨
          a.1 = b.1 ∧ (a.2 = b.2 ∨ (Even (k a.1 : ℕ) ↔ (a.2 = false ∧ b.2 = true)))) := by
  classical
  obtain ⟨X, e, s, -, hins, hs, hle⟩ := hd
  have hcol : ∀ p, ∃ i, d.colour p = Sum.inl i := fun p => by
    rcases d.colour p with i | j
    exacts [⟨i, rfl⟩, j.elim0]
  choose col hcol using hcol
  have hcr : Crosses e (∅ : Finset (Fin (M + 2))) γ := by
    have h := hins.crosses
    rwa [d.obstacles_eq_empty] at h
  have hbetween : ∀ p, ∀ t ∈ uIcc (s (p, false)) (s (p, true)),
      γ.toFun (col p) t ∈ e '' slot p := fun p t ht =>
    hcr.mem_slot_of_between (hs (p, false)).1 (hs (p, true)).1
      (by simpa [hcol, component] using (hs (p, false)).2)
      (by simpa [hcol, component] using (hs (p, true)).2) ht
  have hdis : ∀ p p', p ≠ p' → d.colour p = d.colour p' →
      Disjoint (uIcc (s (p, false)) (s (p, true))) (uIcc (s (p', false)) (s (p', true))) := by
    intro p p' hpp hc
    rw [hcol, hcol, Sum.inl.injEq] at hc
    refine Set.disjoint_left.2 fun t hp hp' => hpp ?_
    obtain ⟨x, ⟨z, -, rfl⟩, hx⟩ := hbetween p t hp
    obtain ⟨y, ⟨z', -, rfl⟩, hy⟩ := hbetween p' t hp'
    exact (BraidWord.strand_injective _ (hcr.injective (hx.trans (hc ▸ hy.symm)))).1
  -- the first and the last time of a slot
  set lo : Fin (M + 2) → ℝ := fun p => min (s (p, false)) (s (p, true)) with hlo
  have hne : ∀ p, s (p, false) ≠ s (p, true) := fun p hp => by
    have h1 := (hs (p, false)).2
    rw [hp, (hs (p, true)).2] at h1
    have := (BraidWord.strand_injective _ (hins.1.1.injective h1)).2
    norm_num at this
  have hsep : ∀ p p', p ≠ p' → col p = col p' → lo p < lo p' →
      ∀ b b', s (p, b) < s (p', b') := by
    intro p p' hpp hc hlt b b'
    have hd' : Disjoint (uIcc (s (p, false)) (s (p, true))) (uIcc (s (p', false)) (s (p', true))) :=
      hdis p p' hpp (by rw [hcol, hcol, hc])
    have hmem : ∀ (p : Fin (M + 2)) (b : Bool),
        s (p, b) ∈ uIcc (s (p, false)) (s (p, true)) := fun p b => by
      cases b
      exacts [left_mem_uIcc, right_mem_uIcc]
    refine lt_of_not_ge fun hge => Set.disjoint_left.1 hd' (show lo p' ∈ _ from ?_) ?_
    · exact ⟨hlt.le, (min_le_iff.2 (by cases b' <;> simp)).trans
        (hge.trans (hmem p b).2)⟩
    · exact ⟨le_rfl, min_le_max⟩
  have hlo_ne : ∀ p p', p ≠ p' → col p = col p' → lo p ≠ lo p' := fun p p' hpp hc h =>
    Set.disjoint_left.1 (hdis p p' hpp (by rw [hcol, hcol, hc]))
      (show lo p ∈ _ from ⟨le_rfl, min_le_max⟩) ⟨h.symm.le, h ▸ min_le_max⟩
  set r : Fin (M + 2) → ℕ :=
    fun p => {p' ∈ (Finset.univ : Finset (Fin (M + 2))) | col p' = col p ∧ lo p' < lo p}.card
    with hr
  have hrb : ∀ p, r p < M + 2 := fun p => by
    refine (Finset.card_lt_univ_of_notMem (x := p) ?_).trans_eq (Fintype.card_fin _)
    simp
  have hrlt : ∀ p p', col p = col p' → lo p < lo p' → r p < r p' := fun p p' hc hlt => by
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨p, ?_, ?_⟩)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.1.trans hc, hx.2.trans hlt⟩
    · simp [hc, hlt]
    · simp
  set kn : Fin (M + 2) → ℕ := fun p => 2 * r p + (if s (p, false) < s (p, true) then 0 else 1)
    with hkn
  have hknR : ∀ p, kn p < R := fun p => by
    have := hrb p
    simp only [hkn]
    split_ifs <;> omega
  have hknlt : ∀ p p', col p = col p' → lo p < lo p' → kn p < kn p' := fun p p' hc hlt => by
    have := hrlt p p' hc hlt
    simp only [hkn]
    split_ifs <;> omega
  have hkneven : ∀ p, Even (kn p) ↔ s (p, false) < s (p, true) := fun p => by
    simp only [hkn]
    split_ifs with h <;> simp [h, parity_simps]
  refine ⟨col, fun p => ⟨kn p, hknR p⟩, hcol, fun p p' h => ?_, fun a b => ?_⟩
  · simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    by_contra hpp
    rcases lt_or_gt_of_ne (hlo_ne p p' hpp h.1) with hlt | hlt
    · exact (hknlt p p' h.1 hlt).ne h.2
    · exact (hknlt p' p h.1.symm hlt).ne h.2.symm
  · obtain ⟨p, x⟩ := a
    obtain ⟨p', x'⟩ := b
    rw [hle, hcol, hcol, Sum.inl.injEq, Fin.mk_lt_mk, hkneven]
    refine and_congr_right fun hc => ?_
    rcases eq_or_ne p p' with rfl | hpp
    · simp only [lt_irrefl, false_or, true_and]
      rcases lt_or_gt_of_ne (hne p) with hlt | hlt <;>
        cases x <;> cases x' <;> simp [hlt, hlt.le, hlt.not_ge, hlt.not_gt]
    · simp only [hpp, false_and, or_false]
      rcases lt_or_gt_of_ne (hlo_ne p p' hpp hc) with hlt | hlt
      · exact iff_of_true (hsep p p' hpp hc hlt x x').le (hknlt p p' hc hlt)
      · exact iff_of_false (hsep p' p hpp.symm hc.symm hlt x' x).not_ge
          (hknlt p' p hc.symm hlt).not_gt

/-- A move of given data on a tangle with enough passes is a plugged pure braid from the term of
the lower central series of the same degree. -/
theorem exists_isDataMove_plug {e : V → V} {Γ : SlabTangle n 0}
    (hc : Crosses e (∅ : Finset (Fin m)) Γ) {q : Fin n → Fin R → Fin m}
    {τ : Fin n → Fin R → ℝ → ℝ} (hp : IsPasses Γ e q τ) (hR : 2 * M + 4 ≤ R)
    {γ γ' : SlabTangle n 0} (hd : IsDataMove d γ γ') :
    ∃ (w : BraidWord m) (hw : toPerm (ofWord w) = 1),
      (⟨ofWord w, hw⟩ : pureBraidGroup m) ∈
        (⊤ : Subgroup (pureBraidGroup m)).lowerCentralSeries M ∧
      ∃ η, IsDataMove d Γ η ∧ (hc.plug (braidTangle w hw)).IsIsotopic η := by
  obtain ⟨col, k, hcol, hinj, hle⟩ := exists_pass hd hR
  set pos : Fin (M + 2) → Fin m := fun p => q (col p) (k p) with hpos
  have hposi : Injective pos := fun p p' h => hinj (Prod.ext_iff.2 (hp.injective _ _ _ _ h))
  have hMm : M + 2 ≤ m := by simpa using Fintype.card_le_of_injective pos hposi
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin m), ∀ p, π (Fin.castLE hMm p) = pos p := by
    classical
    refine ⟨((Equiv.ofInjective _ (Fin.castLE_injective hMm)).symm.trans
      (Equiv.ofInjective pos hposi)).extendSubtype, fun p => ?_⟩
    rw [Equiv.extendSubtype_apply_of_mem _ _ ⟨p, rfl⟩]
    simp
  obtain ⟨v, rfl⟩ := BraidGroup.toPerm_surjective m π
  obtain ⟨j, Z, X₀, hj, hjslot, hZ, hX₀, hins⟩ := exists_conjChart (n := n) (h := 0) d.isTreeWord
    hMm (v := v) (pos := pos) hπ (obst := ∅) (obst₀ := ∅) (fun p => by simp)
    (fun h => by simpa using congrArg (fun s : Finset (Fin (M + 2)) => (0 : Fin (M + 2)) ∈ s) h)
  obtain ⟨η, hη, hη'⟩ := hins e Γ hc
  set f : pureBraidGroup (M + 2) →* pureBraidGroup m :=
    ((BraidGroup.inclusion hMm).comp (pureBraidGroup (M + 2)).subtype).codRestrict _
      fun y => MonoidHom.mem_ker.2
        (BraidGroup.toPerm_inclusion hMm _ (MonoidHom.mem_ker.1 y.2)) with hf
  have hg : v * BraidGroup.inclusion hMm (ofWord d.word) * v⁻¹ ∈ pureBraidGroup m :=
    MonoidHom.mem_ker.2 (by
      rw [map_mul, map_mul, BraidGroup.toPerm_inclusion hMm _ (toPerm_treeWord d.isTreeWord),
        mul_one, map_inv, mul_inv_cancel])
  have htree : (⟨ofWord d.word, MonoidHom.mem_ker.2 (toPerm_treeWord d.isTreeWord)⟩ :
      pureBraidGroup (M + 2)) ∈ (⊤ : Subgroup (pureBraidGroup (M + 2))).lowerCentralSeries M := by
    rcases d.isTreeWord with ht | ht
    · exact ht.mem_lowerCentralSeries
    · convert inv_mem ht.mem_lowerCentralSeries using 1
      exact Subtype.ext (by simp [BraidWord.braid_invWord])
  obtain ⟨w, hwv⟩ := BraidGroup.ofWord_surjective
    (v * BraidGroup.inclusion hMm (ofWord d.word) * v⁻¹)
  have hw : toPerm (ofWord w) = 1 := hwv ▸ MonoidHom.mem_ker.1 hg
  have hpure : (pureBraidGroup m).Normal := MonoidHom.normal_ker _
  refine ⟨w, hw, ?_, η, ⟨X₀, e ∘ j,
    fun a => τ (col a.1) (k a.1) (((if a.2 then 2 else -1) + 4) / 9), ?_, ?_, fun a => ?_,
    fun a b => ?_⟩, hc.plug_trackTangle_isIsotopic hw (hwv ▸ hZ) hη⟩
  · have hconj : Subgroup.map (MulAut.conjNormal v).toMonoidHom
        ((⊤ : Subgroup (pureBraidGroup m)).lowerCentralSeries M) ≤
          (⊤ : Subgroup (pureBraidGroup m)).lowerCentralSeries M :=
      (Subgroup.map_lowerCentralSeries ⊤ _ M).le.trans (Subgroup.lowerCentralSeries_mono M le_top)
    have h1 := hconj (Subgroup.mem_map_of_mem _ (Subgroup.lowerCentralSeries_mono M le_top
      ((Subgroup.map_lowerCentralSeries ⊤ f M).le (Subgroup.mem_map_of_mem f htree))))
    convert h1 using 1
    exact Subtype.ext (by simp [hwv, hf, MonoidHom.codRestrict])
  · rwa [d.obstacles_eq_empty]
  · rwa [d.obstacles_eq_empty]
  · have hz : ((if a.2 then (2 : ℝ) else -1) + 4) / 9 ∈ Icc (-1 : ℝ) 2 := by
      split_ifs <;> norm_num
    refine ⟨hp.mem _ _ _ hz, ?_⟩
    rw [hcol, component, Sum.elim_inl, hp.apply _ _ _ hz, comp_apply, hjslot _ _ ?_]
    split_ifs <;> norm_num
  · rw [hle, hcol, hcol, Sum.inl.injEq]
    refine and_congr_right fun hc' => ?_
    set za : ℝ := ((if a.2 then (2 : ℝ) else -1) + 4) / 9 with hza
    set zb : ℝ := ((if b.2 then (2 : ℝ) else -1) + 4) / 9 with hzb
    have hza' : za ∈ Icc (-1 : ℝ) 2 := by rw [hza]; split_ifs <;> norm_num
    have hzb' : zb ∈ Icc (-1 : ℝ) 2 := by rw [hzb]; split_ifs <;> norm_num
    rcases lt_trichotomy (k a.1) (k b.1) with hlt | he | hgt
    · beta_reduce
      rw [hc']
      exact iff_of_true (.inl hlt) (hp.lt _ _ _ hlt _ hza' _ hzb').le
    · have hab : a.1 = b.1 := hinj (Prod.ext hc' he)
      obtain ⟨p, x⟩ := a
      obtain ⟨p', x'⟩ := b
      simp only at hab
      subst hab
      simp only [lt_irrefl, false_or, true_and]
      have h13 : ((-1 : ℝ) + 4) / 9 < (2 + 4) / 9 := by norm_num
      have m1 : ((-1 : ℝ) + 4) / 9 ∈ Icc (-1 : ℝ) 2 := by norm_num
      have m2 : ((2 : ℝ) + 4) / 9 ∈ Icc (-1 : ℝ) 2 := by norm_num
      rcases Nat.even_or_odd (k p : ℕ) with hev | hod
      · have h := hp.up (col p) _ hev m1 m2 h13
        cases x <;> cases x' <;>
          simp only [hev, if_true, if_false, Bool.false_eq_true] <;>
          simp [h.le, h.not_ge]
      · have h := hp.down (col p) _ hod m1 m2 h13
        have hev : ¬Even (k p : ℕ) := Nat.not_even_iff_odd.2 hod
        cases x <;> cases x' <;>
          simp only [hev, if_true, if_false, Bool.false_eq_true] <;>
          simp [h.le, h.not_ge]
    · beta_reduce
      rw [← hc']
      refine iff_of_false ?_ (hp.lt _ _ _ hgt _ hzb' _ hza').not_ge
      rintro (h | ⟨h, -⟩)
      · exact h.not_gt hgt
      · exact hgt.ne (by rw [h])

end SlabTangle

end Canon
