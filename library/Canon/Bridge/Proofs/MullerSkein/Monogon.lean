import Canon.Bridge.Proofs.MullerSkein.Product
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftMonogon

/-!
# The classes of links with a monogon vanish

A link with a monogon has the crossings of the monogon over the rest.  The lift of the monogon
alone is a trivial arc: the cone over its middle line from the marked point, in the disc of the
monogon and with heights interpolated, is a disc bounded by the arc and a vertical segment.

## Main results

* `Canon.MarkedSurface.HasLiftExchange.liftValue_eq_zero_of_hasMonogon`.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open ShiftBoxes (loopOf arcOf loopOf_isArc arcOf_isArc LoopIndex ArcIndex)

variable {S : MarkedSurface}

/-- Two segments from one point of the unit circle to others meet only at that point. -/
lemma eq_of_smul_chord_eq {z a a' : ℂ} (hz : ‖z‖ = 1) (ha : ‖a‖ = 1) (ha' : ‖a'‖ = 1)
    (hne : a ≠ z) (hne' : a' ≠ z) {u u' : ℝ}
    (e : u • a + (1 - u) • z = u' • a' + (1 - u') • z) :
    (u = 0 ∧ u' = 0) ∨ (u = u' ∧ a = a') := by
  have e' : u • (a - z) = u' • (a' - z) := by
    simp only [Complex.real_smul] at e ⊢
    push_cast at e
    linear_combination e
  rcases eq_or_ne u' 0 with rfl | hu'
  · rw [zero_smul, smul_eq_zero] at e'
    exact .inl ⟨e'.resolve_right (sub_ne_zero.2 hne), rfl⟩
  have hc : a' = z + (u / u') • (a - z) := by
    rw [div_eq_inv_mul, mul_smul, e', inv_smul_smul₀ hu']
    abel
  have hd : a - z ≠ 0 := sub_ne_zero.2 hne
  have h0 : ‖a - z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hd)
  have h1 : ‖z + (u / u') • (a - z)‖ ^ 2 = 1 := by rw [← hc, ha', one_pow]
  have h2 : ‖z + (a - z)‖ ^ 2 = 1 := by rw [add_sub_cancel, ha, one_pow]
  rw [norm_add_sq_real, hz, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h1
  rw [norm_add_sq_real, hz] at h2
  set c := u / u' with hcdef
  have h3 : c * (c - 1) * ‖a - z‖ ^ 2 = 0 := by linear_combination h1 - c * h2
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right h0) with h | h
  · rw [h, zero_smul, add_zero] at hc
    exact absurd hc hne'
  · have huu : u = u' := (div_eq_one_iff_eq hu').1 (hcdef ▸ sub_eq_zero.1 h)
    rw [sub_eq_zero.1 h, one_smul, add_sub_cancel] at hc
    exact .inr ⟨huu, hc.symm⟩

namespace HasLiftExchange

variable {hS : S.BoundaryMarked} {o : _root_.Manifold.Orientation (𝓡∂ 2) S.carrier}
  {R : Type*} [CommRing R] {v : Rˣ}

/-- A single arc from a marked point back to it along a circle which bounds a disc has class
zero. -/
theorem liftValue_eq_zero_of_circle (hex : HasLiftExchange hS o v) {L : Link S}
    (hn : L.numCurves = 1) {i : Fin L.numCurves} (hi : L.isArc i = true)
    {f : closedBall (0 : ℂ) 1 → S.carrier} (hf : Topology.IsEmbedding f)
    (hfe : L.toCurveDiagram.component i ⊆ f '' {z | ‖(z : ℂ)‖ = 1})
    (he : L.curve i 0 = L.curve i 1)
    (hsimple : ∀ s ∈ innerDomain (L.isArc i), ∀ t ∈ innerDomain (L.isArc i),
      L.curve i s = L.curve i t → t = s) :
    liftValue hS o v L = 0 := by
  classical
  have hsub : Subsingleton (Fin L.numCurves) := Fin.subsingleton_iff_le_one.2 hn.le
  obtain ⟨G, -, r, H⟩ := Link.exists_isLiftHeight hS L
  set h := fieldHeight G L
  suffices _root_.Skein.MullerSkein.mk o (S.marked : Set S.carrier) R (v ^ 2)
      (liftTangle hS H) = 0 by
    rw [hex.liftValue_eq_smul_mk H]
    show _ • _root_.Skein.MullerSkein.mk o (S.marked : Set S.carrier) R (v ^ 2)
      (liftTangle hS H) = 0
    rw [this, smul_zero]
  have hpar : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → t ∈ paramDomain (L.isArc i) := fun ht => by
    rw [hi]; exact ht
  let j : Fin (Fintype.card (ArcIndex L)) := Fintype.equivFin (ArcIndex L) ⟨i, hi⟩
  have hj : arcOf L j = i := Subsingleton.elim _ _
  have hone : ∀ k : Fin (Fintype.card (ArcIndex L)), k = j := fun k =>
    (Fintype.equivFin (ArcIndex L)).symm.injective (Subtype.ext (Subsingleton.elim _ _))
  have hloop : IsEmpty (Fin (Fintype.card (LoopIndex L))) :=
    ⟨fun k => Bool.false_ne_true ((loopOf_isArc L k).symm.trans
      ((congrArg L.isArc (Subsingleton.elim (loopOf L k) i)).trans hi))⟩
  -- the points of the circle under the arc
  have hfc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 ∧
      f z = L.curve i t := fun t ht => hfe (mem_image_of_mem _ (hpar ht))
  choose! e he1 he' using hfc
  have hec : ContinuousOn e (Icc 0 1) := by
    refine hf.isInducing.continuousOn_iff.2 (ContinuousOn.congr ?_ he')
    simpa [hi, paramDomain] using L.isTransverse.continuousOn i
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have he0 : e 1 = e 0 := hf.injective (by rw [he' 1 h11, he' 0 h00]; exact he.symm)
  have hend : ∀ b, L.curve i (endParam b) = L.curve i 0 := fun b => by
    cases b
    exacts [rfl, he.symm]
  have hne0 : ∀ t ∈ Ioo (0 : ℝ) 1, (e t : ℂ) ≠ e 0 := fun t ht e' => by
    have h1 := L.isTransverse.notMem_marked (i := i) (t := t) (by rw [hi]; exact ht)
    rw [← he' t (Ioo_subset_Icc_self ht), Subtype.ext e', he' 0 h00] at h1
    exact h1 (L.isTransverse.end_mem_marked hi false)
  -- the disc
  let z : ℝ × ℝ → ℂ := fun q =>
    max 0 (min q.2 1) • (e q.1 : ℂ) + (1 - max 0 (min q.2 1)) • (e 0 : ℂ)
  have hz : ∀ q, z q ∈ closedBall (0 : ℂ) 1 := fun q =>
    (convex_closedBall (0 : ℂ) 1) (e q.1).2 (e 0).2 (le_max_left _ _)
      (sub_nonneg.2 (max_le zero_le_one (min_le_right _ _))) (by ring)
  let D : ℝ × ℝ → S.carrier × ℝ := fun q =>
    (f ⟨z q, hz q⟩, q.2 * h i q.1 + (1 - q.2) * ((1 - q.1) * h i 0 + q.1 * h i 1))
  have hclamp : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → max 0 (min u 1) = u := fun hu => by
    rw [min_eq_left hu.2, max_eq_right hu.1]
  have hz0 : ∀ {q : ℝ × ℝ}, q.2 ∈ Icc (0 : ℝ) 1 → (q.2 = 0 ∨ q.1 = 0 ∨ q.1 = 1) →
      z q = (e 0 : ℂ) := fun {q} hu hq => by
    show max 0 (min q.2 1) • (e q.1 : ℂ) + (1 - max 0 (min q.2 1)) • (e 0 : ℂ) = _
    rw [hclamp hu]
    rcases hq with h | h | h
    · simp [h]
    · rw [h, ← add_smul, add_sub_cancel, one_smul]
    · rw [h, he0, ← add_smul, add_sub_cancel, one_smul]
  have hh : h i 0 ≠ h i 1 := by
    have := H.end_ne i hi false i hi true (by rw [hend, hend]) (by simp)
    simpa [endParam] using this
  have hha : h (arcOf L j) = h i := by rw [hj]
  have hca : L.curve (arcOf L j) = L.curve i := by rw [hj]
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inr
    ⟨_root_.Skein.StatedTangle.empty (𝓡∂ 2) (S.marked : Set S.carrier) Unit, liftTangle hS H,
      ⟨_, _, liftLoop L h r, liftArc L h r, fun _ _ => (), j, D, H.isTangleParam hS, rfl,
        ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩))
  · refine Prod.ext ?_ (funext fun l => ?_)
    · refine (sdiff_eq_empty.2 ?_).symm
      rintro p (⟨k, -⟩ | hp)
      · exact hloop.elim k
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hp
        exact hone k ▸ hk
    · refine (sdiff_eq_empty.2 ?_).symm
      rintro p ⟨k, s, hs, ⟨-, e⟩ | ⟨-, e⟩⟩
      · exact hone k ▸ ⟨(0, s), ⟨h00, hs⟩, e⟩
      · exact hone k ▸ ⟨(1, s), ⟨h11, hs⟩, e⟩
  · refine ContinuousOn.prodMk (hf.continuous.comp_continuousOn
      (Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_)) ?_
    · exact ((by fun_prop : Continuous fun q : ℝ × ℝ => max 0 (min q.2 1)).continuousOn.smul
        (continuous_subtype_val.comp_continuousOn
          (hec.comp continuousOn_fst fun q hq => hq.1))).add
        ((by fun_prop : Continuous fun q : ℝ × ℝ => 1 - max 0 (min q.2 1)).continuousOn.smul
          continuousOn_const)
    · have hcH := (H.contDiffOn i).continuousOn
      rw [hi] at hcH
      exact (continuousOn_snd.mul (hcH.comp continuousOn_fst fun q hq => hq.1)).add
        (by fun_prop)
  · intro t ht
    constructor
    · refine Prod.ext ?_ ?_
      · show f ⟨z (t, 1), hz _⟩ = L.curve (arcOf L j) t
        rw [hca, ← he' t ht]
        exact congrArg f (Subtype.ext (by simp [z]))
      · show 1 * h i t + (1 - 1) * _ = h (arcOf L j) t + r * 0
        rw [hha]
        ring
    · show f ⟨z (t, 0), hz _⟩ ∈ (S.marked : Set S.carrier)
      rw [show (⟨z (t, 0), hz _⟩ : closedBall (0 : ℂ) 1) = e 0 from
        Subtype.ext (hz0 h00 (.inl rfl)), he' 0 h00]
      exact L.isTransverse.end_mem_marked hi false
  · intro u hu
    constructor
    · refine Prod.ext ?_ ?_
      · show f ⟨z (0, u), hz _⟩ = L.curve (arcOf L j) 0
        rw [hca, ← he' 0 h00]
        exact congrArg f (Subtype.ext (hz0 hu (.inr (.inl rfl))))
      · show u * h i 0 + (1 - u) * _ = h (arcOf L j) 0 + r * 0
        rw [hha]
        ring
    · refine Prod.ext ?_ ?_
      · show f ⟨z (1, u), hz _⟩ = L.curve (arcOf L j) 1
        rw [hca, ← he, ← he' 0 h00]
        exact congrArg f (Subtype.ext (hz0 hu (.inr (.inr rfl))))
      · show u * h i 1 + (1 - u) * _ = h (arcOf L j) 1 + r * 0
        rw [hha]
        ring
  · rintro ⟨t, u⟩ ⟨ht, hu⟩ ⟨t', u'⟩ ⟨ht', hu'⟩ heq
    dsimp only at ht hu ht' hu' ⊢
    obtain ⟨e1, e2⟩ := Prod.mk.inj heq
    dsimp only at e2
    have e3 : z (t, u) = z (t', u') := congrArg Subtype.val (hf.injective e1)
    have hin : ∀ {t u : ℝ}, t ∈ Icc (0 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1 →
        (t = 0 ∨ t = 1 ∨ u = 0) ∨ (t ∈ Ioo (0 : ℝ) 1 ∧ u ≠ 0) := fun {t u} ht _ => by
      rcases eq_or_ne u 0 with h | h
      · exact .inl (.inr (.inr h))
      rcases ht.1.eq_or_lt with h0 | h0
      · exact .inl (.inl h0.symm)
      rcases ht.2.eq_or_lt with h1 | h1
      · exact .inl (.inr (.inl h1))
      · exact .inr ⟨⟨h0, h1⟩, h⟩
    have hzne : ∀ {t u : ℝ}, u ∈ Icc (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 → u ≠ 0 →
        z (t, u) ≠ (e 0 : ℂ) := fun {t u} hu ht h e' => by
      simp only [z, hclamp hu] at e'
      refine hne0 t ht (sub_eq_zero.1 ?_)
      have : u • ((e t : ℂ) - (e 0 : ℂ)) = 0 := by
        simp only [Complex.real_smul] at e' ⊢
        push_cast at e'
        linear_combination e'
      exact (smul_eq_zero.1 this).resolve_left h
    have hat : ∀ {t u : ℝ}, u ∈ Icc (0 : ℝ) 1 → (t = 0 ∨ t = 1 ∨ u = 0) →
        z (t, u) = (e 0 : ℂ) ∧ u * h i t + (1 - u) * ((1 - t) * h i 0 + t * h i 1) =
          (1 - t) * h i 0 + t * h i 1 := fun {t u} hu h' => by
      refine ⟨hz0 hu (by tauto), ?_⟩
      rcases h' with rfl | rfl | rfl <;> ring
    rcases hin ht hu with k | ⟨k, ku⟩ <;> rcases hin ht' hu' with k' | ⟨k', ku'⟩
    · rw [(hat hu k).2, (hat hu' k').2] at e2
      obtain rfl : t = t' := mul_left_cancel₀ (sub_ne_zero.2 hh.symm) (by linear_combination e2)
      rcases k with rfl | rfl | rfl
      · exact .inr ⟨rfl, .inl rfl⟩
      · exact .inr ⟨rfl, .inr rfl⟩
      · rcases k' with rfl | rfl | rfl
        · exact .inr ⟨rfl, .inl rfl⟩
        · exact .inr ⟨rfl, .inr rfl⟩
        · exact .inl rfl
    · exact absurd (e3.symm.trans (hat hu k).1) (hzne hu' k' ku')
    · exact absurd (e3.trans (hat hu' k').1) (hzne hu k ku)
    · simp only [z, hclamp hu, hclamp hu'] at e3
      rcases eq_of_smul_chord_eq (he1 0 h00) (he1 t (Ioo_subset_Icc_self k))
        (he1 t' (Ioo_subset_Icc_self k')) (hne0 t k) (hne0 t' k') e3 with ⟨h0, -⟩ | ⟨rfl, ea⟩
      · exact absurd h0 ku
      · have hc : L.curve i t = L.curve i t' := by
          rw [← he' t (Ioo_subset_Icc_self k), Subtype.ext ea, he' t' (Ioo_subset_Icc_self k')]
        exact .inl (Prod.ext (hsimple t (by rw [hi]; exact k) t' (by rw [hi]; exact k') hc).symm
          rfl)
  · exact disjoint_empty _

/-- A link with a monogon has class zero. -/
theorem liftValue_eq_zero_of_hasMonogon (hex : HasLiftExchange hS o v) {L : Link S}
    (h : L.HasMonogon) : liftValue hS o v L = 0 := by
  classical
  obtain ⟨i, hi, he, hoff, f, hf, hfe, hdis⟩ := h
  have hpar : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → t ∈ paramDomain (L.isArc i) := fun ht => by
    rw [hi]; exact ht
  set U : Set S.carrier := (⋃ j ∈ {j | j ≠ i}, L.toCurveDiagram.component j)ᶜ \ S.marked
  have hU : IsOpen U :=
    (((Set.toFinite _).isClosed_biUnion fun j _ =>
      (CurveDiagram.isCompact_component j).isClosed).isOpen_compl).sdiff
      S.marked.finite_toSet.isClosed
  have hX : Disjoint (f '' {z | ‖(z : ℂ)‖ = 1}) L.toCurveDiagram.crossingPoints := by
    refine CurveDiagram.disjoint_circle_crossingPoints hf hU (fun x hx hm => ⟨fun hc => ?_, hm⟩)
      (fun x ⟨hx, hxU⟩ => ?_) (hdis.mono_right subset_union_left)
    · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hc
      exact disjoint_left.1 (hoff j hj) hxj ⟨hfe.le hx, hm⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      by_cases e : j = i
      · exact hfe.ge (e ▸ hj)
      · exact absurd (mem_iUnion₂.2 ⟨j, e, hj⟩) hxU.1
  have hsimple : ∀ s ∈ innerDomain (L.isArc i), ∀ t ∈ innerDomain (L.isArc i),
      L.curve i s = L.curve i t → t = s := by
    intro s hs t ht e
    obtain ⟨k, rfl⟩ := CurveDiagram.isSimple_of_disjoint_crossingPoints
      (hX.mono_left ((CurveDiagram.innerComponent_eq i).trans_subset
        (sdiff_subset.trans hfe.ge))) hs ht e
    rw [hi] at hs ht
    have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs.1, ht.2]
    have h2 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hs.2, ht.1]
    rw [Int.cast_lt] at h1 h2
    obtain rfl : k = 0 := by omega
    simp
  have hmeet : ∀ j, ∀ s ∈ paramDomain (L.isArc j), ∀ t ∈ paramDomain (L.isArc i),
      L.curve j s = L.curve i t → L.curve i t ∉ S.marked → j = i := fun j s hs t ht e hm =>
    of_not_not fun hne => disjoint_left.1 (hoff j hne) ⟨s, hs, e⟩ ⟨mem_image_of_mem _ ht, hm⟩
  -- the same crossings, with the monogon on top
  let M : Link S :=
    { toCurveDiagram := L.toCurveDiagram
      height := fun j t => if j = i then 2 else squash (L.height j t)
      continuous_height := fun j => by
        by_cases e : j = i
        · simp only [if_pos e]; exact continuous_const
        · simp only [if_neg e]; exact contDiff_squash.continuous.comp (L.continuous_height j)
      periodic_height := fun j hj t => by
        have hne : j ≠ i := fun e => by simp [e, hi] at hj
        simp only [if_neg hne]
        exact congrArg squash (L.periodic_height j hj t)
      height_ne := fun a b s hs t ht hst hne => by
        by_cases ea : a = i <;> by_cases eb : b = i
        · rw [ea] at hs hst
          rw [eb] at ht hst
          exact absurd ⟨ea.trans eb.symm, 0, by simp [hsimple s hs t ht hst]⟩ hne
        · rw [ea] at hs hst
          exact absurd (hmeet b t (innerDomain_subset _ ht) s (innerDomain_subset _ hs) hst.symm
            (L.isTransverse.notMem_marked hs)) eb
        · rw [eb] at ht hst
          exact absurd (hmeet a s (innerDomain_subset _ hs) t (innerDomain_subset _ ht) hst
            (L.isTransverse.notMem_marked ht)) ea
        · simp only [if_neg ea, if_neg eb]
          exact fun e => L.height_ne a b s hs t ht hst hne (squash_strictMono.injective e) }
  have hsame : L.SameCrossings M := by
    refine ⟨rfl, fun x hx => funext₂ fun u w => propext ?_⟩
    have hm : x ∉ S.marked := hx.elim id fun hb hm => hb (hS hm)
    have key : ∀ {a b : Fin L.numCurves} {s t : ℝ}, s ∈ paramDomain (L.isArc a) →
        t ∈ paramDomain (L.isArc b) → L.curve a s = x → L.curve b t = x →
        (L.height b t < L.height a s ↔ M.height b t < M.height a s) := by
      intro a b s t hs ht ha hb
      show _ ↔ (if b = i then (2 : ℝ) else squash (L.height b t)) <
        if a = i then (2 : ℝ) else squash (L.height a s)
      by_cases e : a = i ∨ b = i
      · obtain ⟨rfl, rfl⟩ : a = i ∧ b = i := by
          rcases e with rfl | rfl
          · exact ⟨rfl, hmeet b t ht s hs (hb.trans ha.symm) (ha ▸ hm)⟩
          · exact ⟨hmeet a s hs t ht (ha.trans hb.symm) (hb ▸ hm), rfl⟩
        obtain rfl := hsimple s (CurveDiagram.mem_innerDomain_of_notMem_marked hs (ha ▸ hm)) t
          (CurveDiagram.mem_innerDomain_of_notMem_marked ht (hb ▸ hm)) (ha.trans hb.symm)
        simp
      · rw [not_or] at e
        rw [if_neg e.1, if_neg e.2, squash_strictMono.lt_iff_lt]
    constructor <;> rintro ⟨a, s, hs, b, t, ht, ha, hb, hlt, hu, hw⟩
    exacts [⟨a, s, hs, b, t, ht, ha, hb, (key hs ht ha hb).1 hlt, hu, hw⟩,
      ⟨a, s, hs, b, t, ht, ha, hb, (key hs ht ha hb).2 hlt, hu, hw⟩]
  let e₂ := ⇑((Finset.univ.erase i).orderEmbOfFin rfl)
  have hr : range e₂ = (range fun _ : Fin 1 => i)ᶜ := by
    rw [Finset.range_orderEmbOfFin, range_const]; ext; simp
  set X := M.selectLink (fun _ : Fin 1 => i) (Function.injective_of_subsingleton _)
  have hsup : Link.IsSuperposition X (M.selectLink e₂ (RelEmbedding.injective _)) M :=
    Link.isSuperposition_selectLink _ _ hr fun _ s _ b t _ _ => by
      show (if e₂ b = i then (2 : ℝ) else squash (L.height (e₂ b) t)) <
        if i = i then (2 : ℝ) else squash (L.height i s)
      rw [if_pos rfl, if_neg fun e => hr.le (mem_range_self b) ⟨0, e.symm⟩]
      linarith [(squash_mem (L.height (e₂ b) t)).2]
  rw [hex.liftValue_eq_smul_of_sameCrossings hsame, ← hex.liftValue_mul hsup,
    hex.liftValue_eq_zero_of_circle (L := X) rfl (i := (0 : Fin 1)) hi hf hfe.ge he hsimple,
    zero_mul, smul_zero]

end HasLiftExchange

end Canon.MarkedSurface

end
