import Canon.Bridge.Proofs.Clasper.SlabCommutator.CableLevel
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Translate
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Parallels
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Shifted copies of a plugged commutator

A pure braid of the `a`-th term of the lower central series is plugged into a box whose band of
heights holds nothing but the slots.  Then the shifted copies of the new tangle differ from those
of the old one by degree `a + 1`: in the band they are close parallels of the strands of the
braid.

## Main results

* `Canon.SlabTangle.exists_increasing_homeomorph`
* `Canon.SlabTangle.exists_copies_plug_isCongruent`
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Canon.SlabTangle

open PlaneMotion (slotPoint point layerTracks)
open BraidGroup (ofWord toPerm pureBraidGroup)

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- Between two increasing lists of points there is an increasing diffeomorphism of the line. -/
theorem exists_increasing_homeomorph {M : ℕ} {u v : Fin M → ℝ} (hu : StrictMono u)
    (hv : StrictMono v) : ∃ S : ℝ ≃ₜ ℝ, ContDiff ℝ ∞ S ∧ ContDiff ℝ ∞ S.symm ∧
      (∀ x, 0 < deriv S x) ∧ (∀ x, 0 < deriv S.symm x) ∧ ∀ i, S (u i) = v i := by
  obtain ⟨f, hf, hfd, hfa⟩ := exists_increasing_apply_eq hu hv
  obtain ⟨B, hB₀, hB⟩ : ∃ B, (0 : ℝ) ≤ B ∧ ∀ i, |u i| ≤ B :=
    ⟨∑ i, |u i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun i =>
      Finset.single_le_sum (fun j _ => abs_nonneg (u j)) (Finset.mem_univ i)⟩
  -- outside the points the coordinate is pushed to infinity
  set χ : ℝ → ℝ := fun x => (x - B) * Real.smoothTransition (x - B) -
    (-B - x) * Real.smoothTransition (-B - x) with hχ
  have hχs : ContDiff ℝ ∞ χ := ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))).sub
    ((contDiff_const.sub contDiff_id).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)))
  have hw : Monotone fun x : ℝ => x * Real.smoothTransition x := fun x y hxy => by
    rcases le_total x 0 with hx | hx
    · beta_reduce
      rw [Real.smoothTransition.zero_of_nonpos hx, mul_zero]
      rcases le_total y 0 with hy | hy
      · rw [Real.smoothTransition.zero_of_nonpos hy, mul_zero]
      · exact mul_nonneg hy (Real.smoothTransition.nonneg y)
    · exact mul_le_mul hxy (Real.smoothTransition.monotone hxy) (Real.smoothTransition.nonneg x)
        (hx.trans hxy)
  have hχm : Monotone χ := fun x y hxy =>
    sub_le_sub (hw (by linarith)) (hw (by linarith))
  set h : ℝ → ℝ := f + χ with hh
  have hd : ∀ x, 0 < deriv h x := fun x => by
    rw [hh, deriv_add (hf.differentiable (by simp) x) (hχs.differentiable (by simp) x)]
    linarith [hfd x, hχm.deriv_nonneg (x := x)]
  have hfm : Monotone f := (strictMono_of_deriv_pos hfd).monotone
  have hsurj : Function.Surjective h := by
    refine (hf.add hχs).continuous.surjective ?_ ?_
    · refine Filter.tendsto_atTop_mono' _ ?_
        (Filter.tendsto_atTop_add_const_right _ (f (B + 1) - B) Filter.tendsto_id)
      filter_upwards [Filter.eventually_ge_atTop (B + 1)] with x hx
      have h1 : χ x = x - B := by
        simp only [χ, Real.smoothTransition.one_of_one_le (show 1 ≤ x - B by linarith),
          Real.smoothTransition.zero_of_nonpos (show -B - x ≤ 0 by linarith)]
        ring
      simp only [id]
      linarith [hfm hx]
    · refine Filter.tendsto_atBot_mono' _ ?_
        (Filter.tendsto_atBot_add_const_right _ (f (-B - 1) + B) Filter.tendsto_id)
      filter_upwards [Filter.eventually_le_atBot (-B - 1)] with x hx
      have h1 : χ x = x + B := by
        simp only [χ, Real.smoothTransition.one_of_one_le (show 1 ≤ -B - x by linarith),
          Real.smoothTransition.zero_of_nonpos (show x - B ≤ 0 by linarith)]
        ring
      simp only [id]
      linarith [hfm hx]
  have hm : StrictMono h := strictMono_of_deriv_pos hd
  set S := (hm.orderIsoOfSurjective h hsurj).toHomeomorph with hS
  have hSh : (S : ℝ → ℝ) = h := rfl
  have hS' : ∀ x, HasDerivAt S (deriv h x) x := fun x =>
    hSh ▸ ((hf.add hχs).differentiable (by simp) x).hasDerivAt
  have hsymm : ContDiff ℝ ∞ S.symm :=
    S.contDiff_symm_deriv (fun x => (hd x).ne') hS' (hSh ▸ hf.add hχs)
  refine ⟨S, hSh ▸ hf.add hχs, hsymm, fun x => hSh ▸ hd x, fun x => ?_, fun i => ?_⟩
  · have e := (hS' (S.symm x)).comp x (hsymm.differentiable (by simp) x).hasDerivAt
    rw [show (S ∘ S.symm : ℝ → ℝ) = id from funext S.apply_symm_apply] at e
    have e1 := e.unique (hasDerivAt_id x)
    nlinarith [hd (S.symm x)]
  · have hi := abs_le.1 (hB i)
    simp [hSh, hh, χ, hfa, Real.smoothTransition.zero_of_nonpos (show u i - B ≤ 0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show -B - u i ≤ 0 by linarith)]

/-- **Copies of a plugged commutator.**  If nothing but the slots is level with the box, close
shifted copies after and before plugging in a braid of the `a`-th term of the lower central
series differ by degree `a + 1`. -/
theorem exists_copies_plug_isCongruent {n P : ℕ} {g : ℝ → ℝ} (hg : StrictMono g)
    (hgc : ContDiff ℝ ∞ g) {c r : ℝ} (hr : 0 < r) {Γ : SlabTangle n 0}
    (hc : Crosses (BraidWord.coordMap g fun z => c + r * z) (∅ : Finset (Fin P)) Γ)
    (own : Fin P → Fin n)
    (hband : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Γ.toFun i t 2 ∈ Icc (c - r) (c + 2 * r) →
      ∃ p, own p = i ∧ ∃ z ∈ Icc (-1 : ℝ) 2,
        Γ.toFun i t = BraidWord.coordMap g (fun z => c + r * z) (slotLine p z))
    {w : BraidWord P} (hw : toPerm (ofWord w) = 1) {a : ℕ}
    (ha : (⟨ofWord w, hw⟩ : pureBraidGroup P) ∈
      (⊤ : Subgroup (pureBraidGroup P)).lowerCentralSeries a) :
    ∃ η > (0 : ℝ), ∀ {M : ℕ} {π : Fin M → Fin n} {o : Fin M → ℝ} {F : ℝ → ℝ}
      (hΓ : IsShift Γ π o F)
      (hτ : IsShift (hc.plug (trackTangle w hw _ (isDepth_thirdDepth w))) π o F),
      Function.Surjective π → (∀ m, o m ∈ Icc 0 η) →
        IsCongruent (2 * (a + 1)) hτ.copies hΓ.copies := by
  classical
  set hL : ℝ → ℝ := fun z => c + r * z
  obtain ⟨d, hd, hmoved⟩ := exists_moved_isCongruent hw ha (homotopic_columnTracks hw)
    (fun q _ z => columnTracks_mem_interior w q z) hg hgc
  obtain ⟨d', hd', hgap⟩ := exists_gap_of_strictMono hg hgc.continuous (P + 1) one_pos
  refine ⟨min d d', lt_min hd hd', fun {M π o F} hΓ hτ hs ho => ?_⟩
  have hod : ∀ m, o m ∈ Icc 0 d := fun m => ⟨(ho m).1, (ho m).2.trans (min_le_left _ _)⟩
  have hfoot : ∀ p : Fin P, ((p : ℕ) : ℝ) + 1 ∈ Icc (0 : ℝ) (P + 1) := fun p => by
    have : ((p : ℕ) : ℝ) + 1 ≤ P := by exact_mod_cast p.isLt
    exact ⟨by positivity, by linarith⟩
  -- the copies of the slots, from left to right
  let Q := {pm : Fin P × Fin M // own pm.1 = π pm.2}
  let pos : Q → ℝ := fun x => g ((x.1.1 : ℝ) + 1) + o x.1.2
  have hpos : Function.Injective pos := by
    rintro ⟨⟨p, m⟩, hpm⟩ ⟨⟨p', m'⟩, hpm'⟩ e
    simp only [pos] at e
    obtain rfl : p = p' := by
      rcases lt_trichotomy p p' with h | h | h
      · have h1 : ((p : ℕ) : ℝ) + 1 ≤ (p' : ℕ) := by exact_mod_cast h
        linarith [hgap _ (hfoot p) (((p' : ℕ) : ℝ) + 1) (by linarith), (ho m').1, (ho m).2,
          min_le_right d d']
      · exact h
      · have h1 : ((p' : ℕ) : ℝ) + 1 ≤ (p : ℕ) := by exact_mod_cast h
        linarith [hgap _ (hfoot p') (((p : ℕ) : ℝ) + 1) (by linarith), (ho m).1, (ho m').2,
          min_le_right d d']
    have hπ : π m = π m' := by simp only at hpm hpm'; rw [← hpm, ← hpm']
    obtain rfl : m = m' := by
      have hm1 : F ((π m : ℝ) + 1 + o m) = F ((π m' : ℝ) + 1 + o m') := by
        rw [hπ, show o m = o m' by linarith]
      rw [hΓ.apply, hΓ.apply] at hm1
      exact Fin.ext (by exact_mod_cast show ((m : ℕ) : ℝ) = (m' : ℕ) by linarith)
    rfl
  set P' := Fintype.card Q
  let en : Fin P' ≃ Q := (Tuple.sort (pos ∘ (Fintype.equivFin Q).symm)).trans
    (Fintype.equivFin Q).symm
  have hen : StrictMono fun q => pos (en q) :=
    (Tuple.monotone_sort (pos ∘ (Fintype.equivFin Q).symm)).strictMono_of_injective
      (hpos.comp en.injective)
  let π' : Fin P' → Fin P := fun q => (en q).1.1
  let ν : Fin P' → Fin M := fun q => (en q).1.2
  have hown : ∀ q, own (π' q) = π (ν q) := fun q => (en q).2
  have hidx : ∀ p m, own p = π m → ∃ q, π' q = p ∧ ν q = m := fun p m h =>
    ⟨en.symm ⟨(p, m), h⟩, by simp [π'], by simp [ν]⟩
  have hsurj : Function.Surjective π' := fun p => by
    obtain ⟨m, hm⟩ := hs (own p)
    obtain ⟨q, hq, -⟩ := hidx p m hm.symm
    exact ⟨q, hq⟩
  -- the coordinate of the copies
  set lo := g 0
  set hi := g (P + 1) + d
  have hin : ∀ q, lo < pos (en q) ∧ pos (en q) < hi := fun q => by
    have h1 := hfoot (π' q)
    have h2 : ((π' q : ℕ) : ℝ) + 1 < P + 1 := by
      have : ((π' q : ℕ) : ℝ) < P := by exact_mod_cast (π' q).isLt
      linarith
    refine ⟨?_, ?_⟩ <;> simp only [pos, lo, hi]
    · linarith [hg (show (0 : ℝ) < ((π' q : ℕ) : ℝ) + 1 by positivity), (hod (ν q)).1]
    · linarith [hg h2, (hod (ν q)).2]
  set feet : Fin (P' + 2) → ℝ := Fin.cons lo (Fin.snoc (fun q => pos (en q)) hi)
  have hfeet : StrictMono feet := by
    have hlh : lo < hi := by
      simp only [lo, hi]
      linarith [hg.monotone (show (0 : ℝ) ≤ P + 1 by positivity)]
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    induction i using Fin.cases with
    | zero =>
      simp only [feet, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
      by_cases hP : (0 : Fin (P' + 1)) = Fin.last P'
      · rw [hP, Fin.snoc_last]; exact hlh
      · obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.2 hP
        rw [← hj, Fin.snoc_castSucc]
        exact (hin j).1
    | succ i =>
      simp only [feet, Fin.castSucc_succ, Fin.cons_succ, Fin.snoc_castSucc]
      by_cases hP : i.succ = Fin.last P'
      · rw [hP, Fin.snoc_last]; exact (hin i).2
      · obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.2 hP
        rw [← hj, Fin.snoc_castSucc]
        refine hen ?_
        rw [Fin.lt_def, show ((j : ℕ)) = (i : ℕ) + 1 by simpa using congrArg Fin.val hj]
        omega
  obtain ⟨S, hSc, hSs, hSd, hSd', hSa⟩ := exists_increasing_homeomorph hfeet
    (v := fun j : Fin (P' + 2) => ((j : ℕ) : ℝ))
    (fun j j' h => Nat.cast_lt.2 h)
  have hS : StrictMono S := strictMono_of_deriv_pos hSd
  have hS₀ : S lo = 0 := by simpa [feet] using hSa 0
  have hS₁ : S hi = P' + 1 := by
    simpa [feet, ← Fin.succ_last] using hSa (Fin.last (P' + 1))
  have hSq : ∀ q, S (g ((π' q : ℝ) + 1) + o (ν q)) = (q : ℝ) + 1 := fun q => by
    simpa [feet, pos, π', ν] using hSa q.castSucc.succ
  -- the box of the copies
  set G : ℝ → ℝ := F ∘ S.symm with hG
  set e' : V → V := BraidWord.coordMap G hL with he'
  have hGS : ∀ u, G (S u) = F u := fun u => by simp [G]
  have hGd : ∀ x, 0 < deriv G x := fun x => by
    rw [hG, deriv_comp x (hΓ.contDiff.differentiable (by simp) _) (hSs.differentiable (by simp) x)]
    exact mul_pos (hΓ.deriv_pos _) (hSd' x)
  have hGm : StrictMono G := strictMono_of_deriv_pos hGd
  have hLc : ContDiff ℝ ∞ hL := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hLd : ∀ x, deriv hL x = r := fun x => by simp [hL]
  have hLm : StrictMono hL := fun x y h => by simp only [hL]; nlinarith
  have hemb : Skein.IsPositiveEmbedding (standardOrientation 3) e' :=
    Skein.isPositiveEmbedding_of_isOrientationPreserving
      (contDiff_euclidean.2 fun j => by
        have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : V => x i := fun i =>
          (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
        fin_cases j <;> simp [e', BraidWord.coordMap]
        exacts [(hΓ.contDiff.comp hSs).comp (hp 0), hp 1, hLc.comp (hp 2)]).contMDiff
      (BraidWord.coordMap_injective hGm.injective hLm.injective)
      (BraidWord.isOrientationPreserving_coordMap (hΓ.contDiff.comp hSs) hLc fun x => by
        rw [hLd]; exact mul_pos (hGd _) hr)
  set γ := columnTracks w
  set X : Fin P' → Set V := fun q => (fun z =>
    point ⟨S (g (γ (slotPoint (π' q)) z).re + o (ν q)), (γ (slotPoint (π' q)) z).im⟩ z) ''
      Icc (-1) 2 with hX
  set T := trackTangle w hw _ (isDepth_thirdDepth w)
  have hγ : ∀ q ∈ PlaneMotion.slots P, ∀ z,
      (γ q z).re ∈ Icc (0 : ℝ) (P + 1) ∧ (γ q z).im ∈ Icc (-1 : ℝ) 1 := fun q _ z =>
    (interior_subset (columnTracks_mem_interior w q z) : γ q z ∈ PlaneMotion.rect P)
  -- where the two tangles of copies are in the band
  have himg : ∀ (p : Fin P) z, z ∈ Icc (-1 : ℝ) 2 →
      BraidWord.coordMap g hL (slotLine p z) 2 ∈ Icc (c - r) (c + 2 * r) := fun p z hz => by
    simp [BraidWord.coordMap, slotLine_eq, hL]
    constructor <;> nlinarith [hz.1, hz.2]
  have hin' : ∀ m, ∀ t ∈ Icc (0 : ℝ) 1, Γ.toFun (π m) t 2 ∈ Icc (c - r) (c + 2 * r) →
      ∃ q, ν q = m ∧ ∃ z ∈ Icc (-1 : ℝ) 2, hΓ.copies.toFun m t = e' (slotLine q z) ∧
        hτ.copies.toFun m t = e' (point ⟨S (g (γ (slotPoint (π' q)) z).re + o m),
          (γ (slotPoint (π' q)) z).im⟩ z) := fun m t ht hb => by
    obtain ⟨p, hp, z, hz, he⟩ := hband _ t ht hb
    obtain ⟨q, hq, hqm⟩ := hidx p m hp
    refine ⟨q, hqm, z, hz, ?_, ?_⟩
    · rw [hΓ.copies_toFun, he]
      ext j
      fin_cases j <;> simp [e', BraidWord.coordMap, slotLine_eq, hL, ← hq, ← hqm, ← hSq, hGS]
    · rw [hτ.copies_toFun, Crosses.plug_toFun, he, hc.replaceSlots_slot _ p hz,
        ← point_columnTracks hw]
      ext j
      fin_cases j <;> simp [e', BraidWord.coordMap, point, hGS, ← hq, γ, hL]
  have hout : ∀ m, ∀ t ∈ Icc (0 : ℝ) 1, Γ.toFun (π m) t 2 ∉ Icc (c - r) (c + 2 * r) →
      hτ.copies.toFun m t = hΓ.copies.toFun m t ∧ hΓ.copies.toFun m t ∉ e' '' slotBox P' :=
    fun m t ht hb => by
      have hnot : Γ.toFun (π m) t ∉ BraidWord.coordMap g hL '' slotBox P := by
        rintro ⟨x, hx, hxe⟩
        rw [← hxe] at hb
        exact hb (by simp [BraidWord.coordMap, hL]; constructor <;> nlinarith [hx.2.2.1, hx.2.2.2])
      refine ⟨?_, ?_⟩
      · rw [hτ.copies_toFun, hΓ.copies_toFun, Crosses.plug_toFun, replaceSlots_of_notMem _ hnot]
      · rintro ⟨x, hx, hxe⟩
        have h2 := congrArg (fun v : V => v 2) hxe
        simp [e', BraidWord.coordMap, hΓ.copies_toFun, hL] at h2
        exact hb ⟨by nlinarith [hx.2.2.1], by nlinarith [hx.2.2.2]⟩
  have hmem : ∀ q, ∀ z ∈ Icc (-1 : ℝ) 2,
      point ⟨S (g (γ (slotPoint (π' q)) z).re + o (ν q)), (γ (slotPoint (π' q)) z).im⟩ z ∈
        slotBox P' := fun q z hz => by
    obtain ⟨h1, h2⟩ := hγ _ ⟨π' q, rfl⟩ z
    refine ⟨⟨?_, ?_⟩, by simpa [point] using h2, by simpa [point] using hz⟩
    · simp only [point]
      rw [← hS₀]
      simpa using hS.monotone (show lo ≤ _ by linarith [hg.monotone h1.1, (hod (ν q)).1])
    · simp only [point]
      rw [← hS₁]
      simpa using hS.monotone (show _ ≤ hi by linarith [hg.monotone h1.2, (hod (ν q)).2])
  have hslot : ∀ q, ∀ z ∈ Icc (-1 : ℝ) 2, ∃ t ∈ Icc (0 : ℝ) 1,
      hΓ.copies.toFun (ν q) t = e' (slotLine q z) ∧
        hτ.copies.toFun (ν q) t = e' (point ⟨S (g (γ (slotPoint (π' q)) z).re + o (ν q)),
          (γ (slotPoint (π' q)) z).im⟩ z) := fun q z hz => by
    obtain ⟨hmi, -⟩ := hc.straight.symm.subset (mem_image_of_mem _
      (mem_iUnion₂.2 ⟨π' q, by simp, z, hz, rfl⟩))
    obtain ⟨i, t, ht, he⟩ := mem_iUnion.1 hmi
    obtain ⟨p, hp, z', hz', he'⟩ := hband i t ht (he ▸ himg _ z hz)
    obtain ⟨rfl, rfl⟩ := BraidWord.strand_injective _ (hc.injective (he'.symm.trans he))
    obtain rfl : i = π (ν q) := by rw [← hp, hown]
    refine ⟨t, ht, ?_, ?_⟩
    · rw [hΓ.copies_toFun, he']
      ext j
      fin_cases j <;> simp [e', BraidWord.coordMap, slotLine_eq, hL, ← hSq, hGS]
    · rw [hτ.copies_toFun, Crosses.plug_toFun, he', hc.replaceSlots_slot _ _ hz,
        ← point_columnTracks hw]
      ext j
      fin_cases j <;> simp [e', BraidWord.coordMap, point, hGS, γ, hL]
  have hI : IsInserted e' (∅ : Finset (Fin P')) X hΓ.copies hτ.copies := by
    refine ⟨hemb, fun x hx => ?_, ?_, Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_,
      fun m => Subset.antisymm ?_ ?_⟩
    · have h := hc.height !₂[0, 0, x 2]
        ⟨⟨by simp, by simp; positivity⟩, ⟨by simp, by simp⟩, by simpa using hx.2.2⟩
      simpa [e', BraidWord.coordMap] using h
    · have he : fixedLines M 0 = ∅ := eq_empty_of_forall_notMem fun _ ⟨j, _⟩ => j.elim0
      simp [he]
    · rintro y ⟨hy, hb⟩
      obtain ⟨m, t, ht, rfl⟩ := mem_iUnion.1 hy
      by_cases hh : Γ.toFun (π m) t 2 ∈ Icc (c - r) (c + 2 * r)
      · obtain ⟨q, -, z, hz, h1, -⟩ := hin' m t ht hh
        exact ⟨_, mem_iUnion₂.2 ⟨q, by simp, z, hz, rfl⟩, h1.symm⟩
      · exact absurd hb (hout m t ht hh).2
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨q, -, z, hz, rfl⟩ := mem_iUnion₂.1 hx
      obtain ⟨t, ht, h1, -⟩ := hslot q z hz
      exact ⟨mem_iUnion.2 ⟨ν q, t, ht, h1⟩, mem_image_of_mem _ (slotLine_mem_slotBox q hz)⟩
    · rintro y ⟨hy, hb⟩
      obtain ⟨m, t, ht, rfl⟩ := mem_iUnion.1 hy
      by_cases hh : Γ.toFun (π m) t 2 ∈ Icc (c - r) (c + 2 * r)
      · obtain ⟨q, rfl, z, hz, -, h2⟩ := hin' m t ht hh
        exact ⟨_, mem_iUnion₂.2 ⟨q, by simp, z, hz, rfl⟩, h2.symm⟩
      · exact absurd ((hout m t ht hh).1 ▸ hb) (hout m t ht hh).2
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨q, -, z, hz, rfl⟩ := mem_iUnion₂.1 hx
      obtain ⟨t, ht, -, h2⟩ := hslot q z hz
      exact ⟨mem_iUnion.2 ⟨ν q, t, ht, h2⟩, mem_image_of_mem _ (hmem q z hz)⟩
    · rintro _ ⟨⟨t, ht, rfl⟩, hb⟩
      by_cases hh : Γ.toFun (π m) t 2 ∈ Icc (c - r) (c + 2 * r)
      · obtain ⟨q, -, z, hz, h1, -⟩ := hin' m t ht hh
        exact absurd ⟨_, slotLine_mem_slotBox q hz, h1.symm⟩ hb
      · exact ⟨⟨t, ht, (hout m t ht hh).1⟩, hb⟩
    · rintro _ ⟨⟨t, ht, rfl⟩, hb⟩
      by_cases hh : Γ.toFun (π m) t 2 ∈ Icc (c - r) (c + 2 * r)
      · obtain ⟨q, rfl, z, hz, -, h2⟩ := hin' m t ht hh
        exact absurd ⟨_, hmem q z hz, h2.symm⟩ hb
      · exact ⟨⟨t, ht, (hout m t ht hh).1.symm⟩, hb⟩
  exact hmoved hsurj (fun q => hod (ν q)) hSc hS hSq (le_of_eq hS₀.symm)
    (le_of_eq hS₁) hI

end Canon.SlabTangle

end
