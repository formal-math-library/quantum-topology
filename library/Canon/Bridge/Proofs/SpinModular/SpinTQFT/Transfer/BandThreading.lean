/-
Threading a polynomial along the cores of bands beside a link.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Transfer.Projection
import Canon.Other.Proofs.Lemmas.Skein.Threading.Coloured
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Threading beside a link along bands

Threading a polynomial along the cores of a family of bands off a link, the link left untouched,
gives the combination of the links with the copies of the bands at fixed heights, whatever their
numbering.

## Main definitions

* `Canon.bandCoreLink`: the cores of a family of bands, framed across the bands.

## Main results

* `Canon.SkeinModule.threadEach_union_bandCoreLink`
-/

open scoped Manifold ContDiff Topology Polynomial
open Set Function Filter

noncomputable section

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The cores of a family of bands, framed by the derivative across the bands. -/
def bandCoreLink {n : ℕ} {e : Fin n → ℝ × ℝ → M} (he : Skein.IsBandFamily I e) :
    FramedLink I M where
  numComponents := n
  band c t := bandLongitude I (e c) 0 t
  isFramedLinkBand := isFramedLinkBand_bandLongitude (isSmoothBand_of_isBandFamily he)
    (fun c c' t t' s s' hs hs' h => (he.2.2.2.1 c c' t s t' s' hs hs' h).1)
    (κ := fun c => c) (x := fun _ => 0) (fun _ _ h _ => h) fun _ => by simp

/-- The copies of the bands are parallel copies of their cores. -/
theorem isParallelCopies_bandCopies {n : ℕ} {e : Fin n → ℝ × ℝ → M}
    (he : Skein.IsBandFamily I e) (i : Fin n → ℕ) :
    (bandCoreLink he).IsParallelCopies i (bandCopies he i) :=
  ⟨e, 1, isSmoothBand_of_isBandFamily he,
    fun c c' t t' s s' hs hs' h => (he.2.2.2.1 c c' t s t' s' hs hs' h).1, fun _ _ => rfl,
    finSigmaFinEquiv.symm, fun j => copyHeight _ (finSigmaFinEquiv.symm j).2,
    fun j j' h h' => finSigmaFinEquiv.symm.injective <| by
      refine (?_ : ∀ p q : (c : Fin n) × Fin (i c), p.1 = q.1 →
        copyHeight _ p.2 = copyHeight _ q.2 → p = q) _ _ h h'
      rintro ⟨c, a⟩ ⟨c', a'⟩ (h₁ : c = c') e'
      subst h₁
      rw [show a = a' from copyHeight_injective _ e'],
    fun _ => abs_copyHeight_lt _ _, fun _ _ => rfl⟩

omit [IsManifold I ∞ M] in
/-- Bands agree near their strips with bands that stay in a neighbourhood of the strips. -/
theorem exists_bandFamily_mem [T2Space M] {n : ℕ} {e : Fin n → ℝ × ℝ → M}
    (he : Skein.IsBandFamily I e) {U : Set M} (hU : IsOpen U)
    (hUe : ∀ c s u, |u| ≤ 1 → e c (s, u) ∈ U) :
    ∃ e' : Fin n → ℝ × ℝ → M, Skein.IsBandFamily I e' ∧ (∀ c p, e' c p ∈ U) ∧
      ∀ c s u, |u| ≤ 1 → e' c =ᶠ[𝓝 (s, u)] e c := by
  have hr : ∀ c, ∃ r > (1 : ℝ), ∀ s u, |u| ≤ r → e c (s, u) ∈ U := fun c => by
    obtain ⟨A, B, hA, hB, hsA, huB, hAB⟩ := generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ))
      (b := 1)) (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) (hU.preimage (he.1 c).continuous)
      fun p hp => hUe c p.1 p.2 (abs_le.2 hp.2)
    obtain ⟨ε, hε, hεB⟩ := isCompact_Icc.exists_cthickening_subset_open hB huB
    refine ⟨1 + ε, lt_add_of_pos_right _ hε, fun s u hu => ?_⟩
    have hs : e c (s, u) = e c (Int.fract s, u) := by
      have h := (show Periodic (fun v => e c (v, u)) 1 from fun v => he.2.1 c v u).sub_int_mul_eq
        ⌊s⌋ (x := s)
      simp only [mul_one] at h
      exact h.symm
    rw [hs]
    refine hAB ⟨hsA ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hεB ?_⟩
    refine Metric.mem_cthickening_of_dist_le u (max (-1) (min u 1)) ε _
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩ ?_
    rw [Real.dist_eq, abs_le]
    obtain ⟨h1, h2⟩ := abs_le.1 hu
    rcases le_total u 1 with h | h
    · rw [min_eq_left h]
      rcases le_total (-1) u with h' | h'
      · rw [max_eq_right h']; constructor <;> linarith
      · rw [max_eq_left h']; constructor <;> linarith
    · rw [min_eq_right h, max_eq_right (by norm_num)]
      constructor <;> linarith
  choose r hr1 hrU using hr
  choose χ hχ using fun c => (⟨⟨(1 + r c) / 2, r c, by linarith [hr1 c], by linarith [hr1 c]⟩,
    rfl, rfl⟩ : ∃ χ : ContDiffBump (0 : ℝ), χ.rIn = (1 + r c) / 2 ∧ χ.rOut = r c)
  let φ : Fin n → ℝ → ℝ := fun c u => χ c u * u
  have hev : ∀ c s u, |u| ≤ 1 → (fun p : ℝ × ℝ => e c (p.1, φ c p.2)) =ᶠ[𝓝 (s, u)] e c := by
    intro c s u hu
    have h1 : χ c =ᶠ[𝓝 u] 1 := (χ c).eventuallyEq_one_of_mem_ball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, (hχ c).1]
      linarith [hr1 c])
    filter_upwards [continuousAt_snd.tendsto.eventually h1] with p hp
    simp [φ, hp]
  have hsm : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun p : ℝ × ℝ => e c (p.1, φ c p.2) := fun c =>
    (he.1 c).comp (contDiff_fst.prodMk (((χ c).contDiff.comp contDiff_snd).mul
      contDiff_snd)).contMDiff
  refine ⟨_, ⟨hsm, fun c s u => he.2.1 c s _, fun c s u hu => ?_, fun c c' s u s' u' hu hu' h => ?_,
    fun c s u hu => ?_⟩, fun c p => hrU c p.1 _ ?_, hev⟩
  · rw [(hev c s u hu).mfderiv_eq]
    exact he.2.2.1 c s u hu
  · exact he.2.2.2.1 c c' s u s' u' hu hu'
      ((hev c s u hu).eq_of_nhds.symm.trans (h.trans (hev c' s' u' hu').eq_of_nhds))
  · rw [(hev c s u hu).eq_of_nhds]
    exact he.2.2.2.2 c s u hu
  · by_cases h : |p.2| ≤ r c
    · calc |φ c p.2| = χ c p.2 * |p.2| := by rw [abs_mul, abs_of_nonneg (χ c).nonneg]
        _ ≤ 1 * |p.2| := mul_le_mul_of_nonneg_right (χ c).le_one (abs_nonneg _)
        _ ≤ r c := by rw [one_mul]; exact h
    · rw [show φ c p.2 = 0 by
        rw [show φ c p.2 = χ c p.2 * p.2 from rfl, (χ c).zero_of_le_dist (by
          rw [Real.dist_eq, sub_zero, (hχ c).2]; exact (not_le.1 h).le), zero_mul]]
      simpa using (hr1 c).le.trans' zero_le_one

omit [IsManifold I ∞ M] in
/-- Bands equal near a point have one longitude there. -/
theorem bandLongitude_congr {e e' : ℝ × ℝ → M} {s t : ℝ} (h : e =ᶠ[𝓝 (t, s)] e') :
    bandLongitude I e s t = bandLongitude I e' s t :=
  Bundle.TotalSpace.ext h.eq_of_nhds (heq_of_eq (by
    show mfderiv 𝓘(ℝ, ℝ × ℝ) I e (t, s) ((0, 1) : ℝ × ℝ) = mfderiv 𝓘(ℝ, ℝ × ℝ) I e' (t, s) _
    rw [h.mfderiv_eq]
    rfl))

namespace SkeinModule

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] {o : ManifoldOrientation I M}
  {R : Type*} [CommRing R] [Nontrivial R] {A : Rˣ}

/-- **Threading along the cores of bands off a link, the link untouched.** -/
theorem threadEach_union_bandCoreLink (L : FramedLink I M) {n : ℕ} {e : Fin n → ℝ × ℝ → M}
    (he : Skein.IsBandFamily I e) (hd : ∀ c s u, |u| ≤ 1 → e c (s, u) ∉ L.image)
    (hd' : Disjoint L.image (bandCoreLink he).image) (P : R[X])
    (Ls : (Fin n → ℕ) → FramedLink I M)
    (hLs : ∀ i, (Ls i).support = L.support ∪ ⋃ c, ⋃ j : Fin (i c),
      range (bandLongitude I (e c) (copyHeight (i c) j))) :
    threadEach o A (L.union (bandCoreLink he) hd')
        (Fin.append (fun _ => Polynomial.X) fun _ => P :
          Fin (L.numComponents + n) → R[X]) =
      ∑ i ∈ Fintype.piFinset fun _ => P.support,
        (∏ c, P.coeff (i c)) • mk o R A (Ls i) := by
  -- neighbourhoods of the link and of the strips
  let B : Set M := ⋃ c, e c '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  obtain ⟨V, U, hV, hU, hLV, hBU, hVU⟩ := SeparatedNhds.of_isCompact_isCompact
    (s := L.image) (t := B) (by
      rw [L.image_eq_iUnion]
      exact isCompact_iUnion fun j => (L.periodic_curve j).compact_of_continuous one_ne_zero
        (L.continuous_curve j))
    (isCompact_iUnion fun c =>
      (isCompact_Icc.prod isCompact_Icc).image (he.1 c).continuous)
    (disjoint_left.2 fun x hx hx' => by
      obtain ⟨c, ⟨s, u⟩, hp, rfl⟩ := mem_iUnion.1 hx'
      exact hd c s u (abs_le.2 hp.2) hx)
  obtain ⟨e', he', he'U, hee'⟩ := exists_bandFamily_mem he hU fun c s u hu => hBU <|
    mem_iUnion.2 ⟨c, (Int.fract s, u), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      abs_le.1 hu⟩, by
        have h := (show Periodic (fun v => e c (v, u)) 1 from fun v =>
          he.2.1 c v u).sub_int_mul_eq ⌊s⌋ (x := s)
        simp only [mul_one] at h
        exact h⟩
  let eU : Fin n → ℝ × ℝ → (⟨U, hU⟩ : TopologicalSpace.Opens M) := fun c p => ⟨e' c p, he'U c p⟩
  have heU : Skein.IsBandFamily I eU := Skein.IsBandFamily.of_subtype_val he'
  obtain ⟨K, hK⟩ := L.exists_map_subtypeVal_eq ⟨V, hV⟩ hLV
  set fV : (⟨V, hV⟩ : TopologicalSpace.Opens M) → M := Subtype.val
  set fU : (⟨U, hU⟩ : TopologicalSpace.Opens M) → M := Subtype.val
  have hfV : ContMDiff I I ∞ fV := contMDiff_subtype_val
  have hfU : ContMDiff I I ∞ fU := contMDiff_subtype_val
  have hoV := o.isOrientationPreserving_restrict ⟨V, hV⟩
  have hoU := o.isOrientationPreserving_restrict ⟨U, hU⟩
  have hlong : ∀ c u t, |u| ≤ 1 →
      tangentMap I I fU (bandLongitude I (eU c) u t) = bandLongitude I (e c) u t := fun c u t hu =>
    (tangentMap_bandLongitude (hfU.mdifferentiableAt (by simp))
      ((heU.1 c).mdifferentiableAt (by simp))).trans (bandLongitude_congr (hee' c t u hu))
  have hcores : (bandCoreLink heU).map hfU Subtype.val_injective hoU.injective_mfderiv =
      bandCoreLink he := by
    simp only [FramedLink.map, bandCoreLink, FramedLink.mk.injEq, heq_eq_eq, true_and]
    funext c t
    exact hlong c 0 t (by simp)
  have hVU' : Disjoint (range fV) (range fU) := by
    rwa [Subtype.range_coe, Subtype.range_coe]
  have key := threadEach_union_map (A := A) K (bandCoreLink heU) (fun _ => Polynomial.X) (fun _ => P)
    hfV Subtype.val_injective hoV hfU Subtype.val_injective hoU hVU'
    ((hVU'.mono (by rw [FramedLink.image_map]; exact image_subset_range _ _)
      (by rw [FramedLink.image_map]; exact image_subset_range _ _)))
  rw [threadEach_X, threadEach_eq_sum (K := bandCoreLink heU) (fun _ => P)
    (fun i _ => isParallelCopies_bandCopies heU i), map_sum] at key
  have hcongr : ∀ {K₁ K₂ : FramedLink I M} (hK₁ : K₁ = L) (hK₂ : K₂ = bandCoreLink he)
      (h : Disjoint K₁.image K₂.image),
      threadEach o A (K₁.union K₂ h) (Fin.append (fun _ => Polynomial.X) fun _ => P :
        Fin (K₁.numComponents + K₂.numComponents) → R[X]) =
      threadEach o A (L.union (bandCoreLink he) hd')
        (Fin.append (fun _ => Polynomial.X) fun _ => P : Fin (L.numComponents + n) → R[X]) := by
    rintro _ _ rfl rfl _
    rfl
  refine ((hcongr (hK _ _) hcores _).symm.trans key).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul, union₂_mk]
  refine congrArg _ (mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_))
  rw [FramedLink.support_union, hK, FramedLink.support_map, support_bandCopies heU i, hLs i]
  refine congrArg _ ?_
  simp only [image_iUnion, ← range_comp]
  exact iUnion_congr fun c => iUnion_congr fun j => congrArg range (funext fun t =>
    hlong c _ t (abs_copyHeight_lt _ _).le)

end SkeinModule

end Canon

end
