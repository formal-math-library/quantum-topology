/-
Intersections with the cylinder over a closed orbit are additive in broken limits.
-/
import Canon.Lemmas.EmbeddedContact.IndexLimits.CylinderWindows
import Canon.Lemmas.EmbeddedContact.IndexLimits.FamilyIndex
import Canon.Lemmas.EmbeddedContact.IndexLimits.Shift
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Heights

/-!
# Intersections with a cylinder in broken limits

The cylinder over a closed orbit, moved off the orbits of a broken limit, meets the curves near the
levels only.  So its relative intersection numbers with the curves add up to those with the levels.

## Main results

* `EmbeddedContact.HasRelativeIntersection.hasIntersectionNumber_orbitCylinder`: motions that keep
  the orbit off the ends of a surface give the relative intersection number with the cylinder.
* `EmbeddedContact.IsBrokenLimit.eventually_sum_intersection_eq`: the additivity.
-/

open Filter Function Manifold3 Metric Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {γ : ℝ → M} {T : ℝ}

/-- **Motions off the ends** of a surface give its relative intersection number with a cylinder. -/
theorem HasRelativeIntersection.hasIntersectionNumber_orbitCylinder (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hγ : IsReebOrbit α γ T)
    {u : Parametrisation M} {q : ℤ} (h : HasRelativeIntersection α ψ u (orbitCylinder γ T) q)
    {p m : Set M →₀ ℕ} (hu : u.HasEnds α p m) {P : ℝ → M → M} (hP : IsMotion P ψ) {ε : ℝ}
    (hε : 0 < ε)
    (hd : ∀ t ∈ Ioc 0 ε, ∀ C, C ∈ p.support ∨ C ∈ m.support → ∀ y ∈ range γ, P t y ∉ C) :
    HasIntersectionNumber α (u.interior ×ˢ (orbitCylinder γ T).interior) u.map
      ((orbitCylinder γ T).moved (P ε)) q := by
  obtain ⟨σ, C, k, hC, rfl, rfl⟩ := hu
  obtain ⟨δ, ⟨-, hδ⟩, hδε⟩ := ((h.eventually_hasIntersectionNumber hα hJ he hP).and
    (Ioo_mem_nhdsGT hε)).exists
  obtain ⟨⟨_, _, _, hus, -⟩, ⟨_, _, _, hvs, -⟩, -⟩ := h
  have h1 (x) (hx : x ∈ (orbitCylinder γ T).punctures) :
      ∃ τ, (orbitCylinder γ T).IsEnd α x τ (range γ) 1 := by
    rcases mem_punctures_orbitCylinder.1 hx with rfl | rfl
    exacts [⟨_, isEnd_orbitCylinder_infty hγ⟩, ⟨_, isEnd_orbitCylinder_zero hγ⟩]
  choose! τ hτ using h1
  have h2 := HasIntersectionNumber.moved (α := α) (Q := fun t => P ((1 - t) * δ + t * ε)) (n := q)
    (fun p hp => ⟨(hC p hp).tendsToEnd hα, isCompact_of_mem_reebOrbits hα (hC p hp).mem_reebOrbits⟩)
    (fun p hp => ⟨(hτ p hp).tendsToEnd hα, isCompact_of_mem_reebOrbits hα ⟨γ, T, hγ, rfl⟩⟩)
    hus.continuousOn hvs.continuousOn (hP.contMDiff.continuous.comp
      (f := fun q : ℝ × M => ((1 - q.1) * δ + q.1 * ε, q.2)) (by fun_prop))
    (fun t ht p hp _ _ _ y hy => hd _ ?_ _ ?_ y hy) (by simpa using hδ)
  · simpa using h2
  · exact (convex_Ioc 0 ε) ⟨hδε.1, hδε.2.le⟩ ⟨hε, le_rfl⟩ (sub_nonneg.2 ht.2) ht.1 (by ring)
  · exact (Int.units_eq_one_or (σ p)).imp
      (fun h => mem_support_sum_single (Finset.mem_filter.2 ⟨hp, h⟩) (hC p hp).1)
      fun h => mem_support_sum_single (Finset.mem_filter.2 ⟨hp, h⟩) (hC p hp).1

variable {X : M → ℝ × Space →L[ℝ] ℝ × Space} {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ}
  {K : ℕ → Type*} [∀ n, Fintype (K n)] {u : ∀ n, K n → Parametrisation M} {d : ∀ n, K n → ℕ} {l : ℕ}
  {a : ℕ → Fin l → ℝ} {𝒞 : Fin l → Set (ℝ × M) →₀ ℕ} {r : Fin (l + 1) → Set M →₀ ℕ}
  {v : ∀ i, ↥(𝒞 i).support → Parametrisation M}

/-- **Intersections with the cylinder over a closed orbit** are additive in broken limits. -/
theorem IsBrokenLimit.eventually_sum_intersection_eq (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hγ : IsReebOrbit α γ T) (hE : IsFramedSurface α ψ (orbitCylinder γ T))
    (h : IsBrokenLimit α X Z c a 𝒞 r)
    (hv : ∀ i, IsResolution α X (r i.succ) (r i.castSucc) (𝒞 i) (v i))
    (hZ : ∀ n k, (u n k).image ⊆ Z n) (hc : ∀ n, CountsDiscs α (u n) (d n) (c n))
    (hd : ∀ n k, 0 < d n k) (hr : ∀ n, HasFamilyEnds α (u n) (d n) (r (Fin.last l)) (r 0))
    {x' : ∀ i, ↥(𝒞 i).support → ℤ}
    (hx' : ∀ i k, HasRelativeIntersection α ψ (v i k) (orbitCylinder γ T) (x' i k)) :
    ∀ᶠ n in atTop, ∀ x : K n → ℤ,
      (∀ k, HasRelativeIntersection α ψ (u n k) (orbitCylinder γ T) (x k)) →
        ∑ k, d n k * x k = ∑ i, ∑ k : ↥(𝒞 i).support, 𝒞 i (k : Set (ℝ × M)) * x' i k := by
  obtain ⟨q, hq⟩ := exists_hasRelativeIntersection hα he hψ hE hE
  obtain ⟨P, hP, -⟩ := hq.exists_isMotion hα
  have hPs (t : ℝ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (P t) :=
    hP.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hψγ : IsFrameOn α ψ (range γ) := by
    obtain ⟨_, _, _, h1, h2, -⟩ := hE.2.2.2.2 _ (mem_punctures_orbitCylinder.2 (.inl rfl))
    exact (h1.unique (isEnd_orbitCylinder_infty hγ)).2.1 ▸ h2
  -- the moved orbit avoids the orbits of the limit
  have hrα (j : Fin (l + 1)) : IsOrbitSet α (r j) :=
    Fin.cases (hr 0).isOrbitSet.2 (fun i => (hv i).hasFamilyEnds.isOrbitSet.1) j
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, ∀ C ∈ (r j).support, ∀ y ∈ range γ, P t y ∉ C :=
    eventually_all.2 fun j => (Finset.eventually_all _).2 fun C hC =>
      hP.eventually_notMem hα (hrα j C hC) ⟨γ, T, hγ, rfl⟩ hψγ
  obtain ⟨ε₀, hε₀, h1⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 h1
  -- common transverse copies
  have h2 := eventually_all.2 fun i => exists_isPushed_of_hasRelativeIntersection hα he hJ
    (hv i).finite_multiple hE (hx' i) hP univ_mem
  obtain ⟨ε, h2, hε⟩ := (h2.and (Ioo_mem_nhdsGT hε₀)).exists
  choose g hg hgs hgt using h2
  choose R₁ hR₁ using fun i => (hg i).exists_forall_window (ψ := ψ) hα he hγ (hPs ε)
  choose R₂ hR₂ using fun i => (hv i).exists_forall_sum_eq (ψ' := ψ) hα he hγ (fun k => (hx' i k).1)
    (h.tendstoCurve i) hZ hc (hg i).1 (fun x hx => (hgs i x hx).2)
    fun k => ⟨(hgt i k).1, (hgt i k).2.1⟩
  -- the common points are near the levels
  obtain ⟨R₀, hR₀⟩ := h.exists_abs_sub_le (U := (P ε '' range γ)ᶜ) fun j C hC => by
    refine ((isCompact_of_mem_reebOrbits hα ⟨γ, T, hγ, rfl⟩).image
      (hPs ε).continuous).isClosed.isOpen_compl.mem_nhdsSet.2 fun y hy => ?_
    rintro ⟨z, hz, rfl⟩
    exact h1 hε j C hC z hz hy
  obtain ⟨R₃, hR₃⟩ := Finite.exists_le R₁
  obtain ⟨R₄, hR₄⟩ := Finite.exists_le R₂
  let R := max (max R₀ R₃) R₄ + 1
  have hR₀R : R₀ < R := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  have h3 : ∀ᶠ n in atTop, ∀ i j : Fin l, i < j → 2 * R < a n j - a n i :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases hij : i < j
      · exact ((h.tendsto_sub i j hij).eventually_gt_atTop _).mono fun n hn _ => hn
      · exact .of_forall fun n h => absurd h hij
  have h4 := eventually_all.2 fun i => hR₂ i R
    (((hR₄ i).trans (le_max_right _ _)).trans_lt (lt_add_one _))
  filter_upwards [hR₀, h3, h4] with n h5 h3 h4 x hx
  have hfar {i j : Fin l} (hij : i ≠ j) {t : ℝ} (hi : |t - a n i| < R) (hj : |t - a n j| < R) :
      False := by
    have hi := abs_lt.1 hi
    have hj := abs_lt.1 hj
    rcases lt_or_gt_of_ne hij with h | h
    · linarith [h3 i j h]
    · linarith [h3 j i h]
  have h6 (k : K n) : ∃ y : Fin l → ℤ, x k = ∑ i, y i ∧ ∀ i, HasIntersectionNumber α
      ((u n k).interior ×ˢ {w : ℂ | w ≠ 0 ∧ |((orbitCylinder γ T).map (w : OnePoint ℂ)).1| < R})
        (u n k).map (fun w => raise (a n i) (g i (w : OnePoint ℂ))) (y i) := by
    have h6 (x) (hx : x ∈ (orbitCylinder γ T).interior)
        (hxu : (orbitCylinder γ T).moved (P ε) x ∈ (u n k).image) :
        ∃ i, |((orbitCylinder γ T).map x).1 - a n i| ≤ R₀ := by
      refine h5 ((orbitCylinder γ T).moved (P ε) x) (hZ n k hxu)
        (not_not.2 (mem_image_of_mem _ ?_))
      obtain ⟨w, -, rfl⟩ := mem_interior_orbitCylinder.1 hx
      exact mem_range_self _
    have h7 (i) := hR₁ i (u n k) (hx k).1 (max R₀ R₃) R (a n i) ((hR₃ i).trans (le_max_right _ _))
      ((le_max_left _ _).trans_lt (lt_add_one _)) fun x hx hxu hxR => by
        obtain ⟨j, hj⟩ := h6 x hx hxu
        obtain rfl : i = j := by
          by_contra hij
          exact hfar hij hxR (hj.trans_lt hR₀R)
        exact hj.trans (le_max_left _ _)
    choose y hy hyg using h7
    obtain ⟨⟨_, _, _, hus, -⟩, ⟨_, _, _, hEs, -⟩, -⟩ := id (hx k)
    obtain ⟨A, B, hAB, hA, hB⟩ := hr n
    have hle (A : K n → Set M →₀ ℕ) : (A k).support ⊆ (∑ k, d n k • A k).support :=
      Finsupp.support_mono ((le_self_nsmul zero_le (hd n k).ne').trans
        (Finset.single_le_sum (f := fun k => d n k • A k) (fun _ _ => zero_le)
          (Finset.mem_univ k)))
    have h8 := (hx k).hasIntersectionNumber_orbitCylinder hα hJ he hγ (hAB k) hP hε.1
      fun t ht C hC => by
        have h8 := h1 (x := t) ⟨ht.1, ht.2.trans_lt hε.2⟩
        exact hC.elim (fun hC => h8 (Fin.last l) C (hA ▸ hle A hC)) fun hC => h8 0 C (hB ▸ hle B hC)
    have h9 := HasIntersectionNumber.biUnion (s := Finset.univ) (fun i _ j _ hij => ?_)
      fun i _ => hy i
    · refine ⟨y, h8.unique hα he ((u n k).isOpen_interior.prod (orbitCylinder γ T).isOpen_interior)
        ((hus.continuousOn.comp continuousOn_fst fun r hr => hr.1).prodMk
          ((continuousOn_moved hEs.continuousOn (hPs ε).continuous).comp continuousOn_snd
            fun r hr => hr.2)) (h9.mono (iUnion₂_subset fun i _ => prod_mono_right fun x hx => hx.1)
              fun p hp he => ?_), hyg⟩
      obtain ⟨i, hi⟩ := h6 p.2 hp.2 ⟨p.1, hp.1, he⟩
      exact mem_biUnion (Finset.mem_univ i) ⟨hp.1, hp.2, hi.trans_lt hR₀R⟩
    · exact Disjoint.set_prod_right (disjoint_left.2 fun x hx hx' => hfar hij hx.2 hx'.2) _ _
  choose y hxy hy using h6
  have h7 := fun i => h4 i (fun k => (hx k).1) (fun k => y k i) fun k => hy k i
  simp only [hxy, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => (h7 i).trans (Finset.sum_congr rfl fun k _ => by
    rw [(hgt i k).2.2])

end EmbeddedContact
