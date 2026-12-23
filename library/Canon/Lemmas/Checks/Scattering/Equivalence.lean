/-
Lemma 1.9 of Gross, Hacking, Keel and Kontsevich for all scattering diagrams.
-/
import Canon.Lemmas.Cluster.Scattering.EquivalentCriterion

/-!
# Equivalent scattering diagrams

Two scattering diagrams for the same fixed data, consistent or not, have the same path-ordered
products exactly when at every general point of every hyperplane the functions of their walls have
the same product.

## Main statements

* `Checks.Scattering.agreeTo_pathOrderedProduct`: diagrams with the same products of wall functions
  at the general points have the same path-ordered products.
* `Checks.Scattering.isEquivalent_iff`: the criterion.
-/

open Matrix Finset Filter Topology Cluster Cluster.ScatteringDiagram

namespace Checks.Scattering

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ}

section Ring

variable {k : Type*} [CommRing k]

/-- Near a point off the singular locus the walls through a general point of the hyperplane of `n`
are those with the normal `n` through the first point, to each order. -/
theorem eventually_wallsAt (𝔇 : ScatteringDiagram B k) (N : ℕ) {y : ι → ℝ}
    (hy : y ∉ 𝔇.singularLocus) {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) :
    ∀ᶠ z in 𝓝 y, IsGenericOn (wallNormal n) z →
      ∀ W, W ∈ 𝔇.wallsAt N z ↔ W ∈ 𝔇.wallsAt N y ∧ W.normal = n := by
  classical
  have hev : ∀ᶠ z in 𝓝 y, ∀ W ∈ (𝔇.finite_nontrivialAt N).toFinset,
      (y ∈ W.support → intPairing (wallNormal W.normal) z = 0 → z ∈ W.support) ∧
        (y ∉ W.support → z ∉ W.support) := by
    refine (Finset.eventually_all _).2 fun W hW => ?_
    have hW' := (Set.Finite.mem_toFinset _).1 hW
    refine Filter.Eventually.and ?_ ?_
    · by_cases hyW : y ∈ W.support
      · obtain ⟨U, hU, hUs⟩ := W.exists_nhds_of_notMem_intrinsicFrontier hyW fun hfr =>
          hy (Or.inl (Set.mem_biUnion hW'.1 hfr))
        filter_upwards [hU] with z hz _ h0 using hUs z hz h0
      · exact Filter.Eventually.of_forall fun z h => absurd h hyW
    · by_cases hyW : y ∈ W.support
      · exact Filter.Eventually.of_forall fun z h => absurd hyW h
      · filter_upwards [W.isClosed_support'.isOpen_compl.mem_nhds hyW] with z hz _ using hz
  filter_upwards [hev] with z hz hzn W
  simp only [mem_wallsAt]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hy' : y ∈ W.support := by
      by_contra h
      exact (hz W ((Set.Finite.mem_toFinset _).2 ⟨h1, h3⟩)).2 h h2
    exact ⟨⟨h1, hy', h3⟩, hzn.normal_eq hn W.normal_primitive (W.intPairing_eq_zero h2)⟩
  · rintro ⟨⟨h1, h2, h3⟩, rfl⟩
    exact ⟨h1, (hz W ((Set.Finite.mem_toFinset _).2 ⟨h1, h3⟩)).1 h2 hzn.1, h3⟩

variable [DecidableEq ι]

/-- The function of the walls with the normal `n` through a point off the singular locus is, up to
each degree, the function at a general point of the hyperplane of `n`: it is the product over all
the walls through the point, or `1` if these have another normal. -/
theorem eventually_coeff_wallFunctionAt (𝔇 : ScatteringDiagram B k) (N : ℕ) {y : ι → ℝ}
    (hy : y ∉ 𝔇.singularLocus) {n n' : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1)
    (hW : ∀ W ∈ 𝔇.wallsAt N y, W.normal = n') :
    ∀ᶠ z in 𝓝 y, IsGenericOn (wallNormal n) z → ∀ j, j * n.degree ≤ N →
      PowerSeries.coeff j (𝔇.wallFunctionAt n z) =
        PowerSeries.coeff j (if n' = n then 𝔇.wallProductAt N y else 1) := by
  filter_upwards [eventually_wallsAt 𝔇 N hy hn] with z hz hzn j hj
  rw [𝔇.coeff_wallFunctionAt hn hzn hj]
  congr 1
  split_ifs with h
  · have hset : 𝔇.wallsAt N z = 𝔇.wallsAt N y := Finset.ext fun W =>
      (hz hzn W).trans ⟨fun h' => h'.1, fun h' => ⟨h', (hW W h').trans h⟩⟩
    rw [wallProductAt, wallProductAt, hset]
  · have hset : 𝔇.wallsAt N z = ∅ := Finset.eq_empty_of_forall_notMem fun W hW' =>
      h ((hW W ((hz hzn W).1 hW').1).symm.trans ((hz hzn W).1 hW').2)
    rw [wallProductAt, hset, Finset.prod_empty]

/-- Composites of crossings that agree up to a degree one by one agree up to it. -/
theorem agreeTo_eventProduct_map (q : kˣ) {N : ℕ} {α : Type*} (ts : List α)
    {E E' : α → (ex →₀ ℕ) × PowerSeries k × SignType}
    (h : ∀ t ∈ ts, AgreeTo N (wallAutomorphism q (E t).1 (E t).2.1 (E t).2.2 : (ι → ℤ) → _)
      (wallAutomorphism q (E' t).1 (E' t).2.1 (E' t).2.2)) :
    AgreeTo N (eventProduct B q (ts.map E)) (eventProduct B q (ts.map E')) := by
  induction ts with
  | nil => exact AgreeTo.refl N _
  | cons t ts ih =>
    exact AgreeTo.crossingComp (ih fun s hs => h s (List.mem_cons_of_mem t hs))
      (h t List.mem_cons_self)

omit [DecidableEq ι] in
/-- A crossing list gives, at a time, the normal of the walls that are crossed then. -/
theorem exists_normal_of_isCrossingList {𝔇 : ScatteringDiagram B k} {γ : ℝ → ι → ℝ}
    (hγ : 𝔇.IsAdmissiblePath γ) {N : ℕ} {l : List (ℝ × Wall B k)}
    (hl : 𝔇.IsCrossingList γ N l) :
    ∃ n : ℝ → Option (ex →₀ ℕ), ∀ t, (∀ x ∈ l, x.1 = t → n t = some x.2.normal) ∧
      ((∀ x ∈ l, x.1 ≠ t) → n t = none) := by
  classical
  refine ⟨fun t => if h : ∃ x ∈ l, x.1 = t then some h.choose.2.normal else none,
    fun t => ⟨fun x hx hxt => ?_, fun h => dif_neg fun ⟨x, hx, hxt⟩ => h x hx hxt⟩⟩
  have h : ∃ x ∈ l, x.1 = t := ⟨x, hx, hxt⟩
  refine (dif_pos h).trans ?_
  obtain ⟨hx', hxt'⟩ := h.choose_spec
  obtain ⟨h0, h1, hw, -, hs⟩ := (hl.2.2 _).1 hx
  obtain ⟨-, -, hw', -, hs'⟩ := (hl.2.2 _).1 hx'
  rw [Set.mem_preimage, hxt] at hs
  rw [Set.mem_preimage, hxt'] at hs'
  exact congrArg some (normal_eq_of_notMem
    (hγ.2.2.1 t (hxt ▸ ⟨h0.le, h1.le⟩)) hw hw' hs hs')

/-- Two diagrams with the same products of wall functions at the general points have the same
path-ordered products along every path along which both are defined. -/
theorem agreeTo_pathOrderedProduct (hB : ∀ i j : ex, B i j = -B j i) (q : kˣ)
    {𝔇 𝔇' : ScatteringDiagram B k}
    (h : ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ z : ι → ℝ, IsGenericOn (wallNormal n) z →
      𝔇.wallFunctionAt n z = 𝔇'.wallFunctionAt n z)
    {γ : ℝ → ι → ℝ} (hγ : 𝔇.IsAdmissiblePath γ) (hγ' : 𝔇'.IsAdmissiblePath γ) {N : ℕ}
    {l l' : List (ℝ × Wall B k)} (hl : 𝔇.IsCrossingList γ N l) (hl' : 𝔇'.IsCrossingList γ N l') :
    AgreeTo N (pathOrderedProduct q γ l) (pathOrderedProduct q γ l') := by
  classical
  obtain ⟨a, ha⟩ := exists_normal_of_isCrossingList hγ hl
  obtain ⟨a', ha'⟩ := exists_normal_of_isCrossingList hγ' hl'
  set n : ℝ → ex →₀ ℕ := fun t => (a t).getD ((a' t).getD 0) with hn
  set n' : ℝ → ex →₀ ℕ := fun t => (a' t).getD ((a t).getD 0) with hn'
  set ts : List ℝ := ((l.map Prod.fst ++ l'.map Prod.fst).toFinset).sort (· ≤ ·) with hts
  have hmem : ∀ t, t ∈ ts ↔ (∃ x ∈ l, x.1 = t) ∨ ∃ x ∈ l', x.1 = t := fun t => by
    simp [hts]
  have hside : ∀ {𝔈 : ScatteringDiagram B k} {L : List (ℝ × Wall B k)} {t : ℝ},
      𝔈.IsCrossingList γ N L → (∃ x ∈ L, x.1 = t) → 0 < t ∧ t < 1 := by
    rintro 𝔈 L t hL ⟨x, hx, rfl⟩
    exact ⟨((hL.2.2 x).1 hx).1, ((hL.2.2 x).1 hx).2.1⟩
  have hIoo : ∀ t ∈ ts, 0 < t ∧ t < 1 := fun t ht =>
    ((hmem t).1 ht).elim (hside hl) (hside hl')
  -- the normals at the times
  have hn1 : ∀ x ∈ l, x.2.normal = n x.1 := fun x hx => by
    simp only [hn, (ha x.1).1 x hx rfl, Option.getD_some]
  have hn1' : ∀ x ∈ l', x.2.normal = n' x.1 := fun x hx => by
    simp only [hn', (ha' x.1).1 x hx rfl, Option.getD_some]
  have hnone : ∀ t, (¬ ∃ x ∈ l, x.1 = t) → n t = n' t := fun t ht => by
    simp only [hn, hn', (ha t).2 fun x hx hxt => ht ⟨x, hx, hxt⟩, Option.getD_none]
  have hnone' : ∀ t, (¬ ∃ x ∈ l', x.1 = t) → n' t = n t := fun t ht => by
    simp only [hn, hn', (ha' t).2 fun x hx hxt => ht ⟨x, hx, hxt⟩, Option.getD_none]
  have hwall : ∀ {𝔈 : ScatteringDiagram B k} {L : List (ℝ × Wall B k)} {x : ℝ × Wall B k},
      𝔈.IsCrossingList γ N L → x ∈ L → Finset.univ.gcd x.2.normal = 1 ∧
        intPairing (wallNormal x.2.normal) (γ x.1) = 0 := fun hL hx =>
    ⟨Wall.normal_primitive _, Wall.intPairing_eq_zero _ ((hL.2.2 _).1 hx).2.2.2.2⟩
  have hp : ∀ t ∈ ts, Finset.univ.gcd (n t) = 1 ∧ intPairing (wallNormal (n t)) (γ t) = 0 := by
    intro t ht
    by_cases h' : ∃ x ∈ l, x.1 = t
    · obtain ⟨x, hx, rfl⟩ := h'
      exact hn1 x hx ▸ hwall hl hx
    · obtain ⟨x, hx, rfl⟩ := ((hmem t).1 ht).resolve_left h'
      rw [hnone _ h', ← hn1' x hx]
      exact hwall hl' hx
  have hp' : ∀ t ∈ ts, Finset.univ.gcd (n' t) = 1 ∧ intPairing (wallNormal (n' t)) (γ t) = 0 := by
    intro t ht
    by_cases h' : ∃ x ∈ l', x.1 = t
    · obtain ⟨x, hx, rfl⟩ := h'
      exact hn1' x hx ▸ hwall hl' hx
    · obtain ⟨x, hx, rfl⟩ := ((hmem t).1 ht).resolve_right h'
      rw [hnone' _ h', ← hn1 x hx]
      exact hwall hl hx
  have hsort : ts.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  rw [pathOrderedProduct_eq_eventProduct hB q γ hsort
      (fun t ht => ne_zero_of_gcd_eq_one (hp t ht).1) hl.2.1
      fun x hx => ⟨(hmem _).2 (Or.inl ⟨x, hx, rfl⟩), hn1 x hx⟩,
    pathOrderedProduct_eq_eventProduct hB q γ hsort
      (fun t ht => ne_zero_of_gcd_eq_one (hp' t ht).1) hl'.2.1
      fun x hx => ⟨(hmem _).2 (Or.inr ⟨x, hx, rfl⟩), hn1' x hx⟩]
  refine agreeTo_eventProduct_map q ts fun t ht => ?_
  obtain ⟨h0, h1⟩ := hIoo t ht
  simp only [hl.prod_filter_eq h0 h1, hl'.prod_filter_eq h0 h1]
  have hW : ∀ W ∈ 𝔇.wallsAt N (γ t), W.normal = n t := fun W hW =>
    hn1 (t, W) ((hl.2.2 _).2 ⟨h0, h1, (mem_wallsAt.1 hW).1, (mem_wallsAt.1 hW).2.2,
      (mem_wallsAt.1 hW).2.1⟩)
  have hW' : ∀ W ∈ 𝔇'.wallsAt N (γ t), W.normal = n' t := fun W hW =>
    hn1' (t, W) ((hl'.2.2 _).2 ⟨h0, h1, (mem_wallsAt.1 hW).1, (mem_wallsAt.1 hW).2.2,
      (mem_wallsAt.1 hW).2.1⟩)
  have key : ∀ r : ex →₀ ℕ, Finset.univ.gcd r = 1 → intPairing (wallNormal r) (γ t) = 0 →
      ∀ j, j * r.degree ≤ N →
        PowerSeries.coeff j (if n t = r then 𝔇.wallProductAt N (γ t) else 1) =
          PowerSeries.coeff j (if n' t = r then 𝔇'.wallProductAt N (γ t) else 1) := by
    intro r hr hry j hj
    obtain ⟨z, hz, hzr⟩ := exists_isGenericOn_nhds (wallNormal r) hry
      ((eventually_coeff_wallFunctionAt 𝔇 N (hγ.2.2.1 t ⟨h0.le, h1.le⟩) hr hW).and
        (eventually_coeff_wallFunctionAt 𝔇' N (hγ'.2.2.1 t ⟨h0.le, h1.le⟩) hr hW'))
    rw [← hz.1 hzr j hj, ← hz.2 hzr j hj, h r hr z hzr]
  have hc := 𝔇.constantCoeff_wallProductAt N (γ t)
  have hc' := 𝔇'.constantCoeff_wallProductAt N (γ t)
  have h0n := ne_zero_of_gcd_eq_one (hp t ht).1
  have h0n' := ne_zero_of_gcd_eq_one (hp' t ht).1
  by_cases hnn : n t = n' t
  · rw [← hnn]
    refine fun m ν hν => coeff_wallAutomorphism_congr q h0n hc hc' _ m fun j hj => ?_
    simpa [hnn] using key (n t) (hp t ht).1 (hp t ht).2 j (hj.trans hν)
  · have hone : PowerSeries.constantCoeff (1 : PowerSeries k) = 1 := map_one _
    refine AgreeTo.trans (Θ' := fun _ => 1) (fun m ν hν => ?_) fun m ν hν => ?_
    · rw [coeff_wallAutomorphism_congr q h0n hc hone _ m fun j hj => ?_, wallAutomorphism_one q h0n]
      simpa [Ne.symm hnn] using key (n t) (hp t ht).1 (hp t ht).2 j (hj.trans hν)
    · rw [coeff_wallAutomorphism_congr q h0n' hc' hone _ m fun j hj => ?_,
        wallAutomorphism_one q h0n']
      simpa [hnn] using (key (n' t) (hp' t ht).1 (hp' t ht).2 j (hj.trans hν)).symm

end Ring

section Field

variable [DecidableEq ι] {k : Type*} [Field k] [CharZero k] {d : ι → ℕ+}
  {𝔇 𝔇' : ScatteringDiagram B k}

/-- Through a general point of the hyperplane of `n` there is a path that crosses, up to a given
degree, no other hyperplane, and this one only there. -/
theorem exists_isCrossingTimes_singleton {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {y : ι → ℝ}
    (hy : IsGenericOn (wallNormal n) y) {N : ℕ} (hN : n.degree ≤ N) :
    ∃ γ : ℝ → ι → ℝ, IsGenericPath γ ∧ γ (1 / 2) = y ∧
      intPairing (wallNormal n) (deriv γ (1 / 2)) < 0 ∧
        IsCrossingTimes γ N [1 / 2] fun _ => n := by
  classical
  set D : Finset (ex →₀ ℕ) := (Finset.Iic (∑ i : ex, Finsupp.single i N)).filter
    fun ν => ν ≠ 0 ∧ ν.degree ≤ N with hD
  have hmemD : ∀ ν : ex →₀ ℕ, ν ≠ 0 → ν.degree ≤ N → ν ∈ D := fun ν h0 hν => by
    refine Finset.mem_filter.2 ⟨Finset.mem_Iic.2 fun j => ?_, h0, hν⟩
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j
      (fun i _ h => Finsupp.single_eq_of_ne h.symm) (fun h => absurd (Finset.mem_univ j) h),
      Finsupp.single_eq_same]
    exact (Finsupp.le_degree j ν).trans hν
  obtain ⟨γ, _, hγ, -, -, -, hmid, -, hz, -, hd, -, hnear⟩ := exists_isGenericPath_pair_near
    (wallNormal_ne_zero (ne_zero_of_gcd_eq_one hn)) hy hy (D.image wallNormal)
  refine ⟨γ, hγ, hmid, hd _, List.pairwise_singleton _ _, fun t ht => ?_,
    fun t ht ν hν0 hν h0 => ?_⟩
  · rw [List.mem_singleton.1 ht, hmid]
    exact ⟨⟨by norm_num, by norm_num⟩, hn, hN, hy.1⟩
  · have hνy : intPairing (wallNormal ν) y = 0 := by
      by_contra hne
      exact (hnear _ (Finset.mem_image_of_mem _ (hmemD ν hν0 hν)) (mul_self_pos.2 hne) t ht).1 h0
    obtain ⟨c, rfl⟩ := hy.exists_eq_nsmul hn hνy
    refine ⟨List.mem_singleton.2 ((hz t).1 ?_), c, rfl⟩
    rw [wallNormal_nsmul, intPairing_zsmul_left, mul_eq_zero, Int.cast_eq_zero] at h0
    exact h0.resolve_left fun hc => hν0 (by rw [Int.natCast_eq_zero.1 hc, zero_smul])

/-- Equivalent diagrams have the same products of wall functions at the general points. -/
theorem wallFunctionAt_eq_of_isEquivalent (hd : HasMultipliers B d)
    (hB : ∀ i j : ex, B i j = -B j i) (he : 𝔇.IsEquivalent d 𝔇') {n : ex →₀ ℕ}
    (hn : Finset.univ.gcd n = 1) {y : ι → ℝ} (hy : IsGenericOn (wallNormal n) y) :
    𝔇.wallFunctionAt n y = 𝔇'.wallFunctionAt n y := by
  have hn0 := ne_zero_of_gcd_eq_one hn
  have hD0 := multiplierLcm_ne_zero d
  refine ratPower_injective (normalMultiplier_ne_zero d n) hD0
    (𝔇.constantCoeff_wallFunctionAt n y) (𝔇'.constantCoeff_wallFunctionAt n y) ?_
  rw [← rescaleExponent, ← wallFunctionAt_rescale 𝔇 d hn hy, ← wallFunctionAt_rescale 𝔇' d hn hy]
  obtain ⟨m, hm⟩ := exists_wallHeight_eq_one (ι := ι) hn
  set M : ι → ℤ := (multiplierLcm d : ℤ) • m with hMdef
  have hM : IsMultiplierExponent d M := isMultiplierExponent_lcm_smul d m
  have hMh : wallHeight n M = multiplierLcm d := by
    rw [hMdef, wallHeight, smul_dotProduct, ← wallHeight, hm, smul_eq_mul, mul_one]
  refine eq_of_seriesPow_eq ((𝔇.rescale d).constantCoeff_wallFunctionAt n y)
    ((𝔇'.rescale d).constantCoeff_wallFunctionAt n y) hD0 (PowerSeries.ext fun j => ?_)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [constantCoeff_wallFunctionAt]
  set N := (j • n).degree with hNdef
  have hNj : j * n.degree = N := by rw [hNdef, map_nsmul, smul_eq_mul]
  obtain ⟨γ, hγ, hmid, hneg, hts⟩ :=
    exists_isCrossingTimes_singleton hn hy (N := N) (hNj ▸ Nat.le_mul_of_pos_left _ hj)
  have key : ∀ D : ScatteringDiagram B k, ∃ l, D.IsCrossingList γ N l ∧
      MvPowerSeries.coeff (j • n) (classicalPathOrderedProduct d γ l M) =
        PowerSeries.coeff j ((D.rescale d).wallFunctionAt n y ^ multiplierLcm d) := by
    intro D
    obtain ⟨L, hL, hLe⟩ := hts.exists_isCrossingList hB (D.rescale d) (1 : kˣ)
    obtain ⟨l, hl, rfl⟩ := hL.exists_rescale
    refine ⟨l, hl, ?_⟩
    rw [classicalPathOrderedProduct_eq hd γ l (fun x hx => ?_) M hM, hLe]
    · rw [List.map_singleton, eventProduct, eventProduct, crossingComp_one_left, hmid,
        sign_neg hneg,
        coeff_wallAutomorphism_congr 1 hn0 ((D.rescale d).constantCoeff_wallProductAt N y)
          ((D.rescale d).constantCoeff_wallFunctionAt n y) _ M fun i hi =>
            ((D.rescale d).coeff_wallFunctionAt hn hy hi).symm,
        wallAutomorphism, coeff_monomialAutomorphism_nsmul 1 hn0, hMh, one_zpow, Units.val_one,
        one_mul, crossingSeries_one_eq_ratPower
          ((D.rescale d).constantCoeff_wallFunctionAt n y) _ (σ := -1) (by decide),
        ← ratPower_natCast ((D.rescale d).constantCoeff_wallFunctionAt n y)]
      congr 2
      simp
    · obtain ⟨h0, h1, hW, -, hmem⟩ := (hl.2.2 x).1 hx
      exact (hγ.isAdmissiblePath D).2.2.2.2.2 _ ⟨h0.le, h1.le⟩ _ hW hmem
  obtain ⟨l, hl, h1⟩ := key 𝔇
  obtain ⟨l', hl', h2⟩ := key 𝔇'
  rw [← h1, ← h2]
  exact he γ (hγ.isAdmissiblePath 𝔇) (hγ.isAdmissiblePath 𝔇') (j • n) l l' hl hl' M hM

/-- **Lemma 1.9** of the source, for all scattering diagrams: two diagrams are equivalent exactly
when at every general point of every hyperplane the functions of the walls through the point have
the same product. -/
theorem isEquivalent_iff (hd : HasMultipliers B d) (hB : ∀ i j : ex, B i j = -B j i) :
    𝔇.IsEquivalent d 𝔇' ↔ ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ,
      IsGenericOn (wallNormal n) y → 𝔇.wallFunctionAt n y = 𝔇'.wallFunctionAt n y := by
  refine ⟨fun he n hn y hy => wallFunctionAt_eq_of_isEquivalent hd hB he hn hy,
    fun h γ hγ hγ' ν l l' hl hl' m hm => ?_⟩
  have htr : ∀ (D : ScatteringDiagram B k) (L : List (ℝ × Wall B k)), D.IsAdmissiblePath γ →
      D.IsCrossingList γ ν.degree L →
      ∀ x ∈ L, intPairing (wallNormal x.2.normal) (deriv γ x.1) ≠ 0 := by
    intro D L hD hL x hx
    obtain ⟨h0, h1, hW, -, hmem⟩ := (hL.2.2 x).1 hx
    exact hD.2.2.2.2.2 _ ⟨h0.le, h1.le⟩ _ hW hmem
  rw [classicalPathOrderedProduct_eq hd γ l (htr 𝔇 l hγ hl) m hm,
    classicalPathOrderedProduct_eq hd γ l' (htr 𝔇' l' hγ' hl') m hm]
  exact agreeTo_pathOrderedProduct hB 1
    (fun n hn z hz => by
      rw [wallFunctionAt_rescale 𝔇 d hn hz, wallFunctionAt_rescale 𝔇' d hn hz, h n hn z hz])
    ((isAdmissiblePath_rescale_iff 𝔇 d γ).2 hγ) ((isAdmissiblePath_rescale_iff 𝔇' d γ).2 hγ')
    hl.rescale hl'.rescale m ν le_rfl

end Field

end Checks.Scattering
