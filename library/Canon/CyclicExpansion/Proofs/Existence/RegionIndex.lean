import Canon.CyclicExpansion.Proofs.Existence.ColourExponential
import Canon.CyclicExpansion.Proofs.Existence.RegionEuler
import Canon.CyclicExpansion.Proofs.Existence.RegionSteps
import Canon.CyclicExpansion.Proofs.Existence.SaddleExistence
import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.Chart

/-!
# The values of the colour rules are products over the regions

The value of a coloured curve system under the rules of the colours is a constant of the level times
the product over the regions of the quantum dimensions of their colours to the powers of their
Euler characteristics. A region of the largest colour is isolated, with the colour one less beyond
its curves; saddles make it a disc, the disc is removed with its circle, and the products change as
the values do. A circle with two neighbouring colours shows that the constant of a surface without
curves is the same for all colours.

## Main results

* `Canon.CurveSystem.IsColouring.isIsolated_of_forall_le`: regions of the largest colour are
  isolated.
* `Canon.CurveSystem.hasIndexValue_of_isIsolated`: the reduction of an isolated region.
* `Canon.exists_regionIndex`: the value as a product over the regions.
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon

namespace CurveSystem

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {A : ℂˣ} {r : ℕ} {val : CurveSystem X → (X → ℤ) → ℂ} {C : CurveSystem X} {σ : X → ℤ}

/-- The value is `K` times the product over the colours of the quantum dimensions to the powers
of the Euler characteristics of their parts. -/
def HasIndexValue (A : ℂˣ) (r : ℕ) (val : CurveSystem X → (X → ℤ) → ℂ) (K : ℂ)
    (C : CurveSystem X) (σ : X → ℤ) : Prop :=
  ∀ χ : ℤ → ℤ, (∀ c, HasEulerChar ↥(C.levelSet σ c) (χ c)) →
    val C σ = K * ∏ c ∈ Finset.Icc (1 : ℤ) (r - 1), quantumDim A c ^ χ c

/-- The quantum dimensions of the colours of a level are not zero. -/
theorem quantumDim_ne_zero_of_mem (hr : 3 ≤ r) (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) {c : ℤ}
    (hc : c ∈ Finset.Icc (1 : ℤ) (r - 1)) : quantumDim A c ≠ 0 := by
  rw [Finset.mem_Icc] at hc
  exact ColourExponential.quantumDim_ne_zero (by omega) hA fun h => by
    have := Int.le_of_dvd (by omega) h
    omega

/-- The formula goes back along a transfer when the values change by the same ratio. -/
theorem HasIndexValue.of_isTransfer (hr : 3 ≤ r) (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) {K : ℂ}
    {C' : CurveSystem X} {σ' : X → ℤ} {t s m : ℤ} (h : HasIndexValue A r val K C' σ')
    (ht : t ∈ Finset.Icc (1 : ℤ) (r - 1)) (hs : s ∈ Finset.Icc (1 : ℤ) (r - 1))
    (htr : IsTransfer C σ C' σ' t s m)
    (hval : val C σ * quantumDim A t ^ m = val C' σ' * quantumDim A s ^ m) :
    HasIndexValue A r val K C σ := by
  intro χ hχ
  have hne := fun {c} (hc : c ∈ Finset.Icc (1 : ℤ) (r - 1)) => quantumDim_ne_zero_of_mem hr hA hc
  have hprod : ∏ c ∈ Finset.Icc (1 : ℤ) (r - 1),
      quantumDim A c ^ (χ c + (if c = t then m else 0) - if c = s then m else 0) =
      (∏ c ∈ Finset.Icc (1 : ℤ) (r - 1), quantumDim A c ^ χ c) *
        (quantumDim A t ^ m / quantumDim A s ^ m) := by
    rw [Finset.prod_congr rfl (g := fun c => quantumDim A c ^ χ c *
      ((if c = t then quantumDim A c ^ m else 1) / if c = s then quantumDim A c ^ m else 1))
      fun c hc => by
        rw [zpow_sub₀ (hne hc), zpow_add₀ (hne hc)]
        split_ifs <;> simp [div_eq_mul_inv, mul_assoc]]
    rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_ite_eq', if_pos ht,
      Finset.prod_ite_eq', if_pos hs]
  have h' := h _ fun c => htr c (χ c) (hχ c)
  rw [hprod] at h'
  refine mul_right_cancel₀ (zpow_ne_zero m (hne ht)) ?_
  rw [hval, h']
  field_simp [zpow_ne_zero m (hne hs)]

/-- Next to each point of its boundary a region of a colouring has something else. -/
theorem IsColouring.frequently_notMem (hσ : C.IsColouring σ) {P : Set X} (hP : P ∈ C.regions)
    {x : X} (hx : x ∈ closure P ∩ C.support) : ∃ᶠ y in 𝓝[C.supportᶜ] x, y ∉ P := by
  obtain ⟨a, -, hfa, hfa'⟩ := hσ.exists_step x hx.2
  by_contra h
  rw [not_frequently] at h
  obtain ⟨y, hy, hyP⟩ := (hfa.and_eventually h).exists
  obtain ⟨z, hz, hzP⟩ := (hfa'.and_eventually h).exists
  have := hσ.eqOn_region hP (not_not.1 hyP) (not_not.1 hzP)
  omega

/-- A colouring with curves takes two neighbouring values. -/
theorem IsColouring.exists_ne (hσ : C.IsColouring σ) (hC : 0 < C.numCurves) :
    ∃ y z, y ∉ C.support ∧ z ∉ C.support ∧ σ y ≠ σ z := by
  obtain ⟨a, -, hfa, hfa'⟩ := hσ.exists_step (C.curve ⟨0, hC⟩ 0) (mem_iUnion.2 ⟨_, 0, rfl⟩)
  obtain ⟨y, hy, hyC⟩ := (hfa.and_eventually self_mem_nhdsWithin).exists
  obtain ⟨z, hz, hzC⟩ := (hfa'.and_eventually self_mem_nhdsWithin).exists
  exact ⟨y, z, hyC, hzC, by omega⟩

variable [T2Space X]

/-- The part of a colour is made of the regions of the colour. -/
theorem hasEulerChar_levelSet (hσ : C.IsColouring σ) (hfin : C.regions.Finite) {n : Set X → ℤ}
    (hn : ∀ V ∈ C.regions, HasEulerChar V (n V)) (c : ℤ) [DecidablePred fun V => V ⊆ σ ⁻¹' {c}] :
    HasEulerChar ↥(C.levelSet σ c)
      (∑ V ∈ hfin.toFinset.filter (fun V => V ⊆ σ ⁻¹' {c}), n V) := by
  set F := hfin.toFinset.filter (fun V => V ⊆ σ ⁻¹' {c})
  have hF : ∀ V ∈ F, V ∈ C.regions ∧ interior V = V := fun V hV =>
    have h := hfin.mem_toFinset.1 (Finset.mem_filter.1 hV).1
    ⟨h, (isOpen_region h).interior_eq⟩
  have hU := HasEulerChar.iUnion_sum (interior : Set X → Set X) (fun _ => isOpen_interior) F
    (fun V hV W hW hne => (disjoint_regions (hF V hV).1 (hF W hW).1 hne).mono interior_subset
      interior_subset) n (fun V hV => by rw [(hF V hV).2]; exact hn V (hF V hV).1)
  refine hU.of_homeomorph (Homeomorph.setCongr ?_)
  ext y
  constructor
  · intro hy
    obtain ⟨V, hV, hyV⟩ := mem_iUnion₂.1 hy
    exact ⟨(isConnected_region (hF V hV).1).2 (interior_subset hyV),
      (Finset.mem_filter.1 hV).2 (interior_subset hyV)⟩
  · rintro ⟨hy, hyc⟩
    have hV := connectedComponentIn_mem_regions hy
    have hsub : connectedComponentIn C.supportᶜ y ⊆ σ ⁻¹' {c} := fun z hz =>
      (hσ.eqOn_region hV hz (mem_connectedComponentIn hy)).trans hyc
    refine mem_iUnion₂.2 ⟨_, Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hV, hsub⟩, ?_⟩
    rw [(isOpen_region hV).interior_eq]
    exact mem_connectedComponentIn hy

variable [IsManifold (𝓡 2) ∞ X]

/-- A region of the largest colour has the colour one less beyond its curves. -/
theorem IsColouring.isIsolated_of_forall_le (o : ManifoldOrientation (𝓡 2) X)
    (hσ : C.IsColouring σ) {P : Set X} (hP : P ∈ C.regions) {t : ℤ} (ht : ∀ x ∈ P, σ x = t)
    (hmax : ∀ y ∉ C.support, σ y ≤ t) : C.IsIsolated σ P t (t - 1) := by
  refine ⟨hP, ht, by omega, fun x hx => ?_⟩
  obtain ⟨e, he, hd, hsides⟩ := C.exists_sideBands o hP fun y hy => hσ.frequently_notMem hP hy
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx.2
  obtain ⟨hup, -⟩ := hsides i ⟨x, hi, hx.1⟩
  obtain ⟨a, hev, hfa, hfa'⟩ := hσ.exists_step x hx.2
  have ha : a + 1 ≤ t := by
    obtain ⟨y, hy, hyC⟩ := (hfa'.and_eventually self_mem_nhdsWithin).exists
    exact hy ▸ hmax y hyC
  have hat : a = t - 1 := by
    have hfP : ∃ᶠ y in 𝓝[C.supportᶜ] x, y ∈ P := frequently_nhdsWithin_iff.2
      ((mem_closure_iff_frequently.1 hx.1).mono fun y hy => ⟨hy, (isConnected_region hP).2 hy⟩)
    obtain ⟨y, hy, hyt⟩ := (hfP.and_eventually hev).exists
    rw [ht y hy] at hyt
    omega
  set Lo := e i '' (univ ×ˢ Iio 0)
  have hLoC : Lo ⊆ C.supportᶜ := by
    rintro _ ⟨q, ⟨-, hq⟩, rfl⟩ hc
    exact (ne_of_lt hq) ((band_mem_support_iff he hd).1 hc)
  have hU : range (e i) ∈ 𝓝 x := by
    obtain ⟨u, hu⟩ := hi
    exact (he i).1.isLocalDiffeomorph.isOpen_range.mem_nhds ⟨(u, 0), ((he i).2 u).trans hu⟩
  have hsplit : ∀ᶠ y in 𝓝[C.supportᶜ] x, y ∈ P ∨ y ∈ Lo := by
    filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with y hy hyC
    obtain ⟨q, rfl⟩ := hy
    rcases lt_trichotomy q.2 0 with h | h | h
    · exact .inr ⟨q, ⟨trivial, h⟩, rfl⟩
    · exact absurd ((band_mem_support_iff he hd).2 h) hyC
    · exact .inl (hup ⟨q, ⟨trivial, h⟩, rfl⟩)
  obtain ⟨z, hz, hzs⟩ := (hfa.and_eventually hsplit).exists
  have hzLo : z ∈ Lo := hzs.resolve_left fun hzP => by
    rw [ht z hzP] at hz
    omega
  refine hsplit.mono fun y hy => hy.imp_right fun hyLo => ?_
  rw [hσ.eq_of_isPreconnected ((he i).1.isConnected_image_prod isConnected_Iio).isPreconnected
    hLoC hyLo hzLo, hz, hat]

variable [CompactSpace X] [ConnectedSpace X]

omit [IsManifold (𝓡 2) ∞ X] [CompactSpace X] in
/-- When there are curves, each region has one of them at its boundary. -/
theorem degree_pos {P : Set X} (hP : P ∈ C.regions) (hC : 0 < C.numCurves) : 0 < C.degree P := by
  rw [degree, ncard_pos (toFinite _)]
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have hcl : IsClosed P := isClosed_of_closure_subset fun y hy =>
    (closure_region_subset hP hy).resolve_right fun hs => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hs
      exact notMem_empty j (h.subset ⟨y, hj, hy⟩)
  have huniv := IsClopen.eq_univ ⟨hcl, isOpen_region hP⟩ (isConnected_region hP).1.nonempty
  exact (isConnected_region hP).2 (huniv.ge (mem_univ (C.curve ⟨0, hC⟩ 0)))
    (mem_iUnion.2 ⟨⟨0, hC⟩, 0, rfl⟩)

/-- An isolated region is emptied by saddles and a last circle, so the formula follows from that
for fewer regions with the colours off it. -/
theorem hasIndexValue_of_isIsolated (o : ManifoldOrientation (𝓡 2) X) (hr : 3 ≤ r)
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (hv : IsColourRule A r val) {K : ℂ} {N : ℕ} {S : Set ℤ}
    (hS : ∀ c ∈ S, c ∈ Finset.Icc (1 : ℤ) (r - 1))
    (hIH : ∀ (C : CurveSystem X) (σ : X → ℤ), C.IsColouring σ → C.regions.ncard < N →
      (∀ y ∉ C.support, σ y ∈ S) → HasIndexValue A r val K C σ)
    {P : Set X} {t s : ℤ} (hC : 0 < C.numCurves) (h : C.IsIsolated σ P t s)
    (hσ : C.IsColouring σ) (hN : C.regions.ncard ≤ N) (ht : t ∈ Finset.Icc (1 : ℤ) (r - 1))
    (hoff : ∀ y ∉ C.support, y ∉ P → σ y ∈ S) : HasIndexValue A r val K C σ := by
  obtain ⟨χ, hχ, -⟩ := exists_hasEulerChar_region o C h.mem
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 - χ ≤ k := ⟨(2 - χ).toNat, Int.self_le_toNat _⟩
  induction k generalizing C σ P χ with
  | zero =>
    obtain ⟨χ', hχ', hle⟩ := exists_hasEulerChar_region o C h.mem
    have := hχ.unique hχ'
    have := degree_pos h.mem hC
    omega
  | succ k ih =>
    rcases C.disc_or_window o h.mem hC fun x hx => h.frequently_notMem hσ hx with
      ⟨i, f, ρ, hρ, hf, hcurve, hdisc, hothers⟩ | ⟨w, Γ, hw, hwl, hwC, hwP, hΓ, hΓP, hΓ₁, hΓ₂⟩
    · obtain ⟨C', σ', hσ', hlt, hft, hfs, hfc, hfi, hsup, hdisj, heq, -, htr, hwit⟩ :=
        h.disc_step hσ (C.finite_regions o) hρ hf hcurve hdisc hothers
      have hcol : ∀ y ∉ C'.support, σ' y ∈ S := fun y hy => by
        obtain ⟨z, hz, hzP, hzy⟩ := hwit y hy
        exact hzy ▸ hoff z hz hzP
      have hsS : s ∈ S := hfs ▸ hcol _ fun hc =>
        disjoint_left.1 hdisj hc ⟨0, mem_closedBall_self zero_le_one, rfl⟩
      refine (hIH C' σ' hσ' (hlt.trans_le hN) hcol).of_isTransfer hr hA ht (hS s hsS) htr ?_
      have hc := hv.circle C C' σ σ' f hfc hfi hσ hσ' hsup hdisj heq
      rw [hft, hfs] at hc
      have := quantumDim_ne_zero_of_mem hr hA ht
      have := quantumDim_ne_zero_of_mem hr hA (hS s hsS)
      rw [zpow_neg_one, zpow_neg_one]
      field_simp
      linear_combination hc
    · have hwi : ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) w p) := fun p =>
        (hwl.mfderivToContinuousLinearEquiv (by simp) p).injective
      obtain ⟨hl, hr', hstep⟩ :=
        h.saddle_step hσ (C.finite_regions o) hw hwC hwP hΓ hΓP hΓ₁ hΓ₂
      obtain ⟨C', σ', hσ', hC', hout, heq, hmid⟩ :=
        exists_saddle o C hσ w hw hwl.contMDiff hwi hwC (hl.trans hr'.symm)
      obtain ⟨P', hP', hle, hχ', htr, hwit⟩ := hstep C' σ' hσ' hC' hout heq
      have hsS : s ∈ S := hl ▸ hoff _ (fun hc => by
        have h1 : (-1, 0) ∈ strandPair := hwC.subset hc
        norm_num [strandPair] at h1) fun hP₀ => h.ne ((h.colour _ hP₀).symm.trans hl)
      have hcurves : 0 < C'.numCurves := by
        have hmem : w (1 / 2, 1) ∈ C'.support := hC'.superset (show _ = _ by
          rw [Saddle.saddleProfile_eq_one (by norm_num)]; norm_num)
        obtain ⟨i, -⟩ := mem_iUnion.1 hmem
        exact Fin.pos i
      refine (ih hcurves hP' hσ' (hle.trans hN) (fun y hy hyP => ?_) (χ + 1) (hχ' χ hχ)
        (by push_cast at hk; omega)).of_isTransfer hr hA ht (hS s hsS) htr ?_
      · obtain ⟨z, hz, hzP, hzy⟩ := hwit y hy hyP
        exact hzy ▸ hoff z hz hzP
      have hc := hv.saddle C C' σ σ' w hw hwl.contMDiff hwi hσ hσ' hwC hC' hout heq hmid.symm
        (hr'.trans (hl.symm.trans hmid.symm))
      rw [h.colour _ hwP, hmid, hl] at hc
      rw [zpow_one, zpow_one]
      linear_combination hc

/-- The value of a surface without curves in one colour. -/
theorem hasIndexValue_of_numCurves_eq_zero (o : ManifoldOrientation (𝓡 2) X) {g : ℕ}
    (hX : IsSurfaceOfType g 0 X) (hv : IsColourRule A r val) (E : CurveSystem X)
    (hE : E.numCurves = 0) (hσ : C.IsColouring σ) (hC : C.numCurves = 0) {t : ℤ}
    (ht : t ∈ Finset.Icc (1 : ℤ) (r - 1)) (hσt : ∃ x, σ x = t) {K : ℂ}
    (hK : val E (fun _ => t) = K * quantumDim A t ^ (2 - 2 * (g : ℤ))) :
    HasIndexValue A r val K C σ := by
  have hsupp : ∀ D : CurveSystem X, D.numCurves = 0 → D.support = ∅ := fun D hD =>
    eq_empty_of_forall_notMem fun y hy => by
      obtain ⟨i, -⟩ := mem_iUnion.1 hy
      exact (hD ▸ i).elim0
  obtain ⟨x, hx⟩ := hσt
  have hconst : ∀ y, σ y = t := fun y => (hσ.eq_of_isPreconnected isPreconnected_univ
    (by simp [hsupp C hC]) (mem_univ y) (mem_univ x)).trans hx
  intro χ hχ
  have hlev : ∀ c, C.levelSet σ c = if c = t then univ else ∅ := fun c => by
    ext y
    split_ifs with hc
    · simp [levelSet, hsupp C hC, hconst, hc]
    · simp [levelSet, hsupp C hC, hconst, Ne.symm hc]
  have hne : ∀ c, c ≠ t → χ c = 0 := fun c hc => by
    have h0 := hχ c
    rw [hlev, if_neg hc] at h0
    exact h0.unique hasEulerChar_of_isEmpty
  have hreg : C.regions = {univ} := by
    rw [regions, hsupp C hC, compl_empty]
    simp [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  have htot : χ t = 2 - 2 * (g : ℤ) := by
    have h1 := hχ t
    rw [hlev, if_pos rfl] at h1
    have h2 := C.finsum_regions_eq o hX (n := fun _ => χ t) (fun V hV => by
      rw [hreg, mem_singleton_iff] at hV
      exact hV ▸ h1)
    rwa [hreg, finsum_mem_singleton] at h2
  rw [hv.congr C E σ (fun _ => t) (by rw [hsupp C hC, hsupp E hE]) fun y _ => hconst y, hK,
    Finset.prod_eq_single_of_mem t ht fun c _ hc => by rw [hne c hc, zpow_zero], htot]

omit [CompactSpace X] in
/-- A circle round a disc with two neighbouring colours. -/
theorem exists_circle_colouring (a : ℤ) :
    ∃ (C : CurveSystem X) (σ : X → ℤ) (D O : Set X), 0 < C.numCurves ∧ C.IsColouring σ ∧
      C.IsIsolated σ D a (a + 1) ∧ C.IsIsolated σ O (a + 1) a ∧
      ∀ y ∉ C.support, y ∈ D ∨ y ∈ O := by
  classical
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨c, hc, hce, -, -⟩ := exists_modelSpace_embedding_subset
    (E := EuclideanSpace ℝ (Fin 2)) isOpen_univ (mem_univ x₀)
  obtain ⟨γ, hγ⟩ := SimpleClosedCurve.exists_range_eq_image_sphere hc hce.injective 0 one_pos
  let C : CurveSystem X :=
    { numCurves := 1
      curve := fun _ => γ
      disjoint := fun i j h => absurd (Subsingleton.elim i j) h }
  have hsupp : C.support = c '' sphere 0 1 := by
    simp only [support, C, iUnion_const, hγ]
  set D := c '' ball 0 1
  set B := c '' closedBall 0 1
  have hB : IsClosed B := ((isCompact_closedBall _ _).image hce.continuous).isClosed
  have hDo : IsOpen D := hce.isOpenMap _ isOpen_ball
  have hBeq : B = D ∪ C.support := by rw [hsupp, ← image_union, ball_union_sphere]
  have hDC : D ⊆ C.supportᶜ := by
    rintro _ ⟨v, hv, rfl⟩ hc'
    obtain ⟨u, hu, huv⟩ := hsupp.subset hc'
    rw [hce.injective huv] at hu
    exact (mem_ball_zero_iff.1 hv).ne (mem_sphere_zero_iff_norm.1 hu)
  have hBC : Bᶜ ⊆ C.supportᶜ := compl_subset_compl.2 (hBeq ▸ subset_union_right)
  have hcover : C.supportᶜ ⊆ D ∪ Bᶜ := fun y hy =>
    or_iff_not_imp_right.2 fun hyB => (hBeq.subset (not_not.1 hyB)).resolve_right hy
  have hdisj : Disjoint D Bᶜ := disjoint_compl_right_iff_subset.2 (hBeq ▸ subset_union_left)
  have hDc : IsPreconnected D :=
    (convex_ball _ 1).isPreconnected.image c hce.continuous.continuousOn
  -- the two sides of the circle
  have hout : ∀ x ∈ C.support, (∃ᶠ y in 𝓝[C.supportᶜ] x, y ∈ D) ∧
      ∃ᶠ y in 𝓝[C.supportᶜ] x, y ∉ D := by
    rw [hsupp]
    rintro _ ⟨v, hv, rfl⟩
    have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
    have key : ∀ (S : Set (EuclideanSpace ℝ (Fin 2))) (T : Set X), v ∈ closure S → c '' S ⊆ T →
        T ⊆ C.supportᶜ → ∃ᶠ y in 𝓝[(c '' sphere 0 1)ᶜ] c v, y ∈ T := fun S T hS hST hT =>
      frequently_nhdsWithin_iff.2 ((mem_closure_iff_frequently.1 (closure_mono hST
        (image_closure_subset_closure_image hce.continuous ⟨v, hS, rfl⟩))).mono
        fun y hy => ⟨hy, hsupp ▸ hT hy⟩)
    refine ⟨key (ball 0 1) D (by rw [closure_ball _ one_ne_zero]; simp [hv1]) subset_rfl hDC,
      (key (closedBall 0 1)ᶜ Bᶜ ?_ ?_ hBC).mono fun y hy hyD => disjoint_left.1 hdisj hyD hy⟩
    · rw [closure_compl, interior_closedBall _ one_ne_zero]
      simp [hv1]
    · rw [image_subset_iff, preimage_compl, hce.injective.preimage_image]
  let σ : X → ℤ := fun y => if y ∈ D then a else a + 1
  have hσD : ∀ y ∈ D, σ y = a := fun y hy => if_pos hy
  have hσB : ∀ y, y ∉ D → σ y = a + 1 := fun y hy => if_neg hy
  have hσ : C.IsColouring σ := by
    refine ⟨fun x hx => ?_, fun x hx => ⟨a, ?_, ?_, ?_⟩⟩
    · rcases hcover hx with hxD | hxB
      · filter_upwards [hDo.mem_nhds hxD] with y hy
        rw [hσD y hy, hσD x hxD]
      · filter_upwards [hB.isOpen_compl.mem_nhds hxB] with y hy
        rw [hσB y fun h => disjoint_left.1 hdisj h hy,
          hσB x fun h => disjoint_left.1 hdisj h hxB]
    · exact Eventually.of_forall fun y => (em (y ∈ D)).imp (hσD y) (hσB y)
    · exact (hout x hx).1.mono hσD
    · exact (hout x hx).2.mono hσB
  have hregion : ∀ S : Set X, IsPreconnected S → S ⊆ C.supportᶜ → S.Nonempty →
      (∀ T : Set X, IsPreconnected T → T ⊆ C.supportᶜ → (T ∩ S).Nonempty → T ⊆ S) →
      S ∈ C.regions := fun S hS hSC ⟨y, hy⟩ hmax =>
    ⟨y, hSC hy, Subset.antisymm (hmax _ isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) ⟨y, mem_connectedComponentIn (hSC hy), hy⟩)
      (hS.subset_connectedComponentIn hy hSC)⟩
  have hDreg : D ∈ C.regions := hregion D hDc hDC ⟨_, 0, mem_ball_self one_pos, rfl⟩
    fun T hT hTC hTD => hT.subset_left_of_subset_union hDo hB.isOpen_compl hdisj
      (hTC.trans hcover) hTD
  have hBne : Bᶜ.Nonempty := by
    obtain ⟨v, hv⟩ := NormedSpace.exists_lt_norm ℝ (EuclideanSpace ℝ (Fin 2)) 1
    exact ⟨c v, fun ⟨u, hu, huv⟩ =>
      (mem_closedBall_zero_iff.1 hu).not_gt (hce.injective huv ▸ hv)⟩
  have hBreg : Bᶜ ∈ C.regions := hregion _
    (isPreconnected_compl_image_closedBall hce zero_le_one) hBC hBne
    fun T hT hTC hTB => hT.subset_right_of_subset_union hDo hB.isOpen_compl hdisj
      (hTC.trans hcover) hTB
  refine ⟨C, σ, D, Bᶜ, Nat.one_pos, hσ,
    ⟨hDreg, hσD, by omega, fun x _ => Eventually.of_forall fun y => (em (y ∈ D)).imp_right (hσB y)⟩,
    ⟨hBreg, fun y hy => hσB y fun h => disjoint_left.1 hdisj h hy, by omega, fun x _ => ?_⟩,
    fun y hy => hcover hy⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (hcover hy).symm.imp_right (hσD y)

/-- The constant of the surface without curves is the same for neighbouring colours. -/
theorem eq_of_hasIndexValue_succ (o : ManifoldOrientation (𝓡 2) X) {g : ℕ}
    (hX : IsSurfaceOfType g 0 X) (hr : 3 ≤ r) (hA : IsPrimitiveRoot (A : ℂ) (4 * r))
    (hv : IsColourRule A r val) (E : CurveSystem X) (hE : E.numCurves = 0) {a : ℤ}
    (ha : a ∈ Finset.Icc (1 : ℤ) (r - 1)) (ha' : a + 1 ∈ Finset.Icc (1 : ℤ) (r - 1)) {K K' : ℂ}
    (hK : val E (fun _ => a) = K * quantumDim A a ^ (2 - 2 * (g : ℤ)))
    (hK' : val E (fun _ => a + 1) = K' * quantumDim A (a + 1) ^ (2 - 2 * (g : ℤ))) : K = K' := by
  classical
  obtain ⟨C, σ, D, O, hC, hσ, hD, hO, hcover⟩ := exists_circle_colouring (X := X) a
  have key : ∀ (P Q : Set X) (t s : ℤ) (J : ℂ), C.IsIsolated σ P t s →
      (∀ y ∈ Q, σ y = s) → (∀ y ∉ C.support, y ∈ P ∨ y ∈ Q) →
      t ∈ Finset.Icc (1 : ℤ) (r - 1) → s ∈ Finset.Icc (1 : ℤ) (r - 1) →
      val E (fun _ => s) = J * quantumDim A s ^ (2 - 2 * (g : ℤ)) →
      HasIndexValue A r val J C σ := by
    intro P Q t s J hP hQ hPQ ht hs hJ
    refine hasIndexValue_of_isIsolated o hr hA hv (S := {s}) (fun c hc => hc ▸ hs)
      (fun C' σ' hσ' _ hcol => ?_) hC hP hσ le_rfl ht
      fun y hy hyP => hQ y ((hPQ y hy).resolve_left hyP)
    have hC' : C'.numCurves = 0 := Nat.eq_zero_of_not_pos fun hpos => by
      obtain ⟨y, z, hy, hz, hne⟩ := hσ'.exists_ne hpos
      exact hne ((hcol y hy).trans (hcol z hz).symm)
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    exact hasIndexValue_of_numCurves_eq_zero o hX hv E hE hσ' hC' hs ⟨x, hcol x fun hc => by
      obtain ⟨i, -⟩ := mem_iUnion.1 hc
      exact (hC' ▸ i).elim0⟩ hJ
  have h1 := key D O a (a + 1) K' hD hO.colour hcover ha ha' hK'
  have h2 := key O D (a + 1) a K hO hD.colour (fun y hy => (hcover y hy).symm) ha' ha hK
  choose! n hn using fun V (hV : V ∈ C.regions) => exists_hasEulerChar_region o C hV
  set χ : ℤ → ℤ := fun c =>
    ∑ V ∈ (C.finite_regions o).toFinset.filter (fun V => V ⊆ σ ⁻¹' {c}), n V
  have hχ : ∀ c, HasEulerChar ↥(C.levelSet σ c) (χ c) := fun c =>
    hasEulerChar_levelSet hσ _ (fun V hV => (hn V hV).1) c
  exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun c hc =>
    zpow_ne_zero _ (quantumDim_ne_zero_of_mem hr hA hc)) ((h2 χ hχ).symm.trans (h1 χ hχ))

/-- All colourings of the level have their formula with one constant. -/
theorem exists_hasIndexValue (o : ManifoldOrientation (𝓡 2) X) {g : ℕ}
    (hX : IsSurfaceOfType g 0 X) (hr : 3 ≤ r) (hA : IsPrimitiveRoot (A : ℂ) (4 * r))
    (hv : IsColourRule A r val) :
    ∃ K : ℂ, ∀ (C : CurveSystem X) (σ : X → ℤ), C.IsColouring σ →
      (∀ y ∉ C.support, σ y ∈ Finset.Icc (1 : ℤ) (r - 1)) → HasIndexValue A r val K C σ := by
  let E : CurveSystem X :=
    { numCurves := 0, curve := fun i => i.elim0, disjoint := fun i => i.elim0 }
  set Kof : ℤ → ℂ := fun a => val E (fun _ => a) / quantumDim A a ^ (2 - 2 * (g : ℤ))
  have hKof : ∀ a ∈ Finset.Icc (1 : ℤ) (r - 1),
      val E (fun _ => a) = Kof a * quantumDim A a ^ (2 - 2 * (g : ℤ)) := fun a ha =>
    (div_mul_cancel₀ _ (zpow_ne_zero _ (quantumDim_ne_zero_of_mem hr hA ha))).symm
  have hK : ∀ a, 1 ≤ a → a ≤ (r : ℤ) - 1 → Kof a = Kof 1 := fun a h1 => by
    induction a, h1 using Int.leInduction with
    | base => exact fun _ => rfl
    | succ a h1 ih =>
      intro h2
      have ha : a ∈ Finset.Icc (1 : ℤ) (r - 1) := Finset.mem_Icc.2 ⟨h1, by omega⟩
      have ha' : a + 1 ∈ Finset.Icc (1 : ℤ) (r - 1) := Finset.mem_Icc.2 ⟨by omega, h2⟩
      rw [← eq_of_hasIndexValue_succ o hX hr hA hv E rfl ha ha' (hKof a ha) (hKof _ ha'),
        ih (by omega)]
  refine ⟨Kof 1, fun C σ hσ hcol => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, C.regions.ncard < N := ⟨_, Nat.lt_succ_self _⟩
  induction N generalizing C σ with
  | zero => exact absurd hN (Nat.not_lt_zero _)
  | succ N ih =>
    rcases Nat.eq_zero_or_pos C.numCurves with hC | hC
    · obtain ⟨x⟩ := (inferInstance : Nonempty X)
      have hx : x ∉ C.support := fun hc => by
        obtain ⟨i, -⟩ := mem_iUnion.1 hc
        exact (hC ▸ i).elim0
      have ht := hcol x hx
      refine hasIndexValue_of_numCurves_eq_zero o hX hv E rfl hσ hC ht ⟨x, rfl⟩ ?_
      rw [hKof _ ht, hK _ (Finset.mem_Icc.1 ht).1 (Finset.mem_Icc.1 ht).2]
    · obtain ⟨y₀, -, hy₀, -, -⟩ := hσ.exists_ne hC
      have hfinim : (σ '' C.supportᶜ).Finite :=
        (Finset.Icc (1 : ℤ) (r - 1)).finite_toSet.subset (by rintro _ ⟨y, hy, rfl⟩; exact hcol y hy)
      obtain ⟨_, ⟨x, hx, rfl⟩, hmax⟩ :=
        Set.exists_max_image (σ '' C.supportᶜ) id hfinim ⟨_, y₀, hy₀, rfl⟩
      have hiso := hσ.isIsolated_of_forall_le o (connectedComponentIn_mem_regions hx)
        (t := σ x) (fun y hy => hσ.eqOn_region (connectedComponentIn_mem_regions hx) hy
          (mem_connectedComponentIn hx)) fun y hy => hmax _ ⟨y, hy, rfl⟩
      exact hasIndexValue_of_isIsolated o hr hA hv
        (S := (Finset.Icc (1 : ℤ) (r - 1) : Finset ℤ)) (fun c hc => hc)
        (fun C' σ' hσ' hlt hcol' => ih C' σ' hσ' hcol' (by omega)) hC hiso hσ le_rfl
        (hcol x hx) fun y hy _ => hcol y hy

end CurveSystem

/-- Under the rules of the colours the value of a coloured curve system is a constant of the level
times the product over the regions of the quantum dimensions of their colours to the powers of
their Euler characteristics. -/
theorem exists_regionIndex {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    (o : ManifoldOrientation (𝓡 2) X) {g : ℕ} (hg : 2 ≤ g) (hX : IsSurfaceOfType g 0 X)
    (A : ℕ → ℂˣ) (val : ℕ → CurveSystem X → (X → ℤ) → ℂ)
    (hA : ∀ r, 3 ≤ r → IsPrimitiveRoot (A r : ℂ) (4 * r))
    (hval : ∀ r, 3 ≤ r → IsColourRule (A r) r (val r)) :
    ∃ (h : ℕ) (K : ℕ → ℂ), 0 < h ∧ Even h ∧ ∀ C : CurveSystem X, C.regions.Finite ∧
      ∃ n : Set X → ℤ, (∀ V ∈ C.regions, n V + C.degree V ≤ 2) ∧
        ∑ᶠ V ∈ C.regions, n V = -(h : ℤ) ∧
        ∀ r : ℕ, 3 ≤ r → ∀ σ ∈ C.colourings r, ∀ col : Set X → ℤ,
          (∀ x ∉ C.support, col (connectedComponentIn C.supportᶜ x) = σ x) →
          val r C σ = K r * ∏ᶠ V ∈ C.regions, quantumDim (A r) (col V) ^ n V := by
  classical
  have hex : ∀ r : ℕ, ∃ K : ℂ, 3 ≤ r → ∀ (C : CurveSystem X) (σ : X → ℤ), C.IsColouring σ →
      (∀ y ∉ C.support, σ y ∈ Finset.Icc (1 : ℤ) (r - 1)) →
      CurveSystem.HasIndexValue (A r) r (val r) K C σ := fun r => by
    by_cases hr : 3 ≤ r
    · obtain ⟨K, hK⟩ := CurveSystem.exists_hasIndexValue o hX hr (hA r hr) (hval r hr)
      exact ⟨K, fun _ => hK⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose K hK using hex
  refine ⟨2 * g - 2, K, by omega, ⟨g - 1, by omega⟩, fun C => ?_⟩
  have hfin := C.finite_regions o
  choose! n hn using fun V (hV : V ∈ C.regions) =>
    CurveSystem.exists_hasEulerChar_region o C hV
  refine ⟨hfin, n, fun V hV => (hn V hV).2, ?_, fun r hr σ hσ col hcol => ?_⟩
  · rw [C.finsum_regions_eq o hX fun V hV => (hn V hV).1]
    omega
  have hrange : ∀ y ∉ C.support, σ y ∈ Finset.Icc (1 : ℤ) (r - 1) := fun y hy => by
    obtain ⟨h1, h2⟩ := hσ.2.2 y hy
    exact Finset.mem_Icc.2 ⟨h1, by omega⟩
  have hcolV : ∀ V ∈ C.regions, ∀ y ∈ V, col V = σ y := by
    rintro _ ⟨x, hx, rfl⟩ y hy
    rw [hcol x hx]
    exact hσ.1.eqOn_region (CurveSystem.connectedComponentIn_mem_regions hx)
      (mem_connectedComponentIn hx) hy
  rw [hK r hr C σ hσ.1 hrange _ fun c =>
      CurveSystem.hasEulerChar_levelSet hσ.1 hfin (fun V hV => (hn V hV).1) c,
    finprod_mem_eq_finite_toFinset_prod _ hfin,
    ← Finset.prod_fiberwise_of_maps_to (g := col) (t := Finset.Icc (1 : ℤ) (r - 1)) fun V hV => ?_]
  · refine congrArg _ (Finset.prod_congr rfl fun c hc => ?_)
    have hne := CurveSystem.quantumDim_ne_zero_of_mem hr (hA r hr) hc
    have hfilter : hfin.toFinset.filter (fun V => V ⊆ σ ⁻¹' {c}) =
        hfin.toFinset.filter (fun V => col V = c) := Finset.filter_congr fun V hV => by
      rw [hfin.mem_toFinset] at hV
      obtain ⟨y, hy⟩ := (CurveSystem.isConnected_region hV).1.nonempty
      exact ⟨fun h => (hcolV V hV y hy).trans (h hy),
        fun h z hz => (hcolV V hV z hz).symm.trans h⟩
    rw [hfilter, Finset.prod_congr rfl (g := fun V => quantumDim (A r) c ^ n V)
      fun V hV => by rw [(Finset.mem_filter.1 hV).2]]
    induction hfin.toFinset.filter (fun V => col V = c) using Finset.induction with
    | empty => simp
    | @insert V F hV ih => rw [Finset.sum_insert hV, Finset.prod_insert hV, zpow_add₀ hne, ih]
  · rw [hfin.mem_toFinset] at hV
    obtain ⟨y, hy⟩ := (CurveSystem.isConnected_region hV).1.nonempty
    exact hcolV V hV y hy ▸ hrange y ((CurveSystem.isConnected_region hV).2 hy)

end Canon

end
