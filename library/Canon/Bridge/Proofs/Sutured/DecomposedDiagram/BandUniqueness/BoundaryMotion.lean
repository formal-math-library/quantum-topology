/-
Two systems of rings about one core on a surface are isotopic.
-/
import Canon.Bridge.Proofs.Sutured.DecomposedDiagram.BandUniqueness.EssentialAnnulus
import Canon.Lemmas.Port.Topology.InvarianceOfDomain
import Mathlib.Topology.UnitInterval

/-!
# Systems of rings

A system of rings about a closed core `Z` of a compact space `X` consists of finitely many
disjoint punctured planes in `X` whose round rings cover the core, each meeting it in a continuum
that separates the two ends, the sign `1` at the outer end.  An isotopy of `X` carries the rings
of one system about `Z` onto those of any other and keeps the two signs.

## Main definitions

* `Sutured.BandUniqueness.Rings`

## Main results

* `Sutured.BandUniqueness.Rings.exists_isotopy`
-/

open Set Function Metric Topology Filter

noncomputable section

namespace Sutured.BandUniqueness

open Jordan (inside outside cell IsJordanCurve)

/-- The round ring `exp (-1) ≤ ‖z‖ ≤ exp 1`. -/
def ring : Set ℂ :=
  closedBall 0 (Real.exp 1) \ ball 0 (Real.exp (-1))

theorem isCompact_ring : IsCompact ring :=
  (isCompact_closedBall _ _).diff isOpen_ball

theorem ring_subset : ring ⊆ {0}ᶜ := fun z hz (h : z = 0) =>
  hz.2 (h ▸ mem_ball_self (Real.exp_pos _))

variable {X : Type*} [TopologicalSpace X]

/-- Finitely many disjoint punctured planes in `X` whose rings cover the core `Z`, each with a
continuum of the core that separates its ends, the sign `1` outside and `-1` inside. -/
structure Rings (Z : Set X) (P : ℤˣ → Set X) where
  /-- The number of rings. -/
  n : ℕ
  /-- The punctured planes. -/
  chart : Fin n → OpenPartialHomeomorph ℂ X
  source_eq : ∀ i, (chart i).source = {0}ᶜ
  disjoint : Pairwise fun i j => Disjoint (chart i).target (chart j).target
  cover : Z ⊆ ⋃ i, chart i '' ring
  isPreconnected : ∀ i, IsPreconnected ({0}ᶜ ∩ chart i ⁻¹' Z)
  isPreconnected_inside : ∀ i, IsPreconnected (inside ({0}ᶜ ∩ chart i ⁻¹' Z))
  zero_mem_inside : ∀ i, (0 : ℂ) ∈ inside ({0}ᶜ ∩ chart i ⁻¹' Z)
  inner_sign : ∀ i, ∀ z ∈ inside ({0}ᶜ ∩ chart i ⁻¹' Z), z ≠ 0 → chart i z ∈ P (-1)
  outer_sign : ∀ i, ∀ z ∈ outside ({0}ᶜ ∩ chart i ⁻¹' Z), chart i z ∈ P 1

namespace Rings

variable {Z : Set X} {P : ℤˣ → Set X} (R : Rings Z P)

/-- The part of the core in the ring `i`, in its coordinates. -/
def core (i : Fin R.n) : Set ℂ :=
  {0}ᶜ ∩ R.chart i ⁻¹' Z

/-- The union of the rings. -/
def rings : Set X :=
  ⋃ i, R.chart i '' ring

theorem mem_source {i : Fin R.n} {z : ℂ} (hz : z ≠ 0) : z ∈ (R.chart i).source := by
  rw [R.source_eq]
  exact hz

theorem chart_mem_target {i : Fin R.n} {z : ℂ} (hz : z ≠ 0) : R.chart i z ∈ (R.chart i).target :=
  (R.chart i).map_source (R.mem_source hz)

theorem symm_ne_zero {i : Fin R.n} {y : X} (hy : y ∈ (R.chart i).target) :
    (R.chart i).symm y ≠ 0 := by
  have h := (R.chart i).map_target hy
  rwa [R.source_eq] at h

theorem eq_of_mem_target {i j : Fin R.n} {y : X} (hi : y ∈ (R.chart i).target)
    (hj : y ∈ (R.chart j).target) : i = j :=
  by_contra fun h => disjoint_left.1 (R.disjoint h) hi hj

theorem core_subset_ring (i : Fin R.n) : R.core i ⊆ ring := by
  rintro z ⟨hz, hzZ⟩
  obtain ⟨j, w, hw, he⟩ := mem_iUnion.1 (R.cover hzZ)
  obtain rfl := R.eq_of_mem_target (R.chart_mem_target (ring_subset hw) : R.chart j w ∈ _)
    (he.symm ▸ R.chart_mem_target hz)
  rwa [(R.chart j).injOn (R.mem_source (ring_subset hw)) (R.mem_source hz) he] at hw

theorem isCompact_core (hZ : IsClosed Z) (i : Fin R.n) : IsCompact (R.core i) := by
  have he : R.core i = ring ∩ R.chart i ⁻¹' Z :=
    subset_antisymm (fun z hz => ⟨R.core_subset_ring i hz, hz.2⟩)
      fun z hz => ⟨ring_subset hz.1, hz.2⟩
  rw [he]
  exact isCompact_ring.of_isClosed_subset (ContinuousOn.preimage_isClosed_of_isClosed
    ((R.chart i).continuousOn.mono fun z hz => R.mem_source (ring_subset hz))
    isCompact_ring.isClosed hZ) inter_subset_left

theorem core_nonempty (i : Fin R.n) : (R.core i).Nonempty := by
  by_contra h
  have h0 : (0 : ℂ) ∈ inside (R.core i) := R.zero_mem_inside i
  rw [not_nonempty_iff_eq_empty.1 h] at h0
  obtain ⟨z, hz⟩ := Jordan.outside_nonempty (isCompact_empty (X := ℂ))
  refine Jordan.not_isBounded_outside isCompact_empty
      ((Jordan.isBounded_inside isCompact_empty).subset
    fun w _ => Jordan.connectedComponentIn_subset_inside h0 ?_)
  rw [compl_empty, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  exact mem_univ w

/-- Both systems cut the core into the same continua. -/
theorem exists_pairing [T2Space X] (R' : Rings Z P) :
    ∃ π : Fin R.n → Fin R'.n, Bijective π ∧
      ∀ i, R.chart i '' R.core i = R'.chart (π i) '' R'.core (π i) := by
  have himg : ∀ (S : Rings Z P) (i), S.chart i '' S.core i ⊆ Z := fun S i =>
    image_subset_iff.2 fun z hz => hz.2
  have hsub : ∀ (S S' : Rings Z P) (i : Fin S.n),
      ∃ j, S.chart i '' S.core i ⊆ S'.chart j '' S'.core j := by
    intro S S' i
    have hc : IsPreconnected (S.chart i '' S.core i) := (S.isPreconnected i).image _
      ((S.chart i).continuousOn.mono fun z hz => S.mem_source hz.1)
    obtain ⟨z, hz⟩ := S.core_nonempty i
    obtain ⟨j, hj⟩ := mem_iUnion.1 (S'.cover (himg S i (mem_image_of_mem _ hz)))
    refine ⟨j, fun y hy => ?_⟩
    have hcl : ∀ k, IsClosed (S'.chart k '' ring) := fun k =>
      (isCompact_ring.image_of_continuousOn
        ((S'.chart k).continuousOn.mono fun z hz => S'.mem_source (ring_subset hz))).isClosed
    have hyj : y ∈ S'.chart j '' ring := by
      by_contra hne
      obtain ⟨w, -, hw, hw'⟩ := isPreconnected_closed_iff.1 hc (S'.chart j '' ring)
        (⋃ k : {k // k ≠ j}, S'.chart k.1 '' ring) (hcl j)
        (isClosed_iUnion_of_finite fun k => hcl k.1)
        (fun w hw => by
          obtain ⟨k, hk⟩ := mem_iUnion.1 (S'.cover (himg S i hw))
          by_cases hkj : k = j
          · exact Or.inl (hkj ▸ hk)
          · exact Or.inr (mem_iUnion.2 ⟨⟨k, hkj⟩, hk⟩))
        ⟨_, mem_image_of_mem _ hz, hj⟩ ⟨y, hy, by
          obtain ⟨k, hk⟩ := mem_iUnion.1 (S'.cover (himg S i hy))
          exact mem_iUnion.2 ⟨⟨k, fun h => hne (h ▸ hk)⟩, hk⟩⟩
      obtain ⟨⟨k, hkj⟩, u, hu, rfl⟩ := mem_iUnion.1 hw'
      obtain ⟨v, hv, he⟩ := hw
      exact hkj (S'.eq_of_mem_target (S'.chart_mem_target (ring_subset hu))
        (he ▸ S'.chart_mem_target (ring_subset hv)))
    obtain ⟨w, hw, rfl⟩ := hyj
    exact ⟨w, ⟨ring_subset hw, himg S i hy⟩, rfl⟩
  choose π hπ using hsub R R'
  choose τ hτ using hsub R' R
  have hinv : ∀ (S S' : Rings Z P) (f : Fin S.n → Fin S'.n) (g : Fin S'.n → Fin S.n),
      (∀ i, S.chart i '' S.core i ⊆ S'.chart (f i) '' S'.core (f i)) →
      (∀ j, S'.chart j '' S'.core j ⊆ S.chart (g j) '' S.core (g j)) → ∀ i, g (f i) = i := by
    intro S S' f g hf hg i
    obtain ⟨z, hz⟩ := S.core_nonempty i
    obtain ⟨w, hw, he⟩ := hg _ (hf i (mem_image_of_mem _ hz))
    exact S.eq_of_mem_target (S.chart_mem_target hw.1) (he ▸ S.chart_mem_target hz.1)
  refine ⟨π, ⟨(LeftInverse.injective (g := τ) (hinv R R' π τ hπ hτ)),
    (RightInverse.surjective (g := τ) (hinv R' R τ π hτ hπ))⟩, fun i => ?_⟩
  refine subset_antisymm (hπ i) ?_
  have h := hτ (π i)
  rwa [hinv R R' π τ hπ hτ i] at h

/-- Compactly supported isotopies of the punctured planes extend by the identity. -/
theorem exists_extend [CompactSpace X] [T2Space X] (K : Fin R.n → unitInterval → ℂ ≃ₜ ℂ)
    (hK : ∀ i, Continuous fun p : unitInterval × ℂ => K i p.1 p.2)
    (hK0 : ∀ i, K i 0 = Homeomorph.refl ℂ) {A : Fin R.n → Set ℂ} (hA : ∀ i, IsCompact (A i))
    (hA0 : ∀ i, A i ⊆ {0}ᶜ) (hfix : ∀ i t z, z ∉ A i → K i t z = z) :
    ∃ G : unitInterval → X ≃ₜ X, Continuous (fun p : unitInterval × X => G p.1 p.2) ∧
      G 0 = Homeomorph.refl X ∧ (∀ i t z, z ≠ 0 → G t (R.chart i z) = R.chart i (K i t z)) ∧
      ∀ t y, (∀ i, y ∉ (R.chart i).target) → G t y = y := by
  classical
  have hne : ∀ i t z, z ≠ 0 → K i t z ≠ 0 := fun i t z hz h => hz ((K i t).injective
    (h.trans (hfix i t 0 fun h' => hA0 i h' rfl).symm))
  have hne' : ∀ i t z, z ≠ 0 → (K i t).symm z ≠ 0 := fun i t z hz h => hz (by
    rw [← (K i t).apply_symm_apply z, h, hfix i t 0 fun h' => hA0 i h' rfl])
  let ext (f : Fin R.n → ℂ → ℂ) (y : X) : X :=
    if h : ∃ i, y ∈ (R.chart i).target
        then R.chart h.choose (f h.choose ((R.chart h.choose).symm y))
    else y
  have hext : ∀ f i z, z ≠ 0 → ext f (R.chart i z) = R.chart i (f i z) := by
    intro f i z hz
    have h : ∃ j, R.chart i z ∈ (R.chart j).target := ⟨i, R.chart_mem_target hz⟩
    simp only [ext, dif_pos h]
    rw [R.eq_of_mem_target h.choose_spec (R.chart_mem_target hz),
      (R.chart i).left_inv (R.mem_source hz)]
  have hout : ∀ f y, (∀ i, y ∉ (R.chart i).target) → ext f y = y := fun f y hy =>
    dif_neg fun ⟨i, hi⟩ => hy i hi
  have hinv : ∀ (f g : Fin R.n → ℂ → ℂ), (∀ i z, z ≠ 0 → f i z ≠ 0) →
      (∀ i z, g i (f i z) = z) → ∀ y, ext g (ext f y) = y := by
    intro f g hf hgf y
    by_cases h : ∃ i, y ∈ (R.chart i).target
    · obtain ⟨i, hi⟩ := h
      rw [← (R.chart i).right_inv hi, hext f i _ (R.symm_ne_zero hi),
        hext g i _ (hf i _ (R.symm_ne_zero hi)), hgf]
    · simp only [not_exists] at h
      rw [hout f y h, hout g y h]
  have hcont : Continuous fun p : unitInterval × X => ext (fun i => K i p.1) p.2 := by
    refine continuous_iff_continuousAt.2 fun ⟨t, y⟩ => ?_
    by_cases h : ∃ i, y ∈ (R.chart i).target
    · obtain ⟨i, hi⟩ := h
      have hO : IsOpen ((univ : Set unitInterval) ×ˢ (R.chart i).target) :=
        isOpen_univ.prod (R.chart i).open_target
      refine ContinuousOn.continuousAt (s := univ ×ˢ (R.chart i).target) ?_
        (hO.mem_nhds ⟨mem_univ _, hi⟩)
      refine ((R.chart i).continuousOn.comp ((hK i).comp_continuousOn
        (continuousOn_fst.prodMk ((R.chart i).continuousOn_symm.comp continuousOn_snd
          fun p hp => hp.2))) fun p hp => R.mem_source (hne i p.1 _ (R.symm_ne_zero hp.2))).congr
        fun p hp => ?_
      show ext (fun i => K i p.1) p.2 = _
      conv_lhs => rw [← (R.chart i).right_inv hp.2]
      exact hext (fun i => K i p.1) i _ (R.symm_ne_zero hp.2)
    · simp only [not_exists] at h
      set C : Set X := ⋃ i, R.chart i '' A i
      have hC : IsClosed C := isClosed_iUnion_of_finite fun i =>
        ((hA i).image_of_continuousOn ((R.chart i).continuousOn.mono fun z hz =>
          R.mem_source (hA0 i hz))).isClosed
      have hy : y ∉ C := fun hy => by
        obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hy
        exact h i (R.chart_mem_target (hA0 i hz))
      refine continuousAt_snd.congr ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (hC.isOpen_compl.mem_nhds hy)] with p hp
      symm
      by_cases hp' : ∃ i, p.2 ∈ (R.chart i).target
      · obtain ⟨i, hi⟩ := hp'
        show ext (fun i => K i p.1) p.2 = p.2
        have hA' : (R.chart i).symm p.2 ∉ A i := fun h' =>
          hp (mem_iUnion.2 ⟨i, _, h', (R.chart i).right_inv hi⟩)
        rw [← (R.chart i).right_inv hi, hext (fun i => K i p.1) i _ (R.symm_ne_zero hi),
          hfix i _ _ hA']
      · exact hout (fun i => K i p.1) _ fun i hi => hp' ⟨i, hi⟩
  let e (t : unitInterval) : X ≃ X :=
    { toFun := ext fun i => K i t
      invFun := ext fun i => (K i t).symm
      left_inv := hinv _ _ (fun i z hz => hne i t z hz) fun i z => (K i t).symm_apply_apply z
      right_inv := hinv _ _ (fun i z hz => hne' i t z hz) fun i z => (K i t).apply_symm_apply z }
  have he : ∀ t, Continuous (e t) := fun t =>
    hcont.comp (continuous_const.prodMk continuous_id)
  refine ⟨fun t => (he t).homeoOfEquivCompactToT2, hcont, Homeomorph.ext fun y => ?_,
    fun i t z hz => hext (fun i => K i t) i z hz,
    fun t y hy => hout (fun i => K i t) y hy⟩
  show ext (fun i => K i 0) y = y
  by_cases h : ∃ i, y ∈ (R.chart i).target
  · obtain ⟨i, hi⟩ := h
    rw [← (R.chart i).right_inv hi, hext (fun i => K i 0) i _ (R.symm_ne_zero hi), hK0]
    rfl
  · exact hout (fun i => K i 0) _ fun i hi => h ⟨i, hi⟩

/-- The closed region between nested curves is the open one with the two curves. -/
theorem cell_sdiff_inside {A B : Set ℂ} (hA : IsJordanCurve A) (hB : IsJordanCurve B)
    (hBA : B ⊆ inside A) : cell A \ inside B = inside A \ cell B ∪ A ∪ B := by
  have hcell : cell B ⊆ cell A := hA.cell_subset_of_subset_inside hB hBA
  ext z
  constructor
  · rintro ⟨hz | hz, hzB⟩
    · by_cases h : z ∈ B
      · exact Or.inr h
      · exact Or.inl (Or.inl ⟨hz, fun h' => h'.elim hzB h⟩)
    · exact Or.inl (Or.inr hz)
  · rintro ((hz | hz) | hz)
    · exact ⟨Or.inl hz.1, fun h => hz.2 (Or.inl h)⟩
    · refine ⟨Or.inr hz, fun h => ?_⟩
      exact disjoint_left.1 (Jordan.disjoint_inside A)
        (hA.subset_inside_of_isOpen hB.isOpen_inside
            ((Jordan.inside_subset_cell B).trans hcell) h) hz
    · exact ⟨hcell (Or.inr hz), fun h => disjoint_left.1 (Jordan.disjoint_inside B) h hz⟩

/-- **Systems of rings about one core are isotopic.** -/
theorem exists_isotopy [CompactSpace X] [T2Space X] (hZ : IsClosed Z)
    (hP : Disjoint (P 1) (P (-1))) (R' : Rings Z P) :
    ∃ G : unitInterval → X ≃ₜ X, Continuous (fun p : unitInterval × X => G p.1 p.2) ∧
      G 0 = Homeomorph.refl X ∧ G 1 '' R.rings = R'.rings ∧
      ∀ σ, ∀ y ∈ P σ, y ∉ R.rings → G 1 y ∈ P σ := by
  classical
  obtain ⟨π, hπ, hcore⟩ := R.exists_pairing R'
  let φ (i : Fin R.n) : ℂ → ℂ := (R'.chart (π i)).symm ∘ R.chart i
  -- in each pair of planes a common annulus about the continuum
  have hann : ∀ i, ∃ J₀ J₁ : Set ℂ, IsJordanCurve J₀ ∧ IsJordanCurve J₁ ∧
      (0 : ℂ) ∈ inside J₀ ∧ J₀ ⊆ inside J₁ ∧ inside J₀ ⊆ inside (R.core i) ∧
      outside J₁ ⊆ outside (R.core i) ∧
      (∀ z ∈ cell J₁ \ inside J₀, z ≠ 0 ∧ R.chart i z ∈ (R'.chart (π i)).target) ∧
      IsJordanCurve (φ i '' J₁) ∧ IsJordanCurve (φ i '' J₀) ∧
      φ i '' J₀ ⊆ inside (φ i '' J₁) ∧ (0 : ℂ) ∈ inside (φ i '' J₀) ∧
      φ i '' (cell J₁ \ inside J₀) = cell (φ i '' J₁) \ inside (φ i '' J₀) ∧
      R'.core (π i) ⊆ inside (φ i '' J₁) \ cell (φ i '' J₀) := by
    intro i
    set K := R.core i
    set K' := R'.core (π i) with hK'def
    have hK : IsCompact K := R.isCompact_core hZ i
    set U : Set ℂ := {0}ᶜ ∩ R.chart i ⁻¹' (R'.chart (π i)).target
    have hUo : IsOpen U := by
      have h := (R.chart i).continuousOn.isOpen_inter_preimage (R.chart i).open_source
        (R'.chart (π i)).open_target
      rwa [R.source_eq] at h
    have hKU : K ⊆ U := fun z hz => by
      obtain ⟨w, hw, he⟩ := (hcore i).subset (mem_image_of_mem _ hz)
      exact ⟨hz.1, show R.chart i z ∈ _ from he ▸ R'.chart_mem_target hw.1⟩
    have h0 : (0 : ℂ) ∈ inside K := R.zero_mem_inside i
    obtain ⟨J₀, J₁, hJ₀, hJ₁, h0J, hJ₀K, hKJ₁, hsub⟩ := Jordan.exists_annulus_about_separating hK
      (R.isPreconnected i) h0 (R.isPreconnected_inside i) hUo hKU
    have hcelleq : inside J₀ ⊆ inside K := (Jordan.inside_subset_cell J₀).trans hJ₀K
    have hJ01 : J₀ ⊆ inside J₁ := fun z hz => hKJ₁ (Or.inr (hJ₀K (Or.inr hz)))
    have hcell : cell J₁ \ inside J₀ = inside J₁ \ cell J₀ ∪ J₁ ∪ J₀ :=
      cell_sdiff_inside hJ₁ hJ₀ hJ01
    have hO₁ : outside J₁ ∪ J₁ ⊆ outside K := fun z hz => by
      have hz' : z ∉ inside J₁ := fun h => hz.elim
        (disjoint_left.1 (Jordan.disjoint_inside_outside J₁) h)
        (disjoint_left.1 (Jordan.disjoint_inside J₁) h)
      exact (Jordan.mem_inside_or_mem_outside fun h => hz' (hKJ₁ (Or.inl h))).resolve_left
        fun h => hz' (hKJ₁ (Or.inr h))
    have hU0 : ∀ z ∈ U, R.chart i z ∈ (R'.chart (π i)).target ∧ z ∈ (R.chart i).source :=
      fun z hz => ⟨hz.2, R.mem_source hz.1⟩
    have hφc : ContinuousOn (φ i) U := (R'.chart (π i)).continuousOn_symm.comp
      ((R.chart i).continuousOn.mono fun z hz => (hU0 z hz).2) fun z hz => (hU0 z hz).1
    have hφi : InjOn (φ i) U := fun z hz w hw h => (R.chart i).injOn (hU0 z hz).2 (hU0 w hw).2
      ((R'.chart (π i)).symm.injOn (hU0 z hz).1 (hU0 w hw).1 h)
    have hφ0 : ∀ z ∈ U, φ i z ≠ 0 := fun z hz => R'.symm_ne_zero (hU0 z hz).1
    have hφR : ∀ z ∈ U, R'.chart (π i) (φ i z) = R.chart i z := fun z hz =>
      (R'.chart (π i)).right_inv (hU0 z hz).1
    have hφK : φ i '' K = K' := by
      refine subset_antisymm (image_subset_iff.2 fun z hz =>
        ⟨hφ0 z (hKU hz), show R'.chart (π i) (φ i z) ∈ Z from (hφR z (hKU hz)).symm ▸ hz.2⟩) ?_
      intro w hw
      obtain ⟨z, hz, he⟩ := (hcore i).superset (mem_image_of_mem _ hw)
      refine ⟨z, hz, ?_⟩
      show (R'.chart (π i)).symm (R.chart i z) = w
      rw [he, (R'.chart (π i)).left_inv (R'.mem_source hw.1)]
    -- the sign of a point decides its side
    have hK'c : IsCompact K' := R'.isCompact_core hZ (π i)
    have hsign : ∀ z ∈ U, z ∉ K → (z ∈ outside K → φ i z ∈ outside K') ∧
        (z ∈ inside K → φ i z ∈ inside K') := by
      intro z hz hzK
      have hn : φ i z ∉ K' := fun h => hzK (by
        obtain ⟨z', hz', he⟩ := hφK.superset h
        rwa [hφi hz (hKU hz') he.symm])
      constructor <;> intro hzs
      · refine (Jordan.mem_inside_or_mem_outside hn).resolve_left fun h => ?_
        exact disjoint_left.1 hP (R.outer_sign i z hzs)
          (hφR z hz ▸ R'.inner_sign (π i) _ h (hφ0 z hz))
      · refine (Jordan.mem_inside_or_mem_outside hn).resolve_right fun h => ?_
        exact disjoint_left.1 hP (hφR z hz ▸ R'.outer_sign (π i) _ h)
          (R.inner_sign i z hzs hz.1)
    have hRU : ∀ z ∈ cell J₁ \ inside J₀, z ∈ U := hsub
    have hJ₁U : J₁ ⊆ U := fun z hz => hsub (hcell ▸ Or.inl (Or.inr hz))
    have hJ₀U : J₀ ⊆ U := fun z hz => hsub (hcell ▸ Or.inr hz)
    have hjordan : ∀ {J : Set ℂ}, IsJordanCurve J → J ⊆ U → IsJordanCurve (φ i '' J) := by
      rintro _ ⟨c, hc, hci, rfl⟩ hJU
      exact ⟨φ i ∘ c, hφc.comp_continuous hc fun x => hJU (mem_range_self x),
        fun x y h => hci (hφi (hJU (mem_range_self x)) (hJU (mem_range_self y)) h),
        range_comp (φ i) c⟩
    set W := φ i '' (inside J₁ \ cell J₀)
    have hWU : inside J₁ \ cell J₀ ⊆ U := fun z hz => hsub (hcell ▸ Or.inl (Or.inl hz))
    have hWo : IsOpen (inside J₁ \ cell J₀) := hJ₁.isOpen_inside.sdiff hJ₀.isCompact_cell.isClosed
    have hAo : IsOpen W := Port.isOpen_image_of_continuousOn_injOn hWo (hφc.mono hWU) (hφi.mono hWU)
    have hRc : IsCompact (φ i '' (cell J₁ \ inside J₀)) :=
      (hJ₁.isCompact_cell.diff hJ₀.isOpen_inside).image_of_continuousOn (hφc.mono hsub)
    have hWcl : closure W ⊆ φ i '' (cell J₁ \ inside J₀) :=
      closure_minimal (image_mono (hcell ▸ subset_union_left.trans subset_union_left)) hRc.isClosed
    have hdisj : ∀ {S T : Set ℂ}, S ⊆ U → T ⊆ U → Disjoint S T → Disjoint (φ i '' S) (φ i '' T) :=
      fun {S T} hS hT h => disjoint_left.2 fun w ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩ =>
        disjoint_left.1 h ha (hφi (hS ha) (hT hb) (ha'.trans hb'.symm) ▸ hb)
    have hd01 : Disjoint J₁ J₀ := ((Jordan.disjoint_inside J₁).mono_left hJ01).symm
    have hdW : Disjoint W (φ i '' J₁ ∪ φ i '' J₀) := by
      rw [← image_union]
      refine hdisj hWU (union_subset hJ₁U hJ₀U) (disjoint_left.2 fun z hz h => ?_)
      exact h.elim (disjoint_left.1 (Jordan.disjoint_inside J₁) hz.1) fun h => hz.2 (Or.inr h)
    have hWf : frontier W ⊆ φ i '' J₁ ∪ φ i '' J₀ := fun w hw => by
      obtain ⟨z, hz, rfl⟩ := hWcl (frontier_subset_closure hw)
      rw [hcell] at hz
      rcases hz with (hz | hz) | hz
      · exact absurd (mem_image_of_mem _ hz) (hAo.frontier_eq ▸ hw).2
      · exact Or.inl (mem_image_of_mem _ hz)
      · exact Or.inr (mem_image_of_mem _ hz)
    have hclW : J₁ ⊆ closure (inside J₁ \ cell J₀) ∧ J₀ ⊆ closure (inside J₁ \ cell J₀) := by
      constructor
      · intro z hz
        rw [_root_.mem_closure_iff]
        intro o ho hzo
        have h₀ : z ∉ cell J₀ := fun h => h.elim
          (fun h => disjoint_left.1 (Jordan.disjoint_inside J₁)
            (hKJ₁ (Or.inr (hcelleq h))) hz) (disjoint_left.1 hd01 hz)
        obtain ⟨y, ⟨hyo, hy₀⟩, hy⟩ := _root_.mem_closure_iff.1
          (hJ₁.closure_inside.ge (Or.inr hz)) _ (ho.inter hJ₀.isCompact_cell.isClosed.isOpen_compl)
          ⟨hzo, h₀⟩
        exact ⟨y, hyo, hy, hy₀⟩
      · intro z hz
        rw [_root_.mem_closure_iff]
        intro o ho hzo
        obtain ⟨y, ⟨hyo, hy₁⟩, hy⟩ := _root_.mem_closure_iff.1
          (hJ₀.closure_outside.ge (Or.inr hz)) _ (ho.inter hJ₁.isOpen_inside) ⟨hzo, hJ01 hz⟩
        exact ⟨y, hyo, hy₁, fun h => h.elim
          (fun h => disjoint_left.1 (Jordan.disjoint_inside_outside J₀) h hy)
          fun h => Jordan.outside_subset_compl hy h⟩
    have himcl : ∀ {J : Set ℂ}, J ⊆ closure (inside J₁ \ cell J₀) → φ i '' J ⊆ closure W := by
      intro J hJ
      refine (image_mono hJ).trans (ContinuousOn.image_closure ?_)
      refine hφc.mono ?_
      exact (closure_minimal (hcell ▸ subset_union_left.trans subset_union_left)
        (hJ₁.isCompact_cell.diff hJ₀.isOpen_inside).isClosed).trans hsub
    obtain ⟨hBA, h0B, hW⟩ := Jordan.inside_sdiff_cell_of_separating (hjordan hJ₁ hJ₁U)
      (hjordan hJ₀ hJ₀U) (hdisj hJ₁U hJ₀U hd01) hAo
      ((Jordan.isPreconnected_inside_sdiff_cell hJ₀ hJ₁ hJ01).image _ (hφc.mono hWU))
      (hRc.isBounded.subset (subset_closure.trans hWcl)) hdW hWf (himcl hclW.1) (himcl hclW.2)
      hK'c (hφK ▸ image_mono fun z hz => ⟨hKJ₁ (Or.inl hz), fun h => (hJ₀K h).1 hz⟩)
      ((R'.core_nonempty (π i))) (R'.zero_mem_inside (π i))
      (image_subset_iff.2 fun z hz => (hsign z (hJ₀U hz) (hJ₀K (Or.inr hz)).1).2 (hJ₀K (Or.inr hz)))
      (image_subset_iff.2 fun z hz => (hsign z (hJ₁U hz) (hO₁ (Or.inr hz)).1).1 (hO₁ (Or.inr hz)))
      fun h => by
        obtain ⟨z, hz, he⟩ := hWcl h
        exact hφ0 z (hsub hz) he
    refine ⟨J₀, J₁, hJ₀, hJ₁, h0J, hJ01, hcelleq, fun z hz => hO₁ (Or.inl hz),
      fun z hz => ⟨(hsub hz).1, (hsub hz).2⟩, hjordan hJ₁ hJ₁U, hjordan hJ₀ hJ₀U, hBA, h0B, ?_,
      hW ▸ hφK ▸ image_mono fun z hz => ⟨hKJ₁ (Or.inl hz), fun h => (hJ₀K h).1 hz⟩⟩
    rw [hcell, image_union, image_union, cell_sdiff_inside (hjordan hJ₁ hJ₁U) (hjordan hJ₀ hJ₀U)
      hBA, ← hW]
  choose J₀ J₁ hJ₀ hJ₁ h0 h01 hin hout hRt hA hB hBA h0B himg hKR using hann
  -- round rings to the annuli, and the annuli to round rings
  have hr : 0 < Real.exp (-1) := Real.exp_pos _
  have hr1 : 0 < Real.exp 1 := Real.exp_pos _
  have hrr : sphere (0 : ℂ) (Real.exp (-1)) ⊆ inside (sphere (0 : ℂ) (Real.exp 1)) := by
    rw [Jordan.inside_sphere hr1]
    exact sphere_subset_ball (Real.exp_lt_exp.2 (by norm_num))
  have h0r : (0 : ℂ) ∈ inside (sphere (0 : ℂ) (Real.exp (-1))) := by
    rw [Jordan.inside_sphere hr]
    exact mem_ball_self hr
  have hring : cell (sphere (0 : ℂ) (Real.exp 1))
      \ inside (sphere (0 : ℂ) (Real.exp (-1))) = ring := by
    rw [cell, Jordan.inside_sphere hr1, Jordan.inside_sphere hr, ball_union_sphere, ring]
  choose L hL hL0 hL₁ hLi hLR AL hALc hAL0 hLfix using fun i =>
    Jordan.exists_isotopy_annulus (Jordan.isJordanCurve_sphere hr) (Jordan.isJordanCurve_sphere hr1)
      h0r hrr (hJ₀ i) (hJ₁ i) (h0 i) (h01 i)
  let ρ := Equiv.ofBijective π hπ
  have hρ : ∀ j, π (ρ.symm j) = j := fun j => ρ.apply_symm_apply j
  choose N hN hN0 hN₁ hNi hNR AN hANc hAN0 hNfix using fun j =>
    Jordan.exists_isotopy_annulus (hB (ρ.symm j)) (hA (ρ.symm j)) (h0B (ρ.symm j)) (hBA (ρ.symm j))
      (Jordan.isJordanCurve_sphere hr) (Jordan.isJordanCurve_sphere hr1) h0r hrr
  obtain ⟨G₁, hG₁, hG₁0, hG₁in, hG₁out⟩ := R.exists_extend L hL hL0 hALc hAL0 hLfix
  obtain ⟨G₂, hG₂, hG₂0, hG₂in, hG₂out⟩ := R'.exists_extend N hN hN0 hANc hAN0 hNfix
  have hNR' : ∀ j, N j 1 '' (cell (φ (ρ.symm j) '' J₁ (ρ.symm j)) \
      inside (φ (ρ.symm j) '' J₀ (ρ.symm j))) = ring := fun j => (hNR j).trans hring
  have hLR' : ∀ i, L i 1 '' ring = cell (J₁ i) \ inside (J₀ i) := fun i => by
    rw [← hring]
    exact hLR i
  have hrings : G₂ 1 '' (G₁ 1 '' R.rings) = R'.rings := by
    have h1 : G₁ 1 '' R.rings = ⋃ i, R.chart i '' (cell (J₁ i) \ inside (J₀ i)) := by
      rw [rings, image_iUnion]
      refine iUnion_congr fun i => ?_
      rw [image_image, ← hLR', image_image]
      exact image_congr fun z hz => hG₁in i 1 z (ring_subset hz)
    have h2 : ∀ i, R.chart i '' (cell (J₁ i) \ inside (J₀ i)) =
        R'.chart (π i) '' (cell (φ i '' J₁ i) \ inside (φ i '' J₀ i)) := fun i => by
      rw [← himg i, image_image]
      exact image_congr fun z hz => ((R'.chart (π i)).right_inv (hRt i z hz).2).symm
    rw [h1, iUnion_congr h2, image_iUnion, rings,
      ← hπ.2.iUnion_comp fun j => R'.chart j '' ring]
    refine iUnion_congr fun i => ?_
    obtain ⟨j, rfl⟩ : ∃ j, ρ.symm j = i := ⟨π i, ρ.symm_apply_apply i⟩
    rw [← hNR' (π (ρ.symm j)), hρ, image_image, image_image]
    refine image_congr fun z hz => hG₂in _ 1 z fun h => ?_
    subst h
    exact hz.2 (h0B _)
  refine ⟨fun t => (G₁ t).trans (G₂ t), hG₂.comp (continuous_fst.prodMk hG₁), ?_, ?_, ?_⟩
  · ext y
    simp [hG₁0, hG₂0]
  · show (fun y => G₂ 1 (G₁ 1 y)) '' R.rings = R'.rings
    rw [← image_image (G₂ 1) (G₁ 1), hrings]
  intro σ y hy hyR
  show G₂ 1 (G₁ 1 y) ∈ P σ
  -- the first motion keeps the sign
  have hy₁ : G₁ 1 y ∈ P σ := by
    by_cases hyt : ∃ i, y ∈ (R.chart i).target
    swap
    · rwa [hG₁out 1 y fun i hi => hyt ⟨i, hi⟩]
    obtain ⟨i, hi⟩ := hyt
    set z := (R.chart i).symm y
    have hz0 : z ≠ 0 := R.symm_ne_zero hi
    have hzy : R.chart i z = y := (R.chart i).right_inv hi
    have hzr : z ∉ ring := fun h => hyR (mem_iUnion.2 ⟨i, z, h, hzy⟩)
    rw [← hzy, hG₁in i 1 z hz0]
    have hK := R.core_subset_ring i
    by_cases hzs : z ∈ ball (0 : ℂ) (Real.exp (-1))
    · have h1 : L i 1 z ∈ inside (J₀ i) := by
        rw [← hLi i, Jordan.inside_image, Jordan.inside_sphere hr]
        exact mem_image_of_mem _ hzs
      have hzK : z ∈ inside (R.core i) := by
        have hb : ball (0 : ℂ) (Real.exp (-1)) ⊆ (R.core i)ᶜ := fun w hw h => (hK h).2 hw
        exact Jordan.connectedComponentIn_subset_inside (R.zero_mem_inside i)
          ((convex_ball (0 : ℂ) _).isPreconnected.subset_connectedComponentIn
            (mem_ball_self hr) hb hzs)
      have hσ : y ∈ P (-1) := hzy ▸ R.inner_sign i z hzK hz0
      rcases Int.units_eq_one_or σ with rfl | rfl
      · exact absurd hσ (disjoint_left.1 hP hy)
      · exact R.inner_sign i _ (hin i h1) fun h => hz0 ((L i 1).injective (h.trans
          (hLfix i 1 0 fun h' => hAL0 i h' rfl).symm))
    · have hzout : z ∉ closedBall (0 : ℂ) (Real.exp 1) := fun h => hzr ⟨h, hzs⟩
      have hzK : z ∈ outside (R.core i) :=
        Jordan.compl_closedBall_subset_outside (hK.trans sdiff_subset) hzout
      have h1 : L i 1 z ∈ outside (J₁ i) := by
        have hzn : z ∉ sphere (0 : ℂ) (Real.exp 1) := fun h => hzout (sphere_subset_closedBall h)
        refine (Jordan.mem_inside_or_mem_outside fun h => hzn ?_).resolve_left fun h => hzout ?_
        · rw [← hL₁ i] at h
          exact (L i 1).injective.mem_set_image.1 h
        · rw [← hL₁ i, Jordan.inside_image, Jordan.inside_sphere hr1] at h
          exact ball_subset_closedBall ((L i 1).injective.mem_set_image.1 h)
      have hσ : y ∈ P 1 := hzy ▸ R.outer_sign i z hzK
      rcases Int.units_eq_one_or σ with rfl | rfl
      · exact R.outer_sign i _ (hout i h1)
      · exact absurd hy (disjoint_left.1 hP hσ)
  -- and so does the second
  by_cases hyt : ∃ j, G₁ 1 y ∈ (R'.chart j).target
  swap
  · rwa [hG₂out 1 _ fun j hj => hyt ⟨j, hj⟩]
  obtain ⟨j, hj⟩ := hyt
  obtain ⟨i, rfl⟩ := hπ.2 j
  set w := (R'.chart (π i)).symm (G₁ 1 y)
  have hw0 : w ≠ 0 := R'.symm_ne_zero hj
  have hwy : R'.chart (π i) w = G₁ 1 y := (R'.chart (π i)).right_inv hj
  have hwn : w ∉ cell (φ i '' J₁ i) \ inside (φ i '' J₀ i) := fun h => hyR <| by
    obtain ⟨z, hz, he⟩ := (himg i).superset h
    obtain ⟨u, hu, rfl⟩ := (hLR' i).superset hz
    refine mem_iUnion.2 ⟨i, u, hu, (G₁ 1).injective ?_⟩
    rw [hG₁in i 1 u (ring_subset hu), ← hwy, ← he]
    exact ((R'.chart (π i)).right_inv (hRt i _ hz).2).symm
  have hK' := R'.core_subset_ring (π i)
  have hi' : ρ.symm (π i) = i := ρ.symm_apply_apply i
  rw [← hwy, hG₂in _ 1 w hw0]
  rw [← hwy] at hy₁
  by_cases hwB : w ∈ inside (φ i '' J₀ i)
  · have hwK : w ∈ inside (R'.core (π i)) :=
      Jordan.connectedComponentIn_subset_inside (R'.zero_mem_inside (π i))
        ((hB i).isConnected_inside.isPreconnected.subset_connectedComponentIn (h0B i)
          (fun u hu hu' => (hKR i hu').2 (Or.inl hu)) hwB)
    have h1 : N (π i) 1 w ∈ ball (0 : ℂ) (Real.exp (-1)) := by
      rw [← Jordan.inside_sphere hr, ← hNi (π i), hi', Jordan.inside_image]
      exact mem_image_of_mem _ hwB
    have h0' : N (π i) 1 w ≠ 0 := fun h => hw0 ((N (π i) 1).injective (h.trans
      (hNfix (π i) 1 0 fun h' => hAN0 (π i) h' rfl).symm))
    rcases Int.units_eq_one_or σ with rfl | rfl
    · exact absurd (R'.inner_sign (π i) w hwK hw0) (disjoint_left.1 hP hy₁)
    · exact R'.inner_sign (π i) _ (Jordan.connectedComponentIn_subset_inside
        (R'.zero_mem_inside (π i))
            ((convex_ball (0 : ℂ) _).isPreconnected.subset_connectedComponentIn
          (mem_ball_self hr) (fun u hu h => (hK' h).2 hu) h1)) h0'
  · have hwA : w ∈ outside (φ i '' J₁ i) :=
      (Jordan.mem_inside_or_mem_outside fun h => hwn ⟨Or.inr h, hwB⟩).resolve_left fun h =>
        hwn ⟨Or.inl h, hwB⟩
    have hwK : w ∈ outside (R'.core (π i)) := by
      have hO := (hA i).isConnected_outside.isPreconnected
      have hd : outside (φ i '' J₁ i) ⊆ (R'.core (π i))ᶜ := fun u hu hu' =>
        disjoint_left.1 (Jordan.disjoint_inside_outside _) (hKR i hu').1 hu
      refine (Jordan.mem_inside_or_mem_outside (hd hwA)).resolve_left fun h => ?_
      exact Jordan.not_isBounded_outside (hA i).isCompact
        ((Jordan.isBounded_inside (R'.isCompact_core hZ (π i))).subset
          ((hO.subset_connectedComponentIn hwA hd).trans
            (Jordan.connectedComponentIn_subset_inside h)))
    have h1 : N (π i) 1 w ∉ closedBall (0 : ℂ) (Real.exp 1) := by
      intro h
      rw [← ball_union_sphere, ← Jordan.inside_sphere hr1, ← hN₁ (π i), hi', Jordan.inside_image]
        at h
      rcases h with h | h <;> have h' := (N (π i) 1).injective.mem_set_image.1 h
      · exact disjoint_left.1 (Jordan.disjoint_inside_outside _) h' hwA
      · exact Jordan.outside_subset_compl hwA h'
    rcases Int.units_eq_one_or σ with rfl | rfl
    · exact R'.outer_sign (π i) _
        (Jordan.compl_closedBall_subset_outside (hK'.trans sdiff_subset) h1)
    · exact absurd hy₁ (disjoint_left.1 hP (R'.outer_sign (π i) w hwK))

end Rings

end Sutured.BandUniqueness
