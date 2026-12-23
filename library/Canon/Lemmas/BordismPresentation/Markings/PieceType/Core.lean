/-
The compact core of a piece of a marked surface.
-/
import Canon.Lemmas.BordismPresentation.Markings.PieceType.Bicollar
import Canon.Lemmas.BordismPresentation.Markings.RelBase

/-!
# The core of a piece

The outer sides of a piece are those of its pairs of pants whose circles are not inside it.
Removing their open bands leaves the core.  Its circles are those of radius `6/5` of the outer
sides, and its type is found together with the fact that the windings of a map to the circle
along these circles add up to zero.  Here this is done for a piece with no curve inside, a pair
of pants.

## Main definitions

* `BordismPresentation.Markings.IsOuter`, `BordismPresentation.Markings.core`,
  `BordismPresentation.Markings.IsCore`

## Main result

* `BordismPresentation.Markings.exists_isCore_of_inner_eq_empty`
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section

namespace BordismPresentation.Markings

open Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M : Marking X}

/-- A side of a pair of pants of a set whose circle is not inside the set. -/
def IsOuter (U : Set S) (s : Side M) : Prop :=
  s.1.1 ⊆ U ∧ ¬ sideCurve s ⊆ U

/-- The core: the set without the bands of its outer sides. -/
def core (M : Marking X) (U : Set S) : Set S :=
  U \ ⋃ s ∈ {s : Side M | IsOuter U s}, sideMap s '' band

/-- The circle of radius `6/5` of a side. -/
def collarCircle (s : Side M) (z : Circle) : S :=
  sideMap s ((6 / 5 : ℂ) * z)

/-- The winding of a map along the circle of radius `6/5` of a side. -/
def outerWinding (f : S → Circle) (s : Side M) : ℤ :=
  Circle.winding (f ∘ sideMap s) 0 (6 / 5)

/-- The outer sides of a piece, the type of its core and the sum formula. -/
structure IsCore (M : Marking X) (U : Set S) (g : ℕ) (T : Finset (Side M)) : Prop where
  mem_iff : ∀ s, s ∈ T ↔ IsOuter U s
  isOfType : IsOfType ↥(core M U) g T.card 0
  sum_eq_zero : ∀ f : S → Circle, ContinuousOn f (core M U) → ∑ s ∈ T, outerWinding f s = 0

variable {U : Set S}

/-- Membership in the core. -/
theorem mem_core {x : S} :
    x ∈ core M U ↔ x ∈ U ∧ ∀ s : Side M, IsOuter U s → x ∉ sideMap s '' band := by
  simp [core]

/-- The core lies in the piece. -/
theorem core_subset : core M U ⊆ U :=
  sdiff_subset

/-- The points of the circles of radius `6/5`. -/
theorem norm_six_fifths_mul (z : Circle) : ‖(6 / 5 : ℂ) * z‖ = 6 / 5 := by
  simp [Circle.norm_coe]

/-- The circle of radius `6/5` lies in the closed band. -/
theorem six_fifths_mul_mem (z : Circle) : (6 / 5 : ℂ) * z ∈ closedBand := by
  rw [closedBand, mem_ofPred_eq, norm_six_fifths_mul]
  norm_num

/-- The circle of radius `6/5` is continuous. -/
theorem continuous_collarCircle (s : Side M) : Continuous (collarCircle s) :=
  (continuousOn_sideMap s).comp_continuous (by fun_prop) six_fifths_mul_mem

/-- The circle of radius `6/5` is injective. -/
theorem injective_collarCircle (s : Side M) : Function.Injective (collarCircle s) := fun a b h =>
  Circle.ext (mul_left_cancel₀ (by norm_num)
    (injOn_sideMap s (six_fifths_mul_mem a) (six_fifths_mul_mem b) h))

/-- The circle of radius `6/5` lies in the pair of pants. -/
theorem collarCircle_mem_pants (s : Side M) (z : Circle) : collarCircle s z ∈ s.1.1 :=
  sideMap_mem s (by rw [norm_six_fifths_mul]; norm_num) (by rw [norm_six_fifths_mul]; norm_num)

/-- Circles of radius `6/5` of different sides are disjoint. -/
theorem eq_of_collarCircle_eq {s t : Side M} {a b : Circle}
    (h : collarCircle s a = collarCircle t b) : s = t :=
  (eq_of_sideMap_eq (six_fifths_mul_mem a) (six_fifths_mul_mem b)
    (by rw [norm_six_fifths_mul]; norm_num) h).1

/-- A circle of radius `6/5` meets no band. -/
theorem collarCircle_notMem_band (s t : Side M) (z : Circle) :
    collarCircle s z ∉ sideMap t '' band := by
  rintro ⟨w, hw, hwz⟩
  obtain ⟨-, rfl⟩ := eq_of_sideMap_eq (band_subset_closedBand hw) (six_fifths_mul_mem z) hw.1 hwz
  exact absurd hw.2 (by rw [norm_six_fifths_mul]; norm_num)

/-- The circles of radius `6/5` of the pairs of pants inside lie in the core. -/
theorem collarCircle_mem_core {s : Side M} (hs : s.1.1 ⊆ U) (z : Circle) :
    collarCircle s z ∈ core M U :=
  mem_core.2 ⟨hs (collarCircle_mem_pants s z), fun t _ => collarCircle_notMem_band s t z⟩

/-- The circles of the outer sides are boundary points of the core. -/
theorem not_isPlanarAt_collarCircle {s : Side M} (hs : IsOuter U s) (z : Circle) :
    ¬ IsPlanarAt (⟨collarCircle s z, collarCircle_mem_core hs.1 z⟩ : ↥(core M U)) := by
  refine not_isPlanarAt_of_mem_closure_compl _ (s.1.2.isPlanarAt (collarCircle_mem_pants s z)) ?_
  refine closure_mono ?_ (sideMap_mem_closure_band s
    (by rw [norm_six_fifths_mul]; norm_num) (norm_six_fifths_mul z).le)
  exact fun x hx hc => (mem_core.1 hc).2 s hs hx

/-- The winding along a circle of radius `6/5` is a degree. -/
theorem degree_eq_outerWinding {f : S → Circle} {s : Side M}
    (hf : ContinuousOn f (range (collarCircle s))) (γ : C(Circle, Circle))
    (hγ : ∀ z, γ z = f (collarCircle s z)) : Circle.degree γ = outerWinding f s := by
  have hc : ContinuousOn (f ∘ sideMap s) (sphere 0 (6 / 5)) := by
    refine hf.comp ((continuousOn_sideMap s).mono fun w hw => ?_) fun w hw => ?_
    · rw [mem_sphere_zero_iff_norm] at hw
      rw [closedBand, mem_ofPred_eq, hw]
      norm_num
    · rw [mem_sphere_zero_iff_norm] at hw
      refine ⟨⟨(5 / 6 : ℂ) * w, by simp [Submonoid.unitSphere, hw]⟩, ?_⟩
      show sideMap s ((6 / 5 : ℂ) * ((5 / 6 : ℂ) * w)) = _
      rw [← mul_assoc, show (6 / 5 : ℂ) * (5 / 6) = 1 by norm_num, one_mul]
  rw [outerWinding, Circle.winding_eq_degree (by norm_num) hc]
  refine congrArg Circle.degree (ContinuousMap.ext fun z => ?_)
  rw [hγ]
  simp [collarCircle]

/-- A pair of pants with a side on a curve inside a piece lies in the piece. -/
theorem pants_subset_of_sideCurve_subset (hU : M.IsAdapted U) {s : Side M}
    (hs : sideCurve s ⊆ U) : s.1.1 ⊆ U := by
  have hy := sideMap_mem_sideCurve s (w := 1) norm_one
  obtain ⟨z, hzU, hzP⟩ := mem_closure_iff_nhds.1 (sideCurve_subset_closure s hy) U
    ((isOpen_of_isAdapted hU).mem_nhds (hs hy))
  exact (s.1.2.subset_or_disjoint hU).resolve_right fun hd => disjoint_left.1 hd hzP hzU

/-- A point of the interior of the standard pair of pants is off the three bands exactly when
it is in the shrunk one. -/
theorem mem_shrunkPants_iff {z : ℂ} (hz : z ∈ Planar.openHoledDisc 2 Planar.pantsHoles) :
    z ∈ shrunkPants ↔ ∀ k, z ∉ sideModel k '' band := by
  rw [Planar.mem_openHoledDisc_pants] at hz
  constructor
  · rintro ⟨h₀, h₁, h₂⟩ k ⟨w, ⟨hw₁, hw₂⟩, rfl⟩
    fin_cases k
    · simp only [Fin.zero_eta] at h₀
      rw [norm_sideModel_zero, div_le_iff₀ (by linarith)] at h₀
      linarith
    · simp only [Fin.mk_one] at h₁
      rw [norm_sideModel_one] at h₁
      linarith
    · simp only [Fin.reduceFinMk] at h₂
      rw [norm_sideModel_two] at h₂
      linarith
  · intro h
    refine ⟨not_lt.1 fun h₀ => h 0 ⟨2 / z, ⟨?_, ?_⟩, ?_⟩, not_lt.1 fun h₁ => h 1
      ⟨2 * (z + 1), ⟨?_, ?_⟩, ?_⟩, not_lt.1 fun h₂ => h 2 ⟨2 * (z - 1), ⟨?_, ?_⟩, ?_⟩⟩
    · rw [norm_div, Complex.norm_ofNat, one_lt_div (by linarith)]
      exact hz.1
    · rw [norm_div, Complex.norm_ofNat, div_lt_iff₀ (by linarith)]
      linarith
    · simp [sideModel]
    · rw [norm_mul, Complex.norm_ofNat]
      linarith [hz.2.1]
    · rw [norm_mul, Complex.norm_ofNat]
      linarith
    · simp [sideModel]
    · rw [norm_mul, Complex.norm_ofNat]
      linarith [hz.2.2]
    · rw [norm_mul, Complex.norm_ofNat]
      linarith
    · simp [sideModel]

/-- The shrunk pair of pants lies in the open one. -/
theorem shrunkPants_subset : shrunkPants ⊆ Planar.openHoledDisc 2 Planar.pantsHoles :=
  fun _ hz => Planar.mem_openHoledDisc_pants.2
      ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩

/-- **A piece without curves inside is a pair of pants.** -/
theorem isPants_of_inner_eq_empty (hU : M.IsAdapted U) (h0 : inner M U = ∅) : IsPants M U := by
  have hout : outer M U = M.curves := Set.ext fun c => ⟨fun hc => hc.1, fun hc => ⟨hc, fun hcU =>
    (Set.ext_iff.1 h0 c).1 ⟨hc, hcU⟩⟩⟩
  have h := isCutComponent_outer hU
  rwa [hout] at h

/-- A piece without curves inside has the shrunk chart as its core. -/
theorem exists_isCore_of_inner_eq_empty (hU : M.IsAdapted U)
    (h0 : inner M U = ∅) :
    ∃ T : Finset (Side M), T.card = 3 ∧ IsCore M U 0 T := by
  classical
  have hP := isPants_of_inner_eq_empty hU h0
  have := X.t2Space
  have hmem : ∀ s : Side M, IsOuter U s ↔ s.1 = ⟨U, hP⟩ := by
    refine fun s => ⟨fun hs => Subtype.ext ?_, fun hs => ?_⟩
    · refine (eq_or_disjoint hP s.1.2).resolve_right fun hd => ?_
      obtain ⟨y, hy⟩ := (isConnected_of_isCutComponent s.1.2).nonempty
      exact disjoint_left.1 hd hy (hs.1 hy)
    · refine ⟨hs ▸ Subset.rfl, fun hsub => ?_⟩
      have hy := sideMap_mem_sideCurve s (w := 1) norm_one
      exact disjoint_left.1 (disjoint_sideCurve_region s) hy (subset_region hP (hsub hy))
  have hinj : Function.Injective fun k => ((⟨U, hP⟩, k) : Side M) :=
    fun a b h => congrArg Prod.snd h
  set T : Finset (Side M) := Finset.univ.image fun k => ((⟨U, hP⟩, k) : Side M) with hT
  have hcard : T.card = 3 := by
    rw [hT, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have himage : core M U = hP.chart '' shrunkPants := by
    ext x
    rw [mem_core]
    constructor
    · rintro ⟨hxU, hx⟩
      obtain ⟨z, hz, rfl⟩ := (Set.ext_iff.1 hP.image_chart x).2 hxU
      refine ⟨z, (mem_shrunkPants_iff hz).2 fun k ⟨w, hw, hwz⟩ => ?_, rfl⟩
      exact hx (⟨U, hP⟩, k) ((hmem _).2 rfl) ⟨w, hw, congrArg hP.chart hwz⟩
    · rintro ⟨z, hz, rfl⟩
      have hzo := shrunkPants_subset hz
      refine ⟨(Set.ext_iff.1 hP.image_chart _).1 (mem_image_of_mem _ hzo), ?_⟩
      rintro ⟨P, k⟩ hs ⟨w, hw, hwz⟩
      obtain rfl : P = ⟨U, hP⟩ := (hmem _).1 hs
      exact (mem_shrunkPants_iff hzo).1 hz k
        ⟨w, hw, hP.isPieceChart_chart.2.1
          (sideModel_mem_openPants k hw.1 (hw.2.le.trans (by norm_num))) hzo hwz⟩
  have hc : ContinuousOn hP.chart shrunkPants :=
    hP.isPieceChart_chart.1.mono (shrunkPants_subset.trans (openHoledDisc_subset 2 _))
  refine ⟨T, hcard, fun s => ?_, ?_, fun f hf => ?_⟩
  · simp only [hmem, hT, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨k, hk⟩ => hk ▸ rfl, fun h => ⟨s.2, Prod.ext h.symm rfl⟩⟩
  · rw [hcard, himage]
    exact isOfType_planeImage isCompact_shrunkPants hc
      (hP.isPieceChart_chart.2.1.mono shrunkPants_subset) isOfType_shrunkPants
  · have hu : ContinuousOn (f ∘ hP.chart) shrunkPants :=
      hf.comp hc fun z hz => himage ▸ mem_image_of_mem _ hz
    let s : Fin 3 → Side M := fun k => (⟨U, hP⟩, k)
    have hcs : ∀ k, ContinuousOn f (range (collarCircle (s k))) := fun k =>
      hf.mono (range_subset_iff.2 fun z => collarCircle_mem_core (s := s k) (U := U) Subset.rfl z)
    let γ : Fin 3 → C(Circle, Circle) := fun k =>
      ⟨fun z => f (collarCircle (s k) z),
        (hcs k).comp_continuous (continuous_collarCircle _) fun z => mem_range_self z⟩
    rw [hT, Finset.sum_image fun a _ b _ h => hinj h, ← sum_degree_sideModel_eq_zero hu γ
      fun k z => rfl]
    exact Finset.sum_congr rfl fun k _ =>
      (degree_eq_outerWinding (hcs k) (γ k) fun z => rfl).symm

end BordismPresentation.Markings
