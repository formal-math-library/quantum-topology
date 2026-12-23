/-
The regions of the upper families of the surgery triangle that reach the basepoint.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleComplements
import Canon.Lemmas.FloerAnalysis.SURG.TriangleTorusCoordinates

/-!
# Points joined to the basepoint off the upper families

For small `ε` the three upper families lie in the inner bands and the inner cross, whose outside
is connected and holds the basepoint.  So off a closed part `C` of them a point of a band is
joined to the basepoint when a vertical segment to an edge of the half band misses `C`, and every
point of the cross is when `C` leaves the two triangles of the squeezed coordinates open to the
hexagon.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.upperSet_subset_inner`: where the families lie.
* `FloerAnalysis.Surgery.TriangleFrame.base_mem_component_of_band`,
  `base_mem_component_of_torus`: the joined points.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold Manifold3 HeegaardFloer

noncomputable section

namespace FloerAnalysis.Surgery

variable {ε : ℝ}

/-- Where the squeezed value is next to an integer so is the point. -/
theorem exists_abs_sub_lt_of_squeeze (hε : 0 < ε) (hε' : ε ≤ 1) {s : ℝ} {m : ℤ}
    (h : |squeeze (1 / 8) ε s - m| < 3 / 8 * ε) : |s - m| < 3 / 8 := by
  set w := squeeze (1 / 8) ε s
  have hs : |(w - m) / ε| < 3 / 8 := by
    rw [abs_div, abs_of_pos hε, div_lt_iff₀ hε]
    exact h
  have hw : squeeze (1 / 8) ε (m + (w - m) / ε) = w := by
    rw [squeeze_eighth_of_abs_lt (m := m) (by rwa [add_sub_cancel_left]), add_sub_cancel_left,
      mul_div_cancel₀ _ hε.ne', add_sub_cancel]
  rw [← (strictMono_squeeze (η := 1 / 8) (by norm_num) (by norm_num) hε hε').injective hw,
    add_sub_cancel_left]
  exact hs

/-- A coordinate on its way to the outside of the intervals stays off the shorter ones and in the
longer ones. -/
theorem segment_pushFract {b a r x τ : ℝ} (hba : b ≤ a) (har : a < r) (hr : r ≤ 1 / 2)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (h : ∀ m : ℤ, b ≤ |x - m|) :
    (∀ m : ℤ, b ≤ |(1 - τ) * x + τ * pushFract a x - m|) ∧
      ((∃ m : ℤ, |x - m| < r) → ∃ m : ℤ, |(1 - τ) * x + τ * pushFract a x - m| < r) := by
  obtain ⟨hτ0, hτ1⟩ := hτ
  obtain ⟨hb0, hb1⟩ := fract_mem_of_forall_le_abs h
  set f := Int.fract x with hf
  set g := max a (min (1 - a) f) with hg
  have e : (1 - τ) * x + τ * pushFract a x = (⌊x⌋ : ℝ) + ((1 - τ) * f + τ * g) := by
    rw [pushFract, ← hf, ← hg]
    linear_combination (τ - 1) * Int.floor_add_fract x
  have hg0 : a ≤ g := le_max_left _ _
  have hg1 : g ≤ 1 - a := max_le (by linarith) (min_le_left _ _)
  rw [e]
  refine ⟨fun m => ?_, fun ⟨m, hm⟩ => ?_⟩
  · rcases le_or_gt m ⌊x⌋ with hm | hm
    · have : (m : ℝ) ≤ ⌊x⌋ := by exact_mod_cast hm
      exact le_trans (by nlinarith) (le_abs_self _)
    · have : (⌊x⌋ : ℝ) + 1 ≤ m := by exact_mod_cast hm
      exact le_trans (by nlinarith) (neg_le_abs _)
  · have hfl := Int.floor_add_fract x
    rw [← hf] at hfl
    have h2 := abs_lt.1 hm
    have hf0 : 0 ≤ f := Int.fract_nonneg x
    have hf1 : f < 1 := Int.fract_lt_one x
    rcases le_or_gt m ⌊x⌋ with hle | hgt
    · have : (m : ℝ) ≤ ⌊x⌋ := by exact_mod_cast hle
      have hgr : g < r := max_lt har ((min_le_right _ _).trans_lt (by linarith))
      have hmax : (1 - τ) * f + τ * g ≤ max f g :=
        Convex.combo_le_max f g (sub_nonneg.2 hτ1) hτ0 (by ring)
      have hg00 : 0 ≤ g := (le_min (sub_nonneg.2 (har.le.trans (hr.trans (by norm_num)))) hf0).trans
          (le_max_right _ _)
      refine ⟨⌊x⌋, ?_⟩
      rw [add_sub_cancel_left, abs_lt]
      exact ⟨by nlinarith, hmax.trans_lt (max_lt (by linarith) hgr)⟩
    · have : (⌊x⌋ : ℝ) + 1 ≤ m := by exact_mod_cast hgt
      have hgr : 1 - r < g :=
        lt_of_lt_of_le (lt_min (sub_lt_sub_left har _) (by linarith)) (le_max_right _ _)
      have hmin : min f g ≤ (1 - τ) * f + τ * g :=
        Convex.min_le_combo f g (sub_nonneg.2 hτ1) hτ0 (sub_add_cancel _ _)
      have hlow : 1 - r < min f g := lt_min (by linarith) hgr
      have hmax : (1 - τ) * f + τ * g ≤ max f g :=
        Convex.combo_le_max f g (sub_nonneg.2 hτ1) hτ0 (by ring)
      have hg2 : g ≤ 1 := max_le (har.le.trans (hr.trans (by norm_num)))
          ((min_le_right _ _).trans hf1.le)
      have htop : max f g ≤ 1 := max_le hf1.le hg2
      refine ⟨⌊x⌋ + 1, ?_⟩
      rw [abs_lt]
      constructor <;> push_cast <;> nlinarith

/-- A point is a limit of points of the bands off the lines of the model. -/
theorem exists_near_notMem_curves {s : ℝ × ℝ} (hs : s ∈ TorusModel.bands (1 / 8))
    {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 s) :
    ∃ q ∈ U, q ∈ TorusModel.bands (1 / 8) \ TorusModel.curves (3 / 10) := by
  have key : ∀ (a k : ℝ), k ≠ 0 → ∀ᶠ δ : ℝ in 𝓝[≠] 0, ∀ m : ℤ, a + k * δ ≠ m := fun a k hk => by
    have hc := Int.isClosedEmbedding_coe_real.isClosed_range
    by_cases ha : a ∈ range ((↑) : ℤ → ℝ)
    · obtain ⟨n, rfl⟩ := ha
      have hsmall : ∀ᶠ δ : ℝ in 𝓝[≠] 0, |k * δ| < 1 :=
        ((continuous_const.mul continuous_id).abs.continuousAt.eventually_lt continuousAt_const
          (by simp)).filter_mono nhdsWithin_le_nhds
      filter_upwards [hsmall, self_mem_nhdsWithin] with δ hδ hne m he
      have hm : k * δ = ((m - n : ℤ) : ℝ) := by push_cast; exact eq_sub_iff_add_eq'.2 he
      rw [hm, ← Int.cast_abs] at hδ
      have hδ' : |m - n| < 1 := by exact_mod_cast hδ
      rw [Int.abs_lt_one_iff] at hδ'
      rw [hδ', Int.cast_zero] at hm
      exact mul_ne_zero hk hne hm
    · have hev : ∀ᶠ δ : ℝ in 𝓝 0, a + k * δ ∈ (range ((↑) : ℤ → ℝ))ᶜ :=
        (show ContinuousAt (fun δ : ℝ => a + k * δ) 0 by fun_prop).preimage_mem_nhds
          (hc.isOpen_compl.mem_nhds (by simpa using ha))
      filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with δ hδ m he
      exact hδ ⟨m, he.symm⟩
  have hopen : IsOpen (TorusModel.bands (1 / 8)) := by
    rw [TorusModel.bands]
    refine IsOpen.union ?_ ?_ <;> simp only [ofPred_exists] <;>
      exact isOpen_iUnion fun m => isOpen_lt (by fun_prop) continuous_const
  have hmove : ∀ᶠ δ : ℝ in 𝓝[≠] 0,
      (s.1 + 1 * δ, s.2 + 2 * δ) ∈ U ∩ TorusModel.bands (1 / 8) := by
    have hc : ContinuousAt (fun δ : ℝ => (s.1 + 1 * δ, s.2 + 2 * δ)) 0 := by fun_prop
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds (hc.preimage_mem_nhds ?_)
    simpa using inter_mem hU (hopen.mem_nhds hs)
  obtain ⟨δ, ⟨hδU, hδb⟩, h1, h2, h3⟩ := (hmove.and ((key s.1 1 one_ne_zero).and
    ((key s.2 2 two_ne_zero).and (key (s.1 + s.2 - 3 / 10) 3 three_ne_zero)))).exists
  refine ⟨_, hδU, hδb, ?_⟩
  rintro ⟨m, hm | hm | hm⟩ <;> simp only at hm
  exacts [h1 m hm, h2 m hm, h3 m (by linarith)]

namespace TriangleFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)

/-- The inner bands and the inner cross. -/
def inner : Set S :=
  (⋃ i, F.band i '' {p | |p.2| < 1 / 2}) ∪ F.torus '' cross (F.radius / 2)

/-- The points of the three upper families. -/
def upperSet {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) : Set S :=
  circleSet F.meridianSystem ∪ circleSet (F.middleSystem hε hε') ∪
    circleSet (F.longitudeSystem ε)

/-- The points outside the inner bands and the inner cross that are torus points. -/
theorem torus_notMem_inner {p : ℝ × ℝ} (hp : p ∈ cross F.radius)
    (h₁ : ∀ m : ℤ, F.radius / 2 ≤ |p.1 - m|) (h₂ : ∀ m : ℤ, F.radius / 2 ≤ |p.2 - m|) :
    F.torus p ∉ F.inner := by
  rintro (h | ⟨y, hy, he⟩)
  · obtain ⟨i, q, hq, he⟩ := mem_iUnion.1 h
    exact F.band_ne_torus i q (show |q.2| < 1 from (show |q.2| < 1 / 2 from hq).trans_le
        (by norm_num)) p hp he
  · have hy' : y ∈ cross F.radius := mem_cross.2 <| (mem_cross.1 hy).imp
      (fun ⟨m, hm⟩ => ⟨m, hm.trans_le (half_le_self F.radius_pos.le)⟩)
      fun ⟨m, hm⟩ => ⟨m, hm.trans_le (half_le_self F.radius_pos.le)⟩
    obtain ⟨⟨a, ha⟩, c, hc⟩ := F.torus_injective y hy' p hp he
    rcases mem_cross.1 hy with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine (h₁ (m - a)).not_gt ?_
      rwa [show p.1 - ((m - a : ℤ) : ℝ) = y.1 - m by push_cast; linarith]
    · refine (h₂ (m - c)).not_gt ?_
      rwa [show p.2 - ((m - c : ℤ) : ℝ) = y.2 - m by push_cast; linarith]

/-- The points of a band at height one half are outside. -/
theorem band_notMem_inner (i : Fin t) {p : ℝ × ℝ} (hp : |p.2| = 1 / 2) :
    F.band i p ∉ F.inner := by
  have hp1 : |p.2| < 1 := by rw [hp]; norm_num
  rintro (h | ⟨y, hy, he⟩)
  · obtain ⟨j, q, hq, he⟩ := mem_iUnion.1 h
    have hq' : |q.2| < 1 / 2 := hq
    obtain rfl := F.band_disjoint j i q p (hq'.trans_le (by norm_num)) hp1 he
    rw [((F.isBand j).injective q p (by linarith) hp1 he).1, hp] at hq'
    exact lt_irrefl _ hq'
  · refine F.band_ne_torus i p hp1 y (mem_cross.2 <| (mem_cross.1 hy).imp
      (fun ⟨m, hm⟩ => ⟨m, hm.trans_le (half_le_self F.radius_pos.le)⟩)
      fun ⟨m, hm⟩ => ⟨m, hm.trans_le (half_le_self F.radius_pos.le)⟩) he.symm

/-- **The upper families are inner.** -/
theorem upperSet_subset_inner (hε : 0 < ε) (hε8 : ε < 1 / 8) (hr : ε ≤ F.radius) :
    F.upperSet hε (hε8.le.trans (by norm_num)) ⊆ F.inner := by
  have hr2 : 0 < F.radius / 2 := div_pos (hε.trans_le hr) zero_lt_two
  have hband : ∀ {h : ℝ → ℝ}, (∀ s, |h s| < 1 / 2) →
      (⋃ i, range fun s => F.band i (s, h s)) ⊆ F.inner := fun hh => by
    refine iUnion_subset fun i => range_subset_iff.2 fun s => Or.inl ?_
    exact mem_iUnion.2 ⟨i, _, hh s, rfl⟩
  have hg : ∀ s, |ε * Real.sin s| < 1 / 2 := fun s => by
    rw [abs_mul, abs_of_pos hε]
    nlinarith [Real.abs_sin_le_one s]
  have hh : ∀ s, |2 * ε * Real.sin (s - Real.pi / 3)| < 1 / 2 := fun s => by
    rw [abs_mul, abs_of_pos (mul_pos zero_lt_two hε : 0 < 2 * ε)]
    nlinarith [Real.abs_sin_le_one (s - Real.pi / 3)]
  rw [upperSet, circleSet_meridianSystem, circleSet_middleSystem, circleSet_longitudeSystem]
  refine union_subset (union_subset (union_subset (hband fun _ => by simp) ?_)
    (union_subset (hband hg) ?_)) (union_subset (hband hh) ?_) <;>
    refine range_subset_iff.2 fun u => Or.inr (mem_image_of_mem _ ?_)
  · exact mem_cross.2 (Or.inl ⟨0, by simpa using hr2⟩)
  · set v := (squeezeHomeo (η := 1 / 8) (by norm_num) (by norm_num) hε
      (by linarith : ε ≤ 1)).symm u
    have he : (u, diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε
        (hε8.le.trans (by norm_num) : ε ≤ 1) (3 / 10) u) = squeezePair ε (v, 3 / 10 - v) := by
      simp only [squeezePair, diagonalHeight]
      exact Prod.ext ((squeezeHomeo _ _ hε _).apply_symm_apply u).symm rfl
    rw [he]
    exact squeezePair_mem_cross hε (by linarith)
      (mem_bands_of_mem_curves ⟨0, Or.inr (Or.inr (by simp))⟩)
  · exact mem_cross.2 (Or.inr ⟨0, by simpa using hr2⟩)

/-- The upper families in the squeezed coordinates are the lines of the model. -/
theorem squeezedTorus_mem_upperSet_iff (hε : 0 < ε) (hε' : ε < 1 / 2) (hr : ε ≤ F.radius)
    {p : ℝ × ℝ} (hp : squeezePair ε p ∈ cross F.radius) :
    F.squeezedTorus ε p ∈ F.upperSet hε (hε'.le.trans (by norm_num)) ↔
      p ∈ TorusModel.curves (3 / 10) := by
  have h1 : ε ≤ 1 := hε'.le.trans (by norm_num)
  simp only [upperSet, mem_union, F.squeezedTorus_mem_meridianSystem_iff hε h1 hp,
    F.squeezedTorus_mem_middleSystem_iff hε h1 hr hp,
    F.squeezedTorus_mem_longitudeSystem_iff hε hε' hp, TorusModel.curves, mem_ofPred_eq]
  constructor
  · rintro ((⟨m, h⟩ | ⟨m, h⟩) | ⟨m, h⟩)
    exacts [⟨m, Or.inl h⟩, ⟨m, Or.inr (Or.inr h)⟩, ⟨m, Or.inr (Or.inl h)⟩]
  · rintro ⟨m, h | h | h⟩
    exacts [Or.inl (Or.inl ⟨m, h⟩), Or.inr ⟨m, h⟩, Or.inl (Or.inr ⟨m, h⟩)]

/-- A point joined off `C` to a point joined to the basepoint is so too. -/
theorem base_mem_component_of_joined {C T : Set S} (hT : IsPreconnected T) (hTC : Disjoint T C)
    {x y : S} (hx : x ∈ T) (hy : y ∈ T) (h : F.base ∈ connectedComponentIn Cᶜ y) :
    F.base ∈ connectedComponentIn Cᶜ x := by
  rwa [connectedComponentIn_eq
    (hT.subset_connectedComponentIn hx hTC.subset_compl_right hy)]

section Component

variable {hε : 0 < ε} {hε' : ε ≤ 1} (hε8 : ε < 1 / 8) (hr : ε ≤ F.radius) {C : Set S}
  (hC : C ⊆ F.upperSet hε hε')

include hε8 hr hC

/-- Outside one is joined to the basepoint off the upper families. -/
theorem base_mem_component_of_notMem_inner {x : S} (hx : x ∉ F.inner) :
    F.base ∈ connectedComponentIn Cᶜ x :=
  F.outside_isPreconnected.subset_connectedComponentIn hx
    (compl_subset_compl.2 (hC.trans (F.upperSet_subset_inner hε hε8 hr))) F.base_outside

/-- **A point of a band.**  A vertical segment to height one half that misses `C` joins it to the
basepoint. -/
theorem base_mem_component_of_band {i : Fin t} {u y e : ℝ} (he : |e| = 1 / 2)
    (hseg : ∀ z ∈ uIcc y e, F.band i (u, z) ∉ C) :
    F.base ∈ connectedComponentIn Cᶜ (F.band i (u, y)) := by
  refine F.base_mem_component_of_joined
    ((isPreconnected_singleton.prod isPreconnected_uIcc).image (F.band i)
      (F.isBand i).contMDiff.continuous.continuousOn)
    (T := F.band i '' ({u} ×ˢ uIcc y e)) ?_ ⟨(u, y), mk_mem_prod rfl left_mem_uIcc, rfl⟩
    (mem_image_of_mem _ (mk_mem_prod rfl right_mem_uIcc))
    (F.base_mem_component_of_notMem_inner hε8 hr hC (F.band_notMem_inner i (p := (u, e)) he))
  refine disjoint_left.2 ?_
  rintro _ ⟨⟨u', z⟩, ⟨rfl, hz⟩, rfl⟩
  exact hseg z hz

/-- Off the image of the bands of the model every point of the cross is joined to the
basepoint. -/
theorem base_mem_component_of_notMem_bands {p : ℝ × ℝ} (hp : squeezePair ε p ∈ cross F.radius)
    (hb : p ∉ TorusModel.bands (1 / 8)) :
    F.base ∈ connectedComponentIn Cᶜ (F.squeezedTorus ε p) := by
  have hε1 : ε ≤ 1 := by linarith
  simp only [TorusModel.bands, mem_union, mem_ofPred_eq, not_or, not_exists, not_lt] at hb
  set w := squeezePair ε p with hw
  have hfar : ∀ (x : ℝ), (∀ m : ℤ, 1 / 2 - 1 / 8 ≤ |x - m|) →
      ∀ m : ℤ, 3 / 8 * ε ≤ |squeeze (1 / 8) ε x - m| := fun x hx m =>
    not_lt.1 fun h => (hx m).not_gt (by linarith [exists_abs_sub_lt_of_squeeze hε hε1 h])
  set a := F.radius / 2
  have hrad := F.radius_pos
  have hrl := F.radius_lt
  set path : ℝ → ℝ × ℝ := fun τ =>
    ((1 - τ) * w.1 + τ * pushFract a w.1, (1 - τ) * w.2 + τ * pushFract a w.2)
  have hseg : ∀ (i : ℝ × ℝ → ℝ), (∀ m : ℤ, 3 / 8 * ε ≤ |i w - m|) → ∀ τ ∈ Icc (0 : ℝ) 1,
      (∀ m : ℤ, 3 / 8 * ε ≤ |(1 - τ) * i w + τ * pushFract a (i w) - m|) ∧
        ((∃ m : ℤ, |i w - m| < F.radius) →
          ∃ m : ℤ, |(1 - τ) * i w + τ * pushFract a (i w) - m| < F.radius) :=
    fun i hi τ hτ => segment_pushFract (by linarith [show a = F.radius / 2 from rfl])
      (half_lt_self (hε.trans_le hr)) hrl.le hτ hi
  have h1 := hseg Prod.fst (hfar _ hb.1)
  have h2 := hseg Prod.snd (hfar _ hb.2)
  have hcross : ∀ τ ∈ Icc (0 : ℝ) 1, path τ ∈ cross F.radius := fun τ hτ =>
    mem_cross.2 ((mem_cross.1 hp).imp (h1 τ hτ).2 (h2 τ hτ).2)
  have hoffC : ∀ τ ∈ Icc (0 : ℝ) 1, F.torus (path τ) ∉ C := fun τ hτ hmem => by
    obtain ⟨v, hv⟩ := surjective_squeeze (η := 1 / 8) (ε := ε) (by norm_num) (by norm_num)
      (path τ).1
    obtain ⟨v', hv'⟩ := surjective_squeeze (η := 1 / 8) (ε := ε) (by norm_num) (by norm_num)
      (path τ).2
    have he : squeezePair ε (v, v') = path τ := Prod.ext hv hv'
    have hcur := (F.squeezedTorus_mem_upperSet_iff hε (by linarith) hr (p := (v, v'))
      (he ▸ hcross τ hτ)).1 (hC (by rwa [squeezedTorus, he]))
    rcases mem_bands_of_mem_curves hcur with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ((h1 τ hτ).1 m).not_gt ?_
      show |(path τ).1 - m| < 3 / 8 * ε
      rw [← hv, squeeze_eighth_of_abs_lt (m := m) (by linarith), add_sub_cancel_left, abs_mul,
        abs_of_pos hε]
      nlinarith
    · refine ((h2 τ hτ).1 m).not_gt ?_
      show |(path τ).2 - m| < 3 / 8 * ε
      rw [← hv', squeeze_eighth_of_abs_lt (m := m) (hm.trans_le (by norm_num)), add_sub_cancel_left,
          abs_mul,
        abs_of_pos hε]
      nlinarith
  refine F.base_mem_component_of_joined
    ((isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image (fun τ => F.torus (path τ)) fun τ hτ => ?_)
    ?_ ⟨0, by simp, ?_⟩ ⟨1, by simp, rfl⟩
    (F.base_mem_component_of_notMem_inner hε8 hr hC (F.torus_notMem_inner
      (hcross 1 (by simp)) (fun m => ?_) fun m => ?_))
  · exact ((F.torus_isLocalDiffeomorphAt _ (hcross τ hτ)).contMDiffAt.continuousAt.comp
      (f := path) (by fun_prop)).continuousWithinAt
  · refine disjoint_left.2 ?_
    rintro _ ⟨τ, hτ, rfl⟩
    exact hoffC τ hτ
  · simp [path, hw, squeezedTorus]
  · simpa [path] using le_abs_pushFract_sub
      (div_le_div_of_nonneg_right (hrl.le.trans (by norm_num)) zero_le_two) w.1 m
  · simpa [path] using le_abs_pushFract_sub
      (div_le_div_of_nonneg_right (hrl.le.trans (by norm_num)) zero_le_two) w.2 m

/-- **A point of the cross.**  When two segments that miss `C` lead from the two triangles of the
model into the hexagon, every point of the cross off `C` is joined to the basepoint. -/
theorem base_mem_component_of_torus (hCc : IsClosed C) {a₁ a₂ b₁ b₂ : ℝ × ℝ}
    (ha₁ : a₁ ∈ TorusModel.firstTriangle (3 / 10)) (ha₂ : a₂ ∈ TorusModel.secondTriangle (3 / 10))
    (hb₁ : ∃ m n : ℤ, (b₁.1 + m, b₁.2 + n) ∈ TorusModel.hexagon (3 / 10))
    (hb₂ : ∃ m n : ℤ, (b₂.1 + m, b₂.2 + n) ∈ TorusModel.hexagon (3 / 10))
    (hs₁ : ∀ x ∈ segment ℝ a₁ b₁, x ∈ TorusModel.bands (1 / 8) ∧ F.squeezedTorus ε x ∉ C)
    (hs₂ : ∀ x ∈ segment ℝ a₂ b₂, x ∈ TorusModel.bands (1 / 8) ∧ F.squeezedTorus ε x ∉ C)
    {p : ℝ × ℝ} (hp : p ∈ cross F.radius) (hpC : F.torus p ∉ C) :
    F.base ∈ connectedComponentIn Cᶜ (F.torus p) := by
  classical
  have hε1 : ε ≤ 1 := by linarith
  have hrad := F.radius_pos
  have hcr : ∀ {x : ℝ × ℝ}, x ∈ TorusModel.bands (1 / 8) → squeezePair ε x ∈ cross F.radius :=
    fun hx => squeezePair_mem_cross hε ((mul_le_of_le_one_left hε.le (by norm_num)).trans hr) hx
  have hcont : ∀ {x : ℝ × ℝ}, x ∈ TorusModel.bands (1 / 8) →
      ContinuousAt (F.squeezedTorus ε) x := fun hx =>
    (F.squeezedTorus_pos hε hε1 (hcr hx)).1.contMDiffAt.continuousAt
  set B := connectedComponentIn Cᶜ F.base
  have hB : ∀ {x : S}, F.base ∈ connectedComponentIn Cᶜ x ↔ x ∈ B := fun {x} => by
    constructor <;> intro h
    · show x ∈ connectedComponentIn Cᶜ F.base
      rw [← connectedComponentIn_eq h]
      exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h⟩)
    · rw [← connectedComponentIn_eq h]
      exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h⟩)
  have hupper : ∀ {x : ℝ × ℝ}, x ∈ TorusModel.bands (1 / 8) \ TorusModel.curves (3 / 10) →
      F.squeezedTorus ε x ∉ C := fun hx h =>
    hx.2 ((F.squeezedTorus_mem_upperSet_iff hε (hε8.trans_le (by norm_num)) hr (hcr hx.1)).1 (hC h))
  -- the indicator of the points that are not joined
  set G : ℝ × ℝ → ℤ := fun x => if F.squeezedTorus ε x ∈ B then 0 else 1
  have hconn : ∀ T : Set (ℝ × ℝ), IsPreconnected T → T ⊆ TorusModel.bands (1 / 8) →
      (∀ x ∈ T, F.squeezedTorus ε x ∉ C) → ∀ x ∈ T, ∀ y ∈ T, G x = G y := by
    intro T hT hTb hTC x hx y hy
    have hiff : ∀ {x y}, x ∈ T → y ∈ T → F.squeezedTorus ε y ∈ B → F.squeezedTorus ε x ∈ B :=
      fun {x y} hx hy h => hB.1 (F.base_mem_component_of_joined
        (hT.image _ fun z hz => (hcont (hTb hz)).continuousWithinAt)
        (disjoint_left.2 (by rintro _ ⟨z, hz, rfl⟩; exact hTC z hz))
        (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) (hB.2 h))
    simp only [G]
    split_ifs with h1 h2 <;> first | rfl | exact absurd (hiff hy hx h1) h2 | skip
    exact absurd (hiff hx hy ‹_›) h1
  have hdom : TorusModel.IsDomain (1 / 8) (3 / 10) G := by
    refine ⟨fun x m => ?_, fun x m => ?_, fun T hT hsub =>
      hconn T hT (fun x hx => (hsub hx).1) fun x hx => hupper (hsub hx)⟩ <;> simp only [G]
    · rw [show (x.1 + m, x.2) = (x.1 + (m : ℝ), x.2 + ((0 : ℤ) : ℝ)) by simp,
        F.squeezedTorus_periodic]
    · rw [show (x.1, x.2 + m) = (x.1 + ((0 : ℤ) : ℝ), x.2 + (m : ℝ)) by simp,
        F.squeezedTorus_periodic]
  -- the hexagon is joined
  have hz : ((1 / 4, 1 / 2) : ℝ × ℝ) ∈
      TorusModel.hexagon (3 / 10) ∩ TorusModel.bands (1 / 8) :=
    ⟨by refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num, Or.inl ⟨0, by norm_num⟩⟩
  have hG : ∀ {x : ℝ × ℝ}, F.base ∈ connectedComponentIn Cᶜ (F.squeezedTorus ε x) → G x = 0 :=
    fun {x} h => if_pos (hB.1 h)
  have hz0 : G (1 / 4, 1 / 2) = 0 := by
    have hsq : ∀ τ ∈ Icc (1 / 4 : ℝ) (3 / 8),
        squeezePair ε (τ, 1 / 2) ∈ cross F.radius ∧ F.squeezedTorus ε (τ, 1 / 2) ∉ C := by
      rintro τ ⟨hτ1, hτ2⟩
      have hmem : squeezePair ε (τ, 1 / 2) ∈ cross F.radius := by
        refine mem_cross.2 (Or.inl ⟨0, ?_⟩)
        have hsq0 := squeeze_eq (ε := ε) (η := 1 / 8) (by norm_num) (by norm_num) (m := 0)
          (s := τ) ⟨by push_cast; exact lt_of_lt_of_le (by norm_num) hτ1, by push_cast; linarith⟩
        rw [middleStep_eq_zero (by norm_num) (by push_cast; linarith)] at hsq0
        simp only [squeezePair, hsq0]
        push_cast
        rw [abs_lt]
        constructor <;> nlinarith
      refine ⟨hmem, fun h => ?_⟩
      obtain ⟨m, hm⟩ := (F.squeezedTorus_mem_upperSet_iff hε (by linarith) hr hmem).1 (hC h)
      simp only at hm
      have key : ∀ x : ℝ, 0 < x → x < 1 → x ≠ m := fun x h0 h1 e => by
        have a : (0 : ℤ) < m := by exact_mod_cast e ▸ h0
        have b : (m : ℤ) < 1 := by exact_mod_cast e ▸ h1
        omega
      rcases hm with hm | hm | hm
      exacts [key τ (lt_of_lt_of_le (by norm_num) hτ1) (by linarith) hm, key _ (by norm_num)
          (by norm_num) hm,
        key (τ + 1 / 2 - 3 / 10) (by linarith) (by linarith) (by linarith)]
    refine hG (F.base_mem_component_of_joined
      ((isPreconnected_Icc (a := (1 / 4 : ℝ)) (b := 3 / 8)).image
        (fun τ => F.squeezedTorus ε (τ, 1 / 2)) fun τ hτ => ?_) ?_
      ⟨1 / 4, by norm_num, rfl⟩ ⟨3 / 8, by norm_num, rfl⟩
      (F.base_mem_component_of_notMem_bands hε8 hr hC (hsq _ (by norm_num)).1 ?_))
    · exact ((F.squeezedTorus_pos hε hε1 (hsq τ hτ).1).1.contMDiffAt.continuousAt.comp
        (f := fun τ : ℝ => (τ, (1 / 2 : ℝ))) (by fun_prop)).continuousWithinAt
    · refine disjoint_left.2 ?_
      rintro _ ⟨τ, hτ, rfl⟩
      exact (hsq τ hτ).2
    · simp only [TorusModel.bands, mem_union, mem_ofPred_eq, not_or, not_exists, not_lt]
      constructor <;> intro m <;> rcases le_or_gt m 0 with hm | hm
      all_goals first
        | (have : (m : ℝ) ≤ 0 := by exact_mod_cast hm)
          exact le_trans (by linarith) (le_abs_self _)
        | (have : (1 : ℝ) ≤ m := by exact_mod_cast hm)
          exact le_trans (by linarith) (neg_le_abs _)
  -- the triangles are joined to it
  have htri : ∀ a b : ℝ × ℝ, (∃ m n : ℤ, (b.1 + m, b.2 + n) ∈ TorusModel.hexagon (3 / 10)) →
      (∀ x ∈ segment ℝ a b, x ∈ TorusModel.bands (1 / 8) ∧ F.squeezedTorus ε x ∉ C) →
      G a = 0 := fun a b ⟨m, n, hb⟩ hs => by
    rw [hconn _ (convex_segment a b).isPreconnected (fun x hx => (hs x hx).1)
      (fun x hx => (hs x hx).2) a (left_mem_segment ℝ a b) b (right_mem_segment ℝ a b),
      ← hdom.periodic_fst b m, ← hdom.periodic_snd _ n, ← hz0]
    refine hdom.eq_hexagon (by norm_num) (by norm_num) (by norm_num) ⟨hb, ?_⟩ hz
    rcases (hs b (right_mem_segment ℝ a b)).1 with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inl ⟨k + m, by push_cast; rwa [add_sub_add_right_eq_sub]⟩
    · exact Or.inr ⟨k + n, by push_cast; rwa [add_sub_add_right_eq_sub]⟩
  have hzero : ∀ x ∈ TorusModel.bands (1 / 8) \ TorusModel.curves (3 / 10), G x = 0 := by
    intro x hx
    have h1 : G (1 / 20, 1 / 20) = 0 := (hdom.eq_firstTriangle (by norm_num) (by norm_num)
      (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩ ha₁).trans (htri _ _ hb₁ hs₁)
    have h2 : G (1 - 1 / 20, 1 - 1 / 20) = 0 := (hdom.eq_secondTriangle (by norm_num) (by norm_num)
      (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩ ha₂).trans (htri _ _ hb₂ hs₂)
    rcases hdom.eq_values (by norm_num) (by norm_num) (by norm_num) hz hz0 (r := 1 / 20)
      (by norm_num) (by norm_num) hx with e | e | e
    exacts [e.trans h1, e.trans h2, e]
  -- every point of the cross
  obtain ⟨v, hv⟩ := surjective_squeeze (η := 1 / 8) (ε := ε) (by norm_num) (by norm_num) p.1
  obtain ⟨v', hv'⟩ := surjective_squeeze (η := 1 / 8) (ε := ε) (by norm_num) (by norm_num) p.2
  have hs : squeezePair ε (v, v') = p := Prod.ext hv hv'
  have he : F.squeezedTorus ε (v, v') = F.torus p := congrArg F.torus hs
  by_cases hb : (v, v') ∈ TorusModel.bands (1 / 8)
  swap
  · exact he ▸ F.base_mem_component_of_notMem_bands hε8 hr hC (hs ▸ hp) hb
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hopen : IsOpen (connectedComponentIn Cᶜ (F.torus p)) :=
    hCc.isOpen_compl.connectedComponentIn
  obtain ⟨y, hy, hyb⟩ := exists_near_notMem_curves hb
    ((hcont hb).preimage_mem_nhds (hopen.mem_nhds (by
      rw [he]; exact mem_connectedComponentIn hpC)))
  have hy0 : F.squeezedTorus ε y ∈ B := by
    by_contra h
    simpa [G, h] using hzero y hyb
  rw [connectedComponentIn_eq hy]
  exact hB.2 hy0

end Component

end TriangleFrame

end FloerAnalysis.Surgery
