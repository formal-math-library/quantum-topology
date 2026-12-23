/-
Height functions on infinite cyclic covers.
-/
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Instances.Int

/-!
# Height functions on infinite cyclic covers

Let `p : E → X` be a quotient covering map for an action of the integers on `E`
(`IsAddQuotientCoveringMap p ℤ`).  A *height function* is a continuous function `h : E → ℝ` with
`h (1 +ᵥ x) = h x + 1`.

## Main definitions

* `CyclicCovering.IsHeight h`: `h` is a height function.

## Main results

* `CyclicCovering.IsHeight.map_vadd`: `h (n +ᵥ x) = h x + n`.
* `CyclicCovering.exists_isHeight`: over a paracompact Hausdorff base there is a height function.
* `CyclicCovering.IsHeight.isProperMap_prodMk`: the covering map and a height function together
  form a proper map from the total space to the product of the base and the line.
* `CyclicCovering.IsHeight.isCompact_preimage_inter`: the part of the total space over a compact
  subset of the base on which the height is bounded is compact.
-/

open Set Filter Topology

namespace CyclicCovering

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [AddAction ℤ E] {p : E → X}

/-- A height function on a space with an action of the integers: a continuous real function
which the generator `1` raises by `1`. -/
structure IsHeight (h : E → ℝ) : Prop where
  /-- A height function is continuous. -/
  continuous : Continuous h
  /-- The generator raises the height by one. -/
  map_one_vadd (x : E) : h ((1 : ℤ) +ᵥ x) = h x + 1

/-- The integer `n` raises a height function by `n`. -/
theorem IsHeight.map_vadd {h : E → ℝ} (hh : IsHeight h) (n : ℤ) (x : E) :
    h (n +ᵥ x) = h x + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, add_vadd, hh.map_one_vadd, ih]
    push_cast
    ring
  | pred n ih =>
    have h1 := hh.map_one_vadd ((-(n : ℤ) - 1) +ᵥ x)
    rw [← add_vadd, show (1 : ℤ) + (-(n : ℤ) - 1) = -n by ring, ih] at h1
    push_cast at h1 ⊢
    linarith

/-! ### Sheets -/

/-- A *sheet* of an action of the integers: an open set that is disjoint from each of its
translates by a nonzero integer. -/
def IsSheet (U : Set E) : Prop :=
  IsOpen U ∧ ∀ g : ℤ, ((g +ᵥ ·) '' U ∩ U).Nonempty → g = 0

/-- Every point of the total space of a quotient covering map lies in a sheet. -/
theorem exists_isSheet (hp : IsAddQuotientCoveringMap p ℤ) (e : E) :
    ∃ U : Set E, IsSheet U ∧ e ∈ U := by
  obtain ⟨U, hU, hdisj⟩ := hp.disjoint e
  refine ⟨interior U, ⟨isOpen_interior, fun g hg => hdisj g ?_⟩, mem_interior_iff_mem_nhds.mpr hU⟩
  obtain ⟨x, ⟨u, hu, rfl⟩, hx⟩ := hg
  exact ⟨g +ᵥ u, ⟨u, interior_subset hu, rfl⟩, interior_subset hx⟩

/-- A point has at most one translate in a sheet. -/
theorem IsSheet.eq_of_vadd_mem {U : Set E} (hU : IsSheet U) {x : E} {g g' : ℤ}
    (hg : g +ᵥ x ∈ U) (hg' : g' +ᵥ x ∈ U) : g = g' := by
  have h0 : g - g' = 0 := hU.2 (g - g') ⟨g +ᵥ x, ⟨g' +ᵥ x, hg', ?_⟩, hg⟩
  · exact sub_eq_zero.mp h0
  · simp only [← add_vadd, sub_add_cancel]

open Classical in
/-- The index of the translate of a sheet `U` that contains the point `x`: the integer `g` with
`x ∈ g +ᵥ U`, and `0` if there is none. -/
noncomputable def translateIndex (U : Set E) (x : E) : ℤ :=
  if hx : ∃ g : ℤ, (-g) +ᵥ x ∈ U then hx.choose else 0

theorem IsSheet.translateIndex_eq {U : Set E} (hU : IsSheet U) {x : E} {g : ℤ}
    (hg : (-g) +ᵥ x ∈ U) : translateIndex U x = g := by
  have hx : ∃ g : ℤ, (-g) +ᵥ x ∈ U := ⟨g, hg⟩
  rw [translateIndex, dif_pos hx]
  exact neg_injective (hU.eq_of_vadd_mem hx.choose_spec hg)

theorem IsSheet.translateIndex_vadd {U : Set E} (hU : IsSheet U) {u : E} (hu : u ∈ U) (g : ℤ) :
    translateIndex U (g +ᵥ u) = g :=
  hU.translateIndex_eq (by rwa [← add_vadd, neg_add_cancel, zero_vadd])

/-- Over the image of a sheet, the point `x` is the translate by its sheet index of a point of
the sheet. -/
theorem IsSheet.neg_translateIndex_vadd_mem (hp : IsAddQuotientCoveringMap p ℤ) {U : Set E}
    (hU : IsSheet U) {x : E} (hx : p x ∈ p '' U) : (-translateIndex U x) +ᵥ x ∈ U := by
  obtain ⟨u, hu, hux⟩ := hx
  obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.mp hux.symm
  rw [hU.translateIndex_vadd hu, ← add_vadd, neg_add_cancel, zero_vadd]
  exact hu

/-- Over the image of a sheet, the generator raises the sheet index by one. -/
theorem IsSheet.translateIndex_one_vadd (hp : IsAddQuotientCoveringMap p ℤ) {U : Set E}
    (hU : IsSheet U) {x : E} (hx : p x ∈ p '' U) :
    translateIndex U ((1 : ℤ) +ᵥ x) = translateIndex U x + 1 := by
  obtain ⟨u, hu, hux⟩ := hx
  obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.mp hux.symm
  rw [← add_vadd, hU.translateIndex_vadd hu, hU.translateIndex_vadd hu, add_comm]

/-- Over the image of a sheet, the sheet index is locally constant. -/
theorem IsSheet.eventually_translateIndex_eq (hp : IsAddQuotientCoveringMap p ℤ) {U : Set E}
    (hU : IsSheet U) {x : E} (hx : p x ∈ p '' U) :
    ∀ᶠ y in 𝓝 x, translateIndex U y = translateIndex U x := by
  have hmem := hU.neg_translateIndex_vadd_mem hp hx
  have hcont : Continuous fun y : E => (-translateIndex U x) +ᵥ y :=
    hp.toContinuousConstVAdd.continuous_const_vadd _
  filter_upwards [(hU.1.preimage hcont).mem_nhds hmem] with y hy
  exact hU.translateIndex_eq hy

/-! ### Existence -/

/-- **Existence of a height function.**  The total space of a quotient covering map for an
action of the integers, over a paracompact Hausdorff base, has a height function: glue the
sheet indices of a cover of the base by images of sheets with a partition of unity. -/
theorem exists_isHeight [T2Space X] [ParacompactSpace X] (hp : IsAddQuotientCoveringMap p ℤ) :
    ∃ h : E → ℝ, IsHeight h := by
  classical
  -- a sheet over every point of the base
  have hsheet : ∀ b : X, ∃ U : Set E, IsSheet U ∧ b ∈ p '' U := fun b => by
    obtain ⟨e, rfl⟩ := hp.surjective b
    obtain ⟨U, hU, heU⟩ := exists_isSheet hp e
    exact ⟨U, hU, e, heU, rfl⟩
  choose U hU hbU using hsheet
  have hopen : ∀ b, IsOpen (p '' U b) := fun b => hp.isOpenQuotientMap.isOpenMap _ (hU b).1
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun b => p '' U b) hopen
    (fun b _ => mem_iUnion.mpr ⟨b, hbU b⟩)
  have hpc : Continuous p := hp.continuous
  have hmap : ∀ x : E, p ((1 : ℤ) +ᵥ x) = p x := fun x => hp.map_vadd 1
  -- the terms of the sum
  let f : X → E → ℝ := fun b x => ρ b (p x) * (translateIndex (U b) x : ℝ)
  have hzero : ∀ b x, p x ∉ p '' U b → ∀ᶠ y in 𝓝 x, ρ b (p y) = 0 := fun b x hx => by
    have h1 : p x ∉ tsupport (ρ b) := fun h => hx (hρ b h)
    exact hpc.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp h1)
  have hfc : ∀ b, Continuous (f b) := fun b => by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : p x ∈ p '' U b
    · have h1 : ContinuousAt (fun y : E => (translateIndex (U b) y : ℝ)) x :=
        (continuousAt_const (y := (translateIndex (U b) x : ℝ))).congr
          (((hU b).eventually_translateIndex_eq hp hx).mono fun y hy => by simp only [hy])
      exact ((ρ b).continuous.continuousAt.comp hpc.continuousAt).mul h1
    · have h0 : f b =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        (hzero b x hx).mono fun y hy => by simp only [f, hy, zero_mul]
      exact (continuousAt_const (y := (0 : ℝ))).congr h0.symm
  have hlf : LocallyFinite fun b => Function.support (f b) :=
    (ρ.locallyFinite.preimage_continuous hpc).subset fun b x hx => by
      simp only [Function.mem_support, f] at hx
      exact Function.mem_support.mpr (left_ne_zero_of_mul hx)
  refine ⟨fun x => ∑ᶠ b, f b x, continuous_finsum hfc hlf, fun x => ?_⟩
  have hfin : (Function.support fun b => ρ b (p x)).Finite := ρ.locallyFinite.point_finite (p x)
  have hfin' : (Function.support fun b => f b x).Finite :=
    hfin.subset fun b hb => left_ne_zero_of_mul hb
  have hterm : ∀ b, f b ((1 : ℤ) +ᵥ x) = f b x + ρ b (p x) := fun b => by
    simp only [f, hmap]
    by_cases hx : p x ∈ p '' U b
    · rw [(hU b).translateIndex_one_vadd hp hx]
      push_cast
      ring
    · have h0 : ρ b (p x) = 0 := (hzero b x hx).self_of_nhds
      simp [h0]
  calc ∑ᶠ b, f b ((1 : ℤ) +ᵥ x) = ∑ᶠ b, (f b x + ρ b (p x)) := finsum_congr hterm
    _ = ∑ᶠ b, f b x + ∑ᶠ b, ρ b (p x) := finsum_add_distrib hfin' hfin
    _ = ∑ᶠ b, f b x + 1 := by rw [ρ.sum_eq_one (mem_univ (p x))]

/-! ### Properness over the product of the base and the line -/

section Proper

variable {h : E → ℝ}

/-- The covering map and a height function together form a proper map from the total space to
the product of the base and the real line. -/
theorem IsHeight.isProperMap_prodMk (hp : IsAddQuotientCoveringMap p ℤ) (hh : IsHeight h) :
    IsProperMap fun x : E => (p x, h x) := by
  rw [isProperMap_iff_ultrafilter]
  refine ⟨hp.continuous.prodMk hh.continuous, ?_⟩
  rintro 𝒰 ⟨b, r⟩ hlim
  have hlim1 : Tendsto p 𝒰 (𝓝 b) := (continuous_fst.tendsto (b, r)).comp hlim
  have hlim2 : Tendsto h 𝒰 (𝓝 r) := (continuous_snd.tendsto (b, r)).comp hlim
  obtain ⟨e, rfl⟩ := hp.surjective b
  obtain ⟨U, hU, heU⟩ := exists_isSheet hp e
  -- the translate of a point into the sheet tends to `e`
  have hs : Tendsto (fun x : E => (-translateIndex U x) +ᵥ x) 𝒰 (𝓝 e) := by
    refine tendsto_nhds.mpr fun N hN heN => ?_
    have hpV : p '' (N ∩ U) ∈ 𝓝 (p e) :=
      (hp.isOpenQuotientMap.isOpenMap _ (hN.inter hU.1)).mem_nhds ⟨e, ⟨heN, heU⟩, rfl⟩
    filter_upwards [hlim1 hpV] with x hx
    obtain ⟨v, ⟨hvN, hvU⟩, hvx⟩ := hx
    obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.mp hvx.symm
    show (-translateIndex U (g +ᵥ v)) +ᵥ (g +ᵥ v) ∈ N
    rw [hU.translateIndex_vadd hvU, ← add_vadd, neg_add_cancel, zero_vadd]
    exact hvN
  have hx : ∀ x : E, h x = h ((-translateIndex U x) +ᵥ x) + translateIndex U x := fun x => by
    rw [← hh.map_vadd, ← add_vadd, add_neg_cancel, zero_vadd]
  -- the sheet index converges, so it is eventually constant
  have hidx : Tendsto (fun x : E => (translateIndex U x : ℝ)) 𝒰 (𝓝 (r - h e)) := by
    refine (hlim2.sub (hh.continuous.continuousAt.tendsto.comp hs)).congr fun x => ?_
    simp only [Function.comp_apply]
    rw [hx x]
    ring
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : ℤ, (g₀ : ℝ) = r - h e :=
    Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto hidx
      (Eventually.of_forall fun x => ⟨_, rfl⟩)
  have hev : ∀ᶠ x in (𝒰 : Filter E), translateIndex U x = g₀ := by
    rw [← hg₀] at hidx
    have h1 : Tendsto (translateIndex U) 𝒰 (𝓝 g₀) :=
      Int.isClosedEmbedding_coe_real.isEmbedding.isInducing.tendsto_nhds_iff.mpr hidx
    rw [nhds_discrete, tendsto_pure] at h1
    exact h1
  refine ⟨g₀ +ᵥ e, ?_, ?_⟩
  · rw [Prod.mk.injEq]
    exact ⟨hp.map_vadd g₀, by rw [hh.map_vadd, hg₀]; ring⟩
  · have hlim' : Tendsto (fun x : E => g₀ +ᵥ ((-translateIndex U x) +ᵥ x)) 𝒰 (𝓝 (g₀ +ᵥ e)) :=
      ((hp.toContinuousConstVAdd.continuous_const_vadd g₀).tendsto e).comp hs
    have h2 : Tendsto id (𝒰 : Filter E) (𝓝 (g₀ +ᵥ e)) :=
      hlim'.congr' (hev.mono fun x hx => by
        simp only [hx, ← add_vadd, add_neg_cancel, zero_vadd, id])
    exact h2

/-- The part of the total space over a compact subset of the base on which a height function
takes values in a closed interval is compact. -/
theorem IsHeight.isCompact_preimage_inter (hp : IsAddQuotientCoveringMap p ℤ) (hh : IsHeight h)
    {C : Set X} (hC : IsCompact C) (a b : ℝ) : IsCompact (p ⁻¹' C ∩ h ⁻¹' Icc a b) :=
  (hh.isProperMap_prodMk hp).isCompact_preimage (hC.prod isCompact_Icc)

end Proper

end CyclicCovering
