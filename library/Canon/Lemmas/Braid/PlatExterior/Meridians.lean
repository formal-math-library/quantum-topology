/-
Meridians of the cores of a plat in the exterior of the empty word.
-/
import Canon.Lemmas.Braid.PlatExterior.Lower
import Canon.Lemmas.SingularHomology.CircleDegree
import Canon.Lemmas.Topology.TorusWinding
import Mathlib.RingTheory.FiniteType

/-!
# Meridians of the cores

Every core of the exterior of the empty word has a direction map to the circle on the space
without the cores.  A small round circle about a place has degree one for the core of a free end
or of the right end of a pair at this place, degree minus one for the left end, and zero for all
other cores.  So the degrees give an isomorphism from the first homology of the lower half onto
the functions on the cores.

## Main definitions

* `Braid.PlatExterior.coreDegrees`: the degrees of the direction maps.
* `Braid.PlatExterior.colour`: their values on the circle about a place.

## Main results

* `Braid.PlatExterior.coreDegrees_circle`: the values.
* `Braid.PlatExterior.bijective_coreDegrees`: the isomorphism.
-/

noncomputable section

open Set Filter Topology CategoryTheory AlgebraicTopology SingularHomology

namespace Braid

namespace PlatExterior

open Straighten

variable {m r : ℕ}

/-- The first homology of the circle in whole numbers. -/
abbrev circleDegreeEquiv : integralH1 Circle ≃ₗ[ℤ] ℤ :=
  Hurewicz.circleHomologyOneEquiv (A₀ := intCoeff) ULift.moduleEquiv

/-- The class of the circle. -/
def circleClass : integralH1 Circle :=
  circleDegreeEquiv.symm 1

/-- The colours of the cores at a place. -/
def colour (m r k : ℕ) : Fin m ⊕ Fin r → ℤ
  | .inl a => if k = a.val then 1 else 0
  | .inr i => if k = m + 2 * i.val + 1 then 1 else if k = m + 2 * i.val then -1 else 0

/-- The coordinates about a core in the planes across it. -/
def coreArg (m r : ℕ) : Fin m ⊕ Fin r → ℂ × ℝ → ℂ
  | .inl a, q => q.1 - (a.val : ℂ)
  | .inr i, q => ⟨loopRadius m i q - 1 / 2, q.1.im⟩

/-- Space without the cores. -/
def offCores (m r : ℕ) : Set (ℂ × ℝ) :=
  {q | ∀ j, coreArg m r j q ≠ 0}

/-- The coordinates about a core are continuous. -/
theorem continuous_coreArg (j : Fin m ⊕ Fin r) : Continuous (coreArg m r j) := by
  rcases j with a | i
  · exact continuous_fst.sub continuous_const
  · refine Complex.equivRealProdCLM.symm.continuous.comp
      (show Continuous fun q : ℂ × ℝ => (loopRadius m i q - 1 / 2, q.1.im) from ?_)
    unfold loopRadius
    fun_prop

/-- The direction about a core. -/
def coreMap (m r : ℕ) (j : Fin m ⊕ Fin r) : C(↥(offCores m r), Circle) :=
  ⟨fun q => TorusWinding.nrm (coreArg m r j q),
    TorusWinding.continuous_nrm_comp ((continuous_coreArg j).comp continuous_subtype_val)
      fun q => q.2 j⟩

/-- The degrees of the directions about the cores. -/
def coreDegrees (m r : ℕ) : integralH1 ↥(offCores m r) →ₗ[ℤ] (Fin m ⊕ Fin r → ℤ) :=
  LinearMap.pi fun j => circleDegreeEquiv.toLinearMap ∘ₗ integralH1.map (coreMap m r j)

/-- A rotated power map of the circle has the degree of its power. -/
theorem circleDegree_map_eq {f : C(Circle, Circle)} (ζ : Circle) (n : ℤ)
    (h : ∀ u, f u = ζ * u ^ n) : circleDegreeEquiv (integralH1.map f circleClass) = n := by
  have hH : f.Homotopic (Circle.zpowMap n) := by
    refine ContinuousMap.Homotopic.symm ⟨
      { toFun := fun x => Circle.exp ((x.1 : ℝ) * Complex.arg ζ) * Circle.zpowMap n x.2
        continuous_toFun := by fun_prop
        map_zero_left := fun u => by simp
        map_one_left := fun u => by simp [Circle.zpowMap, h] }⟩
  rw [integralH1.map_eq_of_homotopic hH]
  have h1 := Hurewicz.circleHomologyOneEquiv_map_zpowMap (B₀ := intCoeff) ULift.moduleEquiv n
    circleClass
  rw [show Hurewicz.circleHomologyOneEquiv (A₀ := intCoeff) ULift.moduleEquiv circleClass =
      (1 : ℤ) from
    circleDegreeEquiv.apply_symm_apply 1, mul_one] at h1
  exact h1

/-- A direction whose real part keeps its sign has degree zero. -/
theorem circleDegree_map_eq_zero {f : C(Circle, Circle)} {w : Circle → ℂ} (hw : Continuous w)
    {s : ℝ} (hs : ∀ u, 0 < s * (w u).re) (h : ∀ u, f u = TorusWinding.nrm (w u)) :
    circleDegreeEquiv (integralH1.map f circleClass) = 0 := by
  have hs0 : 0 < s * s := mul_self_pos.2 fun h0 => by
    have := hs 1
    rw [h0, zero_mul] at this
    exact lt_irrefl 0 this
  have hpos : ∀ x : unitInterval × Circle,
      0 < s * ((1 - (x.1 : ℝ)) • w x.2 + (x.1 : ℝ) • (s : ℂ)).re := fun x => by
    have h0 := x.1.2.1
    have h1 := x.1.2.2
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
    rcases h0.eq_or_lt with e | e
    · rw [← e]
      simpa using hs x.2
    · nlinarith [mul_pos e hs0, hs x.2]
  have hne : ∀ x : unitInterval × Circle,
      (1 - (x.1 : ℝ)) • w x.2 + (x.1 : ℝ) • (s : ℂ) ≠ 0 := fun x e => by
    have := hpos x
    rw [e, Complex.zero_re, mul_zero] at this
    exact lt_irrefl 0 this
  have hH : f.Homotopic (ContinuousMap.const Circle (TorusWinding.nrm s)) :=
    ⟨{ toFun := fun x => TorusWinding.nrm ((1 - (x.1 : ℝ)) • w x.2 + (x.1 : ℝ) • (s : ℂ))
       continuous_toFun := TorusWinding.continuous_nrm_comp (by fun_prop) hne
       map_zero_left := fun u => by simp [h]
       map_one_left := fun u => by simp }⟩
  rw [integralH1.map_eq_zero_of_homotopic_const hH, LinearMap.zero_apply, map_zero]

/-- The degrees of a round circle about a place. -/
theorem coreDegrees_circle {k : ℕ} (hk : k < m + 2 * r) {c : ℂ} (hc : c ≠ 0) (hc' : ‖c‖ < 1 / 2)
    {z : ℝ} (hz : |z| ≤ 1) (γ : C(Circle, ↥(offCores m r)))
    (hγ : ∀ u : Circle, (γ u : ℂ × ℝ) = ((k : ℂ) + c * u, z)) :
    coreDegrees m r (integralH1.map γ circleClass) = colour m r k := by
  funext j
  show circleDegreeEquiv (integralH1.map (coreMap m r j) (integralH1.map γ circleClass)) = _
  rw [← integralH1.map_comp_apply]
  have hval : ∀ u, (coreMap m r j).comp γ u =
      TorusWinding.nrm (coreArg m r j ((k : ℂ) + c * u, z)) := fun u => by
    rw [← hγ]
    rfl
  have hre : ∀ u : Circle, |(c * u).re| < 1 / 2 := fun u => by
    refine lt_of_le_of_lt (Complex.abs_re_le_norm _) ?_
    rwa [norm_mul, Circle.norm_coe, mul_one]
  have hρ : ∀ (i : ℕ) (u : Circle), loopRadius m i ((k : ℂ) + c * u, z) =
      |(k : ℝ) - pairCentre m i + (c * u).re| := fun i u => by
    rw [loopRadius_of_abs_le hz]
    simp only [Complex.add_re, Complex.natCast_re]
    ring_nf
  have hu : ∀ u : Circle, TorusWinding.nrm (u : ℂ) = u := fun u => by
    apply Subtype.ext
    rw [TorusWinding.coe_nrm (Circle.coe_ne_zero u), Circle.norm_coe]
    simp
  rcases j with a | i
  · simp only [colour]
    rcases eq_or_ne k a.val with rfl | hne
    · rw [if_pos rfl]
      refine circleDegree_map_eq (TorusWinding.nrm c) 1 fun u => ?_
      rw [hval, zpow_one, coreArg, add_sub_cancel_left,
        TorusWinding.nrm_mul hc (Circle.coe_ne_zero u), hu]
    · rw [if_neg hne]
      refine circleDegree_map_eq_zero (w := fun u : Circle => (k : ℂ) + c * u - (a.val : ℂ))
        (by fun_prop) (s := (k : ℝ) - a.val) (fun u => ?_) hval
      have h1 := abs_lt.1 (hre u)
      simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re]
      rcases Nat.lt_or_gt_of_ne hne with g | g
      · have : (k : ℝ) + 1 ≤ a.val := by exact_mod_cast g
        nlinarith
      · have : (a.val : ℝ) + 1 ≤ k := by exact_mod_cast g
        nlinarith
  · simp only [colour]
    by_cases hR : k = m + 2 * i.val + 1
    · rw [if_pos hR]
      refine circleDegree_map_eq (TorusWinding.nrm c) 1 fun u => ?_
      have h1 := abs_lt.1 (hre u)
      have hk' : (k : ℝ) = pairCentre m i + 1 / 2 := by rw [hR, pairCentre]; push_cast; ring
      rw [hval, zpow_one, show coreArg m r (.inr i) ((k : ℂ) + c * u, z) = c * u from
        Complex.ext (by
          simp only [coreArg, hρ]
          rw [hk', abs_of_pos (by linarith)]
          ring) (by simp [coreArg]),
        TorusWinding.nrm_mul hc (Circle.coe_ne_zero u), hu]
    rw [if_neg hR]
    by_cases hL : k = m + 2 * i.val
    · rw [if_pos hL]
      refine circleDegree_map_eq (TorusWinding.nrm (-1) * (TorusWinding.nrm c)⁻¹) (-1) fun u => ?_
      have h1 := abs_lt.1 (hre u)
      have hk' : (k : ℝ) = pairCentre m i - 1 / 2 := by rw [hL, pairCentre]; push_cast; ring
      rw [hval, show coreArg m r (.inr i) ((k : ℂ) + c * u, z) =
          -1 * (starRingEnd ℂ) (c * u) from
        Complex.ext (by
          simp only [coreArg, hρ]
          rw [hk', abs_of_neg (by linarith)]
          simp only [neg_one_mul, Complex.neg_re, Complex.conj_re]
          ring) (by simp [coreArg]; ring),
        TorusWinding.nrm_mul (by norm_num)
          ((map_ne_zero _).2 (mul_ne_zero hc (Circle.coe_ne_zero u))),
        TorusWinding.nrm_conj (mul_ne_zero hc (Circle.coe_ne_zero u)),
        TorusWinding.nrm_mul hc (Circle.coe_ne_zero u), hu, mul_inv, zpow_neg_one, mul_assoc]
    · rw [if_neg hL]
      refine circleDegree_map_eq_zero
        (w := fun u : Circle => coreArg m r (.inr i) ((k : ℂ) + c * u, z))
        ((continuous_coreArg _).comp (by fun_prop)) (s := 1) (fun u => ?_) hval
      have h1 := abs_lt.1 (hre u)
      simp only [coreArg, hρ, one_mul, sub_pos]
      have h2 : 3 / 2 ≤ |(k : ℝ) - pairCentre m i| := by
        rw [pairCentre, le_abs]
        rcases Nat.lt_or_gt_of_ne hL with g | g
        · have g' : ((k + 1 : ℕ) : ℝ) ≤ ((m + 2 * i.val : ℕ) : ℝ) := Nat.cast_le.2 g
          push_cast at g'
          exact Or.inr (by linarith)
        · have g' : ((m + 2 * i.val + 2 : ℕ) : ℝ) ≤ k := Nat.cast_le.2 (by omega)
          push_cast at g'
          exact Or.inl (by linarith)
      have h3 := abs_sub_abs_le_abs_sub ((k : ℝ) - pairCentre m i) (-(c * u).re)
      rw [sub_neg_eq_add, abs_neg] at h3
      linarith [hre u]

/-- A point of a round circle of radius `1 / 6` about a place. -/
def meridianPoint (k : ℕ) (u : Circle) : ℂ × ℝ :=
  ((k : ℂ) + (1 / 6 : ℂ) * u, 0)

/-- The round circle about a place as a loop in a set. -/
def meridian {S : Set (ℂ × ℝ)} (k : ℕ) (h : ∀ u, meridianPoint k u ∈ S) : C(Circle, ↥S) :=
  ⟨fun u => ⟨meridianPoint k u, h u⟩, by unfold meridianPoint; fun_prop⟩

/-- The lower half avoids the cores. -/
theorem lower_subset_offCores : lower m r ⊆ offCores m r := by
  intro q hq j hj
  obtain ⟨-, h1, h2⟩ := mem_lower_iff.1 hq
  rcases j with a | i
  · have hre := congrArg Complex.re hj
    have him := congrArg Complex.im hj
    simp [coreArg] at hre him
    have := h1 a
    rw [hre, him] at this
    norm_num at this
  · have hre := congrArg Complex.re hj
    have him := congrArg Complex.im hj
    simp only [coreArg, Complex.zero_re, Complex.zero_im] at hre him
    have := h2 i
    rw [hre, him] at this
    norm_num at this

/-- Inclusion of a subspace on first homology. -/
abbrev inclH1 {S T : Set (ℂ × ℝ)} (h : S ⊆ T) : integralH1 ↥S →ₗ[ℤ] integralH1 ↥T :=
  integralH1.map ⟨Set.inclusion h, continuous_inclusion h⟩

/-- The inclusion carries a round circle to itself. -/
theorem inclH1_meridian {S T : Set (ℂ × ℝ)} (h : S ⊆ T) {k : ℕ}
    (hk : ∀ u, meridianPoint k u ∈ S) :
    inclH1 h (integralH1.map (meridian k hk) circleClass) =
      integralH1.map (meridian k fun u => h (hk u)) circleClass := by
  rw [inclH1, ← integralH1.map_comp_apply]
  rfl

/-- The degrees of the round circle about a place in a set without cores. -/
theorem coreDegrees_meridian {S : Set (ℂ × ℝ)} (hS : S ⊆ offCores m r) {k : ℕ}
    (hk : k < m + 2 * r) (h : ∀ u, meridianPoint k u ∈ S) :
    coreDegrees m r (inclH1 hS (integralH1.map (meridian k h) circleClass)) = colour m r k := by
  rw [inclH1_meridian]
  exact coreDegrees_circle hk (c := 1 / 6) (by norm_num) (by norm_num) (z := 0) (by norm_num) _
    fun u => rfl

/-- Every core has a place with the colour one at this core and zero at the others. -/
theorem exists_colour_eq_single (j : Fin m ⊕ Fin r) :
    ∃ k < m + 2 * r, colour m r k = Pi.single j 1 := by
  rcases j with a | i
  · refine ⟨a.val, by omega, funext fun j => ?_⟩
    rcases j with b | i
    · simp [colour, Pi.single_apply, Fin.ext_iff, eq_comm]
    · have := a.isLt
      simp only [colour, Pi.single_apply, reduceCtorEq, if_false]
      rw [if_neg (by omega), if_neg (by omega)]
  · refine ⟨m + 2 * i.val + 1, by omega, funext fun j => ?_⟩
    rcases j with b | i'
    · have := b.isLt
      simp only [colour, Pi.single_apply, reduceCtorEq, if_false]
      rw [if_neg (by omega)]
    · simp only [colour, Pi.single_apply, Sum.inr.injEq, Fin.ext_iff]
      split_ifs <;> omega

/-- The colours at the two places of a pair are opposite. -/
theorem colour_pairPartner {p : ℕ} (h : m ≤ p) :
    colour m r (pairPartner m p) = -colour m r p := by
  funext j
  rcases j with a | i
  · have := a.isLt
    have := le_pairPartner_iff.2 h
    simp only [colour, Pi.neg_apply]
    rw [if_neg (by omega), if_neg (by omega), neg_zero]
  · simp only [colour, Pi.neg_apply, pairPartner]
    split_ifs <;> omega

/-- A set without cores that contains the round circles and whose first homology embeds into the
functions on the cores has these functions as its first homology. -/
theorem bijective_coreDegrees {S : Set (ℂ × ℝ)} (hS : S ⊆ offCores m r)
    (hk : ∀ k < m + 2 * r, ∀ u, meridianPoint k u ∈ S)
    {f : integralH1 ↥S →ₗ[ℤ] (Fin m ⊕ Fin r → ℤ)} (hf : Function.Injective f) :
    Function.Bijective ((coreDegrees m r).comp (inclH1 hS)) := by
  classical
  set D := (coreDegrees m r).comp (inclH1 hS)
  have hunit : ∀ j, Pi.single j (1 : ℤ) ∈ LinearMap.range D := by
    intro j
    obtain ⟨k, hkM, hkj⟩ := exists_colour_eq_single (m := m) (r := r) j
    exact ⟨integralH1.map (meridian k (hk k hkM)) circleClass,
      (coreDegrees_meridian hS hkM _).trans hkj⟩
  have hsurj : Function.Surjective D := by
    rw [← LinearMap.range_eq_top, Submodule.eq_top_iff']
    intro x
    rw [pi_eq_sum_univ' x]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hunit j)
  exact ⟨OrzechProperty.injective_of_surjective_of_injective f D hf hsurj, hsurj⟩

/-- Between the levels `-1` and `1` the interior does not depend on the pairing. -/
theorem mem_openStraight_iff_unpaired {q : ℂ × ℝ} (hq : |q.2| < 1) :
    q ∈ openStraight m r ↔ q ∈ openStraight (m + 2 * r) 0 := by
  rw [mem_openStraight_iff, mem_openStraight_iff]
  suffices h : straight m r =ᶠ[𝓝 q] straight (m + 2 * r) 0 from
    ⟨fun h' => mem_of_superset (inter_mem h' h) fun p hp => hp.2.mp hp.1,
      fun h' => mem_of_superset (inter_mem h' h) fun p hp => hp.2.mpr hp.1⟩
  filter_upwards [(isOpen_lt continuous_snd.abs continuous_const).mem_nhds hq] with p hp
  change (p ∈ straight m r) = (p ∈ straight (m + 2 * r) 0)
  rw [straight_iff_slice (le_of_lt hp), straight_iff_slice (le_of_lt hp)]
  simp

/-- The round circles lie in the lower half. -/
theorem meridianPoint_mem_lower {k : ℕ} (hk : k < m + 2 * r) (u : Circle) :
    meridianPoint k u ∈ lower m r := by
  refine ⟨(mem_openStraight_iff_unpaired (by simp [meridianPoint])).2 ?_,
    by simp [meridianPoint]⟩
  suffices meridianPoint k u ∈ lower (m + 2 * r) 0 from this.1
  have hk' : (k : ℝ) + 1 ≤ ((m + 2 * r : ℕ) : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hsq : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe u
    rw [Complex.normSq_apply] at this
    linarith
  have h1 := abs_le.1 (show |(u : ℂ).re| ≤ 1 by rw [← sq_le_one_iff_abs_le_one]; nlinarith)
  have h2 := abs_le.1 (show |(u : ℂ).im| ≤ 1 by rw [← sq_le_one_iff_abs_le_one]; nlinarith)
  have hx : (meridianPoint k u).1.re = k + (u : ℂ).re / 6 := by simp [meridianPoint]; ring
  have hy : (meridianPoint k u).1.im = (u : ℂ).im / 6 := by simp [meridianPoint]; ring
  refine mem_lower_iff.2 ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, fun j => ?_, fun i => i.elim0⟩
  · rw [hx]; linarith
  · rw [hx, mul_zero, add_zero]; linarith
  · rw [hy]; linarith
  · rw [hy]; linarith
  · norm_num [meridianPoint]
  · norm_num [meridianPoint]
  · rw [hx, hy]
    rcases Nat.lt_trichotomy k j.val with g | g | g
    · have : (k : ℝ) + 1 ≤ j.val := by exact_mod_cast g
      nlinarith
    · rw [g]
      nlinarith
    · have : (j.val : ℝ) + 1 ≤ k := by exact_mod_cast g
      nlinarith

end PlatExterior

end Braid
