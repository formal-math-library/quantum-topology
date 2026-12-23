/-
The degrees of a circle-valued function along the two curves of a clasp in the standard model
of a graph clasper.
-/
import Canon.Lemmas.Clasper.CoreWindingSlots
import Canon.Lemmas.Clasper.NodeSweep
import Canon.Lemmas.Clasper.NodeWinding
import Canon.Lemmas.Clasper.TubeCap

/-!
# Degrees along the curves of a clasp

Let a circle-valued function on the standard model be continuous off the cores.  If its degree
along the inner parallel at a slot is `0`, then so is its degree along the meridian of the
clasped solid torus at that slot.  For a node the function is first capped at the cores of the
other two slots, which the sweep of the clasp crosses; this changes neither of the two degrees,
as the three cores are pairwise unlinked.

## Main results

* `Clasper.degree_eq_zero_of_clasp`: the degrees along the two curves of a clasp.
* `Clasper.degree_eq_zero_of_node`: the same at a node.
-/

open Set
open scoped Real

noncomputable section

namespace Clasper

/-- The open cylinder of height `2` and radius `3` of the standard model. -/
def modelCylinder : Set (ℝ × ℂ) := {p | |p.1| < 1 ∧ ‖p.2‖ < 3}

/-- The core of the standard solid torus at a slot. -/
def coreAtSlot (k : Fin 3) : Set (ℝ × ℂ) := range fun t : ℝ => slotRot k (stdTube (t, 0))

/-- The core clasped with that at a slot, seen in the model of one constituent. -/
def flipCore (m : Fin 3) : Set (ℝ × ℂ) :=
  range fun t : ℝ => slotRot m (stdFlip false (stdTube (t, 0)))

/-- The cores clasped with those at the three slots, seen in the model of one constituent. -/
def flipCores : Set (ℝ × ℂ) := ⋃ m : Fin 3, flipCore m

/-- Two free homotopic closed curves in a set on which a circle-valued function is continuous
give the same degree. -/
theorem degree_eq_of_continuousOn_family {X : Type*} [TopologicalSpace X] {g : X → Circle}
    {S : Set X} (hg : ContinuousOn g S) {H : unitInterval × Circle → X} (hH : Continuous H)
    (hS : ∀ p, H p ∈ S) {f₀ f₁ : C(Circle, Circle)} (h₀ : ∀ z, f₀ z = g (H (0, z)))
    (h₁ : ∀ z, f₁ z = g (H (1, z))) : Circle.degree f₀ = Circle.degree f₁ :=
  Circle.degree_eq_of_homotopic ⟨{
    toFun := fun p => g (H p)
    continuous_toFun := hg.comp_continuous hH hS
    map_zero_left := fun z => (h₀ z).symm
    map_one_left := fun z => (h₁ z).symm }⟩

/-- The two symmetries of the band, applied in turn, reverse the core. -/
theorem stdFlip_true_stdFlip_false_core (t : ℝ) :
    stdFlip true (stdFlip false (stdTube (t, 0))) = stdTube (-t, 0) := by
  obtain ⟨a1, a2, a3⟩ := stdTube_coords t 0
  obtain ⟨b1, b2, b3⟩ := stdTube_coords (-t) 0
  have h26 : (26 / 5 : ℂ) = ((26 / 5 : ℝ) : ℂ) := by norm_num
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;>
    simp only [stdFlip, Bool.false_eq_true, if_false, if_true, map_sub, h26, Complex.conj_ofReal,
      Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, a1, a2, a3, b1, b2, b3, Real.cos_neg, Real.sin_neg, Complex.zero_re,
      Complex.zero_im, mul_neg] <;>
    ring

/-- A clasped core seen through either symmetry of the band is a clasped core. -/
theorem slotRot_stdFlip_stdTube_mem_flipCore (k : Fin 3) (b : Bool) (t : ℝ) :
    slotRot k (stdFlip b (stdTube (t, 0))) ∈ flipCore k := by
  cases b
  · exact ⟨t, rfl⟩
  · refine ⟨-t, congrArg (slotRot k) ?_⟩
    have h := congrArg (stdFlip true) (stdFlip_true_stdFlip_false_core (-t))
    rw [stdFlip_stdFlip, neg_neg] at h
    exact h

/-- A point near the vertical line over `1`, rotated to a slot, is not on a clasped core at
another slot. -/
theorem slotRot_ne_slotRot_stdFlip_core {j m : Fin 3} (h : j ≠ m) {p : ℝ × ℂ}
    (hp : ‖p.2 - 1‖ ≤ 41 / 20) (t : ℝ) :
    slotRot m p ≠ slotRot j (stdFlip false (stdTube (t, 0))) := by
  intro e
  have h1 : slotDir j * (stdFlip false (stdTube (t, 0))).2 =
      slotDir m * (((1 : ℝ) : ℂ) + (p.2 - 1)) := by
    rw [Complex.ofReal_one, add_sub_cancel]
    exact (congrArg Prod.snd e).symm
  have h2 := re_le_of_slotDir_mul_eq h h1
  have h3 : (stdFlip false (stdTube (t, 0))).2.re = 21 / 5 - 2 * Real.cos t := by
    rw [stdFlip_false_apply, stdTube_zero_snd]
    simp [Complex.exp_ofReal_mul_I_re]
    ring
  rw [h3] at h2
  linarith [Real.cos_le_one t]

/-- The standard solid torus at a slot does not meet the clasped cores. -/
theorem slotRot_stdTube_notMem_flipCores (m : Fin 3) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    slotRot m (stdTube (t, w)) ∉ flipCores := by
  rintro h
  obtain ⟨j, t', e⟩ := mem_iUnion.1 h
  by_cases hj : j = m
  · subst hj
    exact stdTube_ne_stdFlip_stdTube false t t' (hw.trans one_le_two) (by simp)
      (slotRot_injective j e).symm
  · exact slotRot_ne_slotRot_stdFlip_core hj (stdTube_bounds t hw).2 t' e.symm

/-- The sweep of the clasp at a slot, seen through a symmetry of the band, meets neither the
core at that slot nor the clasped cores. -/
theorem slotRot_stdFlip_claspChamber_notMem {p : ℝ × ℂ} (hp : p ∈ claspChamber) (k : Fin 3)
    (b : Bool) : slotRot k (stdFlip b p) ∉ coreAtSlot k ∪ flipCores := by
  rintro (⟨t, e⟩ | h)
  · have h1 := norm_stdFlip_snd_sub_one b p
    rw [← slotRot_injective k e, norm_stdTube_snd_sub_one t (by simp)] at h1
    simp at h1
    linarith [hp.1]
  · obtain ⟨m, t, e⟩ := mem_iUnion.1 h
    by_cases hm : m = k
    · subst hm
      have h1 : p = stdFlip b (stdFlip false (stdTube (t, 0))) := by
        rw [slotRot_injective m e, stdFlip_stdFlip]
      cases b
      · exact hp.2 t (by rwa [stdFlip_stdFlip] at h1)
      · exact hp.2 (-t) (h1.trans (stdFlip_true_stdFlip_false_core t))
    · refine slotRot_ne_slotRot_stdFlip_core hm ?_ t e.symm
      rw [norm_stdFlip_snd_sub_one]
      linarith [hp.1]

/-- The sweep of the clasp at a slot, seen through a symmetry of the band, stays in the
cylinder. -/
theorem slotRot_stdFlip_claspChamber_mem {p : ℝ × ℂ} (hp : p ∈ claspChamber) (hh : |p.1| < 1)
    (k : Fin 3) (b : Bool) : slotRot k (stdFlip b p) ∈ modelCylinder := by
  refine ⟨by cases b <;> simpa [stdFlip, slotRot] using hh, ?_⟩
  show ‖slotDir k * (stdFlip b p).2‖ < 3
  rw [norm_mul, norm_slotDir, one_mul]
  calc ‖(stdFlip b p).2‖ = ‖(stdFlip b p).2 - 1 + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖(stdFlip b p).2 - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ < 3 := by
      rw [norm_one, norm_stdFlip_snd_sub_one]
      linarith [hp.1]

/-- **The two curves of a clasp.**  Let `g` be continuous on the cylinder without the core at
the slot `k` and without the clasped cores.  If `g` has degree `0` along the inner parallel at
the slot `k`, it has degree `0` along the meridian of the clasped solid torus. -/
theorem degree_eq_zero_of_clasp {g : ℝ × ℂ → Circle} {k : Fin 3} (b : Bool)
    (hg : ContinuousOn g (modelCylinder \ (coreAtSlot k ∪ flipCores))) {par mer : C(Circle, Circle)}
    (hpar : ∀ z : Circle, par z = g (slotRot k (stdTube ((z : ℂ).arg, -1))))
    (hmer : ∀ z : Circle, mer z = g (slotRot k (stdFlip b (stdTube (0, z)))))
    (h : Circle.degree par = 0) : Circle.degree mer = 0 := by
  let ι : C(Circle, Circle) := if b then ⟨fun z => z ^ (-1 : ℤ), continuous_zpow (-1)⟩
    else ContinuousMap.id Circle
  let ι' : C(Circle, Circle) := if b then ContinuousMap.id Circle
    else ⟨fun z => z ^ (-1 : ℤ), continuous_zpow (-1)⟩
  let H : unitInterval × Circle → ℝ × ℂ := fun p =>
    slotRot k (stdFlip b (claspSweep ((p.1 : ℝ), (ι p.2 : ℂ))))
  have hH : Continuous H :=
    (contDiff_slotRot k).continuous.comp ((continuous_stdFlip b).comp
      (continuous_claspSweep.comp (by fun_prop)))
  have hS : ∀ p, H p ∈ modelCylinder \ (coreAtSlot k ∪ flipCores) := fun p => by
    have hn := Circle.norm_coe (ι p.2)
    exact ⟨slotRot_stdFlip_claspChamber_mem (claspSweep_mem_claspChamber p.1.2 hn)
        ((abs_claspSweep_fst_le p.1.2 hn).trans_lt (by norm_num)) k b,
      slotRot_stdFlip_claspChamber_notMem (claspSweep_mem_claspChamber p.1.2 hn) k b⟩
  have h₀ : ∀ z, par z = g (H (0, z)) := fun z => by
    rw [hpar]
    cases b
    · simp [H, ι, claspSweep_zero (Circle.norm_coe z), stdFlip_stdFlip]
    · simp only [H, ι, if_true, ContinuousMap.coe_mk, zpow_neg_one, Circle.coe_inv_eq_conj,
        Set.Icc.coe_zero, stdFlip_true_claspSweep_zero_conj (Circle.norm_coe z)]
  have h₁ : ∀ z, (mer.comp ι') z = g (H (1, z)) := fun z => by
    rw [ContinuousMap.comp_apply, hmer]
    cases b
    · simp [H, ι, ι', claspSweep_one (Circle.norm_coe z)]
    · simp [H, ι, ι', claspSweep_one (z := (z : ℂ)⁻¹)
        (by rw [norm_inv, Circle.norm_coe, inv_one])]
  have e := degree_eq_of_continuousOn_family hg hH hS h₀ h₁
  rw [h, Circle.degree_comp] at e
  cases b <;> simp only [ι', Bool.false_eq_true, if_false, if_true, Circle.degree_zpow,
    Circle.degree_id] at e <;> omega

/-- The winding function of a core has degree `0` along the inner parallel at another slot. -/
theorem degree_coreWinding_slotRot_inner_parallel {n : Fin 3} (hn : n ≠ 0)
    (f : C(Circle, Circle))
    (hf : ∀ z : Circle, f z = coreWinding (slotRot n (stdTube ((z : ℂ).arg, -1)))) :
    Circle.degree f = 0 := by
  have hH : Continuous fun x : ℝ × Circle =>
      slotRot n (stdTube ((x.2 : ℂ).arg, ((2 * x.1 - 1 : ℝ) : ℂ))) :=
    (contDiff_slotRot n).continuous.comp'
      (continuous_stdTube_arg continuous_snd (by fun_prop))
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ (z : Circle) (t : ℝ),
      slotRot n (stdTube ((z : ℂ).arg, ((2 * u - 1 : ℝ) : ℂ))) ≠ stdTube (t, 0) := by
    intro u hu z t e
    rw [← slotRot_zero_apply (stdTube (t, 0))] at e
    refine slotRot_stdTube_ne_of_ne hn _ _ ?_ (by simp) e
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hu.1, hu.2]
  let g : C(Circle, Circle) := ⟨fun z => coreWinding (slotRot n (stdTube ((z : ℂ).arg, 1))),
    continuous_coreWinding_comp ((contDiff_slotRot n).continuous.comp'
      (continuous_stdTube_arg continuous_id continuous_const))
      fun z t => by
        have h := hne 1 ⟨zero_le_one, le_rfl⟩ z t
        norm_num at h
        exact h⟩
  rw [degree_coreWinding_eq_of_family hH hne f g (fun z => by simp [hf])
    (fun z => by norm_num [g])]
  exact degree_coreWinding_slotRot_parallel hn g fun z => rfl

/-- The meridian of the clasped solid torus at another slot is outside the winding disc. -/
theorem lt_norm_slotRot_stdFlip_meridian {n : Fin 3} (hn : n ≠ 0) (b : Bool) {z : ℂ}
    (hz : ‖z‖ ≤ 1) : 41 / 20 < ‖(slotRot n (stdFlip b (stdTube (0, z)))).2 - 1‖ := by
  have hre := (abs_le.1 ((Complex.abs_re_le_norm z).trans hz)).2
  obtain ⟨-, a2, a3⟩ := stdTube_coords 0 z
  simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero] at a2 a3
  have hd := slotDir_re_of_ne_zero hn
  have e : ((slotRot n (stdFlip b (stdTube (0, z)))).2 - 1).re =
      -(26 / 5 - (1 + (2 + z.re / 20))) / 2 - 1 := by
    cases b <;> simp [slotRot, stdFlip, a2, a3, hd] <;> ring
  have h := Complex.abs_re_le_norm ((slotRot n (stdFlip b (stdTube (0, z)))).2 - 1)
  rw [e, abs_of_neg (by linarith)] at h
  linarith

/-- A function continuous on a set without the core at a slot is, after multiplication by a
power of the winding function of the core and a change inside the solid torus at the slot,
continuous on the set. -/
theorem exists_cap_slotRot {g : ℝ × ℂ → Circle} {U : Set (ℝ × ℂ)} (m : Fin 3)
    (hg : ContinuousOn g (U \ coreAtSlot m))
    (hU : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → slotRot m (stdTube (t, w)) ∈ U) :
    ∃ (a : ℤ) (g' : ℝ × ℂ → Circle), ContinuousOn g' U ∧
      ∀ p, (∀ (t : ℝ) (w : ℂ), ‖w‖ < 1 → p ≠ slotRot m (stdTube (t, w))) →
        g' p = g p * coreWinding (slotRot (-m) p) ^ a := by
  have hback : ∀ q, slotRot (-m) (slotRot m q) = q := fun q => by
    rw [slotRot_slotRot, neg_add_cancel, slotRot_zero_apply]
  have hforth : ∀ p, slotRot m (slotRot (-m) p) = p := fun p => by
    rw [slotRot_slotRot, add_neg_cancel, slotRot_zero_apply]
  have hc : Continuous fun v : Circle => slotRot m (stdTube (0, (v : ℂ))) :=
    (contDiff_slotRot m).continuous.comp (contDiff_stdTube.continuous.comp (by fun_prop))
  have hne : ∀ (v : Circle) (t : ℝ), stdTube (0, (v : ℂ)) ≠ stdTube (t, 0) := fun v t e => by
    have hre : -40 < (v : ℂ).re := by
      linarith [(abs_le.1 ((Complex.abs_re_le_norm (v : ℂ)).trans (Circle.norm_coe v).le)).1]
    exact v.coe_ne_zero (exists_int_of_stdTube_eq hre (by simp) e).1
  let m₀ : C(Circle, Circle) := ⟨fun v => g (slotRot m (stdTube (0, (v : ℂ)))),
    hg.comp_continuous hc fun v => ⟨hU _ _ (Circle.norm_coe v).le, by
      rintro ⟨t, e⟩; exact hne v t (slotRot_injective m e).symm⟩⟩
  let m₁ : C(Circle, Circle) := ⟨fun v => coreWinding (stdTube (0, (v : ℂ))),
    continuous_coreWinding_comp (contDiff_stdTube.continuous.comp (by fun_prop)) hne⟩
  have hd₁ : Circle.degree m₁ = 1 :=
    degree_coreWinding_meridian one_pos le_rfl _ fun z => by simp [m₁]
  set a := -Circle.degree m₀
  obtain ⟨G, hG, hGeq⟩ := exists_cap_stdTube
    (g := fun q => g (slotRot m q) * coreWinding q ^ a) (U := slotRot m ⁻¹' U)
    (((hg.comp (contDiff_slotRot m).continuous.continuousOn fun q hq => ⟨hq.1, by
      rintro ⟨t, e⟩; exact hq.2 ⟨t, slotRot_injective m e⟩⟩)).mul
      ((continuous_zpow a).comp_continuousOn
        (continuousOn_coreWinding.mono fun q hq t e => hq.2 ⟨t, e.symm⟩)))
    one_pos one_le_two hU fun f hf => by
      have h := Circle.degree_zpow_mul_zpow m₀ m₁ 1 a
      rw [hd₁, show (1 : ℤ) * Circle.degree m₀ + a * 1 = 0 by simp [a]] at h
      rw [← h]
      congr 1
      ext v
      simp [hf, m₀, m₁]
  refine ⟨a, fun p => G (slotRot (-m) p),
    hG.comp (contDiff_slotRot (-m)).continuous.continuousOn
      (fun p hp => by show slotRot m _ ∈ U; rwa [hforth]), fun p hp => ?_⟩
  show G (slotRot (-m) p) = _
  rw [hGeq _ fun t w hw e => hp t w hw (by rw [← e, hforth]), hforth]

/-- A point of the inner parallel at a slot is outside the solid torus at another slot, and a
point of the meridian of the clasped solid torus too. -/
theorem clasp_ends_ne_slotRot_stdTube {k m : Fin 3} (h : k ≠ m) (b : Bool) (z : Circle) :
    (∀ (t : ℝ) (w : ℂ), ‖w‖ < 1 →
      slotRot k (stdTube ((z : ℂ).arg, -1)) ≠ slotRot m (stdTube (t, w))) ∧
    ∀ (t : ℝ) (w : ℂ), ‖w‖ < 1 →
      slotRot k (stdFlip b (stdTube (0, z))) ≠ slotRot m (stdTube (t, w)) := by
  refine ⟨fun t w hw => slotRot_stdTube_ne_of_ne h _ t (by simp) (hw.le.trans one_le_two),
    fun t w hw e => ?_⟩
  have h1 : slotRot (k - m) (stdFlip b (stdTube (0, (z : ℂ)))) = stdTube (t, w) :=
    slotRot_injective m (by rw [slotRot_slotRot, add_sub_cancel, e])
  have h2 := lt_norm_slotRot_stdFlip_meridian (sub_ne_zero.2 h) b (Circle.norm_coe z).le
  rw [h1] at h2
  linarith [(stdTube_bounds t hw.le).2]

/-- **The clasp at a node.**  Let `g` be continuous on the domain of the star chart of a node
without the cores at the slots and without the clasped cores.  If `g` has degree `0` along the
inner parallel at a slot, it has degree `0` along the meridian of the clasped solid torus. -/
theorem degree_eq_zero_of_node {g : ℝ × ℂ → Circle} {k : Fin 3} (b : Bool)
    (hg : ContinuousOn g (nodeDomain \ ((⋃ m, coreAtSlot m) ∪ flipCores)))
    {par mer : C(Circle, Circle)}
    (hpar : ∀ z : Circle, par z = g (slotRot k (stdTube ((z : ℂ).arg, -1))))
    (hmer : ∀ z : Circle, mer z = g (slotRot k (stdFlip b (stdTube (0, z)))))
    (h : Circle.degree par = 0) : Circle.degree mer = 0 := by
  obtain ⟨h1, h2, h12, hall⟩ : k ≠ k + 1 ∧ k ≠ k + 2 ∧ k + 1 ≠ k + 2 ∧
      ∀ m, m = k ∨ m = k + 1 ∨ m = k + 2 :=
    (by decide : ∀ j : Fin 3, j ≠ j + 1 ∧ j ≠ j + 2 ∧ j + 1 ≠ j + 2 ∧
      ∀ m, m = j ∨ m = j + 1 ∨ m = j + 2) k
  -- the solid torus at a slot lies in the domain and off the other cores
  have htube : ∀ (m : Fin 3) (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
      slotRot m (stdTube (t, w)) ∈ nodeDomain ∧ slotRot m (stdTube (t, w)) ∉ flipCores ∧
      ∀ j ≠ m, slotRot m (stdTube (t, w)) ∉ coreAtSlot j := by
    refine fun m t w hw => ⟨slotRot_stdTube_mem_chartDomain_of_norm_le_two
      (nl := 0) (nd := 0) (nn := 1) (Sum.inr (Sum.inr (0, m))) t (hw.trans one_le_two),
      slotRot_stdTube_notMem_flipCores m t hw, ?_⟩
    rintro j hj ⟨t', e⟩
    exact slotRot_stdTube_ne_of_ne hj t' t (by simp) (hw.trans one_le_two) e
  obtain ⟨a, g₁, hg₁, hg₁e⟩ := exists_cap_slotRot (g := g)
    (U := nodeDomain \ (coreAtSlot k ∪ coreAtSlot (k + 2) ∪ flipCores)) (k + 1)
    (hg.mono fun p hp => ⟨hp.1.1, by
      rintro (hc | hc)
      · obtain ⟨m, hm⟩ := mem_iUnion.1 hc
        rcases hall m with rfl | rfl | rfl
        · exact hp.1.2 (Or.inl (Or.inl hm))
        · exact hp.2 hm
        · exact hp.1.2 (Or.inl (Or.inr hm))
      · exact hp.1.2 (Or.inr hc)⟩)
    fun t w hw => ⟨(htube _ t w hw).1, by
      rintro ((hc | hc) | hc)
      · exact (htube _ t w hw).2.2 k h1 hc
      · exact (htube _ t w hw).2.2 _ h12.symm hc
      · exact (htube _ t w hw).2.1 hc⟩
  obtain ⟨a', g₂, hg₂, hg₂e⟩ := exists_cap_slotRot (g := g₁)
    (U := nodeDomain \ (coreAtSlot k ∪ flipCores)) (k + 2)
    (hg₁.mono fun p hp => ⟨hp.1.1, by
      rintro ((hc | hc) | hc)
      exacts [hp.1.2 (Or.inl hc), hp.2 hc, hp.1.2 (Or.inr hc)]⟩)
    fun t w hw => ⟨(htube _ t w hw).1, by
      rintro (hc | hc)
      · exact (htube _ t w hw).2.2 k h2 hc
      · exact (htube _ t w hw).2.1 hc⟩
  let P : Circle → ℝ × ℂ := fun z => slotRot k (stdTube ((z : ℂ).arg, -1))
  have hP : Continuous P :=
    (contDiff_slotRot k).continuous.comp' (continuous_stdTube_arg continuous_id continuous_const)
  have hPD : ∀ z, P z ∈ modelCylinder \ (coreAtSlot k ∪ flipCores) := fun z => by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact (stdTube_bounds (z : ℂ).arg (w := -1) (by simp)).1.trans_lt (by norm_num)
    · show ‖slotDir k * (stdTube ((z : ℂ).arg, -1)).2‖ < 3
      rw [norm_mul, norm_slotDir, one_mul]
      calc ‖(stdTube ((z : ℂ).arg, -1)).2‖
          = ‖(stdTube ((z : ℂ).arg, -1)).2 - 1 + 1‖ := by rw [sub_add_cancel]
        _ ≤ ‖(stdTube ((z : ℂ).arg, -1)).2 - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ < 3 := by
          rw [norm_stdTube_snd_sub_one _ (by simp), norm_one]
          norm_num
    · rintro (⟨t, e⟩ | e)
      · have := (exists_int_of_stdTube_eq (by simp) (by simp) (slotRot_injective k e)).1
        simp at this
      · exact slotRot_stdTube_notMem_flipCores k _ (by simp) e
  have hg₂' : ContinuousOn g₂ (modelCylinder \ (coreAtSlot k ∪ flipCores)) :=
    hg₂.mono fun p hp => ⟨Or.inl hp.1, hp.2⟩
  -- the winding functions along the parallel
  have hw : ∀ m, k ≠ m → ∃ c : C(Circle, Circle),
      (∀ z, c z = coreWinding (slotRot (-m) (P z))) ∧ Circle.degree c = 0 := by
    intro m hm
    have e : ∀ z : Circle, slotRot (-m) (P z) = slotRot (k - m) (stdTube ((z : ℂ).arg, -1)) :=
      fun z => by simp only [P]; rw [slotRot_slotRot, neg_add_eq_sub]
    refine ⟨⟨fun z => coreWinding (slotRot (-m) (P z)), continuous_coreWinding_comp
      ((contDiff_slotRot (-m)).continuous.comp hP) fun z t => ?_⟩, fun z => rfl, ?_⟩
    · rw [e, ← slotRot_zero_apply (stdTube (t, 0))]
      exact slotRot_stdTube_ne_of_ne (w := -1) (w' := 0) (sub_ne_zero.2 hm) _ _ (by simp) (by simp)
    · exact degree_coreWinding_slotRot_inner_parallel (sub_ne_zero.2 hm) _ fun z => by
        show coreWinding _ = _
        rw [e]
  obtain ⟨c₁, hc₁, hd₁⟩ := hw _ h1
  obtain ⟨c₂, hc₂, hd₂⟩ := hw _ h2
  let par' : C(Circle, Circle) := ⟨fun z => g₂ (P z), hg₂'.comp_continuous hP hPD⟩
  have hpar' : Circle.degree par' = 0 := by
    let q : C(Circle, Circle) := ⟨fun z => c₁ z ^ a * c₂ z ^ a', by fun_prop⟩
    have hq : Circle.degree q = 0 := by
      rw [Circle.degree_zpow_mul_zpow, hd₁, hd₂]
      ring
    have e := Circle.degree_zpow_mul_zpow par q 1 1
    rw [h, hq] at e
    simp only [mul_zero, add_zero] at e
    rw [← e]
    congr 1
    ext z
    have hne := fun m (hm : k ≠ m) => (clasp_ends_ne_slotRot_stdTube (m := m) hm b z).1
    simp [par', q, P, hg₂e _ (hne _ h2), hg₁e _ (hne _ h1), hpar, hc₁, hc₂, mul_assoc]
  refine degree_eq_zero_of_clasp b hg₂' (fun z => rfl) (fun z => ?_) hpar'
  have hne := fun m (hm : k ≠ m) => (clasp_ends_ne_slotRot_stdTube (m := m) hm b z).2
  have hone : ∀ m, k ≠ m →
      coreWinding (slotRot (-m) (slotRot k (stdFlip b (stdTube (0, (z : ℂ)))))) = 1 := by
    intro m hm
    refine coreWinding_eq_one fun hc => ?_
    have := lt_norm_slotRot_stdFlip_meridian (sub_ne_zero.2 hm) b (Circle.norm_coe z).le
    rw [slotRot_slotRot, neg_add_eq_sub] at hc
    linarith [hc.1]
  rw [hmer, hg₂e _ (hne _ h2), hg₁e _ (hne _ h1), hone _ h1, hone _ h2]
  simp

end Clasper
