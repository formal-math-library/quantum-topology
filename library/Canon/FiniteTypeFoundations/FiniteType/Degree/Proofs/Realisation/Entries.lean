/-
The linking of the leaves of a factorisation through the standard pairs.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Realisation.Independence
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.BracketSurgery
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LeafData
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkingInvariance
import Canon.Lemmas.FiniteTypeFoundations.Topology.TangleHomology

/-!
# Linking of leaves

A cobordism through which surgeries along flat models factor maps into the complement of each
core, carrying the meridians and longitudes of its handles to meridians and parallels of leaves.
Where these classes are independent, the classes of parallels give its linking matrix.

## Main results

* `FiniteTypeFoundations.exists_leafCircle`, `FiniteTypeFoundations.exists_leafParam`: maps into
  the complement of a core.
* `FiniteTypeFoundations.circleClass_leafMeridian_eq_zero`: other meridians die there.
* `FiniteTypeFoundations.leafEntry_eq`: the entries of the linking matrix.
-/

open Set Clasper Metric
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g f k : ℕ} {M : Cobordism g f} {P : M.InteriorPiece}
  {J : Fin k → ℝ × ℂ → P.space.carrier}

/-- The meridian of a core misses it. -/
theorem leafMeridianMap_ne_leafCoreMap (z w : Circle) : leafMeridianMap z ≠ leafCoreMap w := by
  intro e
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  have hn := congrArg norm e₂
  simp only [leafMeridianMap, leafCoreMap, ContinuousMap.coe_mk, norm_mul, Circle.norm_coe,
    mul_one, Complex.norm_real, Real.norm_eq_abs] at e₁ e₂ hn
  have hz : (z : ℂ).im = 0 := by simpa using e₁
  have hzn : (z : ℂ).re * (z : ℂ).re = 1 := by
    have h : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
    simpa [hz] using h
  obtain ⟨hl, -⟩ := leafRadius_mem w
  have hre := congrArg Complex.re e₂
  have him := congrArg Complex.im e₂
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, zero_mul,
    sub_zero, add_zero] at hre him
  have hw : (w : ℂ).im = 0 := (mul_eq_zero.1 him.symm).resolve_left (by linarith)
  have hwn : (w : ℂ).re * (w : ℂ).re = 1 := by
    have h : (w : ℂ).re * (w : ℂ).re + (w : ℂ).im * (w : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
    simpa [hw] using h
  have hs : √(3 + (w : ℂ).re ^ 2) = 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) zero_le_two]
    nlinarith
  simp only [leafRadius, hs] at hre
  rcases mul_self_eq_one_iff.1 hzn with hz | hz <;> rcases mul_self_eq_one_iff.1 hwn with hw | hw <;>
    rw [hz, hw] at hre <;> norm_num at hre

/-- The parallel of a core misses it. -/
theorem leafParallelMap_ne_leafCoreMap (z w : Circle) : leafParallelMap z ≠ leafCoreMap w := by
  intro e
  have e₂ := (Prod.ext_iff.1 e).2
  have hn := congrArg norm e₂
  simp only [leafParallelMap, leafCoreMap, ContinuousMap.coe_mk, norm_mul, Circle.norm_coe,
    mul_one, Complex.norm_real, Real.norm_eq_abs] at e₂ hn
  obtain ⟨hz, -⟩ := leafRadius_mem z
  obtain ⟨hw, -⟩ := leafRadius_mem w
  rw [abs_of_nonneg (show (0 : ℝ) ≤ 101 / 100 by norm_num),
    abs_of_nonneg (show (0 : ℝ) ≤ leafRadius z by linarith),
    abs_of_nonneg (show (0 : ℝ) ≤ leafRadius w by linarith)] at hn
  rw [hn] at e₂
  obtain rfl : z = w :=
    Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith)) e₂)
  linarith

/-- A circle in the chart of a leaf, off the core of a leaf. -/
theorem exists_leafCircle (hJ : IsLeafModel P J) (s₀ s : Fin k × Fin 3) (q : C(Circle, ℝ × ℂ))
    (hq : ∀ z, q z ∈ leafDomain) (hne : s = s₀ → ∀ z w, q z ≠ leafCoreMap w) :
    ∃ γ : C(Circle, {y : M.carrier // y ∉ leafCore P J s₀}),
      ∀ z, (γ z).1 = leafPoint P J s (q z) := by
  have h : ∀ z, leafPoint P J s (q z) ∉ leafCore P J s₀ := by
    rintro z ⟨w, hw⟩
    obtain ⟨rfl, e⟩ := (hJ.leafPoint_eq_iff (leafCoreMap_mem_leafDomain w) (hq z)).1 hw
    exact hne rfl z w e.symm
  exact ⟨⟨fun z => ⟨_, h z⟩,
    ((hJ.continuousOn_leafPoint s).comp_continuous q.continuous hq).subtype_mk _⟩, fun z => rfl⟩

/-- The parametrisation of the boundary misses every core. -/
theorem exists_leafParam (P : M.InteriorPiece) (J : Fin k → ℝ × ℂ → P.space.carrier)
    (s : Fin k × Fin 3) :
    ∃ m : C(modelSurface g f, {y : M.carrier // y ∉ leafCore P J s}), ∀ x, (m x).1 = M.param x :=
  ⟨⟨fun x => ⟨M.param x, fun ⟨_, h⟩ => P.map_notMem_range _ ⟨x, h.symm⟩⟩,
    M.param.continuous.subtype_mk _⟩, fun _ => rfl⟩

/-- **The meridian of another core is null off a core.** -/
theorem circleClass_leafMeridian_eq_zero (hJ : IsLeafModel P J) {s₀ s : Fin k × Fin 3}
    (h : s ≠ s₀) (γ : C(Circle, {y : M.carrier // y ∉ leafCore P J s₀}))
    (hγ : ∀ z, (γ z).1 = leafPoint P J s (leafMeridianMap z)) : circleClass γ = 0 := by
  have hmem : ∀ w ∈ closedBall (0 : ℂ) 1,
      ((w.im / 50, ((-(1 + w.re / 50) : ℝ) : ℂ)) : ℝ × ℂ) ∈ leafDomain := by
    intro w hw
    rw [mem_closedBall_zero_iff] at hw
    have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
    have him := (Complex.abs_im_le_norm w).trans hw
    refine mem_leafDomain_of_near ?_ ?_ ?_
    · show |w.im / 50| < 1
      rw [abs_div]
      norm_num
      linarith
    · show 2 / 5 < ‖((-(1 + w.re / 50) : ℝ) : ℂ)‖
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
      linarith
    · show ‖((-(1 + w.re / 50) : ℝ) : ℂ) - 1‖ < 53 / 25
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
  have hoff : ∀ w : closedBall (0 : ℂ) 1,
      leafPoint P J s ((w : ℂ).im / 50, ((-(1 + (w : ℂ).re / 50) : ℝ) : ℂ)) ∉
        leafCore P J s₀ := by
    rintro w ⟨u, hu⟩
    exact h ((hJ.leafPoint_eq_iff (leafCoreMap_mem_leafDomain u) (hmem w w.2)).1 hu).1.symm
  let d : C(closedBall (0 : ℂ) 1, {y : M.carrier // y ∉ leafCore P J s₀}) :=
    ⟨fun w => ⟨_, hoff w⟩,
      ((hJ.continuousOn_leafPoint s).comp_continuous (by fun_prop) fun w : closedBall (0 : ℂ) 1 => hmem w.1 w.2).subtype_mk
        _⟩
  exact circleClass_eq_zero_of_disc γ d fun z => Subtype.ext (hγ z)

/-- **The entries of the linking matrix from the class of a parallel**: in the complement of the
core at `t` read the parallel of the leaf at `s`. -/
theorem leafEntry_eq (hJ : IsLeafModel P J) {R : Cobordism g (f + 3 * k)}
    {L : Matrix (ArcIndex g (f + 3 * k)) (ArcIndex g (f + 3 * k)) ℤ} (hL : R.IsLinkingMatrix L)
    {μ lam : Fin 3 → ℤˣ} {ν : Fin 3 → ℤ} {t : Fin k × Fin 3}
    {ι : C(R.carrier, {y : M.carrier // y ∉ leafCore P J t})}
    {m : C(modelSurface g f, {y : M.carrier // y ∉ leafCore P J t})}
    {γ₀ : C(Circle, {y : M.carrier // y ∉ leafCore P J t})}
    (hγ₀ : ∀ z, (γ₀ z).1 = leafPoint P J t (leafMeridianMap z))
    (harc : ∀ a, firstHomologyMap ι (R.meridianClass (leafArc (Sum.inl a))) =
      firstHomologyMap m (modelMeridian a))
    (hleaf : ∀ (v : Fin k) (i : Fin 3)
      (γm γp : C(Circle, {y : M.carrier // y ∉ leafCore P J t})),
      (∀ z, (γm z).1 = leafPoint P J (v, i) (leafMeridianMap z)) →
      (∀ z, (γp z).1 = leafPoint P J (v, i) (leafParallelMap z)) →
      firstHomologyMap ι (R.meridianClass (leafArc (Sum.inr (v, i + 1)))) =
          (μ i : ℤ) • circleClass γm ∧
        firstHomologyMap ι (R.longitudeClass (leafArc (Sum.inr (v, i + 1)))) =
          (lam i : ℤ) • circleClass γp + ν i • circleClass γm)
    (hind : ∀ (n : ArcIndex g f → ℤ) (j : ℤ),
      ∑ a, n a • firstHomologyMap m (modelMeridian a) + j • circleClass γ₀ = 0 → n = 0 ∧ j = 0)
    {s : Fin k × Fin 3} {γ : C(Circle, {y : M.carrier // y ∉ leafCore P J t})}
    (hγ : ∀ z, (γ z).1 = leafPoint P J s (leafParallelMap z)) {n : ArcIndex g f → ℤ} {j : ℤ}
    (h : circleClass γ = ∑ a, n a • firstHomologyMap m (modelMeridian a) + j • circleClass γ₀) :
    (∀ a, L (leafArc (Sum.inl a)) (leafArc (Sum.inr (s.1, s.2 + 1))) = lam s.2 * n a) ∧
      L (leafArc (Sum.inr (t.1, t.2 + 1))) (leafArc (Sum.inr (s.1, s.2 + 1))) =
        μ t.2 * (lam s.2 * j + if t = s then ν s.2 else 0) := by
  classical
  obtain ⟨T, -, hTR, hTL⟩ := hL
  let sh : Fin k × Fin 3 ≃ Fin k × Fin 3 :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.addRight (1 : Fin 3))
  have hcirc : ∀ u, ∃ γm γp : C(Circle, {y : M.carrier // y ∉ leafCore P J t}),
      (∀ z, (γm z).1 = leafPoint P J u (leafMeridianMap z)) ∧
        ∀ z, (γp z).1 = leafPoint P J u (leafParallelMap z) := fun u => by
    obtain ⟨γm, hm⟩ := exists_leafCircle hJ t u leafMeridianMap leafMeridianMap_mem_leafDomain
      fun _ => leafMeridianMap_ne_leafCoreMap
    obtain ⟨γp, hp⟩ := exists_leafCircle hJ t u leafParallelMap leafParallelMap_mem_leafDomain
      fun _ => leafParallelMap_ne_leafCoreMap
    exact ⟨γm, γp, hm, hp⟩
  have hmer : ∀ u, firstHomologyMap ι (R.meridianClass (leafArc (Sum.inr (sh u)))) =
      if u = t then (μ t.2 : ℤ) • circleClass γ₀ else 0 := fun u => by
    obtain ⟨γm, γp, hm, hp⟩ := hcirc u
    refine (hleaf u.1 u.2 γm γp hm hp).1.trans ?_
    split_ifs with e
    · subst e
      rw [show γm = γ₀ from ContinuousMap.ext fun z => Subtype.ext ((hm z).trans (hγ₀ z).symm)]
    · rw [circleClass_leafMeridian_eq_zero hJ e γm hm]
      exact zsmul_zero _
  obtain ⟨γm, -, hm, -⟩ := hcirc s
  have hlong := (hleaf s.1 s.2 γm γ hm hγ).2
  have hν : circleClass γm = (if t = s then (1 : ℤ) else 0) • circleClass γ₀ := by
    split_ifs with e
    · subst e
      rw [one_smul, show γm = γ₀ from ContinuousMap.ext fun z => Subtype.ext
        ((hm z).trans (hγ₀ z).symm)]
    · rw [zero_smul, circleClass_leafMeridian_eq_zero hJ (Ne.symm e) γm hm]
  rw [hTL.classes hTR, map_sum, ← Equiv.sum_comp leafArc, Fintype.sum_sum_type,
    ← Equiv.sum_comp sh, Finset.sum_eq_single t (fun u _ hu => by
      rw [map_zsmul, hmer, if_neg hu, zsmul_zero]) (by simp), map_zsmul, hmer, if_pos rfl, h, hν]
    at hlong
  simp only [map_zsmul, harc, zsmul_add, ← mul_zsmul] at hlong
  rw [show (lam s.2 : ℤ) • ∑ a, n a • firstHomologyMap m (modelMeridian a) =
      ∑ a, (lam s.2 : ℤ) • n a • firstHomologyMap m (modelMeridian a) from
    map_sum (zsmulAddGroupHom (α := firstHomology {y : M.carrier // y ∉ leafCore P J t})
      (lam s.2 : ℤ)) _ _] at hlong
  simp only [← mul_zsmul] at hlong
  obtain ⟨hn, hj⟩ := hind
    (fun a => L (leafArc (Sum.inl a)) (leafArc (Sum.inr (s.1, s.2 + 1))) - lam s.2 * n a)
    (L (leafArc (Sum.inr (sh t))) (leafArc (Sum.inr (s.1, s.2 + 1))) * μ t.2 -
      (lam s.2 * j + ν s.2 * if t = s then 1 else 0)) (by
    simp only [sub_zsmul, add_zsmul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [← sub_eq_zero] at hlong
    rw [← hlong]
    abel)
  refine ⟨fun a => sub_eq_zero.1 (congrFun hn a), ?_⟩
  rw [sub_eq_zero, mul_ite, mul_one, mul_zero] at hj
  rw [← hj, mul_left_comm, Int.units_coe_mul_self, mul_one]
  rfl

end FiniteTypeFoundations

end
