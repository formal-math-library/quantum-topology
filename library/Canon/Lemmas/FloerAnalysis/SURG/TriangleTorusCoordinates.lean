/-
The coordinates of the torus in which the middle curve is straight.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleTransverse

/-!
# Squeezed coordinates of the torus

Squeezing both coordinates of the torus carries the bands of width `3/8` about the axes into the
cross of width `3 ε / 8`.  In the squeezed coordinates the meridian, the middle curve and the
longitude are the straight lines of `TorusModel`, with `c = 3/10`: all their points lie in the
bands, and off the bands one leaves the inner cross.

## Main definitions

* `FloerAnalysis.Surgery.squeezePair`: the squeeze in both coordinates.
* `FloerAnalysis.Surgery.TriangleFrame.squeezedTorus`: the coordinates.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.squeezedTorus_mem_meridianSystem_iff`,
  `squeezedTorus_mem_middleSystem_iff`, `squeezedTorus_mem_longitudeSystem_iff`: the three
  families in these coordinates.
* `FloerAnalysis.Surgery.TriangleFrame.squeezedTorus_pos`: they are positive.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold Manifold3

noncomputable section

namespace FloerAnalysis.Surgery

variable {ε : ℝ}

/-- The squeeze in both coordinates. -/
def squeezePair (ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (squeeze (1 / 8) ε p.1, squeeze (1 / 8) ε p.2)

/-- The squeeze fixes the integers. -/
theorem squeeze_intCast (m : ℤ) : squeeze (1 / 8) ε m = m := by
  rw [squeeze_of_abs_le (by norm_num) (by norm_num) (m := m) (by norm_num)]
  ring

/-- Next to the integers the squeeze is a homothety. -/
theorem squeeze_eighth_of_abs_lt {s : ℝ} {m : ℤ} (h : |s - m| < 3 / 8) :
    squeeze (1 / 8) ε s = m + ε * (s - m) :=
  squeeze_of_abs_le (by norm_num) (by norm_num) (by linarith)

/-- The squeeze carries the bands into the thin cross. -/
theorem squeezePair_mem_cross (hε : 0 < ε) {r : ℝ} (hr : 3 / 8 * ε ≤ r) {p : ℝ × ℝ}
    (hp : p ∈ TorusModel.bands (1 / 8)) : squeezePair ε p ∈ cross r := by
  have key : ∀ (x : ℝ) (m : ℤ), |x - m| < 1 / 2 - 1 / 8 → |squeeze (1 / 8) ε x - m| < r := by
    intro x m hx
    rw [squeeze_eighth_of_abs_lt (m := m) (by linarith), add_sub_cancel_left, abs_mul, abs_of_pos hε]
    nlinarith
  rw [mem_cross]
  rcases hp with ⟨m, hm⟩ | ⟨m, hm⟩
  exacts [Or.inl ⟨m, key _ m hm⟩, Or.inr ⟨m, key _ m hm⟩]

/-- The squeeze keeps a point with an integer coordinate in every cross. -/
theorem squeezePair_mem_cross_of_intCast {r : ℝ} (hr : 0 < r) {p : ℝ × ℝ}
    (hp : (∃ m : ℤ, p.1 = m) ∨ ∃ m : ℤ, p.2 = m) : squeezePair ε p ∈ cross r := by
  rw [mem_cross]
  rcases hp with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact Or.inl ⟨m, by simp only [squeezePair, hm, squeeze_intCast]; simpa using hr⟩
  · exact Or.inr ⟨m, by simp only [squeezePair, hm, squeeze_intCast]; simpa using hr⟩

/-- The lines of the model lie in the bands. -/
theorem mem_bands_of_mem_curves {p : ℝ × ℝ} (hp : p ∈ TorusModel.curves (3 / 10)) :
    p ∈ TorusModel.bands (1 / 8) := by
  obtain ⟨m, hm | hm | hm⟩ := hp
  · exact Or.inl ⟨m, by rw [hm, sub_self, abs_zero]; norm_num⟩
  · exact Or.inr ⟨m, by rw [hm, sub_self, abs_zero]; norm_num⟩
  · by_contra hn
    simp only [TorusModel.bands, mem_union, mem_ofPred_eq, not_or, not_exists, not_lt] at hn
    obtain ⟨h1, h2⟩ := hn
    have far : ∀ x : ℝ, (∀ k : ℤ, 1 / 2 - 1 / 8 ≤ |x - k|) → |x - ⌊x⌋ - 1 / 2| ≤ 1 / 8 :=
      fun x hx => by
      have a := hx ⌊x⌋
      have b := hx (⌊x⌋ + 1)
      have p := Int.floor_le x
      have q := Int.lt_floor_add_one x
      push_cast at b
      rw [abs_of_nonneg (by linarith)] at a
      rw [abs_of_nonpos (by linarith)] at b
      rw [abs_le]
      constructor <;> linarith
    have a := abs_le.1 (far _ h1)
    have b := abs_le.1 (far _ h2)
    set k := m - ⌊p.1⌋ - ⌊p.2⌋ with hk
    have hk' : (k : ℝ) = m - ⌊p.1⌋ - ⌊p.2⌋ := by rw [hk]; push_cast; ring
    rcases le_or_gt k 0 with hk0 | hk0
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      linarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      linarith

/-- The squeeze in both coordinates is smooth. -/
theorem contDiff_squeezePair : ContDiff ℝ ∞ (squeezePair ε) :=
  ((contDiff_squeeze (by norm_num) (by norm_num)).comp contDiff_fst).prodMk
    ((contDiff_squeeze (by norm_num) (by norm_num)).comp contDiff_snd)

/-- The derivative of the squeeze in both coordinates. -/
theorem hasFDerivAt_squeezePair (p : ℝ × ℝ) :
    HasFDerivAt (squeezePair ε)
      ((deriv (squeeze (1 / 8) ε) p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (deriv (squeeze (1 / 8) ε) p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have hd : ∀ s, HasDerivAt (squeeze (1 / 8) ε) (deriv (squeeze (1 / 8) ε) s) s := fun s =>
    ((contDiff_squeeze (by norm_num) (by norm_num)).differentiable (by simp) s).hasDerivAt
  exact ((hd p.1).comp_hasFDerivAt p hasFDerivAt_fst).prodMk
    ((hd p.2).comp_hasFDerivAt p hasFDerivAt_snd)

namespace TriangleFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)

/-- The squeezed coordinates of the torus. -/
def squeezedTorus (ε : ℝ) (p : ℝ × ℝ) : S :=
  F.torus (squeezePair ε p)

/-- They are periodic. -/
theorem squeezedTorus_periodic (p : ℝ × ℝ) (m n : ℤ) :
    F.squeezedTorus ε (p.1 + m, p.2 + n) = F.squeezedTorus ε p := by
  simp only [squeezedTorus, squeezePair, squeeze_add_intCast]
  exact F.torus_periodic (squeeze (1 / 8) ε p.1, squeeze (1 / 8) ε p.2) m n

/-- Where the squeeze lands in the cross only translations identify points. -/
theorem squeezedTorus_injective (hε : 0 < ε) (hε' : ε ≤ 1) {p q : ℝ × ℝ}
    (hp : squeezePair ε p ∈ cross F.radius) (hq : squeezePair ε q ∈ cross F.radius)
    (h : F.squeezedTorus ε p = F.squeezedTorus ε q) :
    (∃ m : ℤ, p.1 - q.1 = m) ∧ ∃ n : ℤ, p.2 - q.2 = n := by
  have key : ∀ {x y : ℝ}, (∃ m : ℤ, squeeze (1 / 8) ε x - squeeze (1 / 8) ε y = m) →
      ∃ m : ℤ, x - y = m := fun {x y} ⟨m, hm⟩ => by
    refine ⟨m, sub_eq_iff_eq_add'.2
      ((strictMono_squeeze (η := 1 / 8) (by norm_num) (by norm_num) hε hε').injective ?_)⟩
    rw [squeeze_add_intCast]
    linarith
  exact (F.torus_injective _ hp _ hq h).imp key key

/-- The special points in the squeezed coordinates. -/
theorem squeezedTorus_zero_zero : F.squeezedTorus ε (0, 0) = F.torus (0, 0) := by
  have := squeeze_intCast (ε := ε) 0
  simp_all [squeezedTorus, squeezePair]

/-- The top of the first map in the squeezed coordinates. -/
theorem squeezedTorus_first : F.squeezedTorus ε (0, 3 / 10) = F.torus (0, 3 / 10 * ε) := by
  have h0 := squeeze_intCast (ε := ε) 0
  push_cast at h0
  rw [squeezedTorus, squeezePair, h0,
    squeeze_eighth_of_abs_lt (m := 0) (by norm_num [abs_lt])]
  push_cast
  ring_nf

/-- The top of the second map in the squeezed coordinates. -/
theorem squeezedTorus_second : F.squeezedTorus ε (3 / 10, 0) = F.torus (3 / 10 * ε, 0) := by
  have h0 := squeeze_intCast (ε := ε) 0
  push_cast at h0
  rw [squeezedTorus, squeezePair, h0,
    squeeze_eighth_of_abs_lt (m := 0) (by norm_num [abs_lt])]
  push_cast
  ring_nf

/-- The squeezed coordinates miss the strips of the tunnels where they land in the cross. -/
theorem band_ne_squeezedTorus (i : Fin t) {x : ℝ × ℝ} (hx : |x.2| < 1) {p : ℝ × ℝ}
    (hp : squeezePair ε p ∈ cross F.radius) : F.band i x ≠ F.squeezedTorus ε p :=
  F.band_ne_torus i x hx _ hp

/-- **The meridian** is the lines `u = m`. -/
theorem squeezedTorus_mem_meridianSystem_iff (hε : 0 < ε) (hε' : ε ≤ 1) {p : ℝ × ℝ}
    (hp : squeezePair ε p ∈ cross F.radius) :
    F.squeezedTorus ε p ∈ circleSet F.meridianSystem ↔ ∃ m : ℤ, p.1 = m := by
  rw [circleSet_meridianSystem]
  constructor
  · rintro (h | ⟨v, hv⟩)
    · obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
      exact absurd hs (F.band_ne_squeezedTorus i (by simp) hp)
    · obtain ⟨⟨m, hm⟩, -⟩ := F.torus_injective _ hp _ (F.meridian_mem_cross v) hv.symm
      refine ⟨m, (strictMono_squeeze (η := 1 / 8) (by norm_num) (by norm_num) hε hε').injective ?_⟩
      rw [squeeze_intCast]
      simpa [squeezePair] using hm
  · rintro ⟨m, hm⟩
    refine Or.inr ⟨squeeze (1 / 8) ε p.2, ?_⟩
    show F.torus (0, squeeze (1 / 8) ε p.2) = F.torus (squeezePair ε p)
    rw [← F.torus_periodic ((0 : ℝ), squeeze (1 / 8) ε p.2) m 0]
    simp only [squeezePair, hm, squeeze_intCast]
    simp

/-- **The longitude** is the lines `v = m`. -/
theorem squeezedTorus_mem_longitudeSystem_iff (hε : 0 < ε) (hε' : ε < 1 / 2) {p : ℝ × ℝ}
    (hp : squeezePair ε p ∈ cross F.radius) :
    F.squeezedTorus ε p ∈ circleSet (F.longitudeSystem ε) ↔ ∃ m : ℤ, p.2 = m := by
  rw [circleSet_longitudeSystem]
  constructor
  · rintro (h | ⟨u, hu⟩)
    · obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
      exact absurd hs (F.band_ne_squeezedTorus i (abs_longitudeGraph_lt hε hε' s) hp)
    · obtain ⟨-, m, hm⟩ := F.torus_injective _ hp _ (F.longitude_mem_cross u) hu.symm
      refine ⟨m, (strictMono_squeeze (η := 1 / 8) (by norm_num) (by norm_num) hε (by linarith)).injective ?_⟩
      rw [squeeze_intCast]
      simpa [squeezePair] using hm
  · rintro ⟨m, hm⟩
    refine Or.inr ⟨squeeze (1 / 8) ε p.1, ?_⟩
    show F.torus (squeeze (1 / 8) ε p.1, 0) = F.torus (squeezePair ε p)
    rw [← F.torus_periodic (squeeze (1 / 8) ε p.1, (0 : ℝ)) 0 m]
    simp only [squeezePair, hm, squeeze_intCast]
    simp

/-- **The middle curve** is the lines `u + v = 3 / 10 + m`. -/
theorem squeezedTorus_mem_middleSystem_iff (hε : 0 < ε) (hε' : ε ≤ 1) (hr : ε ≤ F.radius)
    {p : ℝ × ℝ} (hp : squeezePair ε p ∈ cross F.radius) :
    F.squeezedTorus ε p ∈ circleSet (F.middleSystem hε hε') ↔
      ∃ m : ℤ, p.1 + p.2 = 3 / 10 + m := by
  have hη : (0 : ℝ) < 1 / 8 := by norm_num
  have hη' : (1 / 8 : ℝ) < 1 / 2 := by norm_num
  rw [squeezedTorus, (F.torus_mem_middleSystem_iff hε hε' hr hp).1]
  have key : ∀ m : ℤ, (squeezePair ε p).2 = middleHeight hε hε' (squeezePair ε p).1 + m ↔
      p.1 + p.2 = 3 / 10 + m := fun m => by
    simp only [squeezePair, middleHeight, diagonalHeight_squeeze hη hη' hε hε', ←
      squeeze_add_intCast]
    rw [(strictMono_squeeze hη hη' hε hε').injective.eq_iff]
    constructor <;> intro h <;> linarith
  exact exists_congr key

/-- **Positive local coordinates** where they land in the cross. -/
theorem squeezedTorus_pos (hε : 0 < ε) (hε' : ε ≤ 1) {p : ℝ × ℝ}
    (hp : squeezePair ε p ∈ cross F.radius) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (F.squeezedTorus ε) p ∧
      0 < signedArea (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (F.squeezedTorus ε) p ((1 : ℝ), (0 : ℝ)))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (F.squeezedTorus ε) p ((0 : ℝ), (1 : ℝ))) := by
  set a := deriv (squeeze (1 / 8) ε) p.1
  set b := deriv (squeeze (1 / 8) ε) p.2
  have ha : 0 < a := hε.trans_le (le_deriv_squeeze (by norm_num) (by norm_num) hε' _)
  have hb : 0 < b := hε.trans_le (le_deriv_squeeze (by norm_num) (by norm_num) hε' _)
  have hd := hasFDerivAt_squeezePair (ε := ε) p
  have hA : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (squeezePair ε) p := by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun y => contDiff_squeezePair.contMDiff y) ?_
    rw [mfderiv_eq_fderiv, hd.fderiv]
    have hL : Bijective ⇑((a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (b • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
      refine ⟨fun x y hxy => ?_, fun y => ⟨(a⁻¹ * y.1, b⁻¹ * y.2), ?_⟩⟩
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy
        exact Prod.ext (mul_left_cancel₀ ha.ne' h1) (mul_left_cancel₀ hb.ne' h2)
      · show (a * (a⁻¹ * y.1), b * (b⁻¹ * y.2)) = y
        simp [ha.ne', hb.ne']
    exact hL
  have hT := F.torus_isLocalDiffeomorphAt _ hp
  refine ⟨IsLocalDiffeomorphAt.comp (hf := hA) (g := F.torus) (hg := hT), ?_⟩
  have hm : ∀ v : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (F.squeezedTorus ε) p v =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) F.torus (squeezePair ε p) (a * v.1, b * v.2) := fun v => by
    rw [show F.squeezedTorus ε = F.torus ∘ squeezePair ε from rfl,
      mfderiv_comp p (hT.mdifferentiableAt (by simp)) hd.hasMFDerivAt.mdifferentiableAt,
      hd.hasMFDerivAt.mfderiv]
    rfl
  set L : ℝ × ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) F.torus (squeezePair ε p)
  rw [hm, hm]
  show 0 < signedArea (L (a * 1, b * 0)) (L (a * 0, b * 1))
  rw [Isotopy.signedArea_map]
  exact mul_pos (by simpa using mul_pos ha hb) (F.torus_pos _ hp)

end TriangleFrame

end FloerAnalysis.Surgery
