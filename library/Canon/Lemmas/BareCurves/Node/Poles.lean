/-
The velocities with which two families of curves branch off at one node.
-/
import Canon.Lemmas.BareCurves.Linear.Curve
import Canon.Lemmas.BareCurves.Node.SimplePoles

/-!
# The poles of the velocities at a node

Two families of curves that branch off at one node of a curve begin to move by fields with the same
poles, up to a factor: their difference is smooth, and it has one value at the node, up to tangent
vectors of the curve.

## Main definitions

* `BareCurves.HaveSamePoles`: fields with the same poles.

## Main results

* `BareCurves.Band.haveSamePoles`, `BareCurves.Hole.haveSamePoles`: the velocities at the two nodes.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} {i : M → X} {J₁ J₂ : ℝ → EndoField E X}
  {φ ψ : ℝ → X → Fin 3 → ℂ} {U V : Set (ℝ × X)}

section Curve

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T1Space S]

/-- The fields `n` and `n'` have the same poles at the points `P`, where the curve has one value: up
to a factor and tangent vectors of `u` they differ by a smooth field `w`, and `w` has one value at
`P`, up to tangent vectors of `u`, which is tangent to the threefold. -/
def HaveSamePoles (i : M → X) (u : S → X) (P : Set S) (n n' : S → E) : Prop :=
  (∀ p ∈ P, ∀ᶠ q in 𝓝[≠] p, n q ∉ range (curveDeriv (E := E) u q)) ∧
  ∃ (c : ℝ) (w : S → E), c ≠ 0 ∧ IsSmoothAlong u w ∧
    (∀ p ∈ (𝓡∂ 2).boundary S, ∃ m, i m = u p ∧ ∃ v, w p = threefoldDeriv i m v) ∧
    (∀ p ∉ P, n' p - c • n p - w p ∈ range (curveDeriv (E := E) u p)) ∧
    ∃ m v, ∀ p ∈ P, i m = u p ∧ w p - threefoldDeriv i m v ∈ range (curveDeriv (E := E) u p)

/-- The field `n` is smooth and tangent to the threefold at the boundary, off `P`. -/
private structure IsPolar (i : M → X) (u : S → X) (P : Set S) (n : S → E) : Prop where
  contMDiffAt : ∀ p ∉ P, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
    (fun q => (⟨u q, n q⟩ : TangentBundle 𝓘(ℝ, E) X)) p
  exists_eq : ∀ p ∈ (𝓡∂ 2).boundary S, p ∉ P → ∀ m, i m = u p → ∃ v, threefoldDeriv i m v = n p

variable {J : EndoField E X} {u : S → X} {P : Set S} {n₁ n₂ : S → E}
  {Q : S → S → Fin 3 → ℂ}

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡∂ 2) ∞ S] [T1Space S] in
private theorem IsPolar.sub_smul (h₂ : IsPolar i u P n₂) (h₁ : IsPolar i u P n₁) (c : ℝ) :
    IsPolar i u P fun p => n₂ p - c • n₁ p := by
  refine ⟨fun p hp => ?_, fun p hp hpP m hm => ?_⟩
  · obtain ⟨h3, h4⟩ := Bundle.contMDiffAt_totalSpace.1 (h₂.contMDiffAt p hp)
    refine Bundle.contMDiffAt_totalSpace.2 ⟨h3, (h4.sub (((contDiff_const_smul c).contMDiff
      (n := ∞)).contMDiffAt.comp p (Bundle.contMDiffAt_totalSpace.1
        (h₁.contMDiffAt p hp)).2)).congr_of_eventuallyEq (.of_forall fun q => ?_)⟩
    exact (map_sub _ _ _).trans (congrArg (_ - ·) (map_smul _ _ _))
  · obtain ⟨v, hv⟩ := h₁.exists_eq p hp hpP m hm
    obtain ⟨w, hw⟩ := h₂.exists_eq p hp hpP m hm
    exact ⟨w - c • v, by rw [map_sub, map_smul, hv, hw]⟩

/-- A field with smooth coordinates at finitely many points extends to them. -/
private theorem IsFlatChart.exists_extension (h : IsFlatChart J₁ i φ U) (hu : IsBorderedCurve J i u)
    (hP : P.Finite) (hPU : ∀ p ∈ P, (0, u p) ∈ U) {n : S → E} (hn : IsPolar i u P n)
    (hPb : ∀ p ∈ P, p ∈ (𝓡∂ 2).boundary S → ∃ᶠ q in 𝓝[≠] p, q ∈ (𝓡∂ 2).boundary S)
    (hQ : ∀ p ∈ P, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ (Q p) p ∧
      ∀ᶠ q in 𝓝 p, q ≠ p → coordDeriv (φ 0) (u q) (n q) = Q p q) :
    ∃ w : S → E, IsSmoothAlong u w ∧
      (∀ p ∈ (𝓡∂ 2).boundary S, ∃ m, i m = u p ∧ ∃ v, w p = threefoldDeriv i m v) ∧
      (∀ p ∉ P, w p = n p) ∧ ∀ p ∈ P, coordDeriv (φ 0) (u p) (w p) = Q p p := by
  classical
  have h1 (p : S) : ∃ V : E, p ∈ P → coordDeriv (φ 0) (u p) V = Q p p := by
    by_cases hp : p ∈ P
    · obtain ⟨V, hV⟩ := h.exists_coordDeriv_eq hu.finrank_eq (hPU p hp) (Q p p)
      exact ⟨V, fun _ => hV⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose V hV using h1
  obtain ⟨w, hw, hw'⟩ : ∃ w : S → E, (∀ p ∈ P, w p = V p) ∧ ∀ p ∉ P, w p = n p :=
    ⟨fun p => if p ∈ P then V p else n p, fun p hp => if_pos hp, fun p hp => if_neg hp⟩
  have h2 (p : S) : ∀ᶠ q in 𝓝 p, q ≠ p → q ∉ P := by
    filter_upwards [(hP.subset (sdiff_subset (t := {p}))).isClosed.isOpen_compl.mem_nhds
      fun h => h.2 rfl] with q hq hqp hqP using hq ⟨hqP, hqp⟩
  refine ⟨w, fun p => ?_, fun p hp => ?_, hw', fun p hp => by rw [hw p hp, hV p hp]⟩
  · by_cases hp : p ∈ P
    · refine h.contMDiffAt_of_coordDeriv hu.finrank_eq (hPU p hp) (hu.contMDiff p) (hQ p hp).1 ?_
      filter_upwards [(hQ p hp).2, h2 p] with q hq hqP
      rcases eq_or_ne q p with rfl | hqp
      · rw [hw q hp, hV q hp]
      · rw [hw' q (hqP hqp), hq hqp]
    · refine (hn.contMDiffAt p hp).congr_of_eventuallyEq ?_
      filter_upwards [hP.isClosed.isOpen_compl.mem_nhds hp] with q hq
      rw [hw' q hq]
  · obtain ⟨m, hm⟩ := hu.mapsTo hp
    refine ⟨m, hm, ?_⟩
    by_cases hpP : p ∈ P
    · have h3 (j : Fin 3) : (Q p p j).im = 0 := by
        by_contra hne
        have h4 : ContinuousAt (fun q => (Q p q j).im) p :=
          (by fun_prop : Continuous fun z : Fin 3 → ℂ => (z j).im).continuousAt.comp
            (hQ p hpP).1.continuousAt
        have h5 : Continuous fun q : S => ((0 : ℝ), u q) :=
          continuous_const.prodMk hu.contMDiff.continuous
        have h6 : ∀ᶠ q in 𝓝[≠] p, (Q p q j).im ≠ 0 ∧ (0, u q) ∈ U ∧ q ∉ P ∧
            coordDeriv (φ 0) (u q) (n q) = Q p q := by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h4.eventually_ne hne),
            nhdsWithin_le_nhds (h5.continuousAt.eventually (h.isOpen.mem_nhds (hPU p hpP))),
            nhdsWithin_le_nhds (h2 p), nhdsWithin_le_nhds (hQ p hpP).2] with q hqp hq hqU hqP hqQ
            using ⟨hq, hqU, hqP hqp, hqQ hqp⟩
        obtain ⟨q, hqb, hq, hqU, hqP, hqQ⟩ := ((hPb p hpP hp).and_eventually h6).exists
        obtain ⟨m', hm'⟩ := hu.mapsTo hqb
        obtain ⟨v, hv⟩ := hn.exists_eq q hqb hqP m' hm'
        refine hq ?_
        rw [← hqQ, ← hv, ← hm']
        exact h.im_mfderiv_eq_zero (hm' ▸ hqU)
          (hu.isSmoothEmbedding.contMDiff.mdifferentiable (by simp) m') v j
      obtain ⟨v, hv⟩ := h.exists_threefoldDeriv_eq_of_im hu.isSmoothEmbedding (m := m) (V := w p)
        (hm ▸ hPU p hpP) (by rw [hm, hw p hpP, hV p hpP]; exact h3)
      exact ⟨v, hv.symm⟩
    · obtain ⟨v, hv⟩ := hn.exists_eq p hp hpP m hm
      exact ⟨v, (hw' p hpP).trans hv.symm⟩

end Curve

section Nodes

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T1Space S] {J : EndoField E X} {u : S → X} {n₁ n₂ : S → E}
  {Φ : (Fin 3 → ℂ) → Fin 3 → ℂ} {p q : S} {Z₁ Z₂ : X → Fin 3 → ℂ}

/-- The `k`-th coordinate. -/
private abbrev pr (k : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj k

/-- The `k`-th axis. -/
private abbrev ax (k : Fin 3) : Fin 3 → ℂ :=
  Pi.single k 1

private theorem im_ax (k j : Fin 3) : (ax k j).im = 0 := by
  by_cases h : j = k <;> simp [ax, h]

private theorem eq_or_eq_or_eq_two : ∀ k l j : Fin 3, k ≠ l → k ≠ 2 → l ≠ 2 →
    j = k ∨ j = l ∨ j = 2 := by
  decide

/-- The poles at a hyperbolic node. -/
private theorem haveSamePoles_pair (h : IsFlatChart J₁ i φ U) (hu : IsBorderedCurve J i u)
    (hT : IsTransition E (φ 0) (ψ 0) (u p) Φ) (hpq : p ≠ q) (huq : u q = u p) (hU : (0, u p) ∈ U)
    (hn₁ : IsPolar i u {p, q} n₁) (hn₂ : IsPolar i u {p, q} n₂)
    (hb : ∀ x ∈ ({p, q} : Set S), x ∈ (𝓡∂ 2).boundary S ∧ ∃ᶠ y in 𝓝[≠] x, y ∈ (𝓡∂ 2).boundary S)
    {k l : Fin 3} (hkl : k ≠ l) (hk : k ≠ 2) (hl : l ≠ 2)
    (hp₁ : HasPole (φ 0) Z₁ u n₁ p (pr k) (ax k) (-ax l))
    (hq₁ : HasPole (φ 0) Z₁ u n₁ q (pr l) (ax l) (-ax k))
    (hp₂ : HasPole (ψ 0) Z₂ u n₂ p (pr 0) (ax 0) (-ax 1))
    (hq₂ : HasPole (ψ 0) Z₂ u n₂ q (pr 1) (ax 1) (-ax 0)) : HaveSamePoles i u {p, q} n₁ n₂ := by
  classical
  have hne {x : S} (hx : x ∈ ({p, q} : Set S)) : NeBot (𝓝[≠] x) :=
    neBot_iff.2 fun h0 => (hb x hx).2 (by simp [h0])
  have := hne (x := p) (by simp)
  have := hne (x := q) (by simp)
  have hTq : IsTransition E (φ 0) (ψ 0) (u q) Φ := huq ▸ hT
  obtain ⟨s, hs, hs'⟩ := hp₁.exists_smul_eq hT hp₂ (hu.contMDiff p)
  obtain ⟨t, ht, ht'⟩ := hq₁.exists_smul_eq hTq hq₂ (hu.contMDiff q)
  -- the factors are real
  have hr {j j' : Fin 3} {z : ℂ} (hz : fderiv ℝ Φ 0 (ax j) = z • ax j') : (z.re : ℂ) = z := by
    have h1 := (hT.eventually_im_fderiv_eq_zero (im_ax j)).self_of_nhds (by simp) j'
    rw [hz] at h1
    exact Complex.ext rfl (by simpa [ax] using h1.symm)
  have hc : s * t = ((s.re * t.re : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, hr hs', hr ht']
  obtain ⟨Zp, hQp, hQp', kp, hkp⟩ := hp₁.exists_contMDiffAt hT hp₂ (hu.contMDiff p) hs hs'
    (f := -ax 1) (by rw [map_neg, ht', smul_neg]) hc
  obtain ⟨Zq, hQq, hQq', kq, hkq⟩ := hq₁.exists_contMDiffAt hTq hq₂ (hu.contMDiff q) ht ht'
    (f := -ax 0) (by rw [map_neg, hs', smul_neg]) (by rw [mul_comm, hc])
  have hall {Y : S → Prop} (h1 : Y p) (h2 : Y q) : ∀ x ∈ ({p, q} : Set S), Y x := by
    rintro x (rfl | rfl)
    exacts [h1, h2]
  obtain ⟨w, hw, hwb, hwn, hwQ⟩ := h.exists_extension hu (toFinite {p, q})
    (hall hU (huq ▸ hU)) (hn₂.sub_smul hn₁ (s.re * t.re)) (fun x hx _ => (hb x hx).2)
    (Q := Function.update (fun _ => Zq) p Zp) (hall
      (by rw [Function.update_self]; exact ⟨hQp, hQp'⟩)
      (by rw [Function.update_of_ne hpq.symm]; exact ⟨hQq, hQq'⟩))
  have hwp : coordDeriv (φ 0) (u p) (w p) = Zp p := by simpa using hwQ p (by simp)
  have hwq : coordDeriv (φ 0) (u p) (w q) = Zq q := by
    simpa [hpq.symm, huq] using hwQ q (by simp)
  -- the values are real
  have hreal {x : S} (hx : x ∈ ({p, q} : Set S)) (hxp : u x = u p) (j : Fin 3) :
      (coordDeriv (φ 0) (u p) (w x) j).im = 0 := by
    obtain ⟨m, hm, v, hv⟩ := hwb x (hb x hx).1
    rw [hv, ← hxp, ← hm]
    exact h.im_mfderiv_eq_zero (hm ▸ hxp ▸ hU)
      (hu.isSmoothEmbedding.contMDiff.mdifferentiable (by simp) m) v j
  have h2 : Zp p 2 = Zq q 2 := by
    have h3 : IsSymmSndFDerivAt ℝ Φ 0 :=
      hT.contDiffAt.self_of_nhds.isSymmSndFDerivAt (by simp [ENat.LEInfty.out])
    rw [hkp, hkq, huq, map_neg, map_neg, h3.eq (ax 1)]
    simp [ax, hk.symm, hl.symm]
  obtain ⟨m, hm, -⟩ := hwb p (hb p (by simp)).1
  -- the common value
  obtain ⟨V, hV⟩ := h.exists_coordDeriv_eq hu.finrank_eq hU (Function.update (Zp p) k (Zq q k))
  obtain ⟨v, hv⟩ := h.exists_threefoldDeriv_eq_of_im hu.isSmoothEmbedding (m := m) (hm ▸ hU)
    (V := V) fun j => by
      rw [hm, hV, ← hwp, ← hwq]
      by_cases hj : j = k
      · rw [hj, Function.update_self]
        exact hreal (by simp) huq k
      · rw [Function.update_of_ne hj]
        exact hreal (by simp) rfl j
  refine ⟨hall (hp₁.eventually_notMem_range hu.contMDiff (m := pr l) (by simp [hkl]) (by simp))
    (hq₁.eventually_notMem_range hu.contMDiff (m := pr k) (by simp [hkl.symm]) (by simp)),
    s.re * t.re, w, fun h0 => ?_, hw, hwb, fun x hx => ⟨0, by rw [hwn x hx, sub_self, map_zero]⟩,
    m, v, hall ⟨hm, ?_⟩ ⟨hm.trans huq.symm, ?_⟩⟩
  · rw [h0, Complex.ofReal_zero] at hc
    exact mul_ne_zero hs ht hc
  · refine hp₁.mem_range hu.contMDiff (h.injective_mfderiv _ hU) (hu.injective p)
      (z := Zp p k - Zq q k) ?_
    rw [hv, map_sub, hwp, hV]
    ext j
    by_cases hj : j = k
    · subst hj
      simp
    · simp [hj]
  · refine hq₁.mem_range hu.contMDiff (huq ▸ h.injective_mfderiv _ hU) (hu.injective q)
      (z := Zq q l - Zp p l) ?_
    rw [huq, hv, map_sub, hwq, hV]
    ext j
    obtain rfl | rfl | rfl := eq_or_eq_or_eq_two k l j hkl hk hl
    · simp [hkl]
    · simp [hkl.symm]
    · simp [hk.symm, hl.symm, h2]

/-- The poles at an elliptic node. -/
private theorem haveSamePoles_singleton [NeBot (𝓝[≠] p)] (h : IsFlatChart J₁ i φ U)
    (hu : IsBorderedCurve J i u) (hT : IsTransition E (φ 0) (ψ 0) (u p) Φ)
    (hp : p ∉ (𝓡∂ 2).boundary S) {m : M} (hm : i m = u p) (hU : (0, u p) ∈ U)
    (hn₁ : IsPolar i u {p} n₁) (hn₂ : IsPolar i u {p} n₂)
    (hp₁ : HasPole (φ 0) Z₁ u n₁ p (pr 0) (ax 0 - Complex.I • ax 1) (ax 0 + Complex.I • ax 1))
    (hp₂ : HasPole (ψ 0) Z₂ u n₂ p (pr 0) (ax 0 - Complex.I • ax 1) (ax 0 + Complex.I • ax 1))
    (hZ₁ : ∀ j, (Z₁ (u p) j).im = 0) (hZ₂ : ∀ j, (Z₂ (u p) j).im = 0) :
    HaveSamePoles i u {p} n₁ n₂ := by
  obtain ⟨s, hs, hs'⟩ := hp₁.exists_smul_eq hT hp₂ (hu.contMDiff p)
  have hI := hT.fderiv_I_smul.self_of_nhds
  have hr {v : Fin 3 → ℂ} (hv : ∀ j, (v j).im = 0) (j : Fin 3) : (fderiv ℝ Φ 0 v j).im = 0 :=
    (hT.eventually_im_fderiv_eq_zero hv).self_of_nhds (by simp) j
  have hf : fderiv ℝ Φ 0 (ax 0 + Complex.I • ax 1) =
      starRingEnd ℂ s • (ax 0 + Complex.I • ax 1) := by
    ext j
    have h1 := congrArg (starRingEnd ℂ) (congrFun hs' j)
    rw [map_sub, hI] at h1
    rw [map_add, hI]
    have h3 := Complex.conj_eq_iff_im.2 (hr (im_ax 0) j)
    have h4 := Complex.conj_eq_iff_im.2 (hr (im_ax 1) j)
    have h5 := Complex.conj_eq_iff_im.2 (im_ax 0 j)
    have h6 := Complex.conj_eq_iff_im.2 (im_ax 1 j)
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul,
      Complex.conj_I, h3, h4, h5, h6] at h1 ⊢
    linear_combination h1
  obtain ⟨Q, hQ, hQ', k, hk⟩ := hp₁.exists_contMDiffAt hT hp₂ (hu.contMDiff p) hs hs' hf
    (Complex.mul_conj s)
  obtain ⟨w, hw, hwb, hwn, hwQ⟩ := h.exists_extension hu (toFinite {p}) (by simpa using hU)
    (hn₂.sub_smul hn₁ (Complex.normSq s)) (by rintro x rfl hx; exact absurd hx hp)
    (Q := fun _ => Q) (by rintro x rfl; exact ⟨hQ, hQ'⟩)
  have hwp : coordDeriv (φ 0) (u p) (w p) = Q p := hwQ p rfl
  have h2 : (Q p 2).im = 0 := by
    have h3 : IsSymmSndFDerivAt ℝ Φ 0 :=
      hT.contDiffAt.self_of_nhds.isSymmSndFDerivAt (by simp [ENat.LEInfty.out])
    have h4 := fderiv_fderiv_I_smul hT.contDiffAt.self_of_nhds hT.fderiv_I_smul
    have h5 : fderiv ℝ (fderiv ℝ Φ) 0 (ax 0 - Complex.I • ax 1) (ax 0 + Complex.I • ax 1) =
        fderiv ℝ (fderiv ℝ Φ) 0 (ax 0) (ax 0) + fderiv ℝ (fderiv ℝ Φ) 0 (ax 1) (ax 1) := by
      have h6 (a b : Fin 3 → ℂ) : fderiv ℝ (fderiv ℝ Φ) 0 (Complex.I • a) b =
          Complex.I • fderiv ℝ (fderiv ℝ Φ) 0 a b := by rw [h3.eq, h4, h3.eq b]
      rw [map_sub, _root_.sub_apply, map_add, map_add, h6, h6, h4, h4, h3.eq (ax 1) (ax 0),
        smul_smul, Complex.I_mul_I]
      module
    rw [hk, h5]
    simp [hT.im_fderiv_fderiv_eq_zero (im_ax 0) (im_ax 0),
      hT.im_fderiv_fderiv_eq_zero (im_ax 1) (im_ax 1), hr hZ₂, hZ₁]
  obtain ⟨V, hV⟩ := h.exists_coordDeriv_eq hu.finrank_eq hU
    ![((Q p 1 + Complex.I * Q p 0).im : ℂ), ((Q p 1 + Complex.I * Q p 0).re : ℂ), Q p 2]
  obtain ⟨v, hv⟩ := h.exists_threefoldDeriv_eq_of_im hu.isSmoothEmbedding (m := m) (hm ▸ hU)
    (V := V) fun j => by
      rw [hm, hV]
      fin_cases j
      exacts [Complex.ofReal_im _, Complex.ofReal_im _, h2]
  refine ⟨?_, Complex.normSq s, w, by simpa using hs, hw, hwb,
    fun x hx => ⟨0, by rw [hwn x hx, sub_self, map_zero]⟩, m, v, ?_⟩
  · rintro x rfl
    exact hp₁.eventually_notMem_range hu.contMDiff (m := pr 1 + Complex.I • pr 0) (by simp)
      (by simp)
  · rintro x rfl
    refine ⟨hm, hp₁.mem_range hu.contMDiff (h.injective_mfderiv _ hU) (hu.injective x)
      (z := Q x 0 - (Q x 1 + Complex.I * Q x 0).im) ?_⟩
    rw [hv, map_sub, hwp, hV]
    ext j
    fin_cases j
    · simp
    · simp
      linear_combination -Complex.re_add_im (Q x 1) - Complex.I * Complex.re_add_im (Q x 0) +
        (Q x 0).im * Complex.I_mul_I
    · simp

end Nodes

section Theorems

variable {J' : ℝ → EndoField E X} {t₀ t₁ t₂ : ℝ} {u : BareMap (range i)}

private theorem zero_mem_halfDisc {ρ : ℝ} (hρ : 0 < ρ) : (0 : ℂ) ∈ halfDisc ρ := by
  simp [halfDisc, hρ]

private theorem IsEdgeDisc.image_mem_nhds {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {ρ : ℝ} (hρ : 0 < ρ) {α : ℂ → S}
    (h : IsEdgeDisc ρ α) : α '' halfDisc ρ ∈ 𝓝 (α 0) := by
  rw [image_eq_range]
  exact h.isOpenEmbedding.isOpen_range.mem_nhds ⟨⟨0, zero_mem_halfDisc hρ⟩, rfl⟩

/-- The points of the boundary near the centre of a half disc. -/
private theorem IsEdgeDisc.frequently_mem_boundary {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {ρ : ℝ} (hρ : 0 < ρ) {α : ℂ → S}
    (h : IsEdgeDisc ρ α) : α 0 ∈ (𝓡∂ 2).boundary S ∧ ∃ᶠ q in 𝓝[≠] α 0, q ∈ (𝓡∂ 2).boundary S := by
  have h0 := zero_mem_halfDisc hρ
  refine ⟨(h.mem_boundary_iff 0 h0).2 rfl, ?_⟩
  have h1 : ∀ᶠ t : ℝ in 𝓝[≠] 0, (t : ℂ) ∈ halfDisc ρ := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℝ) hρ)] with t ht
    simpa [halfDisc] using ht
  have h2 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[halfDisc ρ] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds) h1
  have h3 : Tendsto (fun t : ℝ => α t) (𝓝[≠] 0) (𝓝[≠] α 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((h.contMDiffOn.continuousOn 0 h0).tendsto.comp h2) ?_
    filter_upwards [h1, self_mem_nhdsWithin] with t ht ht0 hα
    have h4 := congrArg Subtype.val (h.isOpenEmbedding.injective (a₁ := ⟨t, ht⟩) (a₂ := ⟨0, h0⟩) hα)
    exact ht0 (Complex.ofReal_eq_zero.1 h4)
  exact h3.frequently
    (h1.mono fun t ht => (h.mem_boundary_iff t ht).2 (Complex.ofReal_im t)).frequently

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
private theorem Band.ne (B : Band J' i t₀ u) {a b : ℂ} (ha : a ∈ halfDisc B.radius)
    (hb : b ∈ halfDisc B.radius) : B.left a ≠ B.right b :=
  B.disjoint.ne_of_mem (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)

private theorem Band.hasPole_left (B : Band J' i t₀ u) :
    HasPole (B.chart 0) (fun x => -deriv (fun r => B.chart r x) 0) u.toFun
      (fun p => velocity E (fun r => B.path r p) 0) (B.left 0) (pr 0) (ax 0) (-ax 1) := by
  have h := B.isFlatChart.hasPole (path := B.path) (α := B.left) (H := halfDisc B.radius)
    (l := pr 0) (e := ax 0) (f := -ax 1) B.radius_pos (zero_mem_halfDisc B.radius_pos)
    (B.isEdgeDisc_left.image_mem_nhds B.radius_pos) (by simp) (fun r hr a ha har => ?_)
    fun a ha hne => (B.contMDiffAt_path _ hne (B.ne ha (zero_mem_halfDisc B.radius_pos))).comp 0
      (contMDiffAt_id.prodMk contMDiffAt_const)
  · rwa [B.path_zero] at h
  · refine ⟨(B.path_left r hr a ha har).1, (B.path_left r hr a ha har).2.trans ?_⟩
    ext j
    fin_cases j <;> simp [neg_div]

private theorem Band.hasPole_right (B : Band J' i t₀ u) :
    HasPole (B.chart 0) (fun x => -deriv (fun r => B.chart r x) 0) u.toFun
      (fun p => velocity E (fun r => B.path r p) 0) (B.right 0) (pr 1) (ax 1) (-ax 0) := by
  have h := B.isFlatChart.hasPole (path := B.path) (α := B.right) (H := halfDisc B.radius)
    (l := pr 1) (e := ax 1) (f := -ax 0) B.radius_pos (zero_mem_halfDisc B.radius_pos)
    (B.isEdgeDisc_right.image_mem_nhds B.radius_pos) (by simp) (fun r hr a ha har => ?_)
    fun a ha hne => (B.contMDiffAt_path _ (B.ne (zero_mem_halfDisc B.radius_pos) ha).symm
      hne).comp 0 (contMDiffAt_id.prodMk contMDiffAt_const)
  · rwa [B.path_zero] at h
  · refine ⟨(B.path_right r hr a ha har).1, (B.path_right r hr a ha har).2.trans ?_⟩
    ext j
    fin_cases j <;> simp [neg_div]

private theorem Hole.hasPole (B : Hole J' i t₀ u) :
    HasPole (B.chart 0) (fun x => -deriv (fun r => B.chart r x) 0) u.toFun
      (fun p => velocity E (fun r => B.path r p) 0) (B.disc 0) (pr 0) (ax 0 - Complex.I • ax 1)
      (ax 0 + Complex.I • ax 1) := by
  have h0 : (0 : ℂ) ∈ ball 0 B.radius := mem_ball_self B.radius_pos
  have h := B.isFlatChart.hasPole (path := B.path) (α := B.disc) (H := ball 0 B.radius)
    (l := pr 0) (e := ax 0 - Complex.I • ax 1) (f := ax 0 + Complex.I • ax 1) B.radius_pos h0
    (by rw [image_eq_range]; exact B.isOpenEmbedding_disc.isOpen_range.mem_nhds ⟨⟨0, h0⟩, rfl⟩)
    (by simp) (fun r hr a ha har => ?_) fun a ha hne => (B.contMDiffAt_path _ hne).comp 0
      (contMDiffAt_id.prodMk contMDiffAt_const)
  · rwa [B.path_zero] at h
  · refine ⟨(B.path_disc r hr a ha har).1, (B.path_disc r hr a ha har).2.trans ?_⟩
    ext j
    fin_cases j
    · simp
    · simp
      ring
    · simp

private theorem Band.mem_region (B : Band J' i t₀ u) : (0, u.toFun (B.left 0)) ∈ B.region ∧
    (0, u.toFun (B.right 0)) ∈ B.region ∧ u.toFun (B.right 0) = u.toFun (B.left 0) := by
  have h0 := zero_mem_halfDisc B.radius_pos
  have h1 := (B.path_left 0 (by simp [B.radius_pos]) 0 h0 (by simp)).1
  have h2 := (B.path_right 0 (by simp [B.radius_pos]) 0 h0 (by simp)).1
  rw [B.path_zero] at h1 h2
  exact ⟨h1, h2, B.isFlatChart.injOn 0 h2 h1 (B.hasPole_right.zero.trans B.hasPole_left.zero.symm)⟩

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {J : EndoField E X}

private theorem Band.isPolar (hu : IsBorderedCurve J i u.toFun) (B : Band J' i t₀ u) :
    IsPolar i u.toFun {B.left 0, B.right 0} fun p => velocity E (fun r => B.path r p) 0 := by
  refine ⟨fun p hp => ?_, fun p hp hpP m hm => ?_⟩
  · rw [mem_insert_iff, mem_singleton_iff, not_or] at hp
    exact B.contMDiffAt_velocity hp.1 hp.2
  · rw [mem_insert_iff, mem_singleton_iff, not_or] at hpP
    exact B.exists_threefoldDeriv_eq_velocity hu.isSmoothEmbedding hpP.1 hpP.2 hm hp

variable [IsManifold (𝓡 3) ∞ M]

/-- **The poles at a hyperbolic node.** Two families of curves with a band at one node begin to move
by fields with the same poles. -/
theorem Band.haveSamePoles (hu : IsBorderedCurve J i u.toFun) (B₁ : Band J₁ i t₁ u)
    (B₂ : Band J₂ i t₂ u) (hJ : ∀ᶠ x in 𝓝 (u.toFun (B₁.left 0)), J₁ t₁ x = J₂ t₂ x)
    (h : ({B₁.left 0, B₁.right 0} : Set u.carrier) = {B₂.left 0, B₂.right 0}) :
    HaveSamePoles i u.toFun {B₁.left 0, B₁.right 0} (fun p => velocity E (fun r => B₁.path r p) 0)
      fun p => velocity E (fun r => B₂.path r p) 0 := by
  have hn₁ := B₁.isPolar hu
  have hn₂ := B₂.isPolar hu
  have hne := B₂.ne (zero_mem_halfDisc B₂.radius_pos) (zero_mem_halfDisc B₂.radius_pos)
  obtain ⟨hl, hr, hlr⟩ := B₁.mem_region
  obtain ⟨hl', hr', hlr'⟩ := B₂.mem_region
  have hb : ∀ x ∈ ({B₂.left 0, B₂.right 0} : Set u.carrier), x ∈ (𝓡∂ 2).boundary u.carrier ∧
      ∃ᶠ y in 𝓝[≠] x, y ∈ (𝓡∂ 2).boundary u.carrier := by
    rintro x (rfl | rfl)
    exacts [B₂.isEdgeDisc_left.frequently_mem_boundary B₂.radius_pos,
      B₂.isEdgeDisc_right.frequently_mem_boundary B₂.radius_pos]
  rw [h] at hn₁ ⊢
  obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := pair_eq_pair_iff.1 h
  · rw [h1] at hJ hl
    obtain ⟨Φ, hΦ⟩ := B₁.isFlatChart.exists_isTransition hu.finrank_eq B₂.isFlatChart hl hl'
      (h1 ▸ B₁.hasPole_left.zero) B₂.hasPole_left.zero (by rwa [B₁.time_zero, B₂.time_zero])
    exact haveSamePoles_pair B₁.isFlatChart hu hΦ hne hlr' hl hn₁ hn₂ hb (k := 0) (l := 1)
      (by decide) (by decide) (by decide) (h1 ▸ B₁.hasPole_left) (h2 ▸ B₁.hasPole_right)
      B₂.hasPole_left B₂.hasPole_right
  · rw [h1, hlr'] at hJ
    rw [h2] at hr
    obtain ⟨Φ, hΦ⟩ := B₁.isFlatChart.exists_isTransition hu.finrank_eq B₂.isFlatChart hr hl'
      (h2 ▸ B₁.hasPole_right.zero) B₂.hasPole_left.zero (by rwa [B₁.time_zero, B₂.time_zero])
    exact haveSamePoles_pair B₁.isFlatChart hu hΦ hne hlr' hr hn₁ hn₂ hb (k := 1) (l := 0)
      (by decide) (by decide) (by decide) (h2 ▸ B₁.hasPole_right) (h1 ▸ B₁.hasPole_left)
      B₂.hasPole_left B₂.hasPole_right

/-- **The poles at an elliptic node.** Two families of curves with a hole at one node begin to move
by fields with the same poles. -/
theorem Hole.haveSamePoles (hu : IsBorderedCurve J i u.toFun) (B₁ : Hole J₁ i t₁ u)
    (B₂ : Hole J₂ i t₂ u) (hJ : ∀ᶠ x in 𝓝 (u.toFun (B₁.disc 0)), J₁ t₁ x = J₂ t₂ x)
    (h : B₁.disc 0 = B₂.disc 0) :
    HaveSamePoles i u.toFun {B₁.disc 0} (fun p => velocity E (fun r => B₁.path r p) 0)
      fun p => velocity E (fun r => B₂.path r p) 0 := by
  have hU (J' : ℝ → EndoField E X) (t : ℝ) (B : Hole J' i t u) :
      (0, u.toFun (B.disc 0)) ∈ B.region := by
    have h1 := (B.path_disc 0 (by simp [B.radius_pos]) 0 (by simp [B.radius_pos]) (by simp)).1
    rwa [B.path_zero] at h1
  have hn (J' : ℝ → EndoField E X) (t : ℝ) (B : Hole J' i t u) :
      IsPolar i u.toFun {B.disc 0} fun p => velocity E (fun r => B.path r p) 0 :=
    ⟨fun p hp => B.contMDiffAt_velocity hp, fun p hp _ m hm =>
      B.exists_threefoldDeriv_eq_velocity hu.isSmoothEmbedding hm hp⟩
  have hb : B₁.disc 0 ∉ (𝓡∂ 2).boundary u.carrier := fun hb =>
    ModelWithCorners.disjoint_interior_boundary.ne_of_mem
      (B₁.disc_mem_interior 0 (by simp [B₁.radius_pos])) hb rfl
  obtain ⟨m, hm⟩ : u.toFun (B₁.disc 0) ∈ range i :=
    (B₁.isFlatChart.mem_range_iff _ (hU _ _ B₁)).2 fun j => by
      rw [B₁.hasPole.zero]
      rfl
  obtain ⟨Φ, hΦ⟩ := B₁.isFlatChart.exists_isTransition hu.finrank_eq B₂.isFlatChart (hU _ _ B₁)
    (h ▸ hU _ _ B₂) B₁.hasPole.zero (h ▸ B₂.hasPole.zero) (by rwa [B₁.time_zero, B₂.time_zero])
  have hne : NeBot (𝓝[≠] (B₁.disc 0)) := by
    have hρ := ball_mem_nhds (0 : ℂ) B₁.radius_pos
    refine Tendsto.neBot (f := B₁.disc) (x := 𝓝[≠] 0)
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((B₁.contMDiffOn_disc.continuousOn.continuousAt hρ).tendsto.mono_left
          nhdsWithin_le_nhds) ?_)
    filter_upwards [nhdsWithin_le_nhds hρ, self_mem_nhdsWithin] with a ha ha0 haB
    exact ha0 (congrArg Subtype.val (B₁.isOpenEmbedding_disc.injective (a₁ := ⟨a, ha⟩)
      (a₂ := ⟨0, mem_ball_self B₁.radius_pos⟩) haB))
  exact haveSamePoles_singleton B₁.isFlatChart hu hΦ hb hm (hU _ _ B₁) (hn _ _ B₁)
    (h ▸ hn _ _ B₂) B₁.hasPole (h ▸ B₂.hasPole)
    (fun j => by simpa using B₁.isFlatChart.im_deriv_eq_zero (hU _ _ B₁) ⟨m, hm⟩ j)
    fun j => by simpa using B₂.isFlatChart.im_deriv_eq_zero (h ▸ hU _ _ B₂) ⟨m, hm⟩ j

end Theorems

end BareCurves
