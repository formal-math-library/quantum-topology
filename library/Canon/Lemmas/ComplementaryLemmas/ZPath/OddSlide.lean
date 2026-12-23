/-
Parallel transport across a handle slide of dimension three commutes with the boundary operators.
-/
import Canon.Lemmas.ComplementaryLemmas.ZPath.OddSlide.Complex
import Canon.Lemmas.ComplementaryLemmas.ZPath.SignOrder

/-!
# A handle slide of dimension three

Over the line we look at a family of functions on a space of dimension three with the saddles
`p = (0, 0, 0)` and `q = (1, 0, 0)` and two minima. Over `0` a trajectory runs from `p` to `q`.
Before `0` the trajectory that leaves `p` in the direction of `q` ends in one minimum, after `0` in
the other. Parallel transport from `-1` to `1` sends `p` to `p + q` and is a chain map.

The sign of the trajectory from `p` to `q` is that of the frame `-ξ, D, A`, for a normal frame `D`
of the descending manifold of `p` and a normal frame `A` of the ascending manifold of `q`. In this
dimension the frame `D, A, -ξ` has the opposite sign. With it parallel transport would send `p` to
`p - q`, which no chain map does.

## Main results

* `ComplementaryLemmas.ZPath.OddSlide.signData`: the choices behind the signs.
* `ComplementaryLemmas.ZPath.OddSlide.sign_eq_neg_one`: the sign of the frame `D, A, -ξ`.
* `ComplementaryLemmas.ZPath.OddSlide.transport_saddle`: the image of `p` under parallel transport.
* `ComplementaryLemmas.ZPath.OddSlide.boundary_comp_transport`: parallel transport commutes with the
  boundary operators.
* `ComplementaryLemmas.ZPath.OddSlide.eq_one_of_comp_eq`: if a map that sends `p` to `p + c q` does, then
  `c = 1`.
-/

open Set Filter Bundle Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.ZPath.OddSlide

/-- The frame `∂/∂t, v` is positive if and only if the frame `v` of the fibre is. -/
theorem pos_parameterFrame
    (e : Module.finrank ℝ (Fin 3 → ℝ) + 1 = Module.finrank ℝ (ℝ × (Fin 3 → ℝ)))
    (v : Fin (Module.finrank ℝ (Fin 3 → ℝ)) → Fin 3 → ℝ) :
    0 < or4.someVector (parameterFrame v ∘ Fin.cast e.symm) ↔ 0 < or3.someVector v := by
  have key {n : ℕ} (hn : 3 = n) (h : 4 = n + 1) (v : Fin n → Fin 3 → ℝ) :
      detForm coords (parameterFrame v ∘ Fin.cast h) =
        detForm (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) (v ∘ Fin.cast hn) := by
    subst hn
    rw [detForm_coords, detForm_id]
    simp [parameterFrame]
  rw [← sign_eq_one_iff, ← sign_eq_one_iff, or3, or4, sign_orient, sign_orient,
    ← key finrank_fibre (finrank_eq.trans e.symm) v]
  rfl

/-- The choices behind the signs. -/
def signData : IISignData f ξ HandleSlide.α where
  fibreOrientation := fun _ ↦ or3
  orientation := fun _ ↦ or4
  isOrientation := fun z _ v hv ↦ eventually_mem_nhdsWithin.mono fun _ hz' ↦ by
    rwa [fderivWithin_pullbackTransition (by norm_num [HandleSlide.α]) _ _ hz']
  orientation_iff := fun _ _ ↦ pos_parameterFrame
  codimD := fun p ↦ 3 - ind (pt p)
  codimA := fun p ↦ ind (pt p)
  codimD_eq := fun p i hp hi ↦ by rw [morseIndex_eq hp hi]; simp
  codimA_eq := fun p i hp hi ↦ morseIndex_eq hp hi
  coD := fun p z ↦ detForm (ContinuousLinearMap.pi fun j : Fin (3 - ind (pt p)) ↦ eqD (pt p) z j)
  coA := fun p z ↦ detForm (ContinuousLinearMap.pi fun j : Fin (ind (pt p)) ↦ eqA (pt p) z j)
  isCoorientationD := fun _ ↦ isCoorientationD
  isCoorientationA := fun _ ↦ isCoorientationA
  normalised := fun t _ p hp w hw _ u v hu hv hD hA ↦ by
    obtain ⟨hy, hp⟩ := exists_locus hp
    obtain rfl : w = pt p := hp.le hw
    rw [← sign_eq_one_iff, or3, sign_orient, sign_eq_one_iff]
    exact normalised_fibres hy hp.le rfl rfl (sub_ind_add _).symm u v hu hv hD hA
  coorientation := fun _ _ _ _ _ ↦ coorientation
  sign := fun _ ↦ 1
  sign_eq := fun _ _ _ _ _ _ _ _ _ h _ ↦ (sign_coorientation h).symm
  sign_eq_one := fun _ _ _ ↦ rfl

/-- With the trajectory in the last place the sign is `-1`. -/
theorem sign_eq_neg_one {t : ℝ} {w : Fin 3 → ℝ} {p q : Set Tot} {i : ℕ}
    (h : IsIIPoint f ξ HandleSlide.α t w p q i) : let c := signData.coorientation t w p q i h
    (SignType.sign (or4.someVector (Fin.append (Fin.append c.normalD c.normalA)
      (fun _ : Fin 1 ↦ ((0 : ℝ), -ξ (pullbackChart HandleSlide.α.toFun t (t, w)))) ∘
        Fin.cast c.finrank_eq.symm)) : ℤ) = -1 := by
  have e := (iiPoint_spec h rfl rfl).2.2.2.2.2.2.1
  have hk : signData.codimD p + signData.codimA q = 3 :=
    Nat.add_right_cancel (e.trans finrank_eq.symm)
  exact (sign_last _ _).trans ((congrArg₂ (fun n (c : ℤ) ↦ (-1) ^ n * c) hk
    (sign_coorientation h)).trans (by norm_num))

theorem codim_eq {y y' : Fin 3 → ℝ} (h : y' = y) (t : ℝ) (w : Fin 3 → ℝ) :
    (∃ e : 3 - ind y' = 3 - ind y, ∀ u : Fin (3 - ind y) → Fin 3 → ℝ,
      SignType.sign (detForm (fibD t y (3 - ind y) w) u) =
        SignType.sign (detForm (ContinuousLinearMap.pi fun j : Fin (3 - ind y') ↦ eqD y' (t, w) j)
          fun j ↦ (0, u (Fin.cast e j)))) ∧
      ∃ e : ind y' = ind y, ∀ u : Fin (ind y) → Fin 3 → ℝ,
        SignType.sign (detForm (fibA t y (ind y) w) u) =
          SignType.sign (detForm (ContinuousLinearMap.pi fun j : Fin (ind y') ↦ eqA y' (t, w) j)
            fun j ↦ (0, u (Fin.cast e j))) := by
  subst h
  exact ⟨⟨rfl, fun _ ↦ rfl⟩, rfl, fun _ ↦ rfl⟩

theorem isRestrictionAt {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    IsRestrictionAt (morseData t) signData t := by
  refine ⟨ht, rfl, rfl, fun x _ p hp hx ↦ codim_eq ?_ t (trivializationCoord x)⟩
  have := (exists_locus hp).2 ▸ hx
  exact this.symm

/-- Parallel transport from `-1` to `1`. -/
def transport (k : ℕ) : (morseData (-1)).Chains k →ₗ[ℤ] (morseData 1).Chains k :=
  MorseComplexData.parallelTransport 𝓘(ℝ) (morseData (-1)) (morseData 1) HandleSlide.h HandleSlide.η
    HandleSlide.α (HandleSlide.isBaseFlowLine le_rfl (by norm_num) le_rfl) signData
    (isRestrictionAt (by norm_num)) (isRestrictionAt (by norm_num)) k

theorem apply_eq_sum {ι κ : Type*} [Fintype ι] (T : (ι →₀ ℤ) →ₗ[ℤ] κ →₀ ℤ) (c : ι →₀ ℤ) (y : κ) :
    T c y = ∑ i, c i * T (Finsupp.single i 1) y := by
  have h : T c = ∑ i, c i • T (Finsupp.single i 1) := by
    simp only [← map_smul, ← map_sum]
    congr
    simp
  simp [h, Finsupp.finsetSum_apply]

theorem boundary_single {a : ℝ} {k : ℕ} (x : (morseData a).critOfIndex (k + 1))
    (y : (morseData a).critOfIndex k) :
    (morseData a).boundary k (Finsupp.single x 1) y = (morseData a).incidence x y := by
  refine (congrArg (fun c : (morseData a).Chains k ↦ c y)
    (Finsupp.linearCombination_single ℤ 1 x)).trans ?_
  rw [one_smul]
  rfl

theorem mem_critOfIndex {a : ℝ} {k : ℕ} {x : Tot} :
    x ∈ (morseData a).critOfIndex k ↔ ∃ u ∈ crit, ind u = k ∧ x = ⟨a, u⟩ := by
  refine Finset.mem_filter.trans ⟨fun ⟨h, hi⟩ ↦ ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := mem_critOver.1 h
    exact ⟨u, hu, (morseIndex_fiberRep a hu).symm.trans hi, rfl⟩
  · rintro ⟨u, hu, hi, rfl⟩
    exact ⟨mem_critOver.2 ⟨u, hu, rfl⟩, (morseIndex_fiberRep a hu).trans hi⟩

open scoped Classical in
/-- The number of Z-paths from `u` to `v`. -/
def entry (u v : Fin 3 → ℝ) : ℤ :=
  if u = v then 1 else if u = ![0, 0, 0] ∧ v = ![1, 0, 0] then 1 else 0

theorem transport_single {k : ℕ} (x : (morseData (-1)).critOfIndex k)
    (y : (morseData 1).critOfIndex k) :
    transport k (Finsupp.single x 1) y = entry x.1.2 y.1.2 := by
  refine (congrArg (fun c : (morseData 1).Chains k ↦ c y)
    (Finsupp.linearCombination_single ℤ 1 x)).trans ?_
  rw [one_smul]
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  obtain ⟨u, hu, hiu, rfl⟩ := mem_critOfIndex.1 hx
  obtain ⟨v, hv, hiv, rfl⟩ := mem_critOfIndex.1 hy
  exact (isSlide.count_eq hu hv (hiu.trans hiv.symm) signData (.inl rfl)
    fun _ _ ↦ rfl).trans (by congr)

theorem sum_one {a : ℝ} (g : Tot → ℤ) :
    ∑ x : (morseData a).critOfIndex 1, g x = g ⟨a, ![0, 0, 0]⟩ + g ⟨a, ![1, 0, 0]⟩ := by
  classical
  have h : (morseData a).critOfIndex 1 = {⟨a, ![0, 0, 0]⟩, ⟨a, ![1, 0, 0]⟩} := by
    ext x
    rw [mem_critOfIndex, Finset.mem_insert, Finset.mem_singleton]
    simp [crit, or_and_right, exists_or, ind]
  rw [Finset.sum_coe_sort, h,
    Finset.sum_pair fun h ↦ zero_ne_one (congrArg (fun z : Tot ↦ z.2 0) h)]

theorem sum_zero {a : ℝ} (g : Tot → ℤ) :
    ∑ x : (morseData a).critOfIndex 0, g x = g ⟨a, ![1, 1, 0]⟩ + g ⟨a, ![1, -1, 0]⟩ := by
  classical
  have h : (morseData a).critOfIndex 0 = {⟨a, ![1, 1, 0]⟩, ⟨a, ![1, -1, 0]⟩} := by
    ext x
    rw [mem_critOfIndex, Finset.mem_insert, Finset.mem_singleton]
    simp [crit, or_and_right, exists_or, ind]
  rw [Finset.sum_coe_sort, h, Finset.sum_pair fun h ↦ by
    have := congrArg (fun z : Tot ↦ z.2 1) h
    norm_num at this]

/-- Parallel transport commutes with the boundary operators. -/
theorem boundary_comp_transport : (morseData 1).boundary 0 ∘ₗ transport 1 =
    transport 0 ∘ₗ (morseData (-1)).boundary 0 := by
  refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring (Finsupp.ext fun y ↦ ?_)
  change (morseData 1).boundary 0 (transport 1 (Finsupp.single x 1)) y =
    transport 0 ((morseData (-1)).boundary 0 (Finsupp.single x 1)) y
  classical
  rw [apply_eq_sum, apply_eq_sum (transport 0)]
  simp only [transport_single, boundary_single]
  rw [sum_one fun z ↦ entry x.1.2 z.2 * (morseData 1).incidence z y,
    sum_zero fun z ↦ (morseData (-1)).incidence x z * entry z.2 y.1.2]
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  obtain ⟨u, hu, hiu, rfl⟩ := mem_critOfIndex.1 hx
  obtain ⟨v, hv, hiv, rfl⟩ := mem_critOfIndex.1 hy
  obtain ⟨e, he, rfl⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ v = ![1, e, 0] := by
    rcases crit_cases hv with ⟨-, h⟩ | ⟨e, he, rfl⟩
    · exact absurd (hiv.symm.trans h) zero_ne_one
    · exact ⟨e, sq_eq_one_iff.1 he, rfl⟩
  rcases crit_cases hu with ⟨rfl | rfl, -⟩ | ⟨e', he', rfl⟩
  · simp only [incidence_zero he, incidence_one he, incidence_zero (Or.inl rfl),
      incidence_zero (Or.inr rfl)]
    rcases he with rfl | rfl <;> norm_num [entry]
  · simp only [incidence_one he, incidence_one (Or.inl rfl), incidence_one (Or.inr rfl)]
    rcases he with rfl | rfl <;> norm_num [entry]
  · have : e' ≠ 0 := by rintro rfl; norm_num at he'
    simp [ind, this] at hiu

/-- The saddle `p` over `a`. -/
def saddle (a : ℝ) : (morseData a).critOfIndex 1 :=
  ⟨⟨a, ![0, 0, 0]⟩, mem_critOfIndex.2 ⟨_, by simp [crit], by simp [ind], rfl⟩⟩

/-- The saddle `q` over `a`. -/
def saddle' (a : ℝ) : (morseData a).critOfIndex 1 :=
  ⟨⟨a, ![1, 0, 0]⟩, mem_critOfIndex.2 ⟨_, by simp [crit], by simp [ind], rfl⟩⟩

/-- A minimum over `a`. -/
def minimum (a : ℝ) : (morseData a).critOfIndex 0 :=
  ⟨⟨a, ![1, 1, 0]⟩, mem_critOfIndex.2 ⟨_, by simp [crit], by simp [ind], rfl⟩⟩

/-- The image of `p` under parallel transport. -/
theorem transport_saddle : transport 1 (Finsupp.single (saddle (-1)) 1) =
    Finsupp.single (saddle 1) 1 + Finsupp.single (saddle' 1) 1 := by
  classical
  refine Finsupp.ext fun y ↦ (transport_single _ _).trans ?_
  have hy : y = saddle 1 ∨ y = saddle' 1 := by
    obtain ⟨v, hv, hi, h⟩ := mem_critOfIndex.1 y.2
    rcases crit_cases hv with ⟨rfl | rfl, -⟩ | ⟨e, he, rfl⟩
    · exact .inl (Subtype.ext h)
    · exact .inr (Subtype.ext h)
    · have : e ≠ 0 := by rintro rfl; norm_num at he
      simp [ind, this] at hi
  rcases hy with rfl | rfl
  · have h : (Finsupp.single (saddle' 1) (1 : ℤ)) (saddle 1) = 0 := by
      rw [Finsupp.single_apply, if_neg]
      exact fun h ↦ one_ne_zero (congrArg (fun z : (morseData 1).critOfIndex 1 ↦ z.1.2 0) h)
    rw [Finsupp.add_apply, h, Finsupp.single_eq_same]
    simp [entry, saddle]
  · simp [entry, saddle, saddle']

/-- If a map that sends `p` to `p + c q` commutes with the boundary operators, then `c = 1`. -/
theorem eq_one_of_comp_eq {c : ℤ} {T : (morseData (-1)).Chains 1 →ₗ[ℤ] (morseData 1).Chains 1}
    (hT : T (Finsupp.single (saddle (-1)) 1) =
      Finsupp.single (saddle 1) 1 + c • Finsupp.single (saddle' 1) 1)
    (h : (morseData 1).boundary 0 ∘ₗ T = transport 0 ∘ₗ (morseData (-1)).boundary 0) : c = 1 := by
  classical
  have h1 := DFunLike.congr_fun (LinearMap.congr_fun h (Finsupp.single (saddle (-1)) 1)) (minimum 1)
  change (morseData 1).boundary 0 (T (Finsupp.single (saddle (-1)) 1)) (minimum 1) =
    transport 0 ((morseData (-1)).boundary 0 (Finsupp.single (saddle (-1)) 1)) (minimum 1) at h1
  rw [hT, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, boundary_single,
    boundary_single, apply_eq_sum (transport 0)] at h1
  simp only [transport_single, boundary_single] at h1
  rw [sum_zero fun z ↦
    (morseData (-1)).incidence (saddle (-1)) z * entry z.2 (minimum 1).1.2] at h1
  simp only [saddle, saddle', minimum, incidence_zero (Or.inl rfl), incidence_zero (Or.inr rfl),
    incidence_one (Or.inl rfl)] at h1
  norm_num [entry] at h1
  linarith

end ComplementaryLemmas.ZPath.OddSlide
