import Canon.Lemmas.ComplementaryLemmas.CompactBoson.Derivative
import Canon.Lemmas.ComplementaryLemmas.PlaneIntegral.Sesquilinear

/-!
# The radius of the free boson as a marginal coupling

The derivative of the correlators of the free boson on a circle with respect to the logarithm of the
radius is the finite part of the integral over the plane of the correlators with one more product of
the two currents, divided by `π`.
-/

open MeasureTheory Filter Topology

open scoped ComplexConjugate

noncomputable section

namespace ComplementaryLemmas.CompactBoson

open PlaneIntegral

variable {l : List (Label × ℂ)} {δ : ℝ}

theorem current_eq_poles (p : Label → ℝ) (l : List (Label × ℂ)) (z : ℂ) :
    current p l z = poles 1 (fun i : Fin l.length => (p l[i].1 : ℂ)) (fun i => l[i].2) z := by
  rw [current, poles, ← Fin.sum_univ_fun_getElem]
  simp [div_eq_mul_inv]

/-- The part of the holomorphic currents without one of their points. -/
def contractedPart (p : Label → ℝ) (l : List (Label × ℂ)) (a : marginalPoints l) : ℂ :=
  wick propagator (current p l) ((marginalPoints l).erase a)

theorem currentPart_cons_none_eq_poles {p : Label → ℝ} (hp : p none = 0) {z : ℂ}
    (hz : (none, z) ∉ l) : currentPart p ((none, z) :: l) =
      currentPart p l * poles 1 (fun i : Fin l.length => (p l[i].1 : ℂ)) (fun i => l[i].2) z +
        poles 2 (contractedPart p l) Subtype.val z := by
  rw [currentPart_cons_none hp hz, current_eq_poles, mul_comm, poles, poles,
    ← Finset.sum_coe_sort (marginalPoints l)]
  simp only [contractedPart, propagator, mul_comm]

/-- The points at which fields stand. -/
def points (l : List (Label × ℂ)) : Finset ℂ := (l.map Prod.snd).toFinset

theorem getElem_mem_points (l : List (Label × ℂ)) (i : Fin l.length) : l[i].2 ∈ points l :=
  List.mem_toFinset.2 (List.mem_map_of_mem (List.getElem_mem i.2))

theorem marginalPoints_subset_points (l : List (Label × ℂ)) (a : marginalPoints l) :
    (a : ℂ) ∈ points l :=
  List.mem_toFinset.2 (List.mem_map_of_mem (mem_marginalPoints.1 a.2))

theorem injective_getElem (hl : l.Pairwise fun q r => q.2 ≠ r.2) :
    Function.Injective fun i : Fin l.length => l[i].2 := by
  have h : (l.map Prod.snd).Nodup := List.pairwise_map.2 hl
  intro i j hij
  have h1 := h.injective_get (a₁ := i.cast (by simp)) (a₂ := j.cast (by simp)) (by simpa using hij)
  exact Fin.ext (by simpa using congrArg Fin.val h1)

theorem notMem_of_mem_region (hδ : 0 < δ) {z : ℂ} (hz : z ∈ region 0 (points l) δ) :
    (none, z) ∉ l := fun h => by
  have h1 := hz.2 z (List.mem_toFinset.2 (List.mem_map_of_mem h))
  rw [sub_self, norm_zero] at h1
  exact hδ.not_gt h1

/-- The exchange of charges at one point, as it comes out of the integrals. -/
theorem exchangedPart_eq (p p' : Label → ℝ) (l : List (Label × ℂ)) :
    exchangedPart p p' l = ∑ a, contractedPart p l a *
      ∑ i : Fin l.length, (p' l[i].1 : ℂ) / ((a : ℂ) - l[i].2) := by
  rw [exchangedPart, ← Finset.sum_coe_sort (marginalPoints l)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [current, ← Fin.sum_univ_fun_getElem, mul_comm, contractedPart]
  rfl

/-- The product of the holomorphic and the antiholomorphic part as a sum over pairs of poles. -/
theorem currentPart_mul_conj {p p' : Label → ℝ} (hp : p none = 0) (hp' : p' none = 0) {z : ℂ}
    (hz : (none, z) ∉ l) : currentPart p ((none, z) :: l) * conj (currentPart p' ((none, z) :: l)) =
      currentPart p l * conj (currentPart p' l) *
        (poles 1 (fun i : Fin l.length => (p l[i].1 : ℂ)) (fun i => l[i].2) z *
          conj (poles 1 (fun i : Fin l.length => (p' l[i].1 : ℂ)) (fun i => l[i].2) z)) +
      currentPart p l * (poles 1 (fun i : Fin l.length => (p l[i].1 : ℂ)) (fun i => l[i].2) z *
        conj (poles 2 (contractedPart p' l) Subtype.val z)) +
      conj (currentPart p' l) * (poles 2 (contractedPart p l) Subtype.val z *
        conj (poles 1 (fun i : Fin l.length => (p' l[i].1 : ℂ)) (fun i => l[i].2) z)) +
      poles 2 (contractedPart p l) Subtype.val z *
        conj (poles 2 (contractedPart p' l) Subtype.val z) := by
  rw [currentPart_cons_none_eq_poles hp hz, currentPart_cons_none_eq_poles hp' hz, map_add, map_mul]
  ring

/-- The product of the holomorphic and the antiholomorphic part is integrable away from the
fields. -/
theorem integrableOn_currentPart {p p' : Label → ℝ} (hp : p none = 0) (hp' : p' none = 0)
    (l : List (Label × ℂ)) (hδ : 0 < δ) : IntegrableOn (fun z =>
      currentPart p ((none, z) :: l) * conj (currentPart p' ((none, z) :: l)))
      (region 0 (points l) δ) := by
  have hs := getElem_mem_points l
  have ha := marginalPoints_subset_points l
  refine IntegrableOn.congr_fun ?_ (fun z hz =>
    (currentPart_mul_conj hp hp' (notMem_of_mem_region hδ hz)).symm)
    (isOpen_region _ _ _).measurableSet
  exact ((((integrableOn_poles_mul_conj_poles 1 1 _ _ hs hs hδ).const_mul _).fun_add
    ((integrableOn_poles_mul_conj_poles 1 2 _ _ hs ha hδ).const_mul _)).fun_add
    ((integrableOn_poles_mul_conj_poles 2 1 _ _ ha hs hδ).const_mul _)).fun_add
    (integrableOn_poles_mul_conj_poles 2 2 _ _ ha ha hδ)

/-- **The regularised integral of the holomorphic times the antiholomorphic part.** -/
theorem tendsto_setIntegral_currentPart {p p' : Label → ℝ} (hp : p none = 0) (hp' : p' none = 0)
    (hl : l.Pairwise fun q r => q.2 ≠ r.2) (hs : (l.map fun q => p q.1).sum = 0) :
    Tendsto (fun δ => (∫ z in region 0 (points l) δ,
        currentPart p ((none, z) :: l) * conj (currentPart p' ((none, z) :: l))) +
      currentPart p l * conj (currentPart p' l) *
        ((l.map fun q => (p q.1 * p' q.1 : ℂ)).sum * ((2 * Real.pi * Real.log δ : ℝ) : ℂ)) -
      (∑ a, contractedPart p l a * conj (contractedPart p' l a)) * ((Real.pi / δ ^ 2 : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (-(Real.pi * (exchangedPart p p' l * conj (currentPart p' l) +
        currentPart p l * conj (exchangedPart p' p l) +
        2 * (l.map fun q => (l.map fun r =>
          ((p q.1 * p' r.1 * Real.log ‖q.2 - r.2‖ : ℝ) : ℂ)).sum).sum *
            (currentPart p l * conj (currentPart p' l)))))) := by
  set c : Fin l.length → ℂ := fun i => (p l[i].1 : ℂ)
  set c' : Fin l.length → ℂ := fun i => (p' l[i].1 : ℂ)
  set s : Fin l.length → ℂ := fun i => l[i].2
  have hsP : ∀ i, s i ∈ points l := getElem_mem_points l
  have haP := marginalPoints_subset_points l
  have h1 := (tendsto_poles_one_one c c' (injective_getElem hl) hsP).const_mul
    (currentPart p l * conj (currentPart p' l))
  have h2 := (tendsto_poles_one_two c (contractedPart p' l) hsP haP).const_mul (currentPart p l)
  have h3 := (tendsto_poles_two_one (contractedPart p l) c' haP hsP).const_mul
    (conj (currentPart p' l))
  have h4 := tendsto_poles_two_two (contractedPart p l) (contractedPart p' l)
    Subtype.val_injective haP
  have e1 : (∑ i, c i) = 0 := by
    rw [← Complex.ofReal_sum, ← Complex.ofReal_zero, ← hs, ← Fin.sum_univ_fun_getElem]
    rfl
  have e2 : ∑ i, c i * conj (c' i) = (l.map fun q => (p q.1 * p' q.1 : ℂ)).sum := by
    rw [← Fin.sum_univ_fun_getElem]
    simp only [c, c', Complex.conj_ofReal]
    rfl
  have e3 : ∑ a, conj (contractedPart p' l a) * ∑ i, c i / conj ((a : ℂ) - s i) =
      conj (exchangedPart p' p l) := by
    simp only [exchangedPart_eq, map_sum, map_mul, map_div₀, Complex.conj_ofReal]
    rfl
  have e4 : ∑ a, contractedPart p l a * ∑ i, conj (c' i) / ((a : ℂ) - s i) =
      exchangedPart p p' l := by
    simp only [exchangedPart_eq, c', Complex.conj_ofReal]
    rfl
  have e5 : ∑ i, ∑ j, c i * conj (c' j) * ((Real.log ‖s i - s j‖ : ℝ) : ℂ) =
      (l.map fun q => (l.map fun r =>
        ((p q.1 * p' r.1 * Real.log ‖q.2 - r.2‖ : ℝ) : ℂ)).sum).sum := by
    simp only [← Fin.sum_univ_fun_getElem, c, c', Complex.conj_ofReal, Complex.ofReal_mul]
    rfl
  rw [e5] at h1
  rw [e3] at h2
  rw [e4] at h3
  simp only [e1, e2, zero_mul, zero_add] at h1
  have h5 := ((h1.add h2).add h3).add h4
  have e6 : ∀ A B X Y Z : ℂ, A * B * -(2 * Real.pi * X) + A * -(Real.pi * Y) +
      B * -(Real.pi * Z) + 0 = -(Real.pi * (Z * B + A * Y + 2 * X * (A * B))) := fun A B X Y Z => by
    ring
  rw [e6] at h5
  refine h5.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have i1 := integrableOn_poles_mul_conj_poles 1 1 c c' hsP hsP hδ
  have i2 := integrableOn_poles_mul_conj_poles 1 2 c (contractedPart p' l) hsP haP hδ
  have i3 := integrableOn_poles_mul_conj_poles 2 1 (contractedPart p l) c' haP hsP hδ
  have i4 := integrableOn_poles_mul_conj_poles 2 2 (contractedPart p l) (contractedPart p' l)
    haP haP hδ
  rw [setIntegral_congr_fun (isOpen_region _ _ _).measurableSet fun z hz =>
    currentPart_mul_conj hp hp' (notMem_of_mem_region hδ hz),
    integral_add (((i1.const_mul _).fun_add (i2.const_mul _)).fun_add (i3.const_mul _)) i4,
    integral_add ((i1.const_mul _).fun_add (i2.const_mul _)) (i3.const_mul _),
    integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul]
  ring

theorem correlator_cons_none_eq_zero (R : ℝ) (z : ℂ)
    (hl : (l.map fun q => charge q.1).sum ≠ 0) : correlator R ((none, z) :: l) = 0 := by
  rw [correlator, if_neg]
  simpa [charge] using hl

/-- The correlators with one more product of currents are integrable away from the fields. -/
theorem integrableOn_correlator (R : ℝ) (l : List (Label × ℂ)) (hδ : 0 < δ) :
    IntegrableOn (fun z => correlator R ((none, z) :: l)) (region 0 (points l) δ) := by
  by_cases hs : (l.map fun q => charge q.1).sum = 0
  · simp only [correlator_cons_none R _ hs]
    exact (integrableOn_currentPart (by simp [momenta, charge]) (by simp [momenta, charge]) l
      hδ).mul_const _
  · simp only [correlator_cons_none_eq_zero R _ hs]
    exact integrableOn_zero

/-- **The regularised integral of the marginal field.** The finite part is `π` times the derivative
of the correlator in the logarithm of the radius. -/
theorem tendsto_setIntegral_correlator (R : ℝ) (hl : l.Pairwise fun q r => q.2 ≠ r.2) :
    ∃ a b : ℂ, Tendsto (fun δ => (∫ z in region 0 (points l) δ, correlator R ((none, z) :: l)) +
      a * ((Real.log δ : ℝ) : ℂ) + b * (((δ ^ 2)⁻¹ : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (Real.pi * variation R l)) := by
  by_cases hs : (l.map fun q => charge q.1).sum = 0
  · have h1 := (tendsto_setIntegral_currentPart (p := fun f => (momenta R f).1)
      (p' := fun f => (momenta R f).2) (by simp [momenta, charge]) (by simp [momenta, charge]) hl
      (sum_map_charge ((AddMonoidHom.fst ℝ ℝ).comp (FreeBoson.momentumWinding R)) hs)).mul_const
        (pairProd (pairFactor R) l)
    have h2 : ∀ z, correlator R ((none, z) :: l) = _ := fun z => correlator_cons_none R z hs
    simp only [h2, variation, if_pos hs, integral_mul_const]
    refine ⟨currentPart (fun f => (momenta R f).1) l *
        conj (currentPart (fun f => (momenta R f).2) l) *
        (l.map fun q => ((momenta R q.1).1 * (momenta R q.1).2 : ℂ)).sum * (2 * Real.pi) *
        pairProd (pairFactor R) l,
      -(∑ a, contractedPart (fun f => (momenta R f).1) l a *
        conj (contractedPart (fun f => (momenta R f).2) l a)) * Real.pi *
        pairProd (pairFactor R) l, ?_⟩
    convert h1 using 2 with δ
    · push_cast
      ring
    · simp only [logTerm]
      ring
  · exact ⟨0, 0, by simp [variation, hs, correlator_cons_none_eq_zero R _ hs]⟩

/-- **The radius is a marginal coupling.** At every radius `exp t` the correlators are
differentiable in `t`, and `π` times the derivative is the finite part of the integral of the
correlators with one more product of the two currents. -/
theorem exists_hasDerivAt_correlator (hl : l.Pairwise fun q r => q.2 ≠ r.2) (t : ℝ) :
    ∃ D a b : ℂ, HasDerivAt (fun u => correlator (Real.exp u) l) D t ∧
      Tendsto (fun δ => (∫ z in region 0 (points l) δ, correlator (Real.exp t) ((none, z) :: l)) +
        a * ((Real.log δ : ℝ) : ℂ) + b * (((δ ^ 2)⁻¹ : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (Real.pi * D)) := by
  obtain ⟨a, b, h⟩ := tendsto_setIntegral_correlator (Real.exp t) hl
  exact ⟨_, a, b, hasDerivAt_correlator hl t, h⟩

end ComplementaryLemmas.CompactBoson
