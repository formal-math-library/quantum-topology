/-
Exchanging two consecutive edges of a collapse in the interior.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.HiddenGraph
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.ConfigurationScales
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList

/-!
# Exchanging two consecutive edges

A point which carries exactly two edges of a collapse in the interior, one from either side, may
be reflected in the midpoint of its two neighbours.  This exchanges the two edge vectors; the two
forms of degree `n` commute up to `(-1) ^ n`, the reflection changes the orientation by
`(-1) ^ (n + 1)`, so the fibre integral vanishes.

## Main results

* `BVBFV.volume_interiorRelative_eq`: two points meet on a null set.
* `BVBFV.integral_interiorFaceValue_consecutive`: **the integral vanishes.**
-/

open Set Filter Module MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n j q : ℕ}

/-- Two points of a collapse meet on a null set. -/
theorem volume_interiorRelative_eq {ε : ℝ} (hε : ε ≠ 0) {a b : Fin (j + 2)} (hab : a ≠ b) :
    (volume : Measure (ConfigurationVector n j 1))
      {u | interiorRelative ε u a = interiorRelative ε u b} = 0 := by
  rcases eq_empty_or_nonempty {u : ConfigurationVector n j 1 |
    interiorRelative ε u a = interiorRelative ε u b} with h | ⟨u₀, hu₀ : _ = _⟩
  · rw [h, measure_empty]
  set K : ConfigurationVector n j 1 →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    interiorRelativeDeriv b - interiorRelativeDeriv a with hK
  have hK0 : K ≠ 0 := by
    intro h0
    have hD : ∀ ξ, interiorRelativeDeriv b ξ = interiorRelativeDeriv a ξ := fun ξ => by
      have := congrArg (fun L : ConfigurationVector n j 1 →L[ℝ] _ => L ξ) h0
      simpa [K, sub_eq_zero] using this
    have hbad : ∀ v : Fin j, ∀ c, c ≠ v.succ.succ →
        interiorRelativeDeriv (n := n) c (Pi.single v (EuclideanSpace.single 0 1), 0) ≠
          interiorRelativeDeriv v.succ.succ (Pi.single v (EuclideanSpace.single 0 1), 0) := by
      intro v c hc
      refine ne_of_eq_of_ne (b := 0) ?_ ?_
      · refine Fin.cases ?_ (fun c' => Fin.cases ?_ (fun c'' hc => ?_) c') c hc
        · simp [interiorRelativeDeriv]
        · simp [interiorRelativeDeriv]
        · simp only [interiorRelativeDeriv, Fin.cons_succ, ContinuousLinearMap.comp_apply]
          exact Pi.single_eq_of_ne (fun h => hc (congrArg (fun z : Fin j => z.succ.succ) h)) _
      · simp only [interiorRelativeDeriv, Fin.cons_succ]
        intro h
        simpa using (congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) => x 0) h).symm
    obtain ⟨hr0, hr1⟩ := interiorRelative_zero_one ε u₀
    rcases eq_or_ne a 0 with rfl | ha
    · rcases eq_or_ne b 1 with rfl | hb1
      · rw [hr0] at hu₀
        exact hε (by rw [← hr1, ← hu₀]; rfl)
      · obtain ⟨v, rfl⟩ : ∃ v : Fin j, v.succ.succ = b :=
          ⟨⟨b.1 - 2, by have := b.2; have : b.1 ≠ 0 := fun h => hab (Fin.ext h.symm)
                        have : b.1 ≠ 1 := fun h => hb1 (Fin.ext h); omega⟩,
            Fin.ext (by have : b.1 ≠ 0 := fun h => hab (Fin.ext h.symm)
                        have : b.1 ≠ 1 := fun h => hb1 (Fin.ext h); simp; omega)⟩
        exact hbad v 0 hab (hD _).symm
    rcases eq_or_ne a 1 with rfl | ha1
    · rcases eq_or_ne b 0 with rfl | hb
      · rw [hr0] at hu₀
        exact hε (by rw [← hr1, hu₀]; rfl)
      · obtain ⟨v, rfl⟩ : ∃ v : Fin j, v.succ.succ = b :=
          ⟨⟨b.1 - 2, by have := b.2; have : b.1 ≠ 0 := fun h => hb (Fin.ext h)
                        have : b.1 ≠ 1 := fun h => hab (Fin.ext h.symm); omega⟩,
            Fin.ext (by have : b.1 ≠ 0 := fun h => hb (Fin.ext h)
                        have : b.1 ≠ 1 := fun h => hab (Fin.ext h.symm); simp; omega)⟩
        exact hbad v 1 hab (hD _).symm
    obtain ⟨v, rfl⟩ : ∃ v : Fin j, v.succ.succ = a :=
      ⟨⟨a.1 - 2, by have := a.2; have : a.1 ≠ 0 := fun h => ha (Fin.ext h)
                    have : a.1 ≠ 1 := fun h => ha1 (Fin.ext h); omega⟩,
        Fin.ext (by have : a.1 ≠ 0 := fun h => ha (Fin.ext h)
                    have : a.1 ≠ 1 := fun h => ha1 (Fin.ext h); simp; omega)⟩
    exact hbad v b hab.symm (hD _)
  have hset : {u : ConfigurationVector n j 1 |
      interiorRelative ε u a = interiorRelative ε u b} ⊆
      (fun u => u + -u₀) ⁻¹' (LinearMap.ker K.toLinearMap : Set (ConfigurationVector n j 1)) := by
    intro u (hu : _ = _)
    have ha := interiorRelative_add ε u₀ (u + -u₀) a
    have hb := interiorRelative_add ε u₀ (u + -u₀) b
    simp only [add_neg_cancel_comm_assoc] at ha hb
    show K (u + -u₀) = 0
    rw [hu, hb, hu₀] at ha
    exact sub_eq_zero.2 (add_left_cancel ha)
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := j) (m := 1)
  refine measure_mono_null hset ?_
  rw [measure_preimage_add_right]
  exact Measure.addHaar_submodule _ _ fun h => hK0 (ContinuousLinearMap.coe_injective
    (LinearMap.ker_eq_top.1 h))

/-- The relative positions of distinct points are all up to a null set. -/
theorem interiorDomain_ae_eq_univ {ε : ℝ} (hε : ε ≠ 0) :
    (interiorDomain ε : Set (ConfigurationVector n j 1)) =ᵐ[volume] univ := by
  rw [ae_eq_univ]
  refine measure_mono_null (t := ⋃ e : {e : Fin (j + 2) × Fin (j + 2) // e.1 ≠ e.2},
    {u | interiorRelative ε u e.1.1 = interiorRelative ε u e.1.2}) (fun u hu => ?_)
    (measure_iUnion_null fun e => volume_interiorRelative_eq hε e.2)
  simp only [interiorDomain, mem_compl_iff, mem_ofPred_eq, Function.Injective, not_forall] at hu
  obtain ⟨a, b, h, hne⟩ := hu
  exact mem_iUnion.2 ⟨⟨(a, b), hne⟩, h⟩

/-- The reflection of the point `i + 2` in the midpoint of `a` and `c`. -/
def pointReflection (i : Fin j) (a c : Fin (j + 2)) (ε : ℝ) (u : ConfigurationVector n j 1) :
    ConfigurationVector n j 1 :=
  (Function.update u.1 i (interiorRelative ε u a + interiorRelative ε u c - u.1 i), u.2)

/-- Its linear part. -/
def pointReflectionLinear (i : Fin j) (a c : Fin (j + 2)) :
    ConfigurationVector n j 1 →L[ℝ] ConfigurationVector n j 1 :=
  let q : Fin j → ConfigurationVector n j 1 →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := fun w =>
    (ContinuousLinearMap.proj w).comp (ContinuousLinearMap.fst ℝ _ _)
  (ContinuousLinearMap.pi fun w => if w = i then
      interiorRelativeDeriv a + interiorRelativeDeriv c - q i else q w).prod
    (ContinuousLinearMap.snd ℝ _ _)

variable {i : Fin j} {a c : Fin (j + 2)}

/-- The reflection is affine. -/
theorem pointReflection_eq (ε : ℝ) (u : ConfigurationVector n j 1) :
    pointReflection i a c ε u = pointReflectionLinear i a c u + pointReflection i a c ε 0 := by
  have ha := interiorRelative_add ε 0 u a
  have hc := interiorRelative_add ε 0 u c
  rw [zero_add] at ha hc
  refine Prod.ext (funext fun w => ?_) (by simp [pointReflection, pointReflectionLinear])
  by_cases hw : w = i
  · subst hw
    simp [pointReflection, pointReflectionLinear, ha, hc]
    abel
  · simp [pointReflection, pointReflectionLinear, hw]

/-- Positions other than the reflected one stay. -/
theorem interiorRelative_pointReflection {ε : ℝ} (u : ConfigurationVector n j 1)
    {w : Fin (j + 2)} (hw : w ≠ i.succ.succ) :
    interiorRelative ε (pointReflection i a c ε u) w = interiorRelative ε u w := by
  refine Fin.cases ?_ (fun w' => Fin.cases ?_ (fun w'' hw => ?_) w') w hw
  · exact fun _ => rfl
  · exact fun _ => rfl
  · exact Function.update_of_ne (fun h => hw (congrArg (fun z : Fin j => z.succ.succ) h)) _ _

/-- The displacement of the positions under the linear part. -/
theorem interiorRelativeDeriv_pointReflectionLinear (h : ConfigurationVector n j 1)
    (w : Fin (j + 2)) :
    interiorRelativeDeriv w (pointReflectionLinear i a c h) =
      if w = i.succ.succ then interiorRelativeDeriv a h + interiorRelativeDeriv c h -
        interiorRelativeDeriv w h
      else interiorRelativeDeriv w h := by
  refine Fin.cases ?_ (fun w' => Fin.cases ?_ (fun w'' => ?_) w') w
  · simp [interiorRelativeDeriv, pointReflectionLinear, (Fin.succ_ne_zero _).symm]
  · rw [if_neg fun h => by simp [Fin.ext_iff] at h]
    simp [interiorRelativeDeriv, pointReflectionLinear]
  · by_cases hw : w'' = i
    · subst hw
      simp [interiorRelativeDeriv, pointReflectionLinear]
    · simp [interiorRelativeDeriv, pointReflectionLinear, hw, Fin.succ_inj]

/-- The determinant of the linear part. -/
theorem det_pointReflectionLinear (ha : a ≠ i.succ.succ) (hc : c ≠ i.succ.succ) :
    LinearMap.det (pointReflectionLinear (n := n) i a c).toLinearMap = (-1) ^ (n + 1) := by
  classical
  set k : ConfigurationVector n j 1 →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (2⁻¹ : ℝ) • (interiorRelativeDeriv a + interiorRelativeDeriv c) with hk
  set σ : ConfigurationVector n j 1 →ₗ[ℝ] ConfigurationVector n j 1 :=
    (LinearMap.inl ℝ _ _ ∘ₗ LinearMap.single ℝ (fun _ => EuclideanSpace ℝ (Fin (n + 1))) i) ∘ₗ
      k.toLinearMap with hσ
  have hblock : ∀ (x : EuclideanSpace ℝ (Fin (n + 1))) (w : Fin (j + 2)), w ≠ i.succ.succ →
      interiorRelativeDeriv w ((Pi.single i x, 0) : ConfigurationVector n j 1) = 0 := by
    intro x w hw
    refine Fin.cases (fun _ => ?_) (fun w' => Fin.cases (fun _ => ?_) (fun w'' hw => ?_) w') w hw
    · simp [interiorRelativeDeriv]
    · simp [interiorRelativeDeriv]
    · simp only [interiorRelativeDeriv, Fin.cons_succ, ContinuousLinearMap.comp_apply]
      exact Pi.single_eq_of_ne (fun h => hw (congrArg (fun z : Fin j => z.succ.succ) h)) _
  have hσσ : σ ∘ₗ σ = 0 := LinearMap.ext fun h => by
    simp [σ, k, hblock _ _ ha, hblock _ _ hc]
  let S : ConfigurationVector n j 1 ≃ₗ[ℝ] ConfigurationVector n j 1 :=
    LinearEquiv.ofLinearMap (LinearMap.id + σ) (LinearMap.id - σ)
      (by rw [LinearMap.add_comp, LinearMap.comp_sub, LinearMap.comp_sub]; simp [hσσ])
      (by rw [LinearMap.sub_comp, LinearMap.comp_add, LinearMap.comp_add]; simp [hσσ])
  let N : ConfigurationVector n j 1 →ₗ[ℝ] ConfigurationVector n j 1 :=
    (LinearMap.pi fun w => (if w = i then (-1 : ℝ) else 1) •
        (LinearMap.proj w ∘ₗ LinearMap.fst ℝ _ _)).prod (LinearMap.snd ℝ _ _)
  have hL : (pointReflectionLinear (n := n) i a c).toLinearMap =
      (S : ConfigurationVector n j 1 →ₗ[ℝ] _) ∘ₗ N ∘ₗ
        (S.symm : ConfigurationVector n j 1 →ₗ[ℝ] _) := by
    refine LinearMap.ext fun h => Prod.ext (funext fun w => ?_) ?_
    · have hk' : ∀ g : ConfigurationVector n j 1, k (N g) = k g := fun g => by
        have hN : N g = g + (Pi.single i (-(2 : ℝ) • g.1 i), 0) := by
          refine Prod.ext (funext fun w => ?_) (by simp [N])
          by_cases hw : w = i
          · subst hw; simp [N]; module
          · simp [N, hw]
        rw [hN, map_add]
        simp [k, hblock _ _ ha, hblock _ _ hc]
      have hk'' : k ((LinearMap.id - σ : ConfigurationVector n j 1 →ₗ[ℝ] _) h) = k h := by
        rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub]
        simp [σ, k, hblock _ _ ha, hblock _ _ hc]
      by_cases hw : w = i
      · subst hw
        have : (S (N ((LinearMap.id - σ : ConfigurationVector n j 1 →ₗ[ℝ] _) h))).1 w =
            (N ((LinearMap.id - σ : ConfigurationVector n j 1 →ₗ[ℝ] _) h)).1 w +
              k (N ((LinearMap.id - σ : ConfigurationVector n j 1 →ₗ[ℝ] _) h)) := by
          simp [S, σ]
          abel
        refine Eq.trans ?_ this.symm
        rw [hk', hk'']
        simp [N, σ, pointReflectionLinear, k]
        module
      · simp [S, σ, N, pointReflectionLinear, hw]
    · simp [S, σ, N, pointReflectionLinear]
  rw [hL, LinearMap.det_conj]
  set e := coordinateBasis n j 1
  let s : Fin (j * (n + 1) + 1 * n) → ℝ := fun l => match coordinateIndex n j 1 l with
    | Sum.inl (w, _) => if w = i then -1 else 1
    | Sum.inr _ => 1
  have hNe : N ∘ e = fun l => s l • e l := funext fun l => by
    obtain ⟨l, rfl⟩ := (coordinateIndex n j 1).symm.surjective l
    rw [Function.comp_apply, coordinateBasis_eq_interiorFrame]
    rcases l with ⟨w, x⟩ | ⟨w, x⟩
    · refine Prod.ext (funext fun w' => ?_) ?_
      · by_cases h : w' = w
        · subst h
          by_cases hi : w' = i <;> simp [N, interiorFrame, s, hi]
        · by_cases hi : w' = i <;> by_cases hw : w = i <;> simp_all [N, interiorFrame, s]
      · by_cases hw : w = i <;> simp [N, interiorFrame, s, hw]
    · refine Prod.ext (funext fun w' => ?_) ?_
      · by_cases hi : w' = i <;> simp [N, interiorFrame, s, hi]
      · simp [N, interiorFrame, s]
  have h1 := e.det_comp N e
  rw [hNe, AlternatingMap.map_smul_univ, e.det_self, mul_one, smul_eq_mul, mul_one] at h1
  rw [← h1, ← Equiv.prod_comp (coordinateIndex n j 1).symm s, Fintype.prod_sum_type]
  simp only [s, Equiv.apply_symm_apply, Fintype.prod_prod_type]
  rw [Finset.prod_comm (γ := Fin j)]
  simp

variable
  {α : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}

/-- Reflecting exchanges the two edges: the product changes its sign. -/
theorem interiorFaceValue_pointReflection (ha : a ≠ i.succ.succ) (hc : c ≠ i.succ.succ)
    {rest : List (Fin (j + 2) × Fin (j + 2))}
    (hrest : ∀ e ∈ rest, e.1 ≠ i.succ.succ ∧ e.2 ≠ i.succ.succ) (ε : ℝ)
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) (u : ConfigurationVector n j 1) :
    interiorFaceValue α ε ((a, i.succ.succ) :: (i.succ.succ, c) :: rest) v
        (pointReflection i a c ε u) =
      -interiorFaceValue α ε ((a, i.succ.succ) :: (i.succ.succ, c) :: rest) v u := by
  set b := i.succ.succ with hb
  set R := pointReflection i a c ε u with hR
  set L := pointReflectionLinear (n := n) i a c with hL
  let A : InteriorSpace n j →L[ℝ] InteriorSpace n j :=
    (ContinuousLinearMap.fst ℝ _ _).prod (L.comp (ContinuousLinearMap.snd ℝ _ _))
  have hrb : interiorRelative ε R b =
      interiorRelative ε u a + interiorRelative ε u c - interiorRelative ε u b := by
    simp [R, b, interiorRelative, pointReflection]
  have hra := interiorRelative_pointReflection (a := a) (c := c) (ε := ε) u ha
  have hrc := interiorRelative_pointReflection (a := a) (c := c) (ε := ε) u hc
  have hedge : ∀ e e' : Fin (j + 2) × Fin (j + 2),
      interiorRelative ε R e.2 - interiorRelative ε R e.1 =
        interiorRelative ε u e'.2 - interiorRelative ε u e'.1 →
      (∀ h, interiorRelativeDeriv e.2 (L h) - interiorRelativeDeriv e.1 (L h) =
        interiorRelativeDeriv e'.2 h - interiorRelativeDeriv e'.1 h) →
      (interiorEdgeForm α ε R e).comp A = interiorEdgeForm α ε u e' := fun e e' h h' => by
    refine Sigma.ext rfl (heq_of_eq ?_)
    show ((α _).compContinuousLinearMap (interiorEdgeDeriv e.1 e.2)).compContinuousLinearMap A =
      (α _).compContinuousLinearMap (interiorEdgeDeriv e'.1 e'.2)
    rw [h]
    ext z
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext l
    exact Prod.ext rfl (h' _)
  have hfix : ∀ w, w ≠ b → ∀ h, interiorRelativeDeriv w (L h) = interiorRelativeDeriv w h :=
    fun w hw h => by rw [hL, interiorRelativeDeriv_pointReflectionLinear, if_neg hw]
  have hbL : ∀ h, interiorRelativeDeriv b (L h) =
      interiorRelativeDeriv a h + interiorRelativeDeriv c h - interiorRelativeDeriv b h :=
    fun h => by rw [hL, interiorRelativeDeriv_pointReflectionLinear, if_pos rfl]
  have hlist : (((a, b) :: (b, c) :: rest).map (interiorEdgeForm α ε R)).map (·.comp A) =
      interiorEdgeForm α ε u (b, c) :: interiorEdgeForm α ε u (a, b) ::
        rest.map (interiorEdgeForm α ε u) := by
    simp only [List.map_cons, List.map_map, List.cons.injEq]
    refine ⟨hedge _ _ (by rw [hrb, hra]; abel) fun h => by rw [hbL, hfix _ ha]; abel,
      hedge _ _ (by rw [hrb, hrc]; abel) fun h => by rw [hbL, hfix _ hc]; abel,
      List.map_congr_left fun e he => hedge e e ?_ fun h => ?_⟩
    · rw [interiorRelative_pointReflection u (hrest e he).1,
        interiorRelative_pointReflection u (hrest e he).2]
    · rw [hfix _ (hrest e he).1, hfix _ (hrest e he).2]
  have hA : (A : InteriorSpace n j → InteriorSpace n j) ∘
      (Fin.append (fun l => ((v l, 0) : InteriorSpace n j)) fun l => (0, interiorFrame n j l)) =
      Fin.append (fun l => ((v l, 0) : InteriorSpace n j))
        (LinearMap.inr ℝ (EuclideanSpace ℝ (Fin (n + 1))) (ConfigurationVector n j 1) ∘
          L.toLinearMap ∘ coordinateBasis n j 1) := by
    funext l
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · simp [A]
    · simp [A, coordinateBasis_eq_interiorFrame]
  have h1 := wedgeValue_map_comp (((a, b) :: (b, c) :: rest).map (interiorEdgeForm α ε R)) A
    (Fin.append (fun l => ((v l, 0) : InteriorSpace n j)) fun l => (0, interiorFrame n j l))
  rw [hlist, hA, wedgeValue_swap] at h1
  rw [← wedgeForm_apply (N := q + (j * (n + 1) + 1 * n))
      (((a, b) :: (b, c) :: rest).map (interiorEdgeForm α ε R)),
    apply_append_eq_det_mul, det_pointReflectionLinear ha hc,
    coordinateBasis_eq_interiorFrame, wedgeForm_apply] at h1
  have h2 : (-1 : ℝ) ^ (n * n) = (-1) ^ n := by
    rcases Nat.even_or_odd n with hn | hn
    · rw [(hn.mul_left n).neg_one_pow, hn.neg_one_pow]
    · rw [(hn.mul hn).neg_one_pow, hn.neg_one_pow]
  change (-1 : ℝ) ^ (n * n) * interiorFaceValue α ε ((a, b) :: (b, c) :: rest) v u =
    (-1 : ℝ) ^ (n + 1) * interiorFaceValue α ε ((a, b) :: (b, c) :: rest) v R at h1
  rw [h2, pow_succ, mul_assoc] at h1
  have h3 := mul_left_cancel₀ (pow_ne_zero n (neg_ne_zero.2 (one_ne_zero (α := ℝ)))) h1
  linarith

/-- The reflection keeps the measure. -/
theorem measurePreserving_pointReflection (ha : a ≠ i.succ.succ) (hc : c ≠ i.succ.succ) (ε : ℝ) :
    MeasurePreserving (pointReflection (n := n) i a c ε) volume volume := by
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := j) (m := 1)
  have hdet := det_pointReflectionLinear (n := n) ha hc
  have hL : MeasurePreserving (pointReflectionLinear (n := n) i a c) volume volume := by
    refine ⟨(pointReflectionLinear i a c).continuous.measurable, ?_⟩
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar
      (volume : Measure (ConfigurationVector n j 1))
      (f := (pointReflectionLinear (n := n) i a c).toLinearMap) (by rw [hdet]; simp)
    rw [hdet] at h
    simpa using h
  have h : pointReflection (n := n) i a c ε =
      (fun u => u + pointReflection i a c ε 0) ∘ pointReflectionLinear i a c :=
    funext (pointReflection_eq ε)
  rw [h]
  exact (measurePreserving_add_right volume _).comp hL

/-- **Two consecutive edges at a point with no other edge**: the fibre integral vanishes. -/
theorem integral_interiorFaceValue_consecutive {ε : ℝ} (hε : ε ≠ 0) (ha : a ≠ i.succ.succ)
    (hc : c ≠ i.succ.succ) {rest : List (Fin (j + 2) × Fin (j + 2))}
    (hrest : ∀ e ∈ rest, e.1 ≠ i.succ.succ ∧ e.2 ≠ i.succ.succ)
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    ∫ u in interiorDomain ε,
      interiorFaceValue α ε ((a, i.succ.succ) :: (i.succ.succ, c) :: rest) v u = 0 := by
  rw [setIntegral_congr_set (interiorDomain_ae_eq_univ hε), setIntegral_univ]
  set f := interiorFaceValue α ε ((a, i.succ.succ) :: (i.succ.succ, c) :: rest) v with hf
  have hinv : Function.Involutive (pointReflection (n := n) i a c ε) := fun u => by
    refine Prod.ext (funext fun w => ?_) rfl
    by_cases hw : w = i
    · subst hw
      simp only [pointReflection, Function.update_self]
      rw [← pointReflection, interiorRelative_pointReflection u ha,
        interiorRelative_pointReflection u hc]
      abel
    · simp [pointReflection, hw]
  let e := MeasurableEquiv.ofInvolutive _ hinv
    (measurePreserving_pointReflection (n := n) ha hc ε).measurable
  have h1 := MeasurePreserving.integral_comp' (f := e)
    (measurePreserving_pointReflection (n := n) ha hc ε) f
  have h2 : ∀ u, f (e u) = -f u := fun u =>
    interiorFaceValue_pointReflection ha hc hrest ε v u
  simp only [h2, integral_neg] at h1
  linarith

end BVBFV
