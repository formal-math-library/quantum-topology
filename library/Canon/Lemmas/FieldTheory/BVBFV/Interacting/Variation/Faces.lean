/-
Boundary faces whose edges carry combinations of forms.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Smooth
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeChange.TwoPointRegion
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.ClusterOrder
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FactorOrder
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.CutEdgeProduct

/-!
# Boundary faces along a polynomial family of propagators

Where each internal edge carries a linear combination of forms smooth on the two-point space, the
form of a boundary face is the combination of the forms with one of them chosen on each edge.  So
along a family `∑ i, t ^ i • e i` of propagators the form of a boundary face is a polynomial in `t`
whose coefficients are smooth forms on the part.

## Main results

* `BVBFV.variedFaceForm_sum`: **the expansion in the forms on the edges.**
* `BVBFV.boundaryFaceForm_with_eta`: the form for another propagator, as a varied form.
* `BVBFV.boundaryFaceForm_polynomial`: **the form along a polynomial family.**
* `BVBFV.exists_boundaryFaceForm_polynomial`: its coefficients are smooth forms on the part.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ}

/-- Finite combinations of forms smooth on the two-point space. -/
theorem isSmoothOnTwoPoints_sum {P : PolarisedManifold n} {q : ℕ} {I : Type*} (s : Finset I)
    (a : I → ℝ) {e : I → P.PairForm q} (he : ∀ i, IsSmoothOnTwoPoints P (e i)) :
    IsSmoothOnTwoPoints P (∑ i ∈ s, a i • e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isSmoothOnTwoPointsIn_univ_iff.1 (by
      rw [Finset.sum_empty]
      exact isSmoothOnTwoPointsIn_of_isSmoothFormOn
        (Manifold.isSmoothForm_zero.isSmoothFormOn _))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isSmoothOnTwoPointsIn_univ_iff.1
      (((isSmoothOnTwoPointsIn_univ_iff.2 (he i)).smul (a i)).add
        (isSmoothOnTwoPointsIn_univ_iff.2 ih))

/-- A product in which the factors of a list are combinations is a combination of products. -/
theorem wedgeValue_map_sum {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {J I : Type*}
    [Fintype I] (q : J → ℕ) (a : J → I → ℝ) (f : ∀ j, I → W [⋀^Fin (q j)]→L[ℝ] ℝ) :
    ∀ (L : List J) (pre : List (HomForm W)) {N : ℕ} (w : Fin N → W),
      wedgeValue (pre ++ L.map fun j => ⟨q j, ∑ i, a j i • f j i⟩) w =
        ∑ c : Fin L.length → I, (∏ k, a (L.get k) (c k)) *
          wedgeValue (pre ++ List.ofFn fun k => ⟨q (L.get k), f (L.get k) (c k)⟩) w
  | [], pre, N, w => by simp
  | j :: L, pre, N, w => by
    rw [List.map_cons, wedgeValue_sum]
    refine Eq.trans ?_ (Fintype.sum_equiv ((Fin.consEquiv fun _ : Fin (L.length + 1) => I) :
      I × (Fin L.length → I) ≃ (Fin (j :: L).length → I)) _ _ fun p => rfl)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [wedgeValue_smul, List.append_cons, wedgeValue_map_sum q a f L, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [Fin.prod_univ_succ, List.ofFn_succ, mul_assoc]
    exact .inl (.inl rfl)

/-- The same with the choices indexed by the members of a list without repetitions. -/
theorem wedgeValue_map_sum_of_nodup {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {J I : Type*} [Fintype I] [DecidableEq J] (q : J → ℕ) (a : J → I → ℝ)
    (f : ∀ j, I → W [⋀^Fin (q j)]→L[ℝ] ℝ) {L : List J} (hL : L.Nodup) (A : Finset J)
    (hA : ∀ j, j ∈ A ↔ j ∈ L) (pre : List (HomForm W)) {N : ℕ} (w : Fin N → W) :
    wedgeValue (pre ++ L.map fun j => ⟨q j, ∑ i, a j i • f j i⟩) w =
      ∑ c : A → I, (∏ j, a j.1 (c j)) * wedgeValue
        (pre ++ L.map fun j => ⟨q j, if hj : j ∈ A then f j (c ⟨j, hj⟩) else 0⟩) w := by
  let e : Fin L.length ≃ A := (hL.getEquiv L).trans (Equiv.subtypeEquivRight fun j => (hA j).symm)
  rw [wedgeValue_map_sum, ← Equiv.sum_comp (Equiv.arrowCongr e.symm (Equiv.refl I))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Equiv.prod_comp e]
  refine congrArg₂ (fun r l => r * wedgeValue (pre ++ l) w)
    (Finset.prod_congr rfl fun k _ => rfl) ?_
  conv_rhs => rw [← List.ofFn_get L, List.map_ofFn]
  refine congrArg List.ofFn (funext fun k => ?_)
  simp [e, hA]
  exact congrArg (fun z => f _ (c z)) (Subtype.ext rfl)

variable {k' : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {τ : Fin (k' + 1) → V.Monomial} {S : List (G.variables ι).Point}
  {Pj : HalfEdge V G τ S → Option (HalfEdge V G τ S)}

/-- The internal factors, the edges listed by their `A`-ends. -/
theorem internalFactorsWith_eq_append (η : HalfEdge V G τ S → Σ q, P.PairForm q)
    (x : Fin (k' + 1) → P.M) (yb : Fin (boundaryCount G S) → P.N) :
    internalFactorsWith η Pj x yb = vertexFactors V G τ S x yb ++
      ((insertionList V G τ S).filter (isInternalHead Pj)).map fun h =>
        (⟨(η h).1, (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
              [⋀^Fin (η h).1]→L[ℝ] ℝ
            from (η h).2 (h.point x yb, ((Pj h).getD h).point x yb)).compContinuousLinearMap
          ((h.pointDeriv yb).prod (((Pj h).getD h).pointDeriv yb))⟩, none) := by
  rw [internalFactorsWith, ← List.filterMap_eq_map, List.filterMap_filter]
  refine congrArg _ (List.filterMap_congr fun h _ => ?_)
  let F : HalfEdge V G τ S → Factor n (k' + 1) (boundaryCount G S) S.length := fun h' =>
    (⟨(η h).1, (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
          [⋀^Fin (η h).1]→L[ℝ] ℝ
        from (η h).2 (h.point x yb, h'.point x yb)).compContinuousLinearMap
      ((h.pointDeriv yb).prod (h'.pointDeriv yb))⟩, none)
  have key : ∀ z : Option (HalfEdge V G τ S), (match z, h.field with
      | some h', Sum.inl _ => some (F h')
      | _, _ => none) = if (z.isSome && h.field.isLeft) = true then some (F (z.getD h)) else none :=
    fun z => by rcases z with - | h' <;> rcases h.field with i | i <;> simp
  exact key (Pj h)

variable (V G τ S Pj) in
open Classical in
/-- The `A`-ends of the internal edges. -/
abbrev internalHeads : Finset (HalfEdge V G τ S) :=
  Finset.univ.filter fun h => isInternalHead Pj h = true

/-- A choice of one form on each edge. -/
abbrev edgeChoice {I : Type*} {d : HalfEdge V G τ S → ℕ} (e : ∀ h, I → P.PairForm (d h))
    (c : internalHeads V G τ S Pj → I) (h : HalfEdge V G τ S) : Σ q, P.PairForm q :=
  ⟨d h, if hh : h ∈ internalHeads V G τ S Pj then e h (c ⟨h, hh⟩) else 0⟩

/-- The integrand with combinations on the edges is the combination of the integrands with a
choice on each edge. -/
theorem faceIntegrandWith_sum {I : Type*} [Fintype I] {d : HalfEdge V G τ S → ℕ}
    (a : HalfEdge V G τ S → I → ℝ) (e : ∀ h, I → P.PairForm (d h)) {q : ℕ} (y : P.N)
    (v : Fin q → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (u : ConfigurationVector n k' (boundaryCount G S)) :
    faceIntegrandWith (fun h => ⟨d h, ∑ i, a h i • e h i⟩) Pj y v t u =
      ∑ c : internalHeads V G τ S Pj → I,
        (∏ h, a h.1 (c h)) * faceIntegrandWith (edgeChoice e c) Pj y v t u := by
  classical
  set x := (collapsePoints G y t ((0 : EuclideanSpace ℝ (Fin n)), u)).1
  set yb := (collapsePoints G y t ((0 : EuclideanSpace ℝ (Fin n)), u)).2
  set D := collapseDeriv G y t ((0 : EuclideanSpace ℝ (Fin n)), u)
  let Φ : ∀ h : HalfEdge V G τ S, P.PairForm (d h) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) × ConfigurationVector n k' (boundaryCount G S))
        [⋀^Fin (d h)]→L[ℝ] ℝ := fun h =>
    { toFun := fun α => ((show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
        [⋀^Fin (d h)]→L[ℝ] ℝ from α (h.point x yb, ((Pj h).getD h).point x yb)
      ).compContinuousLinearMap
        ((h.pointDeriv yb).prod (((Pj h).getD h).pointDeriv yb))).compContinuousLinearMap D
      map_add' := fun α β => ContinuousAlternatingMap.ext fun w => rfl
      map_smul' := fun c α => ContinuousAlternatingMap.ext fun w => rfl }
  have hΦ : ∀ h, Φ h (∑ i, a h i • e h i) = ∑ i, a h i • Φ h (e h i) := fun h => by
    simp only [map_sum, map_smul]
  have hfac : ∀ α : ∀ h, P.PairForm (d h),
      (internalFactorsWith (fun h => ⟨d h, α h⟩) Pj x yb).map (fun f =>
        (⟨f.1.1, f.1.2.compContinuousLinearMap D⟩ :
          HomForm (EuclideanSpace ℝ (Fin n) × ConfigurationVector n k' (boundaryCount G S)))) =
      (vertexFactors V G τ S x yb).map (fun f => ⟨f.1.1, f.1.2.compContinuousLinearMap D⟩) ++
        ((insertionList V G τ S).filter (isInternalHead Pj)).map fun h => ⟨d h, Φ h (α h)⟩ :=
    fun α => by
      rw [internalFactorsWith_eq_append, List.map_append, List.map_map]
      rfl
  have hA : ∀ h, h ∈ internalHeads V G τ S Pj ↔
      h ∈ (insertionList V G τ S).filter (isInternalHead Pj) := fun h => by
    simp [mem_insertionList]
  rw [faceIntegrandWith, hfac, List.map_congr_left (g := fun h => (⟨d h, ∑ i, a h i • Φ h (e h i)⟩ :
      HomForm (EuclideanSpace ℝ (Fin n) × ConfigurationVector n k' (boundaryCount G S))))
    fun h _ => by rw [hΦ], wedgeValue_map_sum_of_nodup d a (fun h i => Φ h (e h i))
      (nodup_insertionList.filter _) _ hA]
  refine Finset.sum_congr rfl fun c _ => congrArg _ ?_
  rw [faceIntegrandWith, hfac]
  refine congrArg (fun l => wedgeValue (_ ++ l) _) (List.map_congr_left fun h _ => ?_)
  split_ifs with hh
  · rfl
  · rw [map_zero]

variable (hincl : G.incl = P.incl) {inA : Bool}
  (hS : ∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J))
  (hPj : IsJoining V G τ S Pj)

/-- A choice among smooth forms is smooth. -/
theorem isSmoothOnTwoPoints_edgeChoice {I : Type*} {d : HalfEdge V G τ S → ℕ}
    {e : ∀ h, I → P.PairForm (d h)} (he : ∀ h i, IsSmoothOnTwoPoints P (e h i))
    (c : internalHeads V G τ S Pj → I) (h : HalfEdge V G τ S) :
    IsSmoothOnTwoPoints P (edgeChoice e c h).2 := by
  by_cases hh : h ∈ internalHeads V G τ S Pj
  · simpa [edgeChoice, hh] using he h (c ⟨h, hh⟩)
  · simpa [edgeChoice, hh] using
      isSmoothOnTwoPoints_sum (P := P) (q := d h) (∅ : Finset Empty) (fun _ => 0)
        (e := fun i => i.elim) fun i => i.elim

include hincl hS hPj in
/-- **The form of a boundary face with combinations on the edges** is the combination of the
forms with a choice on each edge. -/
theorem variedFaceForm_sum {I : Type*} [Fintype I] {d : HalfEdge V G τ S → ℕ}
    (a : HalfEdge V G τ S → I → ℝ) {e : ∀ h, I → P.PairForm (d h)}
    (he : ∀ h i, IsSmoothOnTwoPoints P (e h i)) (oN : Manifold.Orientation (𝓡 n) P.N) (q : ℕ) :
    variedFaceForm (fun h => ⟨d h, ∑ i, a h i • e h i⟩) Pj oN inA q =
      ∑ c : internalHeads V G τ S Pj → I,
        (∏ h, a h.1 (c h)) • variedFaceForm (edgeChoice e c) Pj oN inA q := by
  funext y
  rw [Finset.sum_apply]
  by_cases hy : y ∈ bif inA then G.aPart else G.aPartᶜ
  · have hη : ∀ h, IsSmoothOnTwoPoints P
        ((fun h => (⟨d h, ∑ i, a h i • e h i⟩ : Σ q, P.PairForm q)) h).2 := fun h =>
      isSmoothOnTwoPoints_sum _ _ (he h)
    refine ContinuousAlternatingMap.ext fun v => ?_
    refine (variedFaceForm_apply hincl hη hS hPj oN hy v).trans ?_
    simp only [ContinuousAlternatingMap.sum_apply, Pi.smul_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    have hc := fun c : internalHeads V G τ S Pj → I =>
      faceIntegrandWith_converges hincl (isSmoothOnTwoPoints_edgeChoice he c) hS hPj y v
    have hlim : ∀ u ∈ relativeDomain (n := n) (k' := k') (boundaryCount G S),
        (limUnder (𝓝[>] 0) fun t => faceIntegrandWith
            (fun h => ⟨d h, ∑ i, a h i • e h i⟩) Pj y v t u) =
          ∑ c : internalHeads V G τ S Pj → I, (∏ h, a h.1 (c h)) *
            limUnder (𝓝[>] 0) fun t => faceIntegrandWith (edgeChoice e c) Pj y v t u := by
      intro u hu
      refine Tendsto.limUnder_eq ?_
      exact (tendsto_finsetSum _ fun c _ =>
        (tendsto_nhds_limUnder ((hc c).1 u hu)).const_mul _).congr fun t =>
          (faceIntegrandWith_sum a e y v t u).symm
    rw [setIntegral_congr_fun isOpen_relativeDomain.measurableSet hlim,
      integral_finsetSum _ fun c _ => (hc c).2.const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_const_mul, mul_left_comm]
    exact congrArg _ (variedFaceForm_apply hincl (isSmoothOnTwoPoints_edgeChoice he c) hS hPj oN
      hy v).symm
  · rw [show variedFaceForm (fun h => ⟨d h, ∑ i, a h i • e h i⟩) Pj oN inA q y = 0 from
      if_neg hy]
    refine (Finset.sum_eq_zero fun c _ => ?_).symm
    rw [Pi.smul_apply, show variedFaceForm (edgeChoice e c) Pj oN inA q y = 0 from if_neg hy,
      smul_zero]

/-! ### Another propagator with the same variables

The points and fields of the insertions do not see the propagator, but only after a case
distinction on the insertion. -/

section Propagator

variable (η : P.PairForm n)

/-- The boundary forms do not see the propagator. -/
theorem boundaryForm_with_eta (a : Fin S.length) (y : P.N) :
    boundaryForm (G := { G with eta := η }) (l := S) a y = boundaryForm a y := by
  unfold boundaryForm
  rcases S.get a with ⟨(s | ⟨inA, I, q⟩), c⟩ <;> rfl

/-- The fields of the insertions do not see the propagator. -/
theorem field_with_eta (h : HalfEdge V G τ S) :
    HalfEdge.field (G := { G with eta := η }) h = h.field := by
  rcases h with h | h <;> rfl

/-- The points of the insertions do not see the propagator. -/
theorem point_with_eta (x : Fin (k' + 1) → P.M) (yb : Fin (boundaryCount G S) → P.N)
    (h : HalfEdge V G τ S) :
    HalfEdge.point (G := { G with eta := η }) x yb h = HalfEdge.point (G := G) x yb h := by
  rcases h with h | h <;> rfl

/-- Nor their differentials. -/
theorem pointDeriv_with_eta (yb : Fin (boundaryCount G S) → P.N) (h : HalfEdge V G τ S) :
    HalfEdge.pointDeriv (G := { G with eta := η }) yb h = HalfEdge.pointDeriv (G := G) yb h := by
  rcases h with h | h <;> rfl

/-- The internal factors for the propagator `η` are those with `η` on every edge. -/
theorem internalFactors_with_eta (x : Fin (k' + 1) → P.M)
    (yb : Fin (boundaryCount G S) → P.N) :
    internalFactors V { G with eta := η } τ S Pj x yb =
      internalFactorsWith (G := G) (fun _ => ⟨n, η⟩) Pj x yb := by
  refine (internalFactorsWith_eta (G := { G with eta := η }) (Pj := Pj) x yb).symm.trans ?_
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl (List.map_congr_left fun b _ => ?_))
    (List.filterMap_congr fun (h : HalfEdge V G τ S) _ => ?_)
  · exact Prod.ext (sigma_comp_congr (boundaryForm_with_eta η _ (yb b)) rfl) rfl
  · rcases Pj h with - | h'
    · rfl
    · rcases hf : h.field with i | i <;> have hf' := (field_with_eta η h).trans hf
      · simp only [hf']
        exact congrArg some (Prod.ext (sigma_comp_congr
          (congrArg (fun p : P.M × P.M => (⟨n, η p⟩ :
              HomForm (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))))
            (Prod.ext (point_with_eta η x yb h) (point_with_eta η x yb h')))
          (congrArg₂ ContinuousLinearMap.prod (pointDeriv_with_eta η yb h)
            (pointDeriv_with_eta η yb h'))) rfl)
      · simp only [hf']
        rfl

/-- The integrand of a boundary face for the propagator `η` is that with `η` on every edge. -/
theorem boundaryFaceIntegrand_with_eta {q : ℕ} (y : P.N) (v : Fin q → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (u : ConfigurationVector n k' (boundaryCount G S)) :
    boundaryFaceIntegrand V { G with eta := η } S τ Pj y v t u =
      faceIntegrandWith (G := G) (fun _ => ⟨n, η⟩) Pj y v t u := by
  exact congrArg (fun l : List (Factor n (k' + 1) (boundaryCount G S) S.length) => wedgeValue
    (l.map fun f => (⟨f.1.1, f.1.2.compContinuousLinearMap (collapseDeriv G y t (0, u))⟩ :
      HomForm (EuclideanSpace ℝ (Fin n) × ConfigurationVector n k' (boundaryCount G S))))
    (Fin.append (fun i => (v i, 0)) fun i => (0, relativeFrame i)))
    (internalFactors_with_eta η (collapsePoints G y t (0, u)).1 (collapsePoints G y t (0, u)).2)

/-- The ranks of the action do not see the propagator. -/
theorem collapsedAction_with_eta :
    actionOrder V { G with eta := η } τ S
        (collapsedRank V { G with eta := η } τ S Pj HalfEdge.position) =
      actionOrder V G τ S (collapsedRank V G τ S Pj HalfEdge.position) := by
  have hrank : ∀ h : HalfEdge V G τ S,
      collapsedRank V { G with eta := η } τ S Pj HalfEdge.position h =
        collapsedRank V G τ S Pj HalfEdge.position h := fun h => by
    unfold collapsedRank
    rw [field_with_eta]
    rcases Pj h with - | (h' | h') <;> rcases h.field with i | i <;> rcases h with h | h <;> rfl
  unfold actionOrder
  refine congrArg₂ (· ++ ·) (List.flatMap_congr fun v _ => congrArg _ ?_)
    (List.flatMap_congr fun b _ => congrArg _ ?_)
  all_goals
    refine List.map_congr_left fun (h : HalfEdge V G τ S) _ => ?_
    rw [field_with_eta, hrank]

include hS hPj in
/-- The Koszul sign of the internal parameters depends neither on the point nor on the
propagator. -/
theorem internalParity_with_eta (hη : IsSmoothOnTwoPoints P η) (y y₁ : P.N) :
    internalParity V { G with eta := η } S τ Pj y = internalParity V G S τ Pj y₁ := by
  obtain ⟨Γ, pos, hΓ⟩ := exists_faceGraph (η := fun _ => ⟨n, η⟩) (fun _ => hη) hS hPj
  unfold internalParity
  refine (congrArg (fun l : List (Factor n (k' + 1) (boundaryCount G S) S.length) =>
    parameterSign (W := G.variables ι) l 0)
      (internalFactors_with_eta η (fun _ => G.incl y) fun _ => y)).trans ?_
  rw [hΓ]
  refine ((parameterSign_map Γ.indexList Γ.degree pos _ 0).trans
    (parameterSign_map Γ.indexList Γ.degree pos
      (Γ.factorValue G.incl (fun _ => G.incl y₁) fun _ => y₁) 0).symm).trans ?_
  rw [← hΓ (fun _ => G.incl y₁) fun _ => y₁, ← internalFactorsWith_eta (G := G),
    internalFactorsWith_eq_append, internalFactorsWith_eq_append, parameterSign_eq_dataSign,
    parameterSign_eq_dataSign, List.map_append, List.map_append, List.map_map, List.map_map]
  rfl

include hincl hS hPj in
/-- **The form of a boundary face for the propagator `η`** is a sign, the same for all
propagators, times that with `η` on every edge. -/
theorem boundaryFaceForm_with_eta (hη : IsSmoothOnTwoPoints P η)
    (oN : Manifold.Orientation (𝓡 n) P.N) (y₁ : P.N) :
    boundaryFaceForm V { G with eta := η } S τ Pj oN inA =
      (if k' * (n + 1) + boundaryCount G S * n ≤ internalDegree V G τ S Pj then
        (((sortingSign (actionOrder V G τ S (collapsedRank V G τ S Pj HalfEdge.position)) *
          internalParity V G S τ Pj y₁ : ℤˣ) : ℤ) : ℝ) else 0) •
        variedFaceForm (fun _ => ⟨n, η⟩) Pj oN inA (boundaryFaceDegree V G S τ Pj) := by
  funext y
  rw [Pi.smul_apply]
  by_cases hy : y ∈ bif inA then G.aPart else G.aPartᶜ
  · by_cases hdim : k' * (n + 1) + boundaryCount G S * n ≤ internalDegree V G τ S Pj
    · rw [if_pos hdim]
      refine (if_pos ⟨hy, hdim⟩).trans (formOfValues_eq _ fun v => ?_)
      change _ * (show EuclideanSpace ℝ (Fin n) [⋀^Fin _]→L[ℝ] ℝ from
        variedFaceForm (fun _ => ⟨n, η⟩) Pj oN inA _ y) v = _
      rw [variedFaceForm_apply hincl (fun _ => hη) hS hPj oN hy v,
        internalParity_with_eta hS hPj η hη y y₁, ← mul_assoc]
      refine congrArg₂ (· * ·) (congrArg (fun a : List (ℤ × ℕ) =>
          (((sortingSign a * internalParity V G S τ Pj y₁ : ℤˣ) : ℤ) : ℝ) *
            relativeSign oN y (k' + boundaryCount G S)) (collapsedAction_with_eta η).symm)
        (setIntegral_congr_fun (E := ℝ) (μ := volume)
          (s := relativeDomain (n := n) (k' := k') (boundaryCount G S))
          isOpen_relativeDomain.measurableSet fun u _ => ?_)
      exact congrArg (limUnder (𝓝[>] (0 : ℝ)))
        (funext fun s => (boundaryFaceIntegrand_with_eta η y v s u).symm)
    · rw [if_neg hdim, zero_smul]
      exact if_neg fun h => hdim h.2
  · rw [show boundaryFaceForm V { G with eta := η } S τ Pj oN inA y = 0 from
        if_neg fun h => hy h.1,
      show variedFaceForm (fun _ => (⟨n, η⟩ : Σ q, P.PairForm q)) Pj oN inA _ y = 0 from
        if_neg hy, smul_zero]
    rfl

end Propagator

include hincl hS hPj in
/-- **The form of a boundary face along a polynomial family of propagators**: a sign, the same
for all `t`, times the polynomial whose coefficients are the forms with a choice on each edge. -/
theorem boundaryFaceForm_polynomial {D : ℕ} {e : Fin D → P.PairForm n}
    (he : ∀ i, IsSmoothOnTwoPoints P (e i)) (oN : Manifold.Orientation (𝓡 n) P.N) (y₁ : P.N)
    (t : ℝ) :
    boundaryFaceForm V { G with eta := ∑ i : Fin D, t ^ (i : ℕ) • e i } S τ Pj oN inA =
      (if k' * (n + 1) + boundaryCount G S * n ≤ internalDegree V G τ S Pj then
        (((sortingSign (actionOrder V G τ S (collapsedRank V G τ S Pj HalfEdge.position)) *
          internalParity V G S τ Pj y₁ : ℤˣ) : ℤ) : ℝ) else 0) •
        ∑ c : internalHeads V G τ S Pj → Fin D, t ^ (∑ h, (c h : ℕ)) •
          variedFaceForm (edgeChoice (fun _ => e) c) Pj oN inA
            (boundaryFaceDegree V G S τ Pj) := by
  rw [boundaryFaceForm_with_eta hincl hS hPj _ (isSmoothOnTwoPoints_sum _ _ he) oN y₁]
  have hsum := variedFaceForm_sum hincl hS hPj (fun _ (i : Fin D) => t ^ (i : ℕ))
    (d := fun _ => n) (e := fun _ => e) (fun _ => he) oN
    (boundaryFaceDegree V G S τ Pj)
  simp only [Finset.prod_pow_eq_pow_sum] at hsum
  rw [hsum]

include hincl hS hPj in
/-- **Along a polynomial family of propagators the form of a boundary face is a polynomial**
whose coefficients are smooth forms on the part. -/
theorem exists_boundaryFaceForm_polynomial {D : ℕ} {e : Fin D → P.PairForm n}
    (he : ∀ i, IsSmoothOnTwoPoints P (e i)) (oN : Manifold.Orientation (𝓡 n) P.N)
    (hpart : IsClopen G.aPart) :
    ∃ (m : ℕ) (α : Fin m → (y : P.N) →
        TangentSpace (𝓡 n) y [⋀^Fin (boundaryFaceDegree V G S τ Pj)]→L[ℝ] ℝ),
      (∀ i, α i ∈ sideForms n P.N (bif inA then G.aPart else G.aPartᶜ)
        (boundaryFaceDegree V G S τ Pj)) ∧
      ∀ t : ℝ, boundaryFaceForm V { G with eta := ∑ i : Fin D, t ^ (i : ℕ) • e i } S τ Pj oN inA =
        ∑ i : Fin m, t ^ (i : ℕ) • α i := by
  rcases isEmpty_or_nonempty P.N with hN | ⟨⟨y₁⟩⟩
  · exact ⟨0, Fin.elim0, fun i => i.elim0, fun t => funext fun y => isEmptyElim y⟩
  let N := ∑ _h : internalHeads V G τ S Pj, D
  refine ⟨N + 1, fun i =>
    (if k' * (n + 1) + boundaryCount G S * n ≤ internalDegree V G τ S Pj then
      (((sortingSign (actionOrder V G τ S (collapsedRank V G τ S Pj HalfEdge.position)) *
        internalParity V G S τ Pj y₁ : ℤˣ) : ℤ) : ℝ) else 0) •
      ∑ c ∈ Finset.univ.filter (fun c : internalHeads V G τ S Pj → Fin D =>
        ∑ h, (c h : ℕ) = (i : ℕ)),
        variedFaceForm (edgeChoice (fun _ => e) c) Pj oN inA (boundaryFaceDegree V G S τ Pj),
    fun i => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun c _ => variedFaceForm_mem_sideForms
      hincl (isSmoothOnTwoPoints_edgeChoice (fun _ => he) c) hS hPj oN hpart _), fun t => ?_⟩
  rw [boundaryFaceForm_polynomial hincl hS hPj he oN y₁ t, ← Finset.sum_fiberwise_of_maps_to
    (g := fun c : internalHeads V G τ S Pj → Fin D =>
      (⟨∑ h, (c h : ℕ), Nat.lt_succ_of_le (Finset.sum_le_sum fun h _ => (c h).2.le)⟩ : Fin (N + 1)))
    (fun c _ => Finset.mem_univ _), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm (t ^ (i : ℕ)), Finset.smul_sum (s := Finset.filter _ _) (r := t ^ (i : ℕ))]
  refine congrArg _ (Finset.sum_congr (Finset.filter_congr fun c _ => Fin.ext_iff) fun c hc => ?_)
  rw [(Finset.mem_filter.1 hc).2]

end BVBFV
