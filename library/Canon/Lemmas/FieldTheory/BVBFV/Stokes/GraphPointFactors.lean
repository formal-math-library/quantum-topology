/-
The factors of a graph as forms of points and pairs, and the differential of their product.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.GaugeGraphStokes
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.CutEdgeIntegrand
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.PointFunction

/-!
# The slots of a graph as point factors

Each slot of a graph is a form at one point or the propagator at two points.  The sum of the
products with one factor differentiated is integrable, and against a weight of single points
that vanishes near equal bulk points and near the boundary it satisfies Stokes' formula.

## Main definitions

* `BVBFV.slotPointFactor`: a slot as a point factor, with `BVBFV.graphPointFactors`.
* `BVBFV.graphDifferentialValue`: the sum of the products with one factor differentiated.

## Main results

* `BVBFV.map_value_graphPointFactors`, `BVBFV.isRegular_graphPointFactors`
* `BVBFV.isConfigurationIntegrable_graphDifferentialValue`
* `BVBFV.configurationIntegral_graphPointFactors_stokes`
* `BVBFV.differentialIntegrand_eq`: the differential of the integrand with its sign.

This file contains lemmas and auxiliary definitions only.
-/

open Function Set Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {k : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}

/-- The factor of an insertion joined as given. -/
def insertionPointFactor (h : HalfEdge V G τ l) :
    HalfEdge V G τ l ⊕ Fin l.length → PointFactor n k (boundaryCount G l) M N
  | Sum.inl h' => PointFactor.edge h.vertex h'.vertex
  | Sum.inr a => PointFactor.point h.vertex _ (residualFieldForm (G := G) a)

/-- The factor at a slot as a form of a point or of a pair. -/
def slotPointFactor (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    GraphSlot V G τ l → PointFactor n k (boundaryCount G l) M N
  | Sum.inl (Sum.inl v) => PointFactor.point (Sum.inl v) (V.coeffDegree (τ v)) (V.coeff (τ v))
  | Sum.inl (Sum.inr b) => PointFactor.boundary b _ (boundaryFieldForm b)
  | Sum.inr h => insertionPointFactor h (P h)

/-- The factors of a graph as forms of points and pairs. -/
def graphPointFactors (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    List (PointFactor n k (boundaryCount G l) M N) :=
  (graphSlots V G τ l P).map (slotPointFactor P)

/-- The value of a factor as a homogeneous form. -/
def PointFactor.hom {k m : ℕ} (G : GaugeData n M N) (x : Fin k → M) (y : Fin m → N)
    (j : PointFactor n k m M N) : HomForm (ConfigurationVector n k m) :=
  ⟨j.degree, j.value G x y⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The value of the factor at a slot. -/
theorem hom_slotPointFactor (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (x : Fin k → M) (y : Fin (boundaryCount G l) → N) (s : GraphSlot V G τ l) :
    (slotPointFactor P s).hom G x y = slotHom P x y s := by
  rcases s with (v | b) | h
  · rfl
  · rfl
  · show (insertionPointFactor h (P h)).hom G x y =
      (⟨insertionDegree (P h), insertionFormAt x y h (P h)⟩ : HomForm _)
    generalize P h = q
    rcases h with g | g <;> rcases q with (g' | g') | a <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The values of the factors of a graph.** -/
theorem map_value_graphPointFactors (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (x : Fin k → M) (y : Fin (boundaryCount G l) → N) :
    (graphPointFactors P).map (fun j => (⟨j.degree, j.value G x y⟩ :
        HomForm (ConfigurationVector n k (boundaryCount G l)))) =
      (graphSlots V G τ l P).map (slotHom P x y) := by
  rw [graphPointFactors, List.map_map]
  exact List.map_congr_left fun s _ => hom_slotPointFactor P x y s

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The degree of the product. -/
theorem sum_degree_graphPointFactors (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    ((graphPointFactors P).map PointFactor.degree).sum =
      slotDegreeSum P (graphSlots V G τ l P) := by
  rw [graphPointFactors, List.map_map, slotDegreeSum]
  refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
  rcases s with (v | b) | h
  · rfl
  · rfl
  · show (insertionPointFactor h (P h)).degree = insertionDegree (P h)
    cases P h <;> rfl

/-- The sum of the products of the factors with one differentiated, with the signs of the degrees
before it. -/
def graphDifferentialValue (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (x : Fin k → M) (y : Fin (boundaryCount G l) → N)
    (w : Fin (k * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n k (boundaryCount G l)) : ℝ :=
  ∑ i : Fin (graphSlots V G τ l P).length,
    (-1 : ℝ) ^ slotDegreeSum P ((graphSlots V G τ l P).take i) *
      wedgeValue (((graphSlots V G τ l P).map (slotHom P x y)).set i
        (slotDifferentialHom P x y ((graphSlots V G τ l P).get i))) w

/-- **The differential of the integrand** is a sign times the sum of the products. -/
theorem differentialIntegrand_eq (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (x : Fin k → M) (y : Fin (boundaryCount G l) → N)
    (w : Fin (k * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n k (boundaryCount G l)) :
    differentialIntegrand P x y w =
      (((graphSign P * ((configurationDimension n k (boundaryCount G l) : ℤ) +
        (G.variables ι).listDegree l).negOnePow : ℤˣ) : ℤ) : ℂ) *
          (graphDifferentialValue P x y w : ℂ) := by
  rw [differentialIntegrand, graphDifferentialValue, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : ((((graphSlots V G τ l P).take i).map fun s => (slotDegree P s : ℤ)).sum) =
      (slotDegreeSum P ((graphSlots V G τ l P).take i) : ℤ) := by
    simp [slotDegreeSum, Nat.cast_list_sum, Function.comp_def]
  have hp : ∀ d : ℕ, ((((d : ℤ).negOnePow : ℤˣ) : ℤ) : ℂ) = (-1) ^ d := fun d => by
    simp [Int.negOnePow_def]
  rw [differentialTerm, hs, Int.negOnePow_add]
  simp only [Units.val_mul, Int.cast_mul, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one, hp]
  ring

/-- A constant multiple keeps integrability. -/
theorem IsConfigurationIntegrable.const_mul {m : ℕ} [T2Space M] [CompactSpace M] [T2Space N]
    [CompactSpace N] {oM : Manifold.Orientation (𝓡∂ (n + 1)) M}
    {oN : Manifold.Orientation (𝓡 n) N}
    {F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}
    (hF : IsConfigurationIntegrable oM oN F) (ς : ℂ) :
    IsConfigurationIntegrable oM oN fun x y w => ς * F x y w :=
  Supplements.isConfigurationIntegrable_const_mul ς hF

section Polarised

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {k : ℕ} {τ : Fin k → V.Monomial}
  {l : List (G.variables ι).Point}
  {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}

/-- **The factors of a graph are regular.** -/
theorem isRegular_graphPointFactors (hG : IsStokesGaugeData P G) (hΓ : IsGraph V G τ l Γ) :
    ∀ j ∈ graphPointFactors Γ, j.IsRegular := by
  intro j hj
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hj
  rcases s with (v | b) | h
  · exact V.isSmooth (τ v)
  · exact isSmoothForm_boundaryFieldForm b
  · show (insertionPointFactor h (Γ h)).IsRegular
    rcases e : Γ h with h' | a
    · exact (hΓ.1 h h' e).2.vertex_ne
    · exact hG.isSmoothForm_residualFieldForm a

/-- The product with one factor differentiated is integrable. -/
theorem isConfigurationIntegrable_differentialSlot (hG : IsStokesGaugeData P G)
    (hΓ : IsGraph V G τ l Γ) (i : Fin (graphSlots V G τ l Γ).length) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation (fun x y w =>
      (wedgeValue (((graphSlots V G τ l Γ).map (slotHom Γ x y)).set i
        (slotDifferentialHom Γ x y ((graphSlots V G τ l Γ).get i))) w : ℂ)) := by
  let pre := (graphPointFactors Γ).take i.1
  let post := (graphPointFactors Γ).drop (i.1 + 1)
  have hreg := isRegular_graphPointFactors hG hΓ
  have hprepost : ∀ mid : List (PointFactor n k (boundaryCount G l) P.M P.N),
      (∀ j ∈ mid, j.IsRegular) → IsConfigurationIntegrable P.orientation P.boundaryOrientation
        (fun x y w => (wedgeValue ((pre ++ mid ++ post).map (PointFactor.hom G x y)) w : ℂ)) := by
    intro mid hmid
    have h := isConfigurationIntegrable_regular hG.incl_eq hG.smooth_eta (pre ++ mid ++ post)
      (fun j hj => by
        simp only [List.mem_append] at hj
        rcases hj with (hj | hj) | hj
        exacts [hreg j (List.mem_of_mem_take hj), hmid j hj, hreg j (List.mem_of_mem_drop hj)])
      (1 : ℂ)
    exact (funext fun x => funext fun y => funext fun w => one_mul _ :
      (fun x y w => (1 : ℂ) * (wedgeValue ((pre ++ mid ++ post).map fun j =>
        (⟨j.degree, j.value G x y⟩ : HomForm (ConfigurationVector n k (boundaryCount G l)))) w : ℂ))
        = _) ▸ h
  have hset : ∀ x y (a : HomForm (ConfigurationVector n k (boundaryCount G l))),
      ((graphSlots V G τ l Γ).map (slotHom Γ x y)).set i.1 a =
        pre.map (PointFactor.hom G x y) ++ a :: post.map (PointFactor.hom G x y) := fun x y a => by
    rw [List.set_eq_take_append_cons_drop, if_pos (by simp), ← map_value_graphPointFactors]
    simp only [pre, post, List.map_take, List.map_drop]
    rfl
  have hone : ∀ j : PointFactor n k (boundaryCount G l) P.M P.N, j.IsRegular →
      IsConfigurationIntegrable P.orientation P.boundaryOrientation (fun x y w =>
        (wedgeValue (((graphSlots V G τ l Γ).map (slotHom Γ x y)).set i.1 (j.hom G x y)) w : ℂ)) :=
    fun j hj => by
    have h := hprepost [j] (by simpa using hj)
    refine (configurationIntegral_congr fun x y _ _ _ w => ?_).1.1 h
    rw [hset]
    simp
  rcases hs : (graphSlots V G τ l Γ).get i with (v | b) | g
  · refine (configurationIntegral_congr (oM := P.orientation) (oN := P.boundaryOrientation)
      (F := fun _ _ _ => (0 : ℂ)) fun x y _ _ _ w => ?_).1.1 ?_
    · rw [hset, show slotDifferentialHom Γ x y (Sum.inl (Sum.inl v)) =
        ⟨slotDegree Γ (Sum.inl (Sum.inl v)) + 1, 0⟩ from rfl]
      exact ((congrArg Complex.ofReal (wedgeValue_eq_zero_of_mem
        (List.mem_append_right _ List.mem_cons_self) w)).trans Complex.ofReal_zero).symm
    · exact Supplements.isConfigurationIntegrable_zero
  · refine (configurationIntegral_congr fun x y _ _ _ w => ?_).1.1 (hone
      (PointFactor.boundary b _ (Manifold.extDeriv (𝓡 n) (boundaryFieldForm b)))
      (isSmoothForm_boundaryFieldForm b).extDeriv)
    rfl
  · rcases e : Γ g with g' | a
    · let mid : G.Res → List (PointFactor n k (boundaryCount G l) P.M P.N) := fun r =>
        [PointFactor.point g.vertex _ (G.chi r), PointFactor.point g'.vertex _ (G.chiDual r)]
      have hmid : ∀ r, IsConfigurationIntegrable P.orientation P.boundaryOrientation
          (fun x y w => (((-1 : ℝ) ^ (n + (n + 1) * G.deg r) : ℝ) : ℂ) *
            (wedgeValue ((pre ++ mid r ++ post).map (PointFactor.hom G x y)) w : ℂ)) := fun r =>
        (hprepost (mid r) (by
          intro j hj
          simp only [mid, List.mem_cons, List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl
          exacts [hG.smooth_chi r, hG.smooth_chiDual r])).const_mul _
      refine (configurationIntegral_congr fun x y hx hy hi w => ?_).1.1
        (configurationIntegral_finsetSum Finset.univ _ fun r _ => hmid r).1
      let A : G.Res → ConfigurationVector n k (boundaryCount G l) [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
        fun r => wedgeForm (n + 1) [cutFormA x y g r, cutFormB x y g' r]
      have hA : slotDifferentialHom Γ x y (Sum.inr g) =
          ⟨n + 1, ∑ r, ((-1 : ℝ) ^ (n + (n + 1) * G.deg r)) • A r⟩ := by
        show (⟨insertionDegree (Γ g) + 1, insertionDifferentialAt x y g (Γ g)⟩ : HomForm _) = _
        rw [e]
        refine congrArg (Sigma.mk (β := fun q =>
          ConfigurationVector n k (boundaryCount G l) [⋀^Fin q]→L[ℝ] ℝ) (n + 1))
            (ContinuousAlternatingMap.ext fun u => ?_)
        refine (hG.extDeriv_eta (g.point x y, g'.point x y)
          (hG.point_ne hx hy hi (hΓ.1 g g' e).2) _).trans
          (Eq.trans (Finset.sum_congr rfl fun r _ => ?_)
            (ContinuousAlternatingMap.sum_apply
              (fun r => ((-1 : ℝ) ^ (n + (n + 1) * G.deg r)) • A r) u (s := Finset.univ)).symm)
        refine Eq.trans ?_ (congrArg (((-1 : ℝ) ^ (n + (n + 1) * G.deg r)) * ·)
          (wedgeForm_apply [cutFormA x y g r, cutFormB x y g' r] u).symm)
        exact congrArg (((-1 : ℝ) ^ (n + (n + 1) * G.deg r)) * ·) (crossValue_comp _ _ _ _ u)
      rw [hA, hset, wedgeValue_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [wedgeValue_smul, ← wedgeValue_merge _ _ _ _
        (show G.deg r + (n + 1 - G.deg r) = n + 1 from Nat.add_sub_cancel' (hG.deg_le r)),
        Complex.ofReal_mul]
      congr 2
      simp only [mid, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.cons_append]
      congr 2
      rcases g with g | g <;> rcases g' with g' | g' <;> rfl
    · refine (configurationIntegral_congr fun x y _ _ _ w => ?_).1.1
        (hone (PointFactor.point g.vertex _ (Manifold.extDeriv (𝓡∂ (n + 1))
          (residualFieldForm (G := G) a))) (hG.isSmoothForm_residualFieldForm a).extDeriv)
      congr 3
      show _ = (⟨insertionDegree (Γ g) + 1, insertionDifferentialAt x y g (Γ g)⟩ : HomForm _)
      rw [e]
      rcases g with g | g <;> rfl

/-- **The sum of the products with one factor differentiated is absolutely integrable.** -/
theorem isConfigurationIntegrable_graphDifferentialValue (hG : IsStokesGaugeData P G)
    (hΓ : IsGraph V G τ l Γ) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation
      (fun x y w => (graphDifferentialValue Γ x y w : ℂ)) := by
  refine (configurationIntegral_congr fun x y _ _ _ w => ?_).1.1
    (configurationIntegral_finsetSum (oM := P.orientation) (oN := P.boundaryOrientation)
      Finset.univ _ fun i _ => (isConfigurationIntegrable_differentialSlot hG hΓ i).const_mul
        (((-1 : ℝ) ^ slotDegreeSum Γ ((graphSlots V G τ l Γ).take i) : ℝ) : ℂ)).1
  rw [graphDifferentialValue, Complex.ofReal_sum]
  push_cast
  rfl

/-- **Stokes' formula for the factors of a graph** against a function of single points that
vanishes near configurations with equal bulk points or a bulk point on the boundary. -/
theorem configurationIntegral_graphPointFactors_stokes (hG : IsStokesGaugeData P G)
    (hΓ : IsGraph V G τ l Γ) {φ : PointFunction k (boundaryCount G l) P.M P.N}
    (hφ : φ.IsSmooth (n := n))
    (hφ0 : ∀ p ∈ tsupport (uncurry fun x y => φ.eval G.incl x y),
      Injective p.1 ∧ (n = 0 → Injective p.2) ∧ ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (p.1 v))
    (hdeg : slotDegreeSum Γ (graphSlots V G τ l Γ) + 1 =
      k * (n + 1) + boundaryCount G l * n) :
    let F := fun x y (w : Fin (k * (n + 1) + boundaryCount G l * n) →
        ConfigurationVector n k (boundaryCount G l)) =>
      (wedgeValue (⟨1, φ.covector G x y⟩ :: (graphPointFactors Γ).map fun j =>
          (⟨j.degree, j.value G x y⟩ :
            HomForm (ConfigurationVector n k (boundaryCount G l)))) w : ℂ) +
        (φ.eval G.incl x y : ℂ) * (graphDifferentialValue Γ x y w : ℂ)
    IsConfigurationIntegrable P.orientation P.boundaryOrientation F ∧
      configurationIntegral P.orientation P.boundaryOrientation F = 0 := by
  intro F
  classical
  have hincl : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ G.incl := hG.incl_eq ▸ P.smooth_incl
  have hd : ∀ x y, ∃ L : ConfigurationVector n k (boundaryCount G l) →L[ℝ] ℝ,
      (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) →
        HasFDerivAt (fun u => φ.eval G.incl (configurationBulkPoint x u)
          (configurationBoundaryPoint y u)) L (configurationCoordinates x y) ∧
        ContinuousAlternatingMap.ofSubsingleton ℝ
          (ConfigurationVector n k (boundaryCount G l)) ℝ (0 : Fin 1) L = φ.covector G x y := by
    intro x y
    by_cases hx : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)
    · obtain ⟨L, hL, hLw⟩ := PointFunction.hasFDerivAt_eval hincl hφ
        (isInteriorCoordinate_configurationCoordinates y hx)
      obtain ⟨h1, h2⟩ := points_configurationCoordinates (n := n) x y
      refine ⟨L, fun _ => ⟨hL, ContinuousAlternatingMap.ext fun w => ?_⟩⟩
      rw [h1, h2, chartTangent_configurationCoordinates] at hLw
      refine (hLw (w 0)).trans (congrArg _ (funext fun j => ?_))
      fin_cases j
      rfl
    · exact ⟨0, fun h => absurd h hx⟩
  choose dφ hdφ using hd
  obtain ⟨hi, he⟩ := configurationIntegral_gaugeGraph_stokes hG hΓ
    (fun x y => φ.eval G.incl x y) dφ hφ0
    (fun c e u hu => ((PointFunction.contDiffAt_eval hincl hφ hu).of_le
      (WithTop.coe_le_coe.2 le_top : (1 : WithTop ℕ∞) ≤ ∞)))
    (fun x y hx => (hdφ x y hx).1) rfl hdeg
  refine (fun hc => ?_) (configurationIntegral_congr (oM := P.orientation)
    (oN := P.boundaryOrientation) (F := F) (F' := fun x y w =>
      (wedgeValue (⟨1, ContinuousAlternatingMap.ofSubsingleton ℝ
          (ConfigurationVector n k (boundaryCount G l)) ℝ (0 : Fin 1) (dφ x y)⟩ ::
        (graphSlots V G τ l Γ).map fun s => (⟨slotDegree Γ s, slotFormAt Γ x y s⟩ :
          HomForm (ConfigurationVector n k (boundaryCount G l)))) w : ℂ) +
        (φ.eval G.incl x y : ℂ) * (graphDifferentialValue Γ x y w : ℂ)) fun x y _ _ hx w => ?_)
  · exact ⟨hc.1.2 hi, hc.2.trans he⟩
  · simp only [F]
    rw [(hdφ x y hx).2, map_value_graphPointFactors]
    rfl

end Polarised

end BVBFV
