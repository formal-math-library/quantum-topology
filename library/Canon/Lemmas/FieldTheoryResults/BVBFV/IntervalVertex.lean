/-
A vertex of three fields that collapses onto a boundary field of the interval.
-/
import Canon.FieldTheory.BVBFV.BoundaryOperator
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Smooth
import Canon.Lemmas.FieldTheory.BVBFV.IntervalGaugeFixing
import Canon.Lemmas.Manifold.Integral.Segment
import Canon.Lemmas.FieldTheoryResults.BVBFV.FinitePoints

/-!
# A cubic vertex at the ends of the interval

On the interval with two `B`-ends the vertex `A⁰ A¹ B₀` collapses onto the boundary field `𝔹₀` in
one way, along an edge from the boundary to its `B₀`, and leaves the composite field `[𝔹₀₁]`.  The
limit of the propagator has the sign of the end, and so does the fibre, one relative position of a
boundary point, for the orientation as a boundary.

## Main results

* `BVBFV.collapseTerm_singleton`: one vertex that collapses onto one boundary field in one way.
* `FieldTheoryResults.BVBFV.IntervalVertex.coeff_one_cubic`: the first order of `Ω_pert` on one field.
-/

open MeasureTheory Filter Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {ι : Type} [Fintype ι] (V : Interaction n M ι) [Subsingleton V.Monomial] (G : GaugeData n M N)
  (oN : Manifold.Orientation (𝓡 n) N) (τ : Fin (0 + 1) → V.Monomial)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- **One vertex that collapses onto one boundary field in one way only.** -/
theorem collapseTerm_singleton (F : List (G.variables ι).Point → StateRing)
    (x : (G.variables ι).Point) {inA : Bool} {w : List ι}
    (hx : CompositeIndex.block? x.1 = some (inA, w))
    (h₀ : ∀ b P, ¬ IsCollapsedGraph V G τ [] b P)
    (P₀ : HalfEdge V G τ [x] → Option (HalfEdge V G τ [x]))
    (h : ∀ P, IsCollapsedGraph V G τ [x] inA P ↔ P = P₀) :
    collapseTerm V G oN 0 F [x] =
      constantCoefficient
        (((0 + 1).factorial : ℂ)⁻¹ *
          (((((0 : ℕ) + 1) * (n + 1) + (boundaryCount G [x] : ℤ) * n +
            ((0 : ℕ) * (n + 1) + (boundaryCount G [x] : ℤ) * n) *
              (((externalInsertions V G τ [x] P₀).map
                fun h => fieldDegree n h.field).sum + 1)).negOnePow *
                  sortingSign [((G.variables ι).degree x.1, 0)] : ℤˣ) : ℤ) * Complex.I *
          Complex.I ^ (0 + 1) *
          (∏ b, blockConstant n (blockAt G [x] b).1 (blockAt G [x] b).2.length) *
          ((-1) ^ (n + 1) * Complex.I) ^ internalEdgeCount V G τ [x] P₀ *
          (blockConstant n inA (externalWord V G τ [x] P₀).length)⁻¹)
        (1 + (internalEdgeCount V G τ [x] P₀ : ℤ) - ((0 : ℕ) + 1) -
          (∑ b, ((blockAt G [x] b).2.length : ℤ)) + (externalWord V G τ [x] P₀).length) *
      collapsedValue G oN inA (externalWord V G τ [x] P₀) _
        (boundaryFaceForm V G [x] τ P₀ oN inA) F [] := by
  classical
  have e1 : List.filter (fun a => decide (a ∈ ({0} : Finset (Fin ([x] : List
      (G.variables ι).Point).length)))) (List.finRange _) = [0] := rfl
  have e2 : List.filter (fun a => decide (a ∉ ({0} : Finset (Fin ([x] : List
      (G.variables ι).Point).length)))) (List.finRange _) = [] := rfl
  have hzero : ∀ a : Fin ([x] : List (G.variables ι).Point).length, a = 0 :=
    fun a => Subsingleton.elim (α := Fin 1) _ _
  have h₀' (b : Bool) (τ' : Fin (0 + 1) → V.Monomial) (P) :
      ¬ IsCollapsedGraph V G τ' [] b P := by
    obtain rfl : τ' = τ := Subsingleton.elim _ _
    exact h₀ b P
  have hsub (b : Bool) {A : Finset (Fin ([x] : List (G.variables ι).Point).length)}
      (hA : A ∈ Finset.univ.powerset.filter (fun A =>
        ∀ a ∈ A, ∃ J, CompositeIndex.block? (([x] : List (G.variables ι).Point).get a).1 =
          some (b, J))) (hne : A ≠ ∅) : b = inA ∧ A = {0} := by
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hne
    obtain ⟨J, hJ⟩ := (Finset.mem_filter.1 hA).2 a ha
    obtain rfl := hzero a
    have hJ' := hx.symm.trans hJ
    exact ⟨(congrArg Prod.fst (Option.some.inj hJ')).symm,
      Finset.eq_singleton_iff_unique_mem.2 ⟨ha, fun y _ => hzero y⟩⟩
  rw [collapseTerm]
  rw [Finset.sum_eq_single_of_mem inA (Finset.mem_univ _) ?_,
    Finset.sum_eq_single_of_mem {0} ?_ ?_]
  · dsimp only
    rw [e1, e2, Fintype.sum_subsingleton _ τ]
    refine (Finset.sum_eq_single_of_mem P₀ ?_ fun P hP hne => absurd
      ((h P).1 (Finset.mem_filter.1 hP).2) hne).trans ?_
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (h P₀).2 rfl⟩
    · rfl
  · exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), fun a _ =>
      ⟨w, by rw [hzero a]; exact hx⟩⟩
  · intro A hA hne
    obtain rfl : A = ∅ := by_contra fun h => hne (hsub inA hA h).2
    exact Finset.sum_eq_zero fun τ' _ => Finset.sum_eq_zero fun P hP =>
      absurd (Finset.mem_filter.1 hP).2 (h₀' inA τ' P)
  · intro b _ hb
    refine Finset.sum_eq_zero fun A hA => ?_
    obtain rfl : A = ∅ := by_contra fun h => hb (hsub b hA h).1
    exact Finset.sum_eq_zero fun τ' _ => Finset.sum_eq_zero fun P hP =>
      absurd (Finset.mem_filter.1 hP).2 (h₀' b τ' P)

section FirstOrder

variable {G} {F : List (G.variables ι).Point → StateRing}
  (hF : ∀ l, PowerSeries.coeff 1 (F l) = 0)

include hF

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] [T2Space N] [CompactSpace N] in
/-- The differential of a boundary field adds no first order. -/
theorem coeff_one_boundaryDeRhamOperator (x : (G.variables ι).Point) :
    PowerSeries.coeff 1 (boundaryDeRhamOperator G F [x]) = 0 := by
  have h (L : List (G.variables ι).Point) :
      PowerSeries.coeff 1 ((L.map fun y => F [y]).sum) = 0 := by
    induction L with
    | nil => simp
    | cons y L ih => rw [List.map_cons, List.sum_cons, map_add, hF, ih, add_zero]
  rw [boundaryDeRhamOperator, constantCoefficient, PowerSeries.coeff_C_mul]
  refine (congrArg (_ * ·) ?_).trans (mul_zero _)
  simpa [boundaryDeRhamAux, koszulSign, GradedSpace.listDegree] using h _

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- The Laplacian of the residual fields adds no first order. -/
theorem coeff_one_residualLaplacian (l : List (G.variables ι).Point) :
    PowerSeries.coeff 1 (constantCoefficient 1 2 * residualLaplacian G F l) = 0 := by
  rw [constantCoefficient, PowerSeries.coeff_C_mul, residualLaplacian, map_sum]
  refine (congrArg (_ * ·) (Finset.sum_eq_zero fun i _ => ?_)).trans (mul_zero _)
  rw [map_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [koszulSign, ← zsmul_eq_mul, map_zsmul, hF, smul_zero]

end FirstOrder

end BVBFV

namespace FieldTheoryResults.BVBFV.IntervalVertex

open _root_.BVBFV IntervalModel

/-! ### The ends -/

/-- The sign of an end of the interval. -/
def endSign : (interval ∅).N → ℝ :=
  Sum.elim (fun _ => -1) fun _ => 1

/-- It is the sign of the end as an oriented point. -/
theorem relativeSign_boundaryOrientation (y : (interval ∅).N) :
    relativeSign (n := 0) (interval ∅).boundaryOrientation y (0 + 1) = endSign y := by
  obtain y | y := y
  · exact (pow_one _).trans (Manifold.frameSign_euclidean_zero y _).2
  · exact (pow_one _).trans (Manifold.frameSign_euclidean_zero y _).1

/-- Near an end the propagator from this end to a bulk point takes the sign of the end. -/
theorem tendsto_step (G : GaugeData 0 (interval ∅).M (interval ∅).N)
    (hG : G.incl = (interval ∅).incl) (y : (interval ∅).N) :
    Tendsto (fun t => step (pos ((interval ∅).incl y))
      (pos (collapseBulk G y t 0 (EuclideanSpace.single 0 1)))) (𝓝[>] 0) (𝓝 (endSign y)) := by
  set x₀ : free.M := (interval ∅).incl y with hx
  obtain ⟨α, β, hβ, h⟩ := exists_pos_extChartAt_symm x₀
  set c₀ : EuclideanSpace ℝ (Fin (0 + 1)) := extChartAt (𝓡∂ (0 + 1)) x₀ x₀ with hc₀
  let z (t : ℝ) : EuclideanSpace ℝ (Fin (0 + 1)) := c₀ + t • EuclideanSpace.single 0 1
  have hz0 (t : ℝ) : z t 0 = c₀ 0 + t := by simp [z]
  have hz (t : ℝ) : collapseBulk G y t 0 (EuclideanSpace.single 0 1) =
      (extChartAt (𝓡∂ (0 + 1)) x₀).symm (z t) := by
    rw [collapseBulk, collapseBase, extChartAt_symm_of_dim_zero, hG]
    have h0 : horizontalPart (EuclideanSpace.single (0 : Fin (0 + 1)) (1 : ℝ)) = 0 :=
      Subsingleton.elim _ _
    rw [h0, map_zero, add_zero]
    simp [z, hx, hc₀]
  have hc0 : c₀ ∈ (extChartAt (𝓡∂ (0 + 1)) x₀).target := mem_extChartAt_target x₀
  have hc : Tendsto z (𝓝[>] 0) (𝓝[range (𝓡∂ (0 + 1))] c₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun t ht => ?_⟩
    · have hcont : Continuous z := by fun_prop
      have := hcont.tendsto 0
      rw [show z 0 = c₀ by simp [z]] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have h1 := extChartAt_target_subset_range x₀ hc0
      rw [range_modelWithCornersEuclideanHalfSpace] at h1 ⊢
      show 0 ≤ z t 0
      rw [hz0]
      exact add_nonneg h1 (le_of_lt ht)
  have hx0 : pos x₀ = α + β * c₀ 0 := by
    rw [← h c₀ hc0, hc₀, extChartAt_to_inv]
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), pos (collapseBulk G y t 0 (EuclideanSpace.single 0 1)) =
      pos x₀ + β * t := by
    filter_upwards [hc (extChartAt_target_mem_nhdsWithin x₀)] with t ht
    rw [hz, h _ ht, hz0, hx0]
    ring
  have hlim : Tendsto (fun t : ℝ => pos x₀ + β * t) (𝓝[>] 0) (𝓝 (pos x₀)) := by
    have : Continuous fun t : ℝ => pos x₀ + β * t := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hI (x : free.M) : 0 ≤ pos x ∧ pos x ≤ 1 := (show unitInterval from x).2
  obtain y | y := y
  · have hp : pos x₀ = 0 := pos_inclLeft y
    rw [hp] at hlim ht ⊢
    refine ((hlim.sub_const 1).congr' ?_).trans ?_
    · filter_upwards [ht] with t ht
      have h0 := (hI (collapseBulk G (Sum.inl y) t 0 (EuclideanSpace.single 0 1))).1
      rw [step, if_neg (not_lt.2 h0), ht]
    · rw [show endSign (Sum.inl y) = -1 from rfl, zero_sub]
  · have hp : pos x₀ = 1 := pos_inclRight y
    rw [hp] at hlim ht ⊢
    refine hlim.congr' ?_
    filter_upwards [ht, self_mem_nhdsWithin] with t ht h0
    have h1 := (hI (collapseBulk G (Sum.inr y) t 0 (EuclideanSpace.single 0 1))).2
    have h2 : pos (collapseBulk G (Sum.inr y) t 0 (EuclideanSpace.single 0 1)) < 1 := by
      refine lt_of_le_of_ne h1 fun e => ?_
      rw [ht] at e
      exact mul_ne_zero hβ (ne_of_gt h0) (by linarith)
    rw [step, if_pos h2, ht, sub_zero]

/-- The fibre over one relative position of a boundary point is a point. -/
theorem volume_relativeDomain_one :
    (volume : Measure (ConfigurationVector 0 0 1)).real (relativeDomain 1) = 1 := by
  have hu : relativeDomain (n := 0) (k' := 0) 1 = univ :=
    eq_univ_of_forall fun u => ⟨fun v => v.elim0, fun a b _ => Subsingleton.elim (α := Fin 1) a b,
      Function.injective_of_subsingleton _⟩
  have hpoint : (volume : Measure (EuclideanSpace ℝ (Fin 0))) univ = 1 := by
    have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 0)).measure_preimage
      (s := univ) MeasurableSet.univ.nullMeasurableSet
    rw [preimage_univ] at h
    rw [h]
    simp [volume_pi]
  rw [hu, Measure.real, Measure.volume_eq_prod, ← univ_prod_univ, Measure.prod_prod]
  simp [volume_pi, Measure.pi_univ, hpoint]

/-! ### The vertex -/

/-- The interaction `A⁰ A¹ B₀` in dimension one. -/
def cubic : Interaction 0 (interval ∅).M (Fin 2) where
  Monomial := Unit
  arity _ := 3
  field _ := ![Sum.inl 0, Sum.inl 1, Sum.inr 0]
  coeffDegree _ := 0
  coeff _ := constantForm 1
  degree_eq _ := by simp [Fin.sum_univ_three, fieldDegree]
  isSmooth _ := isSmoothForm_constantForm 1
  closed _ := extDeriv_constantForm 1

instance : Subsingleton cubic.Monomial :=
  inferInstanceAs (Subsingleton Unit)

variable {R : Type} [Fintype R] (deg : R → ℕ)
  (χ : (r : R) → (x : (interval ∅).M) → TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin (deg r)]→L[ℝ] ℝ)
  (χ' : (r : R) → (x : (interval ∅).M) →
    TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin (0 + 1 - deg r)]→L[ℝ] ℝ)

/-- The interval with its propagator and any residual fields. -/
abbrev endsData : GaugeData 0 (interval ∅).M (interval ∅).N where
  incl := (interval ∅).incl
  aPart := (interval ∅).aPart
  Res := R
  deg := deg
  chi := χ
  chiDual := χ'
  eta := kernel

/-- A function on the ends as a boundary field. -/
def endField (f : (interval ∅).N → ℝ) : sideForms 0 (interval ∅).N (interval ∅).aPartᶜ 0 :=
  ⟨fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 0) y) (Fin 0) (f y),
    (Manifold.isSmoothForm_constOfIsEmpty_iff _).2
      (contMDiff_of_discreteTopology (M := Ends)), fun _ hy => absurd (notMem_empty _) hy⟩

/-- The composite field `[𝔹_w]` with the values `f`. -/
def endPoint (w : List (Fin 2)) (hw : w ≠ []) (f : (interval ∅).N → ℝ) :
    (compositeSpace 0 (interval ∅).N (Fin 2) R (interval ∅).aPart deg).Point :=
  ⟨Sum.inr (false, ⟨w, hw⟩, 0), endField f⟩

variable (f : (interval ∅).N → ℝ)

/-- The boundary field `𝔹₀` with the values `f`. -/
abbrev field₀ : (compositeSpace 0 (interval ∅).N (Fin 2) R (interval ∅).aPart deg).Point :=
  endPoint deg [0] (List.cons_ne_nil _ _) f

/-- The composite field `[𝔹₀₁]` with the values `f`. -/
abbrev field₀₁ : (compositeSpace 0 (interval ∅).N (Fin 2) R (interval ∅).aPart deg).Point :=
  endPoint deg [0, 1] (List.cons_ne_nil _ _) f

/-- The insertions of one vertex and one boundary field. -/
abbrev Ins : Type :=
  HalfEdge cubic (endsData deg χ χ') (fun _ : Fin (0 + 1) => ()) [field₀ deg f]

/-- The insertion at the boundary. -/
abbrev boundaryIns : Ins deg χ χ' f :=
  Sum.inr ⟨(⟨0, Nat.one_pos⟩ : Fin 1), (⟨0, Nat.one_pos⟩ : Fin 1)⟩

/-- The insertions at the vertex. -/
abbrev vertexIns (p : Fin 3) : Ins deg χ χ' f :=
  Sum.inl ⟨0, p⟩

/-- The vertex joined to the boundary field by its `B₀`. -/
def joined : Ins deg χ χ' f → Option (Ins deg χ χ' f)
  | Sum.inl ⟨_, p⟩ => if (show Fin 3 from p) = 2 then some (boundaryIns deg χ χ' f) else none
  | Sum.inr _ => some (vertexIns deg χ χ' f 2)

/-- These are all insertions. -/
theorem ins_cases (h : Ins deg χ χ' f) :
    (∃ p, h = vertexIns deg χ χ' f p) ∨ h = boundaryIns deg χ χ' f := by
  rcases h with ⟨v, p⟩ | ⟨b, p⟩
  · obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact Or.inl ⟨p, rfl⟩
  · obtain rfl : b = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : p = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) p _
    exact Or.inr rfl

/-- The vertex collapses onto the boundary field in one way. -/
theorem isCollapsedGraph_iff (J : Ins deg χ χ' f → Option (Ins deg χ χ' f)) :
    IsCollapsedGraph cubic (endsData deg χ χ') (fun _ : Fin (0 + 1) => ()) [field₀ deg f]
      false J ↔ J = joined deg χ χ' f := by
  constructor
  · rintro ⟨hj, he⟩
    have h2 : J (vertexIns deg χ χ' f 2) = some (boundaryIns deg χ χ' f) := by
      cases e : J (vertexIns deg χ χ' f 2) with
      | none =>
        obtain ⟨i, hi⟩ := he _ e
        cases hi
      | some h' =>
        obtain ⟨p, rfl⟩ | rfl := ins_cases deg χ χ' f h'
        · exact absurd rfl ((hj _ _ e).2.2 ⟨0, (2 : Fin 3)⟩ ⟨0, p⟩ rfl rfl)
        · rfl
    have hb : J (boundaryIns deg χ χ' f) = some (vertexIns deg χ χ' f 2) := (hj _ _ h2).1
    have h01 (p : Fin 3) (hp : p ≠ 2) : J (vertexIns deg χ χ' f p) = none := by
      cases e : J (vertexIns deg χ χ' f p) with
      | none => rfl
      | some h' =>
        obtain ⟨q, rfl⟩ | rfl := ins_cases deg χ χ' f h'
        · exact absurd rfl ((hj _ _ e).2.2 ⟨0, p⟩ ⟨0, q⟩ rfl rfl)
        · have := (hj _ _ e).1
          rw [hb] at this
          have h3 := Option.some.inj this
          exact absurd (eq_of_heq (Sigma.mk.inj (Sum.inl.inj h3)).2).symm hp
    funext h
    obtain ⟨p, rfl⟩ | rfl := ins_cases deg χ χ' f h
    · by_cases hp : p = 2
      · subst hp; exact h2
      · exact (h01 p hp).trans (if_neg hp).symm
    · exact hb
  · rintro rfl
    refine ⟨fun h h' e => ?_, fun h e => ?_⟩
    · obtain ⟨p, rfl⟩ | rfl := ins_cases deg χ χ' f h
      · by_cases hp : p = 2
        · subst hp
          obtain rfl := Option.some.inj e
          exact ⟨rfl, Or.inr ⟨0, rfl, rfl⟩, fun g g' _ hg => nomatch hg⟩
        · exact absurd ((if_neg hp).symm.trans e) (Option.some_ne_none _).symm
      · obtain rfl := Option.some.inj e
        exact ⟨rfl, Or.inl ⟨0, rfl, rfl⟩, fun g g' hg => nomatch hg⟩
    · obtain ⟨p, rfl⟩ | rfl := ins_cases deg χ χ' f h
      · fin_cases p
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · cases e
      · cases e

/-- Without the boundary field the vertex does not collapse. -/
theorem not_isCollapsedGraph_nil (inA : Bool)
    (J : HalfEdge cubic (endsData deg χ χ') (fun _ : Fin (0 + 1) => ()) [] →
      Option (HalfEdge cubic (endsData deg χ χ') (fun _ : Fin (0 + 1) => ()) [])) :
    ¬ IsCollapsedGraph cubic (endsData deg χ χ') (fun _ : Fin (0 + 1) => ()) [] inA J := by
  rintro ⟨hj, he⟩
  have hn (p : Fin 3) : J (Sum.inl ⟨0, p⟩) = none := by
    cases e : J (Sum.inl ⟨0, p⟩) with
    | none => rfl
    | some h' =>
      obtain ⟨v, q⟩ | ⟨b, _⟩ := h'
      · exact absurd (Subsingleton.elim (α := Fin 1) _ _) ((hj _ _ e).2.2 ⟨0, p⟩ ⟨v, q⟩ rfl rfl)
      · exact Fin.elim0 (show Fin 0 from b)
  cases inA with
  | false => obtain ⟨i, hi⟩ := he _ (hn 2); cases hi
  | true => obtain ⟨i, hi⟩ := he _ (hn 0); cases hi

/-! ### The form of the face -/

/-- The order of the factors is even. -/
theorem sortingSign_cubic :
    sortingSign (actionOrder cubic (endsData deg χ χ') (fun _ : Fin (0 + 1) => ())
      [field₀ deg f] (collapsedRank cubic (endsData deg χ χ') (fun _ : Fin (0 + 1) => ())
        [field₀ deg f] (joined deg χ χ' f) HalfEdge.position)) = 1 := by
  have h : actionOrder cubic (endsData deg χ χ') (fun _ : Fin (0 + 1) => ()) [field₀ deg f]
      (collapsedRank cubic (endsData deg χ χ') (fun _ : Fin (0 + 1) => ()) [field₀ deg f]
        (joined deg χ χ' f) HalfEdge.position) =
          [(0, 0), (1, 10), (1, 11), (-1, 9), (-1, 1), (1, 8)] := by
    with_unfolding_all rfl
  rw [h]
  rfl

/-- The internal factors have degree zero. -/
theorem internalParity_cubic (y : (interval ∅).N) :
    internalParity cubic (endsData deg χ χ') [field₀ deg f] (fun _ : Fin (0 + 1) => ())
      (joined deg χ χ' f) y = 1 := by
  obtain ⟨a, b, c, hL⟩ : ∃ a b c : ConfigurationVector 0 (0 + 1) (boundaryCount (endsData deg χ χ')
      [field₀ deg f]) [⋀^Fin 0]→L[ℝ] ℝ, internalFactors cubic (endsData deg χ χ')
        (fun _ : Fin (0 + 1) => ()) [field₀ deg f] (joined deg χ χ' f)
          (fun _ => (endsData deg χ χ').incl y) (fun _ => y) =
            [(⟨0, a⟩, none), (⟨0, b⟩, some (⟨0, Nat.one_pos⟩ : Fin 1)), (⟨0, c⟩, none)] :=
    ⟨_, _, _, rfl⟩
  refine (congrArg (fun L : List (Factor 0 (0 + 1) _ _) => parameterSign L 0) hL).trans ?_
  with_unfolding_all rfl

variable (oN : Manifold.Orientation (𝓡 0) (interval ∅).N)

/-- The values of the field that the collapse leaves. -/
def faceValue (y : (interval ∅).N) : ℝ :=
  relativeSign oN y (0 + 1) * (f y * endSign y)

/-- For the orientation as a boundary the signs cancel. -/
theorem faceValue_boundaryOrientation : faceValue f (interval ∅).boundaryOrientation = f := by
  funext y
  rw [faceValue, relativeSign_boundaryOrientation]
  obtain y | y := y
  · show -1 * (f _ * -1) = _
    ring
  · show 1 * (f _ * 1) = _
    ring

/-- The opposite orientation changes the sign. -/
theorem faceValue_neg : faceValue f (-oN) = -faceValue f oN := by
  funext y
  have h : relativeSign (-oN) y (0 + 1) = -relativeSign oN y (0 + 1) := by
    rw [relativeSign, relativeSign, zero_add, pow_one, pow_one, Subsingleton.elim (fun _ => _)
      ⇑(Module.finBasis ℝ (EuclideanSpace ℝ (Fin 0)))]
    exact Manifold.frameSign_neg_basis (oN.toFun y) _
  rw [faceValue, h, neg_mul]
  rfl

/-- **The form of the face**: the boundary field with the sign of the orientation and the limit of
the propagator at each end. -/
theorem boundaryFaceForm_cubic (y : (interval ∅).N) (v) :
    boundaryFaceForm cubic (endsData deg χ χ') [field₀ deg f] (fun _ : Fin (0 + 1) => ())
      (joined deg χ χ' f) oN false y v = faceValue f oN y := by
  unfold boundaryFaceForm
  erw [if_pos ⟨notMem_empty y, Nat.zero_le _⟩]
  have hI : ∀ u (t : ℝ) (v : Fin 0 → EuclideanSpace ℝ (Fin 0)),
      boundaryFaceIntegrand cubic (endsData deg χ χ') [field₀ deg f]
        (fun _ : Fin (0 + 1) => ()) (joined deg χ χ' f) y v t u =
          f y * step (pos ((interval ∅).incl y))
            (pos (collapseBulk (endsData deg χ χ') y t 0 (EuclideanSpace.single 0 1))) := by
    intro u t v
    unfold boundaryFaceIntegrand
    erw [wedgeValue_cons_scalar, wedgeValue_cons_scalar, wedgeValue_cons_scalar,
      wedgeValue_nil_no_vectors]
    show (1 : ℝ) * (f (collapseBase (n := 0) y _) * (step (pos ((interval ∅).incl
      (collapseBase (n := 0) y _))) (pos (collapseBulk _ y t 0 _)) * 1)) = _
    rw [collapseBase, extChartAt_symm_of_dim_zero, one_mul, mul_one]
    rfl
  have hv (v : Fin 0 → EuclideanSpace ℝ (Fin 0)) :
      (∫ u in relativeDomain _, limUnder (𝓝[>] 0) fun t => boundaryFaceIntegrand cubic
        (endsData deg χ χ') [field₀ deg f] (fun _ : Fin (0 + 1) => ()) (joined deg χ χ' f) y v t
          u) = f y * endSign y := by
    simp only [hI, ((tendsto_step (endsData deg χ χ') rfl y).const_mul (f y)).limUnder_eq,
      setIntegral_const]
    erw [volume_relativeDomain_one]
    exact one_smul _ _
  refine congrArg (fun α : EuclideanSpace ℝ (Fin 0) [⋀^Fin 0]→L[ℝ] ℝ => α v)
    (formOfValues_eq (ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 0)) (Fin 0)
      (faceValue f oN y)) fun v => ?_)
  erw [hv v]
  rw [sortingSign_cubic, internalParity_cubic]
  simp only [mul_one, Units.val_one, Int.cast_one, one_mul]
  rfl

/-- The value after the collapse is the value at the composite field. -/
theorem collapsedValue_cubic (F : List ((endsData deg χ χ').variables (Fin 2)).Point → StateRing)
    {J : List (Fin 2)} (hJ : J = [0, 1]) {q : ℕ} (hq : q = 0)
    (σ : (y : (interval ∅).N) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ) (g : (interval ∅).N → ℝ)
    (hσ : ∀ y v, σ y v = g y) :
    collapsedValue (endsData deg χ χ') oN false J q σ F [] = F [field₀₁ deg g] := by
  subst hJ hq
  obtain rfl : σ = (endField g).1 := funext fun y => ContinuousAlternatingMap.ext fun v => hσ y v
  rw [collapsedValue, dif_pos (List.cons_ne_nil _ _)]
  erw [dif_pos (endField g).2]
  rfl

/-- The vertex takes the boundary field `𝔹₀` to the composite field `[𝔹₀₁]`. -/
theorem collapseTerm_cubic (F : List ((endsData deg χ χ').variables (Fin 2)).Point → StateRing) :
    collapseTerm cubic (endsData deg χ χ') oN 0 F [field₀ deg f] =
      constantCoefficient 1 2 * F [field₀₁ deg (faceValue f oN)] := by
  refine (collapseTerm_singleton cubic (endsData deg χ χ') oN (fun _ => ()) F (field₀ deg f) rfl
    (not_isCollapsedGraph_nil deg χ χ') (joined deg χ χ' f)
      (isCollapsedGraph_iff deg χ χ' f)).trans ?_
  refine congrArg₂ (· * ·) (congrArg₂ constantCoefficient ?_ ?_) ?_
  · refine Eq.trans (b := (((0 + 1).factorial : ℂ))⁻¹ * ((-1 : ℤ) : ℂ) * Complex.I *
      Complex.I ^ (0 + 1) * blockConstant 0 false 1 * ((-1) ^ (0 + 1) * Complex.I) ^ (1 : ℕ) *
      (blockConstant 0 false 2)⁻¹) ?_ ?_
    · refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg (· * _ * _)
        (congrArg (fun z : ℤ => _ * (z : ℂ)) ?_)) ?_) (congrArg (_ ^ ·) ?_)) (congrArg
          (fun m => (blockConstant 0 false m)⁻¹) ?_)
      · with_unfolding_all rfl
      · exact Finset.prod_eq_single_of_mem (⟨0, Nat.one_pos⟩ : Fin (boundaryCount
          (endsData deg χ χ') [field₀ deg f])) (Finset.mem_univ _) fun b _ hb =>
            absurd (Subsingleton.elim (α := Fin 1) b _) hb
      · with_unfolding_all rfl
      · with_unfolding_all rfl
    · simp [blockConstant]
  · with_unfolding_all rfl
  · refine collapsedValue_cubic deg χ χ' oN F ?_ ?_ _ _ ?_
    · with_unfolding_all rfl
    · with_unfolding_all rfl
    · exact fun y v => boundaryFaceForm_cubic deg χ χ' f oN y v

/-- **The first order of `Ω_pert`** on the boundary field `𝔹₀`. -/
theorem coeff_one_cubic (F : List ((endsData deg χ χ').variables (Fin 2)).Point → StateRing) :
    PowerSeries.coeff 1 (perturbativeBoundaryOperator cubic (endsData deg χ χ') oN F
      [field₀ deg f]) =
        hbarMonomial 1 2 * PowerSeries.coeff 0 (F [field₀₁ deg (faceValue f oN)]) := by
  rw [perturbativeBoundaryOperator, PowerSeries.coeff_mk, Finset.sum_range_one, collapseTerm_cubic,
    constantCoefficient, PowerSeries.coeff_C_mul]

variable {F : List ((endsData deg χ χ').variables (Fin 2)).Point → StateRing}
  (hF : ∀ l, PowerSeries.coeff 1 (F l) = 0)

include hF

/-- **The first order of `Ω`** on the boundary field `𝔹₀`, for values without a first order. -/
theorem coeff_one_boundaryOperator :
    PowerSeries.coeff 1 (boundaryOperator cubic (endsData deg χ χ') oN F [field₀ deg f]) =
      hbarMonomial 1 2 * PowerSeries.coeff 0 (F [field₀₁ deg (faceValue f oN)]) :=
  (map_add _ (boundaryDeRhamOperator (endsData deg χ χ') F _) _).trans
    ((congrArg (· + _) (coeff_one_boundaryDeRhamOperator hF _)).trans
      ((zero_add _).trans (coeff_one_cubic deg χ χ' f oN F)))

/-- **The first order of `ħ² Δ + Ω`** on the boundary field `𝔹₀`, for values without a first
order. -/
theorem coeff_one_masterOperator :
    PowerSeries.coeff 1 (masterOperator cubic (endsData deg χ χ') oN F [field₀ deg f]) =
      hbarMonomial 1 2 * PowerSeries.coeff 0 (F [field₀₁ deg (faceValue f oN)]) :=
  (map_add _ (constantCoefficient 1 2 * residualLaplacian (endsData deg χ χ') F _) _).trans
    ((congrArg (· + _) (coeff_one_residualLaplacian hF _)).trans
      ((zero_add _).trans (coeff_one_boundaryOperator deg χ χ' f oN hF)))

end FieldTheoryResults.BVBFV.IntervalVertex
