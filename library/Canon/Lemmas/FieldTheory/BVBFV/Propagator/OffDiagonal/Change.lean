/-
Changes of a propagator on the boundary.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.PeriodVectorComparison
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.OffDiagonal.Boundary
import Canon.Lemmas.StatementNotions.BVBFV.PulledRepresentatives

/-!
# Changing a propagator on the boundary

A closed kernel is on `∂₂M × ∂₁M` a combination of products of representatives, up to an exact form.
Both extend to the pairs of points as closed smooth forms with the conditions on the boundary, which
may be added to a propagator.

## Main results

* `BVBFV.GaugeFixing.exists_boundaryPart_eq_add`: the changed propagator.
* `BVBFV.exists_gaugeFixing_repA_repB`: gauge fixings with given representatives.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology FieldTheoryResults.BVBFV FieldTheoryResults.BV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

section Sum

variable {n : ℕ} {P : PolarisedManifold n}

/-- Renaming the degree keeps equality at a point. -/
theorem castForm_congr_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {i j : ℕ} (h : i = j) {θ θ' : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ}
    {x : X} (e : θ x = θ' x) : castForm h θ x = castForm h θ' x := by
  subst h
  exact e

/-- The boundary part of a sum. -/
theorem boundaryPart_add {k : ℕ} (χ χ' : P.PairForm k) :
    boundaryPart (χ + χ') = boundaryPart χ + boundaryPart χ' := by
  funext z
  by_cases hz : z.1 ∈ P.bPart ∧ z.2 ∈ P.aPart
  · rw [Pi.add_apply, boundaryPart_of_mem _ hz.1 hz.2, boundaryPart_of_mem _ hz.1 hz.2,
      boundaryPart_of_mem _ hz.1 hz.2, pullback_add, Pi.add_apply]
  · rw [Pi.add_apply, boundaryPart_of_not_mem _ hz, boundaryPart_of_not_mem _ hz,
      boundaryPart_of_not_mem _ hz, add_zero]

/-- A closed form with the conditions may be added to a propagator. -/
theorem GaugeFixing.exists_add (G : GaugeFixing P) {ν : P.PairForm n} (hν : ν ∈ pairForms P n)
    (hd : Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ν = 0) :
    ∃ G' : GaugeFixing P, G'.repA = G.repA ∧ G'.repB = G.repB ∧
      G'.propagator = G.propagator + ν := by
  have hs := isSmoothForm_of_mem_pairForms hν
  have hb := fun z => Manifold.mfderiv_apply_zero_eq_zero
    (P.smooth_incl.mdifferentiableAt (x := z) (by simp)) BoundarylessManifold.isInteriorPoint
    (isBoundaryPoint_incl P z)
  obtain ⟨hη, hA, hB, ⟨r, eA, eB, hdual, hdη⟩, hlim⟩ := G.isPropagator
  have hn : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (-ν) := by
    have := hs.const_smul (-1)
    rwa [neg_one_smul] at this
  have hoff : G.propagator ∈ smoothFormsOn (I := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) unrestricted
      {q : P.M × P.M | q.1 ≠ q.2} n := fun q hq => ⟨hη.contDiffWithinAt q hq, trivial⟩
  have hdn : Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (-ν) = 0 := by
    rw [← neg_one_smul ℝ ν, Manifold.extDeriv_smul, hd, smul_zero]
  refine ⟨{ G with
    propagator := G.propagator + ν
    isPropagator := ?_ }, rfl, rfl, rfl⟩
  rw [← sub_neg_eq_add]
  refine ⟨hη.sub (isSmoothOnTwoPoints_of_isSmoothForm hn), fun z hz y hy u w => ?_,
    fun z hz x hx u w => ?_, ⟨r, eA, eB, hdual, fun x hx w => ?_⟩,
    fun y hy => tendsto_integral_spherePair_sub hη hn hy (hlim y hy)⟩
  · rw [sub_neg_eq_add]
    exact (congrArg₂ (· + ·) (hA z hz y hy u w) ((hν _ (mem_univ _)).2.1 ⟨z, hz, rfl⟩ _
      fun i => hb z (u i))).trans (add_zero 0)
  · rw [sub_neg_eq_add]
    exact (congrArg₂ (· + ·) (hB z hz x hx u w) ((hν _ (mem_univ _)).2.2 ⟨z, hz, rfl⟩ _
      fun i => hb z (u i))).trans (add_zero 0)
  · refine (DFunLike.congr_fun ?_ w).trans (hdη x hx w)
    rw [extDeriv_sub_apply hoff (IsSmoothForm.mem_smoothFormsOn_unrestricted hn _) hx, hdn,
      Pi.zero_apply, sub_zero]

end Sum

variable {m : ℕ} {Q : PolarisedManifold (m + 1)}

section Members

variable {G : GaugeFixing Q} (c : ResidualBases G)

/-- The members of the bases. -/
abbrev BasisIndex := Σ p : Fin (m + 1 + 2), Fin (c.rank p)

open Classical in
/-- The representatives of the first basis on `∂₂M`. -/
def memberA (k : BasisIndex c) :
    (y : Q.N) → TangentSpace (𝓡 (m + 1)) y [⋀^Fin (k.1 : ℕ)]→L[ℝ] ℝ := fun y =>
  if y ∈ Q.bPart then pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) Q.incl
    (G.repA _ (c.basisA k.1 k.2)).1.1 y else 0

open Classical in
/-- The representatives of the dual basis on `∂₁M`. -/
def memberB (k : BasisIndex c) :
    (y : Q.N) → TangentSpace (𝓡 (m + 1)) y [⋀^Fin (m + 1 + 1 - k.1)]→L[ℝ] ℝ := fun y =>
  if y ∈ Q.aPart then pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) Q.incl
    (G.repB _ (c.basisB k.1 k.2)).1.1 y else 0

theorem memberA_mem (k : BasisIndex c) :
    memberA c k ∈ supportedCocycles (a := m + 1) Q.bPart k.1 :=
  piecewise_mem_supportedCocycles Q.isClopen_aPart.compl (isSmoothForm_pullback_repA G _ _)
    (extDeriv_pullback_repA G _ _)

theorem memberB_mem (k : BasisIndex c) :
    memberB c k ∈ supportedCocycles (a := m + 1) Q.aPart (m + 1 + 1 - k.1) :=
  piecewise_mem_supportedCocycles Q.isClopen_aPart (isSmoothForm_pullback_repB G _ _)
    (extDeriv_pullback_repB G _ _)

/-- A closed field on `∂₂M` orthogonal to the members extends to a closed form. -/
theorem exists_extension_of_memberA {i : ℕ}
    {θ : (x : Q.N) → TangentSpace (𝓡 (m + 1)) x [⋀^Fin i]→L[ℝ] ℝ}
    (hθ : θ ∈ supportedCocycles (a := m + 1) Q.bPart i)
    (h : ∀ k, pairing Q.boundaryOrientation (memberA c k) θ = 0) :
    ∃ Ψ : (x : Q.M) → TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin i]→L[ℝ] ℝ,
      IsSmoothForm (𝓡∂ (m + 1 + 1)) Ψ ∧ Manifold.extDeriv (𝓡∂ (m + 1 + 1)) Ψ = 0 ∧
      ∀ y ∈ Q.bPart, θ y = pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) Q.incl Ψ y := by
  obtain ⟨hθm, hθd⟩ := mem_formsOn_of_mem_supportedCocycles hθ
  refine G.exists_closed_extension_fst ⟨θ, hθm⟩ hθd fun k x => ?_
  rw [boundaryWedgeIntegral_comm, G.boundaryWedgeIntegral_repA_eq_zero_of_basis c hθm.1
    (fun p i => ?_), mul_zero]
  rw [boundaryWedgeIntegral_comm]
  refine mul_eq_zero_of_right _ (Eq.trans ?_ (h ⟨p, i⟩))
  refine congrArg (integral _ _) (funext fun y => ?_)
  by_cases hy : y ∈ Q.bPart
  · exact wedgeForms_apply_congr (if_pos hy).symm rfl
  · exact (BoundaryKernel.wedgeForms_eq_zero_right (hθ.2 y hy)).trans
      (BoundaryKernel.wedgeForms_eq_zero_right (hθ.2 y hy)).symm

/-- A closed field on `∂₁M` orthogonal to the members extends to a closed form. -/
theorem exists_extension_of_memberB {j : ℕ}
    {φ : (x : Q.N) → TangentSpace (𝓡 (m + 1)) x [⋀^Fin j]→L[ℝ] ℝ}
    (hφ : φ ∈ supportedCocycles (a := m + 1) Q.aPart j)
    (h : ∀ k, pairing Q.boundaryOrientation (memberB c k) φ = 0) :
    ∃ Φ : (x : Q.M) → TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin j]→L[ℝ] ℝ,
      IsSmoothForm (𝓡∂ (m + 1 + 1)) Φ ∧ Manifold.extDeriv (𝓡∂ (m + 1 + 1)) Φ = 0 ∧
      ∀ y ∈ Q.aPart, φ y = pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) Q.incl Φ y := by
  obtain ⟨hφm, hφd⟩ := mem_formsOn_of_mem_supportedCocycles hφ
  refine G.exists_closed_extension ⟨φ, hφm⟩ hφd fun k x => ?_
  rw [boundaryWedgeIntegral_comm, G.boundaryWedgeIntegral_repB_eq_zero_of_basis c hφm.1
    (fun p i => ?_), mul_zero]
  rw [boundaryWedgeIntegral_comm]
  refine mul_eq_zero_of_right _ (Eq.trans ?_ (h ⟨p, i⟩))
  refine congrArg (integral _ _) (funext fun y => ?_)
  by_cases hy : y ∈ Q.aPart
  · exact wedgeForms_apply_congr (if_pos hy).symm rfl
  · exact (BoundaryKernel.wedgeForms_eq_zero_right (hφ.2 y hy)).trans
      (BoundaryKernel.wedgeForms_eq_zero_right (hφ.2 y hy)).symm

/-- The boundary part of a closed kernel is a combination of products of members, up to an exact
form. -/
theorem IsClosedKernel.exists_sum_memberProduct {δ : Q.PairForm (m + 1)}
    (h : IsClosedKernel Q δ) : ∃ C : BasisIndex c → BasisIndex c → ℝ,
      boundaryPart δ - ∑ x : BasisIndex c × BasisIndex c,
          C x.1 x.2 • memberProduct (memberA c) (memberB c) (m + 1) x.1 x.2 ∈
        coboundariesOn (I := (𝓡 (m + 1)).prod (𝓡 (m + 1))) unrestricted univ (m + 1) := by
  have hper : ∀ {i j : ℕ} (hd : m + 1 + (i + j) = m + 1 + (m + 1))
      {θ : (x : Q.N) → TangentSpace (𝓡 (m + 1)) x [⋀^Fin i]→L[ℝ] ℝ}
      {φ : (x : Q.N) → TangentSpace (𝓡 (m + 1)) x [⋀^Fin j]→L[ℝ] ℝ},
      θ ∈ supportedCocycles (a := m + 1) Q.bPart i → φ ∈ supportedCocycles (a := m + 1) Q.aPart j →
      boundaryKernelIntegral δ θ φ = 0 →
        pairing (Q.boundaryOrientation.prod Q.boundaryOrientation) (boundaryPart δ)
          (externalWedge θ φ) = 0 := fun hd _ _ hθ hφ h0 => by
    rw [pairing_externalWedge_eq_pairIntegral hd]
    exact mul_eq_zero_of_right _ ((boundaryKernelIntegral_eq_boundaryPart δ
      (fun y hy => hθ.2 y fun h => h hy) hφ.2).symm.trans h0)
  refine exists_sum_memberProduct_sub_mem_coboundariesOn Q.boundaryOrientation
    Q.boundaryOrientation Q.isClopen_aPart.compl Q.isClopen_aPart (memberA_mem c) (memberB_mem c)
    ⟨IsSmoothForm.mem_smoothFormsOn_unrestricted h.isSmoothForm_boundaryPart _,
      fun z _ => congrFun h.extDeriv_boundaryPart z⟩
    (fun z hz => boundaryPart_of_not_mem δ fun h => hz h)
    (fun i j hd θ hθ hαθ φ hφ => ?_) fun i j hd θ hθ φ hφ hβφ => ?_
  · obtain ⟨hθm, -⟩ := mem_formsOn_of_mem_supportedCocycles hθ
    obtain ⟨hφm, hφd⟩ := mem_formsOn_of_mem_supportedCocycles hφ
    obtain ⟨Ψ, hΨ, hΨd, hΨθ⟩ := exists_extension_of_memberA c hθ hαθ
    exact hper hd hθ hφ (h.boundaryKernelIntegral_fst (by omega) hθm.1 hθ.2 hφm.1 hφd
      (fun y hy => hφ.2 y hy) hΨ hΨd hΨθ)
  · obtain ⟨hθm, hθd⟩ := mem_formsOn_of_mem_supportedCocycles hθ
    obtain ⟨Φ, hΦ, hΦd, hΦφ⟩ := exists_extension_of_memberB c hφ hβφ
    exact hper hd hθ hφ (h.boundaryKernelIntegral_snd (by omega) hθm.1 hθd
      (fun y hy => hθ.2 y fun h => h hy) hΦ hΦd hΦφ hφ.2)

variable (C : BasisIndex c → BasisIndex c → ℝ)

/-- The combination of products of representatives with given coefficients. -/
def basisSum : Q.PairForm (m + 1) :=
  productSum (fun x : BasisIndex c × BasisIndex c => C x.1 x.2)
    (fun x => (G.repA _ (c.basisA x.1.1 x.1.2)).1) (fun x => (G.repB _ (c.basisB x.2.1 x.2.2)).1)
    (m + 1)

/-- It is closed. -/
theorem extDeriv_basisSum :
    Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (basisSum c C) = 0 := by
  have key := fun x : BasisIndex c × BasisIndex c =>
    externalWedge_smooth_closed (G.repA _ (c.basisA x.1.1 x.1.2)) (G.repB _ (c.basisB x.2.1 x.2.2))
  refine (extDeriv_sum _ fun x _ => ?_).trans (Finset.sum_eq_zero fun x _ => ?_)
  · split
    next hx => exact (castForm_smooth_closed hx (key x).1 (key x).2).1.const_smul _
    next => exact isSmoothForm_zero
  · split
    next hx =>
      exact (Manifold.extDeriv_smul _ _).trans ((congrArg _
        (castForm_smooth_closed hx (key x).1 (key x).2).2).trans (smul_zero _))
    next => exact funext extDeriv_zero_apply

/-- One product on the boundary. -/
theorem pullback_product_eq_memberProduct {z : Q.N × Q.N} (hz : z.1 ∈ Q.bPart ∧ z.2 ∈ Q.aPart)
    (k l : BasisIndex c) (hx : (k.1 : ℕ) + (m + 1 + 1 - l.1) = m + 1) :
    pullback ((𝓡 (m + 1)).prod (𝓡 (m + 1))) ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
      (Prod.map Q.incl Q.incl) (castForm hx (externalWedge (G.repA _ (c.basisA k.1 k.2)).1.1
        (G.repB _ (c.basisB l.1 l.2)).1.1)) z =
      memberProduct (memberA c) (memberB c) (m + 1) k l z := by
  rw [memberProduct, dif_pos hx]
  refine (congrFun (pullback_castForm hx _ _) z).trans (castForm_congr_apply hx ?_)
  refine (congrFun (pullback_prodMap_externalWedge (Q.smooth_incl.mdifferentiable (by simp))
    (Q.smooth_incl.mdifferentiable (by simp)) _ _) z).trans ?_
  exact ((externalWedge_congr (θ := memberA c k) (φ := memberB c l) (z := z) (if_pos hz.1)).trans
    (externalWedge_congr_right (if_pos hz.2))).symm

/-- Its boundary part. -/
theorem boundaryPart_basisSum : boundaryPart (basisSum c C) =
    ∑ x : BasisIndex c × BasisIndex c,
      C x.1 x.2 • memberProduct (memberA c) (memberB c) (m + 1) x.1 x.2 := by
  funext z
  rw [Finset.sum_apply]
  by_cases hz : z.1 ∈ Q.bPart ∧ z.2 ∈ Q.aPart
  · rw [boundaryPart_of_mem _ hz.1 hz.2]
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply]
    refine (map_sum (pairEval _ _) _ _).trans ?_
    refine Eq.trans ?_ (ContinuousAlternatingMap.sum_apply _ _).symm
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : (x.1.1 : ℕ) + (m + 1 + 1 - x.2.1) = m + 1
    · rw [dif_pos hx]
      exact congrArg (C x.1 x.2 * ·)
        (DFunLike.congr_fun (pullback_product_eq_memberProduct c hz x.1 x.2 hx) v)
    · rw [dif_neg hx, memberProduct, dif_neg hx, smul_zero]
      rfl
  · rw [boundaryPart_of_not_mem _ hz]
    refine (Finset.sum_eq_zero fun x _ => ?_).symm
    by_cases hx : (x.1.1 : ℕ) + (m + 1 + 1 - x.2.1) = m + 1
    · rw [memberProduct, dif_pos hx, Pi.smul_apply,
        (externalWedge_supported hx (memberA_mem c x.1) (memberB_mem c x.2)).2 z fun h => hz h,
        smul_zero]
    · rw [memberProduct, dif_neg hx, smul_zero]
      rfl

end Members

/-- **A closed kernel changes the boundary values of a propagator** to those of another. -/
theorem GaugeFixing.exists_boundaryPart_eq_add (G : GaugeFixing Q) {δ : Q.PairForm (m + 1)}
    (h : IsClosedKernel Q δ) :
    ∃ G' : GaugeFixing Q, G'.repA = G.repA ∧ G'.repB = G.repB ∧
      boundaryPart G'.propagator = boundaryPart G.propagator + boundaryPart δ := by
  obtain ⟨c⟩ := nonempty_residualBases G
  obtain ⟨C, hC⟩ := h.exists_sum_memberProduct c
  rw [← boundaryPart_basisSum] at hC
  obtain ⟨τ, hτ, hτ0, hτd⟩ := exists_supported_extDeriv_eq
    (Q.isClopen_aPart.compl.prod Q.isClopen_aPart)
    (fun z hz => by
      rw [Pi.sub_apply, boundaryPart_of_not_mem _ fun h => hz h,
        boundaryPart_of_not_mem _ fun h => hz h, sub_zero]) hC
  obtain ⟨lam, hlam, hlamm, hlamτ⟩ :=
    exists_boundaryPart_extDeriv_eq hτ fun z hz => hτ0 z fun h => hz h
  have hS : basisSum c C ∈ pairForms Q (m + 1) := productSum_mem _ _ _ _
  obtain ⟨G', hA, hB, hG⟩ := G.exists_add (Submodule.add_mem _ hS hlamm) (by
    rw [Manifold.extDeriv_add (isSmoothForm_of_mem_pairForms hS) hlam.extDeriv,
      Manifold.extDeriv_extDeriv hlam, add_zero, extDeriv_basisSum])
  refine ⟨G', hA, hB, ?_⟩
  rw [hG, boundaryPart_add, boundaryPart_add, hlamτ, hτd, add_sub_cancel]

/-- Any representatives belong to a gauge fixing. -/
theorem exists_gaugeFixing_repA_repB {repA : ∀ p, Q.cohomologyA p →ₗ[ℝ] Q.closedA p}
    {repB : ∀ p, Q.cohomologyB p →ₗ[ℝ] Q.closedB p} (hA : ∀ p x, Q.classA p (repA p x) = x)
    (hB : ∀ p x, Q.classB p (repB p x) = x) :
    ∃ G : GaugeFixing Q, G.repA = repA ∧ G.repB = repB := by
  obtain ⟨g⟩ := nonempty_gaugeFixing Q
  obtain ⟨c⟩ := nonempty_residualBases g
  obtain ⟨g', h1, h2⟩ := StatementNotions.BVBFV.exists_gaugeFixing_exactChange c
    (fun t => (repA _ (c.basisA t.1 t.2)).1.1 - (g.repA _ (c.basisA t.1 t.2)).1.1)
    (fun t => (repB _ (c.basisB t.1 t.2)).1.1 - (g.repB _ (c.basisB t.1 t.2)).1.1)
    (fun t => StatementNotions.BVBFV.sub_mem_relativeExactForms ((hA _ (c.basisA t.1 t.2)).trans
      (g.classA_repA _ (c.basisA t.1 t.2)).symm))
    fun t => StatementNotions.BVBFV.sub_mem_relativeExactForms ((hB _ (c.basisB t.1 t.2)).trans
      (g.classB_repB _ (c.basisB t.1 t.2)).symm)
  refine ⟨g', funext fun p => ?_, funext fun k => ?_⟩
  · by_cases hp : p < m + 1 + 2
    · exact (c.basisA ⟨p, hp⟩).ext fun i => Subtype.ext (Subtype.ext
        ((h1 ⟨⟨p, hp⟩, i⟩).trans (add_sub_cancel _ _)))
    · exact LinearMap.ext fun x => by
        rw [Q.cohomologyA_eq_zero (by omega) x, map_zero, map_zero]
  · by_cases hk : k < m + 1 + 2
    · obtain ⟨p, hp, rfl⟩ : ∃ p, p < m + 1 + 2 ∧ k = m + 1 + 1 - p :=
        ⟨m + 1 + 1 - k, by omega, by omega⟩
      exact (c.basisB ⟨p, hp⟩).ext fun i => Subtype.ext (Subtype.ext
        ((h2 ⟨⟨p, hp⟩, i⟩).trans (add_sub_cancel _ _)))
    · exact LinearMap.ext fun x => by
        rw [Q.cohomologyB_eq_zero (by omega) x, map_zero, map_zero]

end BVBFV
