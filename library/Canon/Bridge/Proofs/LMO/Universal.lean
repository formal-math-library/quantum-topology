import Canon.Bridge.Proofs.LMO.Omega
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Bridge.Proofs.Manifold.HomologySphere
import Canon.Jacobi.BaseChange
import Canon.Knot.Morse
import Canon.Manifold3.FiniteType
import Canon.Other.Proofs.FiniteType.HomologySphere.Filtration
import Canon.Other.Proofs.FiniteType.LMO.Invariant
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.Universality
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence

/-!
# The series of Le, Murakami and Ohtsuki in the two parts of the library

Given that the classes `[ι_n(Ž)]` of corresponding framed links agree, the LMO invariant of a
homology sphere in the other part of the library has the terms of `LMO.omegaSeries` of any Morse framed link
presenting it, read with rational coefficients. If moreover the classes of homology spheres and
their filtrations by Y-graphs correspond, universality there gives universality here.

## Main results

* `LMO.exists_isMorse_isSurgery`: every homology sphere is surgery on a Morse framed link.
* `LMO.baseChange_ofTrivalentParts_eq_omegaSeries`, `LMO.isLMOInvariant_of_forall_eq_omegaSeries`:
  the two invariants determine each other.
* `LMO.isFiniteTypeOfDegree_comp_mkQ`, `LMO.exists_eq_comp_mkQ`: the two halves of universality.
-/

noncomputable section

open scoped Manifold ContDiff
open Jacobi Canon.FiniteType

namespace LMO

/-- Every integral homology sphere is the result of surgery on a Morse framed link. -/
theorem exists_isMorse_isSurgery (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) :
    ∃ (k : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
      L.toLink.IsMorse ∧ Kirby.IsSurgery L.toSphere M.carrier M.orientation := by
  obtain ⟨A, hA⟩ := (⟨M.toOther, hM.toOther M.orientation⟩ :
    Canon.OrientedHomologySphere).exists_isSurgeryPresentation
  obtain ⟨k, L, _, _, _, _, _, hL, _, _, hS⟩ :=
    Kirby.exists_isMorse_isSurgery_of_isSurgeryPresentation hA
  exact ⟨k, L, hL, hS⟩

variable (hC : ∀ (n : ℕ) {k : ℕ} (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    (v : Fin k → ℝ → EuclideanSpace ℝ (Fin 3))
    (hv : ∀ i, Canon.IsFraming (L.toLink.toPeriodOne.curve i) (v i)),
    L.toLink.IsMorse →
      (∀ i, (⟨L.toLink.toPeriodOne, v, hv⟩ : Canon.SpatialFramedLink).framingNumber i =
        L.framing i) →
      Canon.FiniteType.LMO.IsIotaValue n ⟨L.toLink.toPeriodOne, v, hv⟩
        (Space.truncatedEquiv ℂ n (omega.iotaClass ℂ n (modifiedIntegral L))))

include hC

/-- The value `Ω_n` of any presentation of a manifold of the other part of the library is that of a Morse
framed link presenting the manifold here. -/
theorem component_eq_topPart (n : ℕ) {M : BordismB.ClosedOrientedManifold 3} {k : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hL : L.toLink.IsMorse)
    (hS : Kirby.IsSurgery L.toSphere M.carrier M.orientation) {F : Canon.SpatialFramedLink}
    (hF : F.IsSurgeryPresentation M.toOther.orientation)
    {x : TruncatedTrivalentAlgebra ℂ n} (hx : Canon.FiniteType.LMO.IsOmega n F x) :
    TruncatedTrivalentAlgebra.component ℂ n n x =
      Space.trivalentEquiv ℂ (omegaSeries.topPart ℂ n (omega n L)) := by
  obtain ⟨G, N, hN, hh, hG⟩ := exists_isSurgeryPresentation_isOmega n (hC n) hL hS
  rw [trivalentEquiv_topPart, (Canon.FiniteType.LMO.omega_topological_invariant n).2 F G
    M.toOther N hF hN hh.symm x _ hx hG]

/-- The LMO invariant of the other part of the library, read as a series with complex coefficients, is the
series `Ω(M)`. -/
theorem baseChange_ofTrivalentParts_eq_omegaSeries (M : BordismB.ClosedOrientedManifold 3)
    {z : ℕ → TrivalentSpace ℚ} (hz : M.toOther.IsLMOInvariant z) {k : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hL : L.toLink.IsMorse)
    (hS : Kirby.IsSurgery L.toSphere M.carrier M.orientation) :
    Space.Completed.baseChange (algebraMap ℚ ℂ) (Space.Completed.ofTrivalentParts z) =
      omegaSeries M L hL hS := by
  obtain ⟨h0, F, hF, h⟩ := hz
  refine GradedCompletion.ext fun d => ?_
  rw [Space.Completed.component_baseChange, Space.Completed.component_ofTrivalentParts,
    Space.baseChange_vertexProj, GradedCompletion.component_apply]
  refine Eq.trans ?_ (PowerSeries.coeff_mk d fun n =>
    if n = 0 then 1 else omegaSeries.topPart ℂ n (omega n L)).symm
  split_ifs with hd
  · subst hd
    rw [h0, map_one, Space.baseChange_one]
    exact Space.vertexProj_of_mem ℂ (2 * 0) (Space.one_mem_degreePart ℂ)
  · obtain ⟨x, hx, hm⟩ := h d (Nat.pos_of_ne_zero hd)
    rw [component_eq_topPart hC d hL hS hF hx] at hm
    rw [show Space.baseChange (algebraMap ℚ ℂ) Empty ((Space.trivalentEquiv ℚ).symm (z d)) =
        omegaSeries.topPart ℂ d (omega d L) from (Space.trivalentEquiv ℂ).injective (by
      rw [Space.trivalentEquiv_baseChange, AlgEquiv.apply_symm_apply, hm])]
    exact Space.vertexProj_of_mem ℂ (2 * d) (omegaSeries.topPart_mem ℂ d (omega d L))

/-- A rational series that is `Ω(M)` for every Morse framed link presenting `M` gives the LMO
invariant of the other part of the library by its terms. -/
theorem isLMOInvariant_of_forall_eq_omegaSeries (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) (x : Space.Completed ℚ)
    (hx : ∀ (k : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
      (hL : L.toLink.IsMorse) (hS : Kirby.IsSurgery L.toSphere M.carrier M.orientation),
        Space.Completed.baseChange (algebraMap ℚ ℂ) x = omegaSeries M L hL hS) :
    M.toOther.IsLMOInvariant fun d =>
      Space.trivalentEquiv ℚ (GradedCompletion.component (Space.degreePart ℚ) d x) := by
  obtain ⟨F, hF⟩ := (⟨M.toOther, hM.toOther M.orientation⟩ :
    Canon.OrientedHomologySphere).exists_isSurgeryPresentation
  obtain ⟨k, L, hL, hS⟩ := exists_isMorse_isSurgery M hM
  have key : ∀ d, Space.baseChange (algebraMap ℚ ℂ) Empty
      (GradedCompletion.component (Space.degreePart ℚ) d x) =
        if d = 0 then 1 else omegaSeries.topPart ℂ d (omega d L) := fun d => by
    rw [← Space.Completed.component_baseChange, hx k L hL hS, GradedCompletion.component_apply]
    exact PowerSeries.coeff_mk d fun n =>
      if n = 0 then (1 : Space ℂ Empty) else omegaSeries.topPart ℂ n (omega n L)
  refine ⟨?_, F, hF, fun d hd => ?_⟩
  · refine (congrArg (Space.trivalentEquiv ℚ) ?_).trans (map_one (Space.trivalentEquiv ℚ))
    exact Space.baseChange_empty_injective (algebraMap ℚ ℂ)
      ((key 0).trans ((if_pos rfl).trans (Space.baseChange_one _).symm))
  · obtain ⟨y, hy⟩ := Canon.FiniteType.LMO.exists_isOmega d F
    refine ⟨y, hy, ?_⟩
    rw [← Space.trivalentEquiv_baseChange, key, if_neg (by omega),
      component_eq_topPart hC d hL hS hF hy]

omit hC

variable (e : Manifold3.HomologySphereClass ≃ Canon.HomologySphereClass)
  (he : ∀ (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier),
    e (Quot.mk _ ⟨M, hM⟩) =
      (⟨M.toOther, hM.toOther M.orientation⟩ : Canon.OrientedHomologySphere).toClass)
  (hY : ∀ d, (Manifold3.yFiltration ℚ d).map (Finsupp.lmapDomain ℚ ℚ e) =
    Canon.yGraphFiltration ℚ d)

include hC he

/-- The rational map whose values are the series `Ω(M)` exists. -/
theorem exists_linearMap_baseChange_eq_omegaSeries :
    ∃ Z : (Manifold3.HomologySphereClass →₀ ℚ) →ₗ[ℚ] Space.Completed ℚ,
      ∀ (M : BordismB.ClosedOrientedManifold 3)
        (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) (k : ℕ)
        (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (hL : L.toLink.IsMorse)
        (hS : Kirby.IsSurgery L.toSphere M.carrier M.orientation),
          Space.Completed.baseChange (algebraMap ℚ ℂ)
            (Z (Finsupp.single (Quot.mk _ ⟨M, hM⟩) 1)) = omegaSeries M L hL hS := by
  obtain ⟨Z, hZ⟩ := Canon.lmo_universality.1
  refine ⟨Finsupp.linearCombination ℚ fun c => Space.Completed.ofTrivalentParts (Z (e c)),
    fun M hM k L hL hS => ?_⟩
  have key : ∀ c, Finsupp.linearCombination ℚ
      (fun c => Space.Completed.ofTrivalentParts (Z (e c))) (Finsupp.single c 1) =
        Space.Completed.ofTrivalentParts (Z (e c)) := fun c => by simp
  refine (congrArg _ ((key _).trans (congrArg (fun c => Space.Completed.ofTrivalentParts (Z c))
    (he M hM)))).trans ?_
  exact baseChange_ofTrivalentParts_eq_omegaSeries hC M
    (hZ (⟨M.toOther, hM.toOther M.orientation⟩ : Canon.OrientedHomologySphere)) hL hS

variable {Z : (Manifold3.HomologySphereClass →₀ ℚ) →ₗ[ℚ] Space.Completed ℚ}
  (hZ : ∀ (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) (k : ℕ)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (hL : L.toLink.IsMorse)
    (hS : Kirby.IsSurgery L.toSphere M.carrier M.orientation),
      Space.Completed.baseChange (algebraMap ℚ ℂ)
        (Z (Finsupp.single (Quot.mk _ ⟨M, hM⟩) 1)) = omegaSeries M L hL hS)

include hZ

/-- The terms of the values of such a map are LMO invariants of the other part of the library. -/
theorem forall_isLMOInvariant (N : Canon.OrientedHomologySphere) :
    N.IsLMOInvariant fun d => Space.trivalentEquiv ℚ
      (GradedCompletion.component (Space.degreePart ℚ) d
        (Z (Finsupp.single (e.symm (Quot.mk _ N)) 1))) := by
  let M := BordismB.ClosedOrientedManifold.ofOther N.toClosedOrientedManifold
  have hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier :=
    N.isIntegralHomologySphere_ofOther
  have hc : e.symm (Quot.mk _ N) = Quot.mk _ ⟨M, hM⟩ :=
    e.symm_apply_eq.2 (he M hM).symm
  rw [hc]
  exact isLMOInvariant_of_forall_eq_omegaSeries hC M hM _ (hZ M hM)

omit hC he hZ

/-- The sum of the low terms of the values, through the classes of the other part of the library. -/
theorem trivalentPartialSum_comp (N : ℕ) :
    Space.Completed.trivalentPartialSum N ∘ₗ Z =
      (Finsupp.linearCombination ℚ fun c => ∑ j ∈ Finset.range N, Space.trivalentEquiv ℚ
        (GradedCompletion.component (Space.degreePart ℚ) j (Z (Finsupp.single (e.symm c) 1)))) ∘ₗ
      Finsupp.lmapDomain ℚ ℚ e := by
  refine Finsupp.basisSingleOne.ext fun c => ?_
  simp [Space.Completed.trivalentPartialSum_apply]

include hC he hZ hY

/-- The part of degree at most `d / 2` has degree `d` for the filtration by Y-graphs. -/
theorem isFiniteTypeOfDegree_comp_mkQ (d : ℕ)
    (f : (Space.Completed ℚ ⧸
      GradedCompletion.degreeGE (Space.degreePart ℚ) (d / 2 + 1)) →ₗ[ℚ] ℚ) :
    Manifold3.IsFiniteTypeOfDegree (Manifold3.yFiltration ℚ) d
      (f ∘ₗ (GradedCompletion.degreeGE (Space.degreePart ℚ) (d / 2 + 1)).mkQ ∘ₗ Z) := by
  refine ⟨Or.inr (Or.inr rfl), fun x hx => ?_⟩
  have hx' : Finsupp.lmapDomain ℚ ℚ e x ∈ Canon.yGraphFiltration ℚ (d + 1) :=
    hY (d + 1) ▸ Submodule.mem_map_of_mem hx
  have h := ((Canon.lmo_universality.2 (fun c j => Space.trivalentEquiv ℚ
      (GradedCompletion.component (Space.degreePart ℚ) j (Z (Finsupp.single (e.symm c) 1))))
    (forall_isLMOInvariant hC e he hZ) d).1
    (f ∘ₗ (GradedCompletion.degreeGE (Space.degreePart ℚ) (d / 2 + 1)).mkQ ∘ₗ
      Space.Completed.ofTrivalent)).2 hx'
  rw [LinearMap.mem_ker] at h ⊢
  refine Eq.trans ?_ h
  rw [← LinearMap.comp_assoc, Space.Completed.comp_mkQ_eq_comp_trivalentPartialSum,
    LinearMap.comp_assoc, trivalentPartialSum_comp e]
  rfl

/-- An invariant of degree `d` factors through the part of degree at most `d / 2`. -/
theorem exists_eq_comp_mkQ (d : ℕ) (v : (Manifold3.HomologySphereClass →₀ ℚ) →ₗ[ℚ] ℚ)
    (hv : Manifold3.IsFiniteTypeOfDegree (Manifold3.yFiltration ℚ) d v) :
    ∃ f : (Space.Completed ℚ ⧸
        GradedCompletion.degreeGE (Space.degreePart ℚ) (d / 2 + 1)) →ₗ[ℚ] ℚ,
      v = f ∘ₗ (GradedCompletion.degreeGE (Space.degreePart ℚ) (d / 2 + 1)).mkQ ∘ₗ Z := by
  have hv' : Canon.IsFiniteTypeHomologySphereInvariant (Canon.yGraphFiltration ℚ) d
      (v ∘ₗ Finsupp.lmapDomain ℚ ℚ e.symm) := by
    refine ⟨Or.inr (Or.inr rfl), fun x hx => ?_⟩
    rw [← hY] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
      Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp, e.symm_comp_self, Finsupp.mapDomain_id]
    exact hv.2 hy
  obtain ⟨f', hf'⟩ :=
    (Canon.lmo_universality.2 (fun c j => Space.trivalentEquiv ℚ
      (GradedCompletion.component (Space.degreePart ℚ) j (Z (Finsupp.single (e.symm c) 1))))
    (forall_isLMOInvariant hC e he hZ) d).2 _ hv'
  obtain ⟨g, hg⟩ := Space.Completed.exists_comp_mkQ_eq (R := ℚ) (d / 2 + 1) f'
  refine ⟨g, ?_⟩
  rw [← LinearMap.comp_assoc, hg, LinearMap.comp_assoc, trivalentPartialSum_comp e,
    ← LinearMap.comp_assoc, ← hf', LinearMap.comp_assoc, ← Finsupp.lmapDomain_comp,
    e.symm_comp_self, Finsupp.lmapDomain_id, LinearMap.comp_id]

end LMO

end
