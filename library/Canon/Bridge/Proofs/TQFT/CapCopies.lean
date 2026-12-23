/-
Copies of the product of the circle and the sphere spliced with the tubes of a manifold.
-/
import Canon.Bridge.Proofs.TQFT.CapTubes
import Canon.Bridge.Proofs.TQFT.ClosedTubes
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SectorTrace.CapSplice
import Canon.Other.Proofs.TQFT.BordismReversal

/-!
# Tubes spliced with copies of the product of the circle and the sphere

The exterior of the near solid tori in `k` copies of the product of the circle and the sphere
consists of `k` solid tori, so glued to the exterior of `k` tubes of a closed manifold it gives
that manifold back, the far cores going to the cores of the tubes.

## Main definitions

* `Canon.TubeExterior.capMap`: the map of the copies to the manifold off the near cores.

## Main results

* `Canon.TubeExterior.exists_diffeomorph_capCopies`
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

open TubeSplice (capNear capFar)
open CircleSurgery (circleTimesSphereManifold)

namespace TubeExterior

variable {k : ℕ} {M : ClosedOrientedManifold 3}

/-- The copies mapped to a manifold with tubes by the inverses of the far solid tori. -/
def capMap (t : Fin k → Circle × ℂ → M.carrier) : (capUnion k).carrier → M.carrier :=
  circleTimesSphereManifold.copiesDesc fun i => t i ∘ invFun capFar

theorem capMap_farTubes (t : Fin k → Circle × ℂ → M.carrier) (i : Fin k) (q : Circle × ℂ) :
    capMap t (farTubes k i q) = t i q := by
  show capMap t (circleTimesSphereManifold.copiesIncl i (capFar q)) = _
  rw [capMap, ClosedOrientedManifold.copiesDesc_copiesIncl]
  exact congrArg (t i) (leftInverse_invFun CircleSurgery.farTube_injective q)

/-- Off the near cores the copies are the far solid tori. -/
theorem exists_farTubes_eq {x : (capUnion k).carrier}
    (hx : ∀ i, x ∉ coreCircle (nearTubes k i)) : ∃ i q, farTubes k i q = x := by
  obtain ⟨i, y, rfl⟩ := circleTimesSphereManifold.exists_copiesIncl_eq x
  rcases CircleSurgery.range_nearTube_union_range_farTube.ge (mem_univ y) with
    ⟨⟨z, w⟩, rfl⟩ | ⟨q, rfl⟩
  · rcases eq_or_ne w 0 with rfl | hw
    · exact absurd ⟨z, rfl⟩ (hx i)
    · refine ⟨i, (z, w⁻¹), congrArg (circleTimesSphereManifold.copiesIncl i) ?_⟩
      exact (CircleSurgery.farTube_eq_nearTube_inv z (inv_ne_zero hw)).trans (by rw [inv_inv])
  · exact ⟨i, q, rfl⟩

variable {t : Fin k → Circle × ℂ → M.carrier} (h : IsFramedLinkTubes M.orientation t)

include h in
theorem isLocalDiffeomorphAt_capMap (i : Fin k) (q : Circle × ℂ) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (capMap t) (farTubes k i q) := by
  refine (((isFramedLinkTubes_farTubes k).tube i).isLocalDiffeomorph q).of_comp_right ?_
  exact ((h.tube i).isLocalDiffeomorph q).congr_of_eventuallyEq
    (Eventually.of_forall fun u => capMap_farTubes t i u)

include h in
theorem preservesOrientationAt_capMap (i : Fin k) (q : Circle × ℂ) :
    PreservesOrientationAt (capUnion k).orientation M.orientation (capMap t) (farTubes k i q) := by
  have hf := (isFramedLinkTubes_farTubes k).tube i
  refine PreservesOrientationAt.of_comp_right
    (SolidTorus.isOrientationPreserving_of_isOrientedTube hf q)
    (PreservesOrientationAt.congr (SolidTorus.isOrientationPreserving_of_isOrientedTube (h.tube i) q)
      (Eventually.of_forall fun u => capMap_farTubes t i u))
    ((isLocalDiffeomorphAt_capMap h i q).mdifferentiableAt (by simp))
    ((hf.isLocalDiffeomorph q).mdifferentiableAt (by simp))

variable [Nonempty (Fin k)]

include h in
/-- The exterior of the near tubes of the copies, turned round, glued to the exterior of the tubes
is the manifold: by the stretched inverses of the far tubes and by the stretching. -/
theorem exists_diffeomorph_capCopies :
    let x := (closedTubesExterior (M := (capUnion k).reverse)
      (isFramedLinkTubes_nearTubes k).reverse_tubes).reverse
    let y := closedTubesExterior h
    ∃ Ψ : (x.comp y).carrier ≃ₘ^∞⟮collarModel 2, 𝓡 3⟯ M.carrier,
      IsOrientationPreserving (x.comp y).orientation M.orientation Ψ ∧
      (∀ w, Ψ ((x.gluing y).inl w) =
        capMap t (tubesStretching (M := (capUnion k).reverse)
          (isFramedLinkTubes_nearTubes k).reverse_tubes w)) ∧
      ∀ w, Ψ ((x.gluing y).inr w) = tubesStretching h w := by
  intro x y
  set Q := capUnion k
  set hQ := (isFramedLinkTubes_nearTubes k).reverse_tubes
  set φ₁ := closedBordismDiffeomorph 2 Q.reverse
  set φ₂ := closedBordismDiffeomorph 2 M
  have ho₁ := (isOrientationPreserving_closedBordismDiffeomorph 2 Q.reverse).symm_diffeomorph
  have ho₂ := (isOrientationPreserving_closedBordismDiffeomorph 2 M).symm_diffeomorph
  have hw₁ : ∀ u ∈ coresExterior (closedTubes (M := Q.reverse) fun i => nearTubes k i ∘ discConj),
      ∃ i q, farTubes k i q = φ₁.symm u := fun u hu => exists_farTubes_eq fun i hm =>
        symm_notMem_coreCircle hu i
          ((coreCircle_comp_discConj (M := Q) (nearTubes k i)).symm ▸ hm)
  obtain ⟨Ψ, hΨo, hΨ₁, hΨ₂⟩ := exists_diffeomorph_tubesBlowup_splice
    (isFramedLinkTubes_closedTubes hQ) (isFramedLinkTubes_closedTubes h)
    (f₁ := capMap t ∘ φ₁.symm) (f₂ := φ₂.symm) (oN := M.orientation)
    (fun u hu => by
      obtain ⟨i, q, e⟩ := hw₁ u hu
      exact (φ₁.symm.isLocalDiffeomorph u).comp _ _ (e ▸ isLocalDiffeomorphAt_capMap h i q))
    (fun u _ => φ₂.symm.isLocalDiffeomorph u)
    (fun u hu => by
      obtain ⟨i, q, e⟩ := hw₁ u hu
      exact (preservesOrientationAt_neg_neg_iff.2 (e ▸ preservesOrientationAt_capMap h i q)).comp
        (ho₁ u) ((e ▸ isLocalDiffeomorphAt_capMap h i q :
          IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (capMap t) (φ₁.symm u)).mdifferentiableAt (by simp))
        ((φ₁.symm.isLocalDiffeomorph u).mdifferentiableAt (by simp)))
    (fun u _ => ho₂ u)
    (fun u hu u' hu' e => by
      obtain ⟨i, q, ei⟩ := hw₁ u hu
      obtain ⟨j, q', ej⟩ := hw₁ u' hu'
      rw [comp_apply, comp_apply, ← ei, ← ej, capMap_farTubes, capMap_farTubes] at e
      obtain ⟨hij, hqq⟩ := Prod.ext_iff.1 (injective_uncurry_tubes
        (isFramedLinkTubes_closedTubes h) (a₁ := (i, q)) (a₂ := (j, q')) (congrArg φ₂ e))
      refine φ₁.symm.injective (ei.symm.trans (Eq.trans ?_ ej))
      rw [show i = j from hij, show q = q' from hqq])
    φ₂.symm.injective.injOn
    (fun i p hp => by
      show capMap t (φ₁.symm (φ₁ (nearTubes k i (discConj p)))) = φ₂.symm (φ₂ (t i _))
      rw [φ₁.symm_apply_apply, φ₂.symm_apply_apply]
      have e : nearTubes k i (discConj p) = farTubes k i ((discConj p).1, (discConj p).2⁻¹) := by
        refine congrArg (circleTimesSphereManifold.copiesIncl i) ?_
        rw [capFar, CircleSurgery.farTube_eq_nearTube_inv (discConj p).1
          (inv_ne_zero (by simpa [discConj_eq] using hp)), inv_inv]
      rw [e, capMap_farTubes]
      refine congrArg (t i) (Prod.ext rfl ?_)
      show (conj p.2)⁻¹ = _
      rw [Complex.inv_def, Complex.conj_conj, Complex.normSq_conj, Complex.normSq_eq_norm_sq,
        Complex.real_smul, mul_comm])
    (fun u hu u' hu' e => by
      obtain ⟨i, ⟨z, w⟩, ei⟩ := hw₁ u hu
      rw [comp_apply, ← ei, capMap_farTubes] at e
      have hw : w ≠ 0 := by
        rintro rfl
        exact symm_notMem_coreCircle hu' i ⟨z, e⟩
      refine ⟨i, discConj (z, w⁻¹), ?_⟩
      show φ₁ (nearTubes k i (discConj (discConj (z, w⁻¹)))) = u
      rw [show discConj (discConj (z, w⁻¹)) = (z, w⁻¹) by simp [discConj_eq],
        show nearTubes k i (z, w⁻¹) = farTubes k i (z, w) from congrArg
          (circleTimesSphereManifold.copiesIncl i) (CircleSurgery.farTube_eq_nearTube_inv z hw).symm,
        ei, φ₁.apply_symm_apply])
    (eq_univ_of_forall fun y => by
      by_cases hy : ∃ i, y ∈ coreCircle (t i)
      · obtain ⟨i, z, rfl⟩ := hy
        refine .inl ⟨φ₁ (farTubes k i (z, 0)),
          (mem_coresExterior_closedTubes_iff (M := Q.reverse)).2 fun j hm => ?_, ?_⟩
        · rw [coreCircle_comp_discConj (M := Q) (nearTubes k j)] at hm
          obtain ⟨v, hv⟩ := hm
          exact farTubes_zero_notMem i j z hv.symm
        · show capMap t (φ₁.symm (φ₁ _)) = _
          rw [φ₁.symm_apply_apply, capMap_farTubes]
      · exact .inr ⟨φ₂ y, mem_coresExterior_closedTubes_iff.2 (not_exists.1 hy),
          φ₂.symm_apply_apply y⟩)
  exact ⟨Ψ, hΨo, fun w => (hΨ₁ w).trans
    (stretchedTubesMap_apply (isFramedLinkTubes_closedTubes hQ) (capMap t ∘ φ₁.symm) w |>.trans
      (congrArg (capMap t)
        (stretchedTubesMap_apply (isFramedLinkTubes_closedTubes hQ) φ₁.symm w).symm)), hΨ₂⟩

end TubeExterior

end Canon

end
