/-
Proof of the criterion for homology spheres by surgery on framed closed braids.
-/
import Canon.Bridge.Proofs.Kirby.LinkingPresentation
import Canon.Export.FiniteType.FramedClosureHomologySphereIff.Statements
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Export.FiniteType.CrossingLinking
import Canon.Lemmas.Kirby.SurgeryClosed
import Canon.Lemmas.ReshetikhinTuraev.ClosedBraidLinking

/-!
# Homology spheres by surgery on framed closed braids: proof

Proof of the statement in `Statements`.
-/

noncomputable section

open scoped Manifold ContDiff Matrix
open Metric (sphere)

namespace Export

open Braid

variable {n m : ℕ}

/-- A surjective colouring by cycles has a framed closure for all framings that it carries. -/
theorem exists_isFramedBraidClosure_of_lab {κ : Type*} [Fintype κ] (β : BraidGroup n)
    {lab : Fin n → κ}
    (hsurj : Function.Surjective lab)
    (hlab : ∀ p q, lab p = lab q ↔ (BraidGroup.toPerm n β).SameCycle p q) {φ : Fin n → ℤ}
    (ψ : κ → ℤ) (hψ : ∀ p, ψ (lab p) = φ p) :
    ∃ (m : ℕ) (g : Fin n → Fin m)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
      (IsBraidClosureThrough β g L.toLink ∧
         ∀ p, L.framing (g p) = φ p) := by
  obtain ⟨x, rfl⟩ := BraidGroup.mk_surjective n β
  obtain ⟨w, rfl⟩ : ∃ w, FreeGroup.mk w = x := ⟨_, FreeGroup.mk_toWord⟩
  let e := (Fintype.equivFin κ).symm
  let f : Fin (Fintype.card κ) → Fin n := fun c => Function.surjInv hsurj (e c)
  have hf' : ∀ c, lab (f c) = e c := fun c => Function.surjInv_eq hsurj _
  have hiff : ∀ c k, (strandPerm w).SameCycle (f c) k ↔ e c = lab k := fun c k => by
    rw [strandPerm_eq_toPerm_inv, Equiv.Perm.sameCycle_inv, ← hlab, hf']
  have hf : ∀ k, ∃! c, (strandPerm w).SameCycle (f c) k := fun k =>
    ⟨e.symm (lab k), (hiff _ _).2 (e.apply_symm_apply _), fun c hc =>
      e.eq_symm_apply.2 ((hiff _ _).1 hc)⟩
  refine ⟨_, fun p => e.symm (lab p),
    ⟨(ClosedBraid.closedBraid w f hf).toSphere, fun c => ψ (e c)⟩, ⟨w, f, _, rfl,
    ClosedBraid.isClosedBraidFrom_closedBraid w f hf, Knot.Link.IsotopicB.refl _,
    fun p => (hlab _ _).1 ((hf' _).trans (e.apply_symm_apply _))⟩, fun p => ?_⟩
  exact (congrArg ψ (e.apply_symm_apply _)).trans (hψ p)

/-- The matrix of framings and half crossing counts is the linking matrix of a framed closure. -/
theorem IsBraidClosureThrough.exists_linkingMatrix_eq {κ : Type*} {β : BraidGroup n}
    {lab : Fin n → κ} (hsurj : Function.Surjective lab)
    (hlab : ∀ p q, lab p = lab q ↔ (BraidGroup.toPerm n β).SameCycle p q) {φ : Fin n → ℤ}
    {A : Matrix κ κ ℤ} (hdiag : ∀ p, A (lab p) (lab p) = φ p)
    (hoff : ∀ j k, j ≠ k → 2 * A j k = crossingCount β lab s(j, k))
    {g : Fin n → Fin m} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsBraidClosureThrough β g L.toLink) (hfr : ∀ p, L.framing (g p) = φ p) :
    ∃ e : Fin m ≃ κ, (∀ p, e (g p) = lab p) ∧
      L.toLink.linkingMatrix L.framing = A.submatrix e e := by
  obtain ⟨w, f, L₀, rfl, hL₀, hiso, hfg⟩ := h
  have hcyc : ∀ p q, lab p = lab q ↔ (strandPerm w).SameCycle p q := fun p q => by
    rw [hlab, strandPerm_eq_toPerm_inv, Equiv.Perm.sameCycle_inv]
  have hfl : ∀ p, lab (f (g p)) = lab p := fun p => (hlab _ _).2 (hfg p)
  have hgf : ∀ c, g (f c) = c := fun c =>
    (hL₀.1 (f c)).unique ((hcyc _ _).1 (hfl (f c))) (Equiv.Perm.SameCycle.refl _ _)
  let e : Fin m ≃ κ := Equiv.ofBijective (fun c => lab (f c)) ⟨fun a b hab =>
    (hL₀.1 (f b)).unique ((hcyc _ _).1 hab) (Equiv.Perm.SameCycle.refl _ _), fun j => by
      obtain ⟨p, rfl⟩ := hsurj j
      exact ⟨g p, hfl p⟩⟩
  refine ⟨e, hfl, ?_⟩
  ext a b
  rcases eq_or_ne a b with rfl | hab
  · rw [Knot.Link.linkingMatrix, Matrix.of_apply, if_pos rfl, Matrix.submatrix_apply]
    show L.framing a = A (lab (f a)) (lab (f a))
    rw [hdiag, ← hfr, hgf]
  · rw [Knot.Link.linkingMatrix_apply_of_ne _ _ hab, Matrix.submatrix_apply,
      hiso.sphereLinkingNumber_eq, Knot.Link.sphereLinkingNumber_toSphere,
      ReshetikhinTuraev.linkingNumber_eq_linkingMatrix hL₀ hab]
    refine mul_left_cancel₀ (two_ne_zero' ℤ) ?_
    rw [two_mul_linkingMatrix_eq_crossingCount w
      (fun p q => (hcyc p q).trans (ReshetikhinTuraev.Component.mk_eq_mk_iff w p q).symm)
      (e.injective.ne hab), hoff _ _ (e.injective.ne hab)]
    rfl

/-- A framed link of the sphere has a closed oriented result of surgery. -/
theorem exists_closedOrientedManifold_isSurgery_sphere
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    ∃ M : BordismB.ClosedOrientedManifold 3, Kirby.IsSurgery L M.carrier M.orientation := by
  obtain ⟨M, _, _, _, o, hT2, h⟩ := Kirby.exists_isSurgery_of_intFramedLink L
  have := hT2
  have := h.compactSpace
  exact ⟨⟨M, o⟩, h⟩

/-- For a presentation of a group by a square integer matrix, the group is trivial exactly when
the matrix is unimodular. -/
theorem subsingleton_quotient_range_iff {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℤ) :
    Subsingleton ((κ → ℤ) ⧸ LinearMap.range A.mulVecLin) ↔ A.det = 1 ∨ A.det = -1 := by
  rw [Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top, Matrix.coe_mulVecLin,
    Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, Int.isUnit_iff]

/-- A surgery on a framed closed braid has the cokernel of its matrix as first homology and is a
homology sphere exactly when the matrix is unimodular; the closure and the surgery exist.

Route: the older `exists_isClosureClass_iff` redone for arbitrary framed closures: the linking
numbers by `ReshetikhinTuraev.linkingNumber_eq_linkingMatrix` and
`Export.two_mul_linkingMatrix_eq_crossingCount`, the surgery by
`Kirby.exists_isSurgery_of_intFramedLink`, the first homology by
`Kirby.IsSurgery.exists_linkingPresentation_closedOriented`. -/
theorem framedBraidClosure_homologySphere_iff_proved {n : ℕ} {κ : Type*} [Fintype κ]
    [DecidableEq κ]
    (β : BraidGroup n) (lab : Fin n → κ) (hsurj : Function.Surjective lab)
    (hlab : ∀ p q, lab p = lab q ↔ (BraidGroup.toPerm n β).SameCycle p q)
    (φ : Fin n → ℤ) (A : Matrix κ κ ℤ) (hdiag : ∀ p, A (lab p) (lab p) = φ p)
    (hoff : ∀ j k, j ≠ k → 2 * A j k = crossingCount β lab s(j, k)) :
    (∃ (m : ℕ) (g : Fin n → Fin m)
        (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
      (IsBraidClosureThrough β g L.toLink ∧
         ∀ p, L.framing (g p) = φ p)) ∧
      ∀ (m : ℕ) (g : Fin n → Fin m)
        (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
        (IsBraidClosureThrough β g L.toLink ∧
           ∀ p, L.framing (g p) = φ p) →
          (∃ e : Fin m ≃ κ, (∀ p, e (g p) = lab p) ∧
              L.toLink.linkingMatrix L.framing = A.submatrix e e) ∧
            (∃ M : BordismB.ClosedOrientedManifold 3,
              Kirby.IsSurgery L M.carrier M.orientation) ∧
            ∀ M : BordismB.ClosedOrientedManifold 3, Kirby.IsSurgery L M.carrier M.orientation →
              Nonempty ((AlgebraicTopology.singularHomologyB ℤ 1).obj (TopCat.of M.carrier) ≃ₗ[ℤ]
                  ((κ → ℤ) ⧸ LinearMap.range A.mulVecLin)) ∧
                (Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier ↔ A.det = 1 ∨ A.det = -1) := by
  refine ⟨exists_isFramedBraidClosure_of_lab β hsurj hlab (fun j => A j j) hdiag,
    fun m g L hL => ?_⟩
  obtain ⟨e, he, hA⟩ := hL.1.exists_linkingMatrix_eq hsurj hlab hdiag hoff hL.2
  refine ⟨⟨e, he, hA⟩, exists_closedOrientedManifold_isSurgery_sphere L, fun M hM => ?_⟩
  have := hM.connectedSpace
  obtain ⟨ψ, -, hψ, hker, -⟩ := hM.exists_linkingPresentation_closedOriented
  let Ψ : (κ → ℤ) →+ (AlgebraicTopology.singularHomologyB ℤ 1).obj (TopCat.of M.carrier) :=
    ψ.comp (LinearEquiv.funCongrLeft ℤ ℤ e).toLinearMap.toAddMonoidHom
  have hrange : Ψ.ker = (LinearMap.range A.mulVecLin).toAddSubgroup := by
    ext x
    rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, LinearMap.mem_range]
    refine (hker (x ∘ e)).trans ?_
    rw [hA]
    refine ⟨fun ⟨u, hu⟩ => ⟨u ∘ e.symm, e.surjective.injective_comp_right ?_⟩,
      fun ⟨u, hu⟩ => ⟨u ∘ e, ?_⟩⟩
    · show (A.mulVecLin (u ∘ e.symm)) ∘ e = x ∘ e
      rw [Matrix.mulVecLin_apply, ← hu, Matrix.submatrix_mulVec_equiv]
    · rw [Matrix.submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm,
        Function.comp_id, ← hu, Matrix.mulVecLin_apply]
  let T₀ : ((κ → ℤ) ⧸ LinearMap.range A.mulVecLin) ≃+
      (AlgebraicTopology.singularHomologyB ℤ 1).obj (TopCat.of M.carrier) :=
    (QuotientAddGroup.quotientAddEquivOfEq hrange.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective Ψ
        (hψ.comp (LinearEquiv.funCongrLeft ℤ ℤ e).surjective))
  let T := (T₀.toLinearEquiv fun c x => map_intCast_smul T₀.toAddMonoidHom ℤ ℤ c x).symm
  refine ⟨⟨T⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨-, -, -, -, -, hsub⟩ := h
    have : Subsingleton ((AlgebraicTopology.singularHomologyB ℤ 1).obj (TopCat.of M.carrier)) :=
      hsub
    exact (subsingleton_quotient_range_iff A).1 T.symm.toEquiv.subsingleton
  · have := (subsingleton_quotient_range_iff A).2 h
    exact ⟨finrank_euclideanSpace_fin, inferInstance, inferInstance, inferInstance, inferInstance,
      T.toEquiv.subsingleton⟩

end Export

end
