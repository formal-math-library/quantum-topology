/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.ExtendedFillings
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.Regroup.Weights
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.GluingData.Lagrangians
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Bordism
import Canon.Lemmas.Bordism.SurfaceRealClasses
import Canon.Lemmas.DefectTQFT.HQFT.Extended.Elbows
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.SurfaceModel

/-!
# The Maslov index of a capped pair of fillings

For the elbow over a surface the correction of weights at the doubled surface, for a direct sum of
carried subspaces against the diagonal, is the Maslov index of the two carried subspaces and the
subspace of the surface.

## Main results

* `ShortProofs.SurgeryHQFT.maslovIndexB_diagonal`: the identity of linear algebra.
* `ShortProofs.SurgeryHQFT.maslovIndexB_capped`: the identity on surfaces.
-/

open Set Function AlgebraicTopology HQFT DefectTQFT LinearMap.BilinForm
open FieldTheoryResults.HQFTUnique (capUnion reverseManifold)
open scoped Manifold ContDiff

universe v

noncomputable section

namespace ShortProofs.SurgeryHQFT

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {β : LinearMap.BilinForm ℝ V}

/-- The diagonal is Lagrangian for the difference of a nondegenerate form and itself. -/
theorem isLagrangianB_diagonal (hnd : β.Nondegenerate) :
    (diffForm β β).IsLagrangianB (LinearMap.range (LinearMap.id.prod LinearMap.id)) := by
  refine isLagrangian_of_forall_mem_iff fun p => ⟨?_, fun h => ⟨p.1, ?_⟩⟩
  · rintro ⟨c, rfl⟩ _ ⟨d, rfl⟩
    simp
  · refine Prod.ext rfl (sub_eq_zero.1 (hnd.1 (p.1 - p.2) fun b => ?_))
    have h' : -β p.1 b + β p.2 b = 0 := h (b, b) ⟨b, rfl⟩
    rw [map_sub, LinearMap.sub_apply]
    linarith

/-- **A direct sum against the diagonal** has the Maslov index of the three subspaces. -/
theorem maslovIndexB_diagonal [FiniteDimensional ℝ V] (hβ₀ : β.IsAlt) (hnd : β.Nondegenerate)
    {a K L : Submodule ℝ V} (ha : β.IsLagrangianB a) (hK : β.IsLagrangianB K)
    (hL : β.IsLagrangianB L) :
    (diffForm β β).maslovIndexB (K.prod a) (L.prod L)
        (LinearMap.range (LinearMap.id.prod LinearMap.id)) =
      β.maslovIndexB a L K := by
  have hB := isAlt_diffForm hβ₀ hβ₀
  have hΔ := isLagrangianB_diagonal hnd
  have hKa := hK.prod_diffForm hβ₀ hβ₀ ha
  have hKL := hK.prod_diffForm hβ₀ hβ₀ hL
  have hLL := hL.prod_diffForm hβ₀ hβ₀ hL
  have c := maslovIndexB_cocycle hB hΔ hKa hKL hLL
  rw [maslovIndexB_range_prod_prod_right hK, maslovIndexB_range_prod_prod_left K L hL,
    (maslovIndexB_prod_degenerate hK hL ha hL).1] at c
  simp only [Submodule.comap_id, Submodule.map_id] at c
  have h₀ : β.maslovIndexB L K L = 0 :=
    (maslovIndexB_rotate hβ₀ hL hK hL).symm.trans
      (maslovIndexB_self_right_of_isotropic β K hL.1)
  rw [maslovIndexB_rotate hB hΔ hKa hLL, maslovIndexB_rotate hβ₀ hK ha hL]
  linarith

/-- A direct sum read on a pair of maps that split the space. -/
theorem map_prod_inf_comap {Y Y' : Type*} [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Y']
    [Module ℝ Y'] (r : V →ₗ[ℝ] Y) (s : V →ₗ[ℝ] Y') (j : V →ₗ[ℝ] Y') (t : Y' →ₗ[ℝ] Y)
    (hr : r = t ∘ₗ s) (hbij : Bijective (j.prod s)) (A : Submodule ℝ Y) (B : Submodule ℝ Y') :
    (A.comap r ⊓ B.comap j).map (j.prod s) = B.prod (A.comap t) := by
  subst hr
  rw [← Submodule.map_comap_eq_of_surjective hbij.2 (B.prod (A.comap t))]
  refine congrArg (Submodule.map _) (Submodule.ext fun c => ?_)
  exact and_comm

end Algebra

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- Carried direct sums over a surface made of two copies, read on the copies. -/
theorem map_prod_union {U P T M : Type} [TopologicalSpace U] [TopologicalSpace P]
    [TopologicalSpace T] [TopologicalSpace M] (i : C(P, U)) (j : C(T, U)) (t s : C(M, U))
    (f : C(P, M)) (e : C(T, M)) (hi : s.comp f = i) (hj : t.comp e = j)
    (he : Injective (singularCohomologyB.map ℝ ℝ 1 e))
    (hbij : Bijective ((singularCohomologyB.map ℝ ℝ 1 t).prod (singularCohomologyB.map ℝ ℝ 1 s)))
    (A : Submodule ℝ (singularCohomologyB ℝ P ℝ 1))
    (B : Submodule ℝ (singularCohomologyB ℝ M ℝ 1)) :
    (A.comap (singularCohomologyB.map ℝ ℝ 1 i) ⊓
        (B.map (singularCohomologyB.map ℝ ℝ 1 e)).comap (singularCohomologyB.map ℝ ℝ 1 j)).map
        ((singularCohomologyB.map ℝ ℝ 1 t).prod (singularCohomologyB.map ℝ ℝ 1 s)) =
      B.prod (A.comap (singularCohomologyB.map ℝ ℝ 1 f)) := by
  subst hi hj
  rw [singularCohomologyB.map_comp ℝ ℝ 1 t e, Submodule.comap_comp,
    Submodule.comap_map_eq_of_injective he]
  exact map_prod_inf_comap _ _ _ _ (singularCohomologyB.map_comp ℝ ℝ 1 s f) hbij A B

/-- The elbow carries back the diagonal of the two copies of the surface. -/
theorem map_prod_pullLagrangian_capW (M : ExtendedXSurface X x) {U : Type} [TopologicalSpace U]
    (h : C(U, (capW M 0).base₀.toXManifold.M)) (t s : C(M.toXManifold.M, U))
    (ht : ∀ m, h (t m) = (capUnion M.toXManifold).j m)
    (hs : ∀ m, h (s m) = (capUnion M.toXManifold).i m) :
    ((capW M 0).forgetTarget.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1 h)).map
        ((singularCohomologyB.map ℝ ℝ 1 t).prod (singularCohomologyB.map ℝ ℝ 1 s)) =
      LinearMap.range (LinearMap.id.prod LinearMap.id) := by
  let cyl := M.toXManifold.cylinderCobordism
  let R := singularCohomologyB.map ℝ ℝ 1
    (⟨cyl.incl₀, cyl.isClosedEmbedding₀.continuous⟩ : C(M.toXManifold.M, cyl.W))
  let i₀ : C((capW M 0).base₀.toXManifold.M, cyl.W) :=
    ⟨(capW M 0).toXCobordism.incl₀, (capW M 0).toXCobordism.isClosedEmbedding₀.continuous⟩
  have : IsEmpty (capW M 0).base₁.toXManifold.M :=
    inferInstanceAs (IsEmpty (HQFT.Model.emptyX X x 2).M)
  have := subsingleton_singularCohomology_of_subsingleton ℝ
    (capW M 0).base₁.toXManifold.M ℝ one_ne_zero
  have hpull : (capW M 0).forgetTarget.pullLagrangian =
      Submodule.map (singularCohomologyB.map ℝ ℝ 1 i₀) ⊤ :=
    congrArg (Submodule.map _) (eq_top_iff.2 fun c _ =>
      (congrArg (· ∈ (capW M 0).lagrangian₁) (this.elim _ 0)).mpr (zero_mem _))
  let q : C(cyl.W, M.toXManifold.M) := DefectTQFT.SurfaceModel.cylProj x M.toXManifold
  have hR : R ∘ₗ singularCohomologyB.map ℝ ℝ 1 q = LinearMap.id :=
    (singularCohomologyB.map_comp ℝ ℝ 1 q
      (⟨cyl.incl₀, cyl.isClosedEmbedding₀.continuous⟩ : C(M.toXManifold.M, cyl.W))).symm.trans
      ((congrArg (singularCohomologyB.map ℝ ℝ 1)
        (ContinuousMap.ext fun _ => rfl :
          q.comp ⟨cyl.incl₀, cyl.isClosedEmbedding₀.continuous⟩ = ContinuousMap.id _)).trans
        (singularCohomologyB.map_id ℝ ℝ 1 (X := M.toXManifold.M)))
  have e : ∀ (u : C(M.toXManifold.M, U)) (v : C(M.toXManifold.M, cyl.W)),
      (∀ m, i₀ (h (u m)) = v m) → ∀ w, singularCohomologyB.map ℝ ℝ 1 u
        (singularCohomologyB.map ℝ ℝ 1 h (singularCohomologyB.map ℝ ℝ 1 i₀ w)) =
          singularCohomologyB.map ℝ ℝ 1 v w := fun u v huv w => by
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, ← LinearMap.comp_apply,
      ← singularCohomologyB.map_comp, show i₀.comp (h.comp u) = v from ContinuousMap.ext huv]
  rw [hpull, ← Submodule.map_comp, ← Submodule.map_comp]
  refine Eq.trans ?_ (LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 (fun c => ⟨_, LinearMap.congr_fun hR c⟩ : Surjective R)))
  rw [Submodule.map_top]
  congr 1
  refine LinearMap.ext fun w => ?_
  refine Prod.ext ?_ ?_
  · exact (e t ⟨cyl.incl₁, cyl.isClosedEmbedding₁.continuous⟩
      (fun m => congrArg (capW M 0).toXCobordism.incl₀ (ht m)) w).trans
      (LinearMap.congr_fun (DefectTQFT.SurfaceModel.map_incl_eq x M.toXManifold).symm w)
  · exact e s ⟨cyl.incl₀, cyl.isClosedEmbedding₀.continuous⟩
      (fun m => congrArg (capW M 0).toXCobordism.incl₀ (hs m)) w

/-- The intersection form of a surface made of two copies of one, the first reversed. -/
theorem exists_splitting {S U : BordismB.ClosedOrientedManifold 2} {t s : C(S.carrier, U.carrier)}
    (hts : ContMDiff (𝓡 2) (𝓡 2) ∞ t) (hss : ContMDiff (𝓡 2) (𝓡 2) ∞ s) (hti : Injective t)
    (hsi : Injective s) (hpT : S.reverse.orientation.Preserves U.orientation t)
    (hpS : S.orientation.Preserves U.orientation s) (hc : IsCompl (range t) (range s))
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}
    (hβ : S.IsCupPairing (p := 1) (q := 1) ℝ β)
    {βU : LinearMap.BilinForm ℝ (singularCohomologyB ℝ U.carrier ℝ 1)}
    (hβU : U.IsCupPairing (p := 1) (q := 1) ℝ βU) :
    Bijective ((singularCohomologyB.map ℝ ℝ 1 t).prod (singularCohomologyB.map ℝ ℝ 1 s)) ∧
      βU = (diffForm β β).compl₁₂
        ((singularCohomologyB.map ℝ ℝ 1 t).prod (singularCohomologyB.map ℝ ℝ 1 s))
        ((singularCohomologyB.map ℝ ℝ 1 t).prod (singularCohomologyB.map ℝ ℝ 1 s)) := by
  obtain ⟨Ψ, hΨ, hpres⟩ :=
    Manifold.Orientation.exists_diffeomorph_sum hts hss hti hsi hpT hpS hc
  refine ⟨bijective_prod_map_of_pieces Ψ.toHomeomorph t s (fun a => congrFun hΨ (Sum.inl a))
    fun b => congrFun hΨ (Sum.inr b), LinearMap.ext₂ fun c d => ?_⟩
  refine ((hβ.reverse.sum hβ).apply_map_map (k := 1) hβU Ψ hpres c d).symm.trans ?_
  have e₁ : singularCohomologyB.map ℝ ℝ 1 t =
      singularCohomologyB.map ℝ ℝ 1 ContinuousMap.sumInl ∘ₗ singularCohomologyB.map ℝ ℝ 1
        (⟨Ψ, Ψ.continuous⟩ : C(S.carrier ⊕ S.carrier, U.carrier)) :=
    (congrArg (singularCohomologyB.map ℝ ℝ 1)
      (ContinuousMap.ext fun a => (congrFun hΨ (Sum.inl a)).symm)).trans
      (singularCohomologyB.map_comp ℝ ℝ 1 _ _)
  have e₂ : singularCohomologyB.map ℝ ℝ 1 s =
      singularCohomologyB.map ℝ ℝ 1 ContinuousMap.sumInr ∘ₗ singularCohomologyB.map ℝ ℝ 1
        (⟨Ψ, Ψ.continuous⟩ : C(S.carrier ⊕ S.carrier, U.carrier)) :=
    (congrArg (singularCohomologyB.map ℝ ℝ 1)
      (ContinuousMap.ext fun a => (congrFun hΨ (Sum.inr a)).symm)).trans
      (singularCohomologyB.map_comp ℝ ℝ 1 _ _)
  rw [e₁, e₂]
  rfl

/-- Direct sums over a surface made of two copies of one against the diagonal. -/
theorem maslovIndexB_copies {S U : BordismB.ClosedOrientedManifold 2} {P T : Type}
    [TopologicalSpace P] [TopologicalSpace T] (i : C(P, U.carrier)) (j : C(T, U.carrier))
    (t s : C(S.carrier, U.carrier)) (f : C(P, S.carrier)) (e : C(T, S.carrier))
    (hi : s.comp f = i) (hj : t.comp e = j)
    (hf : Injective (singularCohomologyB.map ℝ ℝ 1 f))
    (he : Injective (singularCohomologyB.map ℝ ℝ 1 e))
    (hbij : Bijective ((singularCohomologyB.map ℝ ℝ 1 t).prod (singularCohomologyB.map ℝ ℝ 1 s)))
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}
    (hβ : S.IsCupPairing (p := 1) (q := 1) ℝ β)
    {βU : LinearMap.BilinForm ℝ (singularCohomologyB ℝ U.carrier ℝ 1)}
    (hβU : βU = (diffForm β β).compl₁₂
      ((singularCohomologyB.map ℝ ℝ 1 t).prod (singularCohomologyB.map ℝ ℝ 1 s))
      ((singularCohomologyB.map ℝ ℝ 1 t).prod (singularCohomologyB.map ℝ ℝ 1 s)))
    {A : Submodule ℝ (singularCohomologyB ℝ P ℝ 1)}
    {K L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}
    {Δ : Submodule ℝ (singularCohomologyB ℝ U.carrier ℝ 1)}
    (hΔ : Δ.map ((singularCohomologyB.map ℝ ℝ 1 t).prod (singularCohomologyB.map ℝ ℝ 1 s)) =
      LinearMap.range (LinearMap.id.prod LinearMap.id))
    (hA : β.IsLagrangianB (A.comap (singularCohomologyB.map ℝ ℝ 1 f)))
    (hK : β.IsLagrangianB K) (hL : β.IsLagrangianB L) :
    βU.maslovIndexB
        (A.comap (singularCohomologyB.map ℝ ℝ 1 i) ⊓
          (K.map (singularCohomologyB.map ℝ ℝ 1 e)).comap (singularCohomologyB.map ℝ ℝ 1 j))
        ((L.map (singularCohomologyB.map ℝ ℝ 1 f)).comap (singularCohomologyB.map ℝ ℝ 1 i) ⊓
          (L.map (singularCohomologyB.map ℝ ℝ 1 e)).comap (singularCohomologyB.map ℝ ℝ 1 j)) Δ =
      β.maslovIndexB (A.comap (singularCohomologyB.map ℝ ℝ 1 f)) L K := by
  have : FiniteDimensional ℝ (singularCohomologyB ℝ S.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  rw [hβU, maslovIndexB_compl₁₂ _ _ hbij, map_prod_union i j t s f e hi hj he hbij,
    map_prod_union i j t s f e hi hj he hbij, Submodule.comap_map_eq_of_injective hf, hΔ,
    maslovIndexB_diagonal hβ.isAlt hβ.nondegenerate hA hK hL]

/-- **The weight correction of a capped pair**: on a surface `U` identified with the doubled
surface of the elbow, a direct sum against the diagonal has the index of the summands. -/
theorem maslovIndexB_capped (M : ExtendedXSurface X x) {P T U : ExtendedXSurface X x}
    (C : P.DisjointUnion T U) (f : P.Iso M) (eT : T.Iso (revSurface M))
    (h : U.Iso (capW M 0).base₀)
    (hi : ∀ m, h.toXHomeomorph.toDiffeomorph (C.toDisjointUnion.i m) =
      (capUnion M.toXManifold).i (f.toXHomeomorph.toDiffeomorph m))
    (hj : ∀ m, h.toXHomeomorph.toDiffeomorph (C.toDisjointUnion.j m) =
      (capUnion M.toXManifold).j (eT.toXHomeomorph.toDiffeomorph m))
    {βU : LinearMap.BilinForm ℝ (singularCohomologyB ℝ U.toXManifold.M ℝ 1)}
    (hβU : (toClosedSurface U.toXManifold).IsCupPairing (p := 1) (q := 1) ℝ βU)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.toXManifold.M ℝ 1)}
    (hβ₀ : (toClosedSurface M.toXManifold).IsCupPairing (p := 1) (q := 1) ℝ β)
    {A : Submodule ℝ (singularCohomologyB ℝ P.toXManifold.M ℝ 1)}
    (hA : β.IsLagrangianB (A.comap (singularCohomologyB.map ℝ ℝ 1
      (⟨f.toXHomeomorph.toDiffeomorph, f.toXHomeomorph.toDiffeomorph.continuous⟩ :
        C(P.toXManifold.M, M.toXManifold.M)))))
    {K : Submodule ℝ (singularCohomologyB ℝ M.toXManifold.M ℝ 1)} (hK : β.IsLagrangianB K) :
    βU.maslovIndexB
        (A.comap (singularCohomologyB.map ℝ ℝ 1
            ⟨C.toDisjointUnion.i, C.toDisjointUnion.isLocalDiffeomorph_i.contMDiff.continuous⟩) ⊓
          (K.map (singularCohomologyB.map ℝ ℝ 1
              (⟨eT.toXHomeomorph.toDiffeomorph, eT.toXHomeomorph.toDiffeomorph.continuous⟩ :
                C(T.toXManifold.M, M.toXManifold.M)))).comap (singularCohomologyB.map ℝ ℝ 1
            ⟨C.toDisjointUnion.j, C.toDisjointUnion.isLocalDiffeomorph_j.contMDiff.continuous⟩))
        U.lagrangian
        ((capW M 0).forgetTarget.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
          (⟨h.toXHomeomorph.toDiffeomorph, h.toXHomeomorph.toDiffeomorph.continuous⟩ :
            C(U.toXManifold.M, (capW M 0).base₀.toXManifold.M)))) =
      β.maslovIndexB (A.comap (singularCohomologyB.map ℝ ℝ 1
        (⟨f.toXHomeomorph.toDiffeomorph, f.toXHomeomorph.toDiffeomorph.continuous⟩ :
          C(P.toXManifold.M, M.toXManifold.M)))) M.lagrangian K := by
  let D := C.toDisjointUnion
  let fd := f.toXHomeomorph.toDiffeomorph
  let ed := eT.toXHomeomorph.toDiffeomorph
  let iS : C(P.toXManifold.M, U.toXManifold.M) := ⟨D.i, D.isLocalDiffeomorph_i.contMDiff.continuous⟩
  let jS : C(T.toXManifold.M, U.toXManifold.M) := ⟨D.j, D.isLocalDiffeomorph_j.contMDiff.continuous⟩
  -- the two copies of the surface in the union
  let s : C(M.toXManifold.M, U.toXManifold.M) := iS.comp ⟨fd.symm, fd.symm.continuous⟩
  let t : C(M.toXManifold.M, U.toXManifold.M) := jS.comp ⟨ed.symm, ed.symm.continuous⟩
  have hs : ∀ m, h.toXHomeomorph.toDiffeomorph (s m) = (capUnion M.toXManifold).i m := fun m =>
    (hi _).trans (congrArg (capUnion M.toXManifold).i (fd.apply_symm_apply m))
  have ht : ∀ m, h.toXHomeomorph.toDiffeomorph (t m) = (capUnion M.toXManifold).j m := fun m =>
    (hj _).trans (congrArg (capUnion M.toXManifold).j (ed.apply_symm_apply m))
  have hpT : (toClosedSurface M.toXManifold).reverse.orientation.Preserves
      (toClosedSurface U.toXManifold).orientation t := by
    rw [show (toClosedSurface M.toXManifold).reverse.orientation =
        (toClosedSurface (reverseManifold M.toXManifold)).orientation from
      (ManifoldOrientation.toOrientation_reverse _).symm]
    exact preserves_toClosedSurface (M := reverseManifold M.toXManifold) (N := U.toXManifold)
      (D.isPreserving_j.comp (eT.toXHomeomorph.symm.isPreserving)
        (fun y => (D.isLocalDiffeomorph_j.contMDiff y).mdifferentiableAt (by simp))
        fun y => ed.symm.mdifferentiable (by simp) y)
  have hpS : (toClosedSurface M.toXManifold).orientation.Preserves
      (toClosedSurface U.toXManifold).orientation s :=
    preserves_toClosedSurface (M := M.toXManifold) (N := U.toXManifold)
      (D.isPreserving_i.comp (f.toXHomeomorph.symm.isPreserving)
        (fun y => (D.isLocalDiffeomorph_i.contMDiff y).mdifferentiableAt (by simp))
        fun y => fd.symm.mdifferentiable (by simp) y)
  obtain ⟨hbij, hform⟩ := exists_splitting (S := toClosedSurface M.toXManifold)
    (U := toClosedSurface U.toXManifold) (t := t) (s := s)
    (D.isLocalDiffeomorph_j.contMDiff.comp ed.symm.contMDiff)
    (D.isLocalDiffeomorph_i.contMDiff.comp fd.symm.contMDiff)
    (D.injective_j.comp ed.symm.injective) (D.injective_i.comp fd.symm.injective) hpT hpS
    (by
      show IsCompl (range (D.j ∘ ⇑ed.symm)) (range (D.i ∘ ⇑fd.symm))
      rw [range_comp, range_comp, show range ⇑ed.symm = univ from ed.symm.surjective.range_eq,
        show range ⇑fd.symm = univ from fd.symm.surjective.range_eq, image_univ, image_univ]
      exact D.isCompl_range.symm) hβ₀ hβU
  have hL : β.IsLagrangianB M.lagrangian :=
    BordismB.ClosedOrientedManifold.IsLagrangianB.of_isCupPairing
      (M := toClosedSurface M.toXManifold) M.isLagrangian hβ₀
  have key := maslovIndexB_copies (S := toClosedSurface M.toXManifold)
    (U := toClosedSurface U.toXManifold) iS jS t s
    (⟨fd, fd.continuous⟩ : C(P.toXManifold.M, M.toXManifold.M))
    (⟨ed, ed.continuous⟩ : C(T.toXManifold.M, M.toXManifold.M))
    (ContinuousMap.ext fun m => congrArg D.i (fd.symm_apply_apply m))
    (ContinuousMap.ext fun m => congrArg D.j (ed.symm_apply_apply m))
    (bijective_map_diffeomorph fd).1 (bijective_map_diffeomorph ed).1 hbij hβ₀ hform
    (map_prod_pullLagrangian_capW M
      (⟨h.toXHomeomorph.toDiffeomorph, h.toXHomeomorph.toDiffeomorph.continuous⟩ :
        C(U.toXManifold.M, (capW M 0).base₀.toXManifold.M)) t s ht hs) hA hK hL
  rw [show U.lagrangian = (M.lagrangian.map (singularCohomologyB.map ℝ ℝ 1
        (⟨fd, fd.continuous⟩ : C(P.toXManifold.M, M.toXManifold.M)))).comap
          (singularCohomologyB.map ℝ ℝ 1 iS) ⊓
      (M.lagrangian.map (singularCohomologyB.map ℝ ℝ 1
        (⟨ed, ed.continuous⟩ : C(T.toXManifold.M, M.toXManifold.M)))).comap
          (singularCohomologyB.map ℝ ℝ 1 jS) from
    C.lagrangian_eq.trans (congrArg₂ (fun a b =>
      Submodule.comap (singularCohomologyB.map ℝ ℝ 1 iS) a ⊓
        Submodule.comap (singularCohomologyB.map ℝ ℝ 1 jS) b) f.map_lagrangian.symm
          eT.map_lagrangian.symm)]
  refine Eq.trans ?_ (Eq.trans key ?_)
  · refine congr (congrArg₂ βU.maslovIndexB ?_ ?_) ?_ <;> rfl
  · rfl

end ShortProofs.SurgeryHQFT

end
