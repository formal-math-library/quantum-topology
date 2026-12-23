/-
Signatures of fillings and the exchange of the halves of their boundaries.
-/
import Canon.Lemmas.Bordism.CarriedLagrangian
import Canon.Lemmas.Bordism.ComponentRestriction
import Canon.Lemmas.Bordism.FundamentalCycleRel
import Canon.Lemmas.Bordism.SeamOfGluing
import Canon.Lemmas.BordismPresentation.Signature.Wall.Defect
import Canon.Lemmas.BordismPresentation.Signature.Wall.PieceEdge
import Canon.Lemmas.FurtherTheory.SMoveTorus.Lines
import Canon.Lemmas.LinearAlgebra.MaslovEquiv

/-!
# Signatures and the exchange of halves

Closed 3-manifolds `C₁ = X₁ ∪ Y` and `C₂ = X₂ ∪ Y` with the same second half are filled by `A` and,
with the opposite orientation, by `B`.  If `A` and `B` are glued along `Y`, the signature of the
result is the sum of the two signatures plus the Maslov index of the subspaces of `X₁`, `X₂` and `Y`
in the cohomology of the common surface.  For four gluings of two first and two second halves the
weights of Walker change in the same way as the signatures.

## Main results

* `BordismB.IsGluing.signature_eq_add_maslovIndexB`.
* `BordismB.ExtendedBordismB.weight_exchange`.
-/

open scoped Manifold ContDiff
open Set Function Module AlgebraicTopology Topology
open BordismPresentation.Signature BordismPresentation.SignatureLayer

noncomputable section

namespace BordismB

variable {S M₁ M₂ N : ClosedOrientedManifold 2} {X₁ : BordismB M₁ S} {X₂ : BordismB M₂ S}
  {Y : BordismB S N} {C₁ : BordismB M₁ N} {C₂ : BordismB M₂ N} {u₁ : X₁.carrier → C₁.carrier}
  {f₁ : Y.carrier → C₁.carrier} {u₂ : X₂.carrier → C₂.carrier} {f₂ : Y.carrier → C₂.carrier}

/-- From an end without points all subspaces are carried to the restrictions of all classes. -/
theorem pushLagrangian_eq_range [IsEmpty M₁.carrier] (X : BordismB M₁ S)
    (L : Submodule ℝ (singularCohomologyB ℝ M₁.carrier ℝ 1)) :
    X.pushLagrangian L = LinearMap.range (singularCohomologyB.map ℝ ℝ 1 X.outEnd) := by
  have := singularCohomologyB.subsingleton_of_isEmpty (X := M₁.carrier) ℝ ℝ 1
  rw [pushLagrangian, Subsingleton.elim L ⊤, Submodule.comap_top, Submodule.map_top]

/-- From an end without points all subspaces are carried back to the restrictions of all
classes. -/
theorem pullLagrangian_eq_range [IsEmpty N.carrier] (Y : BordismB S N)
    (L : Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1)) :
    Y.pullLagrangian L = LinearMap.range (singularCohomologyB.map ℝ ℝ 1 Y.inEnd) := by
  have := singularCohomologyB.subsingleton_of_isEmpty (X := N.carrier) ℝ ℝ 1
  rw [pullLagrangian, Subsingleton.elim L ⊤, Submodule.comap_top, Submodule.map_top]

namespace IsGluing

/-- The second half of a gluing is a piece. -/
theorem isRetractiblePiece_right (h : IsGluing X₁ Y C₁ u₁ f₁) :
    IsRetractiblePiece (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f₁ :=
  h.isSeamGluing.isRetractiblePiece_right X₁.isOpenEmbedding_outCollar fun y =>
    Y.boundary_eq.ge (Or.inl ⟨_, by simp [Manifold.halfLineMk], rfl⟩)

/-- Outside the second half lies the first one: its classes restrict to the common surface like
those of the outside. -/
theorem map_range_outside (h : IsGluing X₁ Y C₁ u₁ f₁)
    (hedge : MapsTo f₁ ((𝓡∂ (2 + 1)).boundary Y.carrier) (closure (range f₁)ᶜ))
    (κ : C(S.carrier, ↥((𝓡∂ (2 + 1)).boundary Y.carrier)))
    (hκ : ∀ x, (κ x : Y.carrier) = Y.inEnd x) :
    (LinearMap.range (singularCohomologyB.map ℝ ℝ 1
      (⟨hedge.restrict, h.continuous_right.restrict hedge⟩ :
        C(↥((𝓡∂ (2 + 1)).boundary Y.carrier), ↥(closure (range f₁)ᶜ))))).map
          (singularCohomologyB.map ℝ ℝ 1 κ) =
      LinearMap.range (singularCohomologyB.map ℝ ℝ 1 X₁.outEnd) := by
  have hu : IsClosedEmbedding u₁ := h.continuous_left.isClosedEmbedding h.2.1.1
  have hagree : ∀ x, u₁ (X₁.outEnd x) = f₁ (Y.inEnd x) := fun x => (h.2.2.1.2 _ _).2 ⟨x, rfl, rfl⟩
  have hcl : range u₁ = closure (range f₁)ᶜ := by
    refine Subset.antisymm ?_ (closure_minimal (fun c hc => ?_) hu.isClosed_range)
    · rintro _ ⟨w, rfl⟩
      by_cases hw : u₁ w ∈ range f₁
      · obtain ⟨v, hv⟩ := hw
        obtain ⟨y, rfl, rfl⟩ := (h.2.2.1.2 w v).1 hv.symm
        rw [← hv]
        exact hedge (Y.boundary_eq.ge (Or.inl ⟨_, by simp [Manifold.halfLineMk], rfl⟩))
      · exact subset_closure hw
    · exact (h.2.2.1.1.ge (mem_univ c)).resolve_right hc
  let e : X₁.carrier ≃ₜ ↥(closure (range f₁)ᶜ) :=
    hu.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hcl)
  have hsurj : LinearMap.range (singularCohomologyB.map ℝ ℝ 1
      (e : C(X₁.carrier, ↥(closure (range f₁)ᶜ)))) = ⊤ :=
    LinearMap.range_eq_top.2 fun c => ⟨singularCohomologyB.map ℝ ℝ 1
      (e.symm : C(↥(closure (range f₁)ᶜ), X₁.carrier)) c, by
        rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
          show (e.symm : C(↥(closure (range f₁)ᶜ), X₁.carrier)).comp
            (e : C(X₁.carrier, ↥(closure (range f₁)ᶜ))) = ContinuousMap.id _ from
            ContinuousMap.ext e.symm_apply_apply, singularCohomologyB.map_id, LinearMap.id_apply]⟩
  rw [← LinearMap.range_comp, ← singularCohomologyB.map_comp,
    ← LinearMap.range_comp_of_range_eq_top _ hsurj, ← singularCohomologyB.map_comp]
  congr 2
  exact ContinuousMap.ext fun x => Subtype.ext ((congrArg f₁ (hκ x)).trans (hagree x).symm)

variable [IsEmpty M₁.carrier] [IsEmpty M₂.carrier] [IsEmpty N.carrier]

/-- **The signature of two fillings glued along the common half.** -/
theorem signature_eq_add_maslovIndexB (h₁ : IsGluing X₁ Y C₁ u₁ f₁) (h₂ : IsGluing X₂ Y C₂ u₂ f₂)
    {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace (2 + 1)) P]
    [IsManifold (𝓡∂ (2 + 1)) ∞ P] {o : Manifold.Orientation (𝓡∂ (2 + 1)) P}
    {A : Bounding (𝓡∂ (2 + 1)) C₁.carrier C₁.orientation}
    {B : Bounding (𝓡∂ (2 + 1)) C₂.carrier (-C₂.orientation)} {Z : Bounding (𝓡∂ (2 + 1)) P o}
    {k : A.carrier → Z.carrier} {k' : B.carrier → Z.carrier}
    (hk : IsPieceGluing ((𝓡∂ 1).prod (𝓡∂ (2 + 1))) (𝓡∂ (2 + 1)) (A.collar ∘ Prod.map id f₁)
      (B.collar ∘ Prod.map id f₂) A.orientation B.orientation Z.orientation k k')
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}
    (hβ : S.IsCupPairing (p := 1) (q := 1) ℝ β)
    (L₁ : Submodule ℝ (singularCohomologyB ℝ M₁.carrier ℝ 1))
    (L₂ : Submodule ℝ (singularCohomologyB ℝ M₂.carrier ℝ 1))
    (L : Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1)) {a b z : ℤ}
    (ha : Manifold.IsSignature 1 A.orientation a) (hb : Manifold.IsSignature 1 B.orientation b)
    (hz : Manifold.IsSignature 1 Z.orientation z) :
    z = a + b + β.maslovIndexB (X₁.pushLagrangian L₁) (X₂.pushLagrangian L₂)
      (Y.pullLagrangian L) := by
  let D := ↥((𝓡∂ (2 + 1)).boundary Y.carrier)
  have hbd : (𝓡∂ (2 + 1)).boundary Y.carrier = range Y.inEnd := by
    refine Y.boundary_eq.trans ((union_eq_left.2 ?_).trans Y.image_inCollar_zero)
    rintro _ ⟨p, -, -⟩
    exact isEmptyElim p.2
  have hi : IsClosedEmbedding Y.inEnd := Y.isClosedEmbedding_inCollar_zero
  let κ' : S.carrier ≃ₜ D := hi.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hbd.symm)
  let κ : C(S.carrier, D) := ⟨κ', κ'.continuous⟩
  let κi : C(D, S.carrier) := ⟨κ'.symm, κ'.symm.continuous⟩
  have hκ : ∀ x, (κ x : Y.carrier) = Y.inEnd x := fun x => rfl
  have hbij : Bijective (singularCohomologyB.map ℝ ℝ 1 κ) := by
    refine bijective_iff_has_inverse.2 ⟨singularCohomologyB.map ℝ ℝ 1 κi, fun c => ?_, fun c => ?_⟩
    · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, show κ.comp κi =
        ContinuousMap.id _ from ContinuousMap.ext κ'.apply_symm_apply, singularCohomologyB.map_id,
        LinearMap.id_apply]
    · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, show κi.comp κ =
        ContinuousMap.id _ from ContinuousMap.ext κ'.symm_apply_apply, singularCohomologyB.map_id,
        LinearMap.id_apply]
  have : FiniteDimensional ℝ (singularCohomologyB ℝ S.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  have : FiniteDimensional ℝ (singularCohomologyB ℝ D ℝ 1) :=
    .of_injective (singularCohomologyB.map ℝ ℝ 1 κ) hbij.1
  have hp₁ := h₁.isRetractiblePiece_right
  have hp₂ := h₂.isRetractiblePiece_right
  have he₁ := hp₁.mapsTo_closure_compl A
  have he₂ := hp₂.mapsTo_closure_compl B
  obtain ⟨zF, σ, C, hzF, hσ, hC, -, hform⟩ := hk.exists_signature_eq_sub_maslovIndexB
    (by simp) (by simp) hp₁ hp₂ he₁ he₂ Y.orientation fun y hy => by
      have h := h₁.2.2.2.2.1 y fun hy' => (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint
        _).1 hy (Y.boundary_eq.ge (Or.inl hy'))
      exact ⟨h.1.contMDiffAt.mdifferentiableAt (by simp), h.2⟩
  obtain ⟨y, y', hy, -, hyy⟩ := Y.exists_isFundamentalCycle_ends hzF
  have hσy : σ = -singularChainPush (1 + 1) κ y := by
    refine singularChainPush_injective _ (f := (ContinuousMap.id Y.carrier).restrict
      ((𝓡∂ (2 + 1)).boundary Y.carrier)) Subtype.val_injective ?_
    have := isEmpty_singularSimplex (X := N.carrier) 2
    rw [map_neg, ← singularChainPush_comp]
    refine hσ.trans (hyy.trans ?_)
    rw [Subsingleton.elim y' 0, map_zero, zero_sub]
    rfl
  have hCβ : C =
      -(β.compl₁₂ (singularCohomologyB.map ℝ ℝ 1 κ) (singularCohomologyB.map ℝ ℝ 1 κ)) := by
    refine LinearMap.ext fun c => LinearMap.ext fun c' => ?_
    obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
    obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq c'
    change _ = -β (singularCohomologyB.map ℝ ℝ 1 κ _) (singularCohomologyB.map ℝ ℝ 1 κ _)
    rw [hC, hσy, map_neg, singularCohomologyB.map_mk, singularCohomologyB.map_mk,
      hβ.apply_mk_mk (k := 1) hy, coe_singularCocycleMap, coe_singularCocycleMap,
      cochainCup_eq_cochainCupAux, ← singularCochainMap_cochainCupAux,
      linearCombination_singularCochainMap_eq]
  rw [hform ha hb hz, hCβ, BordismPresentation.ModularFunctor.maslovIndexB_neg,
    LinearMap.BilinForm.maslovIndexB_compl₁₂ _ _ hbij, h₁.map_range_outside he₁ κ hκ,
    h₂.map_range_outside he₂ κ hκ, pushLagrangian_eq_range, pushLagrangian_eq_range,
    pullLagrangian_eq_range, sub_neg_eq_add, ← LinearMap.range_comp, ← singularCohomologyB.map_comp]
  rfl

end IsGluing

/-- **Weights and signatures under the exchange of halves.**  Four closed 3-manifolds
`Cᵢⱼ = Xᵢ ∪ Yⱼ` are filled, and for `j = 1` and `j = 2` the fillings of `C₁ⱼ` and `-C₂ⱼ` are glued
along `Yⱼ`. -/
theorem ExtendedBordismB.weight_exchange {S M₁ M₂ N₁ N₂ : ExtendedSurface}
    [IsEmpty M₁.surface.carrier] [IsEmpty M₂.surface.carrier] [IsEmpty N₁.surface.carrier]
    [IsEmpty N₂.surface.carrier] {X₁ : ExtendedBordismB M₁ S} {X₂ : ExtendedBordismB M₂ S}
    {Y₁ : ExtendedBordismB S N₁} {Y₂ : ExtendedBordismB S N₂} {C₁₁ : ExtendedBordismB M₁ N₁}
    {C₁₂ : ExtendedBordismB M₁ N₂} {C₂₁ : ExtendedBordismB M₂ N₁} {C₂₂ : ExtendedBordismB M₂ N₂}
    {u₁₁ f₁₁ u₁₂ f₁₂ u₂₁ f₂₁ u₂₂ f₂₂} (h₁₁ : X₁.IsGluing Y₁ C₁₁ u₁₁ f₁₁)
    (h₁₂ : X₁.IsGluing Y₂ C₁₂ u₁₂ f₁₂) (h₂₁ : X₂.IsGluing Y₁ C₂₁ u₂₁ f₂₁)
    (h₂₂ : X₂.IsGluing Y₂ C₂₂ u₂₂ f₂₂)
    {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace (2 + 1)) P]
    [IsManifold (𝓡∂ (2 + 1)) ∞ P] {o : Manifold.Orientation (𝓡∂ (2 + 1)) P}
    {P' : Type} [TopologicalSpace P'] [ChartedSpace (EuclideanHalfSpace (2 + 1)) P']
    [IsManifold (𝓡∂ (2 + 1)) ∞ P'] {o' : Manifold.Orientation (𝓡∂ (2 + 1)) P'}
    {A₁ : Bounding (𝓡∂ (2 + 1)) C₁₁.toBordismB.carrier C₁₁.toBordismB.orientation}
    {B₁ : Bounding (𝓡∂ (2 + 1)) C₂₁.toBordismB.carrier (-C₂₁.toBordismB.orientation)}
    {Z₁ : Bounding (𝓡∂ (2 + 1)) P o} {k₁ : A₁.carrier → Z₁.carrier} {k₁' : B₁.carrier → Z₁.carrier}
    (hk₁ : IsPieceGluing ((𝓡∂ 1).prod (𝓡∂ (2 + 1))) (𝓡∂ (2 + 1)) (A₁.collar ∘ Prod.map id f₁₁)
      (B₁.collar ∘ Prod.map id f₂₁) A₁.orientation B₁.orientation Z₁.orientation k₁ k₁')
    {A₂ : Bounding (𝓡∂ (2 + 1)) C₁₂.toBordismB.carrier C₁₂.toBordismB.orientation}
    {B₂ : Bounding (𝓡∂ (2 + 1)) C₂₂.toBordismB.carrier (-C₂₂.toBordismB.orientation)}
    {Z₂ : Bounding (𝓡∂ (2 + 1)) P' o'} {k₂ : A₂.carrier → Z₂.carrier}
    {k₂' : B₂.carrier → Z₂.carrier}
    (hk₂ : IsPieceGluing ((𝓡∂ 1).prod (𝓡∂ (2 + 1))) (𝓡∂ (2 + 1)) (A₂.collar ∘ Prod.map id f₁₂)
      (B₂.collar ∘ Prod.map id f₂₂) A₂.orientation B₂.orientation Z₂.orientation k₂ k₂')
    {a₁ b₁ z₁ a₂ b₂ z₂ : ℤ} (ha₁ : Manifold.IsSignature 1 A₁.orientation a₁)
    (hb₁ : Manifold.IsSignature 1 B₁.orientation b₁)
    (hz₁ : Manifold.IsSignature 1 Z₁.orientation z₁)
    (ha₂ : Manifold.IsSignature 1 A₂.orientation a₂)
    (hb₂ : Manifold.IsSignature 1 B₂.orientation b₂)
    (hz₂ : Manifold.IsSignature 1 Z₂.orientation z₂) :
    C₁₁.weight + C₂₂.weight - C₁₂.weight - C₂₁.weight = z₂ - a₂ - b₂ - (z₁ - a₁ - b₁) := by
  have : FiniteDimensional ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  obtain ⟨g₁₁, β, hβ, w₁₁⟩ := h₁₁
  obtain ⟨g₁₂, β', hβ', w₁₂⟩ := h₁₂
  obtain rfl := hβ.eq (k := 1) hβ'
  obtain ⟨g₂₁, β', hβ', w₂₁⟩ := h₂₁
  obtain rfl := hβ.eq (k := 1) hβ'
  obtain ⟨g₂₂, β', hβ', w₂₂⟩ := h₂₂
  obtain rfl := hβ.eq (k := 1) hβ'
  have hpush : ∀ {M : ExtendedSurface} (X : ExtendedBordismB M S),
      β.IsLagrangianB (X.toBordismB.pushLagrangian M.lagrangian) := fun {M} X =>
    have ⟨_, hM, hL⟩ := M.isLagrangian
    X.toBordismB.isLagrangianB_pushLagrangian hM hβ hL
  have hpull : ∀ {N : ExtendedSurface} (Y : ExtendedBordismB S N),
      β.IsLagrangianB (Y.toBordismB.pullLagrangian N.lagrangian) := fun {N} Y =>
    have ⟨_, hN, hL⟩ := N.isLagrangian
    Y.toBordismB.isLagrangianB_pullLagrangian hβ hN hL
  have hS := S.isLagrangian.of_isCupPairing hβ
  have c₁ := LinearMap.BilinForm.maslovIndexB_cocycle hβ.isAlt (hpush X₁) (hpush X₂) hS (hpull Y₁)
  have c₂ := LinearMap.BilinForm.maslovIndexB_cocycle hβ.isAlt (hpush X₁) (hpush X₂) hS (hpull Y₂)
  have s₁ := g₁₁.signature_eq_add_maslovIndexB g₂₁ hk₁ hβ M₁.lagrangian M₂.lagrangian N₁.lagrangian
    ha₁ hb₁ hz₁
  have s₂ := g₁₂.signature_eq_add_maslovIndexB g₂₂ hk₂ hβ M₁.lagrangian M₂.lagrangian N₂.lagrangian
    ha₂ hb₂ hz₂
  linarith

end BordismB
