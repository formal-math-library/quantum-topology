/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Descent.Transfer
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Kernel.ExtendedTheory

/-!
# The surgery theory without extension data

If the two Gauss sums of the neutral component are the rank, a surgery theory with gluing anomaly
is that of an HQFT: neither Lagrangian subspaces nor weights are seen, so one Lagrangian subspace
chosen on every surface gives all laws without conditions.

## Main definitions

* `ShortProofs.SurgeryHQFT.PlainVectors.toHQFT`: the theory without extension data.

## Main results

* `ShortProofs.SurgeryHQFT.isSurgeryExtendedHQFT_of_isIsomorphic`: being the surgery theory is
  invariant under isomorphisms.
* `ShortProofs.SurgeryHQFT.exists_hqft_of_gaussSum_eq`: **without anomaly the extension data can be
  dropped**.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
open AlgebraicTopology FieldTheoryResults.HQFTUnique DefectTQFT.SurgeryHQFT.ExtendedKernel
open scoped Manifold ContDiff TensorProduct

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C} {D : k}
  {φ : FundamentalGroup.Concat X x ≃* G} {E : ExtendedHQFT X x k}

namespace PlainVectors

variable {V : PlainVectors S D φ E} (hV : V.IsWeightFree)

/-- The identification of the space of a disjoint union, for any extension data. -/
def tensorExt {A B L : ExtendedXSurface X x}
    (U : A.toXManifold.DisjointUnion B.toXManifold L.toXManifold) :
    E.space L ≃ₗ[k] E.space A ⊗[k] E.space B :=
  (transfer hV (A := L) (B := unionSurface A B U)
    (XManifold.XHomeomorph.refl L.toXManifold)).trans (E.tensorIso (unionData A B U))

include hV

/-- Identifications of the pieces and of the union commute. -/
theorem tensorExt_transfer {A B L A' B' L' : ExtendedXSurface X x} (De : A'.DisjointUnion B' L')
    (U : A.toXManifold.DisjointUnion B.toXManifold L.toXManifold)
    (f : A'.toXManifold.XHomeomorph A.toXManifold) (g : B'.toXManifold.XHomeomorph B.toXManifold)
    (h : L'.toXManifold.XHomeomorph L.toXManifold)
    (hi : ∀ m, h.toDiffeomorph (De.toDisjointUnion.i m) = U.i (f.toDiffeomorph m))
    (hj : ∀ m, h.toDiffeomorph (De.toDisjointUnion.j m) = U.j (g.toDiffeomorph m))
    (z : E.space L') :
    tensorExt hV U (transfer hV h z) =
      TensorProduct.map (transfer hV f).toLinearMap (transfer hV g).toLinearMap
        (E.tensorIso De z) := by
  show E.tensorIso (unionData A B U) (transfer hV (A := L) (B := unionSurface A B U)
    (XManifold.XHomeomorph.refl L.toXManifold) (transfer hV h z)) = _
  rw [transfer_transfer hV h (M := unionSurface A B U) _ h (fun _ => rfl)]
  exact transfer_tensorIso hV De (unionData A B U) f g h hi hj z

/-- For every direct sum the identification is that of the theory with gluing anomaly. -/
theorem tensorExt_apply {A B : ExtendedXSurface X x} {M : XManifold.{0} X x 2}
    {L₁ L₂ : Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1)}
    {h₁ : (toClosedSurface M).IsLagrangianB L₁} {h₂ : (toClosedSurface M).IsLagrangianB L₂}
    (De : A.DisjointUnion B ⟨M, L₂, h₂⟩) (z : E.space ⟨M, L₂, h₂⟩) :
    tensorExt hV (L := ⟨M, L₁, h₁⟩) De.toDisjointUnion
      (transfer hV (A := ⟨M, L₂, h₂⟩) (B := ⟨M, L₁, h₁⟩) (XManifold.XHomeomorph.refl M) z) =
        E.tensorIso De z := by
  refine (tensorExt_transfer hV De _ (XManifold.XHomeomorph.refl A.toXManifold)
    (XManifold.XHomeomorph.refl B.toXManifold) _ (fun _ => rfl) (fun _ => rfl) z).trans ?_
  induction E.tensorIso De z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp [transfer_refl]

/-- The identifications are natural. -/
theorem tensorExt_natural {A B L A' B' L' : ExtendedXSurface X x}
    (U : A.toXManifold.DisjointUnion B.toXManifold L.toXManifold)
    (U' : A'.toXManifold.DisjointUnion B'.toXManifold L'.toXManifold)
    (f : A.toXManifold.XHomeomorph A'.toXManifold) (g : B.toXManifold.XHomeomorph B'.toXManifold)
    (h : L.toXManifold.XHomeomorph L'.toXManifold)
    (hi : ∀ m, h.toDiffeomorph (U.i m) = U'.i (f.toDiffeomorph m))
    (hj : ∀ m, h.toDiffeomorph (U.j m) = U'.j (g.toDiffeomorph m)) (z : E.space L) :
    tensorExt hV U' (transfer hV h z) =
      TensorProduct.map (transfer hV f).toLinearMap (transfer hV g).toLinearMap
        (tensorExt hV U z) := by
  obtain ⟨z, rfl⟩ := (transfer hV (A := unionSurface A B U) (B := L)
    (XManifold.XHomeomorph.refl L.toXManifold)).surjective z
  rw [transfer_transfer hV _ h (A := unionSurface A B U) h (fun _ => rfl)]
  exact (tensorExt_transfer hV (unionData A B U) U' f g h hi hj z).trans
    (congrArg _ (tensorExt_apply hV (unionData A B U) z).symm)

/-- The identification with the pieces exchanged. -/
theorem tensorExt_swap {A B L : ExtendedXSurface X x}
    (U : A.toXManifold.DisjointUnion B.toXManifold L.toXManifold)
    (U' : B.toXManifold.DisjointUnion A.toXManifold L.toXManifold) (hi : ∀ m, U'.i m = U.j m)
    (hj : ∀ m, U'.j m = U.i m) :
    (tensorExt hV U').toLinearMap =
      (TensorProduct.comm k (E.space A) (E.space B)).toLinearMap ∘ₗ
        (tensorExt hV U).toLinearMap := by
  let De : B.DisjointUnion A (unionSurface A B U) := ⟨U', by
    show A.lagrangian.comap _ ⊓ B.lagrangian.comap _ = _
    rw [inf_comm]
    exact congrArg₂ (· ⊓ ·)
      (congrArg (fun u => B.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 u))
        (ContinuousMap.ext fun m => (hi m).symm))
      (congrArg (fun u => A.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 u))
        (ContinuousMap.ext fun m => (hj m).symm))⟩
  refine LinearMap.ext fun z => ?_
  obtain ⟨z, rfl⟩ := (transfer hV (A := unionSurface A B U) (B := L)
    (XManifold.XHomeomorph.refl L.toXManifold)).surjective z
  refine (tensorExt_apply hV De z).trans ?_
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe]
  refine Eq.trans ?_ (congrArg _ (tensorExt_apply hV (unionData A B U) z).symm)
  exact LinearMap.congr_fun (E.tensorIso_swap (unionData A B U) De hi hj) z

/-- The identifications are associative. -/
theorem tensorExt_assoc {A B P AB BP L : ExtendedXSurface X x}
    (U₁ : A.toXManifold.DisjointUnion B.toXManifold AB.toXManifold)
    (U₂ : AB.toXManifold.DisjointUnion P.toXManifold L.toXManifold)
    (T₁ : B.toXManifold.DisjointUnion P.toXManifold BP.toXManifold)
    (T₂ : A.toXManifold.DisjointUnion BP.toXManifold L.toXManifold)
    (h₁ : ∀ m, U₂.i (U₁.i m) = T₂.i m) (h₂ : ∀ m, U₂.i (U₁.j m) = T₂.j (T₁.i m))
    (h₃ : ∀ m, U₂.j m = T₂.j (T₁.j m)) :
    (TensorProduct.assoc k (E.space A) (E.space B) (E.space P)).toLinearMap ∘ₗ
        TensorProduct.map (tensorExt hV U₁).toLinearMap LinearMap.id ∘ₗ
          (tensorExt hV U₂).toLinearMap =
      TensorProduct.map LinearMap.id (tensorExt hV T₁).toLinearMap ∘ₗ
        (tensorExt hV T₂).toLinearMap := by
  let AB' := unionSurface A B U₁
  let BP' := unionSurface B P T₁
  let L' := unionSurface AB' P U₂
  let De : A.DisjointUnion BP' L' := ⟨T₂, by
    show Submodule.comap _ (_ ⊓ _) ⊓ P.lagrangian.comap _ =
      A.lagrangian.comap _ ⊓ Submodule.comap _ (_ ⊓ _)
    refine (congrArg₂ (· ⊓ ·) (Submodule.comap_inf _ _ _) rfl).trans ((inf_assoc _ _ _).trans
      (Eq.trans ?_ (congrArg₂ (· ⊓ ·) rfl (Submodule.comap_inf _ _ _).symm)))
    exact congrArg₂ (· ⊓ ·) (comap_comap_map _ _ _ h₁ _)
      (congrArg₂ (· ⊓ ·)
        ((comap_comap_map _ _ _ h₂ _).trans (comap_comap_comp _ _ _).symm)
        (Eq.trans (congrArg (fun u => P.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 u))
          (ContinuousMap.ext h₃)) (comap_comap_comp _ _ _).symm))⟩
  refine LinearMap.ext fun z => ?_
  obtain ⟨z, rfl⟩ := (transfer hV (A := L') (B := L)
    (XManifold.XHomeomorph.refl L.toXManifold)).surjective z
  have el := tensorExt_transfer hV (unionData AB' P U₂) U₂
    (XManifold.XHomeomorph.refl AB.toXManifold) (XManifold.XHomeomorph.refl P.toXManifold)
    (XManifold.XHomeomorph.refl L.toXManifold) (fun _ => rfl) (fun _ => rfl) z
  have er := tensorExt_transfer hV De T₂ (XManifold.XHomeomorph.refl A.toXManifold)
    (XManifold.XHomeomorph.refl BP.toXManifold) (XManifold.XHomeomorph.refl L.toXManifold)
    (fun _ => rfl) (fun _ => rfl) z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  refine (congrArg (fun t => TensorProduct.assoc k _ _ _ (TensorProduct.map _ _ t)) el).trans ?_
  refine Eq.trans ?_ (congrArg (TensorProduct.map _ _) er).symm
  rw [TensorProduct.map_map, TensorProduct.map_map]
  have l₁ : (tensorExt hV U₁).toLinearMap ∘ₗ (transfer hV (A := AB')
      (XManifold.XHomeomorph.refl AB.toXManifold)).toLinearMap =
        (E.tensorIso (unionData A B U₁)).toLinearMap :=
    LinearMap.ext (tensorExt_apply hV (unionData A B U₁))
  have r₁ : (tensorExt hV T₁).toLinearMap ∘ₗ (transfer hV (A := BP')
      (XManifold.XHomeomorph.refl BP.toXManifold)).toLinearMap =
        (E.tensorIso (unionData B P T₁)).toLinearMap :=
    LinearMap.ext (tensorExt_apply hV (unionData B P T₁))
  have l₂ : (transfer hV (XManifold.XHomeomorph.refl P.toXManifold)).toLinearMap =
      (LinearMap.id : E.space P →ₗ[k] E.space P) := LinearMap.ext (transfer_refl hV P)
  have r₂ : (transfer hV (XManifold.XHomeomorph.refl A.toXManifold)).toLinearMap =
      (LinearMap.id : E.space A →ₗ[k] E.space A) := LinearMap.ext (transfer_refl hV A)
  rw [l₁, r₁, l₂, r₂, LinearMap.id_comp, LinearMap.id_comp]
  exact LinearMap.congr_fun (E.tensorIso_assoc (unionData A B U₁) (unionData AB' P U₂)
    (unionData B P T₁) De h₁ h₂ h₃) z

/-- An empty second piece undoes the inclusion of the first. -/
theorem tensorExt_unit_right {A B L : ExtendedXSurface X x}
    (U : A.toXManifold.DisjointUnion B.toXManifold L.toXManifold) (hB : IsEmpty B.toXManifold.M)
    (e : A.toXManifold.XHomeomorph L.toXManifold) (he : ∀ m, e.toDiffeomorph m = U.i m) :
    (TensorProduct.rid k (E.space A)).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (E.unitIso B hB).toLinearMap ∘ₗ
          (tensorExt hV U).toLinearMap = (transfer hV e).symm.toLinearMap := by
  have : Subsingleton (singularCohomologyB ℝ B.toXManifold.M ℝ 1) :=
    subsingleton_singularCohomology_of_subsingleton ℝ B.toXManifold.M ℝ one_ne_zero
  let LU := unionSurface A B U
  let e' : A.Iso LU := ⟨e, by
    have h : LU.lagrangian = A.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
        ⟨U.i, U.isLocalDiffeomorph_i.contMDiff.continuous⟩) :=
      inf_eq_left.2 fun c _ => (congrArg (· ∈ B.lagrangian) (Subsingleton.elim _ 0)).mpr
        (zero_mem _)
    have hc : (⟨e.toDiffeomorph, e.toDiffeomorph.continuous⟩ :
        C(A.toXManifold.M, L.toXManifold.M)) =
          ⟨U.i, U.isLocalDiffeomorph_i.contMDiff.continuous⟩ := ContinuousMap.ext he
    rw [h, ← hc]
    exact Submodule.map_comap_eq_of_surjective (surjective_map_diffeomorph e.toDiffeomorph) _⟩
  refine LinearMap.ext fun z => ?_
  obtain ⟨z, rfl⟩ := (transfer hV (A := LU) (B := L)
    (XManifold.XHomeomorph.refl L.toXManifold)).surjective z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [LinearEquiv.eq_symm_apply]
  refine (congrArg (fun t => transfer hV e (TensorProduct.rid k _ (TensorProduct.map _ _ t)))
    (tensorExt_apply hV (unionData A B U) z)).trans ?_
  refine (congrArg (transfer hV e) (LinearMap.congr_fun
    (E.tensorIso_unit_right (unionData A B U) hB e' he) z)).trans ?_
  obtain ⟨a, rfl⟩ := (E.act e').surjective z
  show transfer hV e ((E.act e').symm (E.act e' a)) = _
  rw [LinearEquiv.symm_apply_apply, ← transfer_iso hV e']
  exact (transfer_transfer hV _ _ e (fun _ => rfl) a).symm

/-- An empty first piece undoes the inclusion of the second. -/
theorem tensorExt_unit_left {A B L : ExtendedXSurface X x}
    (U : A.toXManifold.DisjointUnion B.toXManifold L.toXManifold) (hA : IsEmpty A.toXManifold.M)
    (e : B.toXManifold.XHomeomorph L.toXManifold) (he : ∀ m, e.toDiffeomorph m = U.j m) :
    (TensorProduct.lid k (E.space B)).toLinearMap ∘ₗ
        TensorProduct.map (E.unitIso A hA).toLinearMap LinearMap.id ∘ₗ
          (tensorExt hV U).toLinearMap = (transfer hV e).symm.toLinearMap := by
  rw [← tensorExt_unit_right hV U.symm hA e he,
    tensorExt_swap hV U U.symm (fun _ => rfl) fun _ => rfl]
  refine LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  induction tensorExt hV U z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp

/-- Disjoint unions of cobordisms go to tensor products. -/
theorem τ_tensorExt {W₁ W₂ W : WeightedXCobordism X x}
    (U : W₁.toXCobordism.DisjointUnion W₂.toXCobordism W.toXCobordism) :
    (tensorExt hV (A := W₁.base₁) (B := W₂.base₁) (L := W.base₁) U.base₁).toLinearMap ∘ₗ E.τ W =
      TensorProduct.map (E.τ W₁) (E.τ W₂) ∘ₗ
        (tensorExt hV (A := W₁.base₀) (B := W₂.base₀) (L := W.base₀) U.base₀).toLinearMap := by
  let L₀ := unionSurface W₁.base₀ W₂.base₀ U.base₀
  let L₁ := unionSurface W₁.base₁ W₂.base₁ U.base₁
  let W' : WeightedXCobordism X x := ⟨W.toXCobordism, L₀.lagrangian, L₀.isLagrangian,
    L₁.lagrangian, L₁.isLagrangian, W₁.weight + W₂.weight⟩
  let r := XCobordism.XHomeomorph.refl W.toXCobordism
  refine LinearMap.ext fun z => ?_
  obtain ⟨z, rfl⟩ := (transfer hV (A := W'.base₀) (B := W.base₀) r.base₀).surjective z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  refine (congrArg (tensorExt hV (A := W₁.base₁) (B := W₂.base₁) (L := W.base₁) U.base₁)
    (transfer_τ hV (W := W') (W' := W) r z)).trans ?_
  refine (tensorExt_apply hV (A := W₁.base₁) (B := W₂.base₁) (M := W.toXCobordism.xBase₁)
    (L₁ := W.lagrangian₁) (L₂ := L₁.lagrangian) (h₁ := W.isLagrangian₁) (h₂ := L₁.isLagrangian)
    (unionData W₁.base₁ W₂.base₁ U.base₁) (E.τ W' z)).trans ?_
  refine Eq.trans ?_ (congrArg (TensorProduct.map (E.τ W₁) (E.τ W₂))
    (tensorExt_apply hV (A := W₁.base₀) (B := W₂.base₀) (M := W.toXCobordism.xBase₀)
      (L₁ := W.lagrangian₀) (L₂ := L₀.lagrangian) (h₁ := W.isLagrangian₀) (h₂ := L₀.isLagrangian)
      (unionData W₁.base₀ W₂.base₀ U.base₀) z).symm)
  exact LinearMap.congr_fun (E.τ_disjointUnion (W := W') U (unionData W₁.base₀ W₂.base₀ U.base₀)
    (unionData W₁.base₁ W₂.base₁ U.base₁) rfl rfl rfl) z

/-- Glued cobordisms go to composites. -/
theorem τ_transfer_gluing {W₀ W₁ W : WeightedXCobordism X x}
    (f : W₀.toXCobordism.xBase₁.XHomeomorph W₁.toXCobordism.xBase₀)
    (g : XCobordism.Gluing W₀.toXCobordism W₁.toXCobordism W.toXCobordism f) :
    E.τ W ∘ₗ (transfer hV (A := W₀.base₀) (B := W.base₀) g.base₀).toLinearMap =
      (transfer hV (A := W₁.base₁) (B := W.base₁) g.base₁).toLinearMap ∘ₗ E.τ W₁ ∘ₗ
        (transfer hV (A := W₀.base₁) (B := W₁.base₀) f).toLinearMap ∘ₗ E.τ W₀ := by
  let M := pullSurface W₀.base₁ f.symm
  let V₁ : WeightedXCobordism X x := ⟨W₁.toXCobordism, M.lagrangian, M.isLagrangian,
    W₁.lagrangian₁, W₁.isLagrangian₁, W₁.weight⟩
  let f' : W₀.base₁.Iso V₁.base₀ := ⟨f, (isoSymm (pullIso W₀.base₁ f.symm)).map_lagrangian⟩
  let M₀ := pullSurface W₀.base₀ g.base₀.symm
  let M₁ := pullSurface V₁.base₁ g.base₁.symm
  obtain ⟨β, hβ, -⟩ := W₀.isLagrangian₁
  let U : WeightedXCobordism X x := ⟨W.toXCobordism, M₀.lagrangian, M₀.isLagrangian,
    M₁.lagrangian, M₁.isLagrangian, W₀.weight + V₁.weight -
      β.maslovIndexB W₀.pushLagrangian W₀.lagrangian₁
        (V₁.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
          ⟨f'.toXHomeomorph.toDiffeomorph, f'.toXHomeomorph.toDiffeomorph.continuous⟩))⟩
  let e₀ : W₀.base₀.Iso U.base₀ :=
    ⟨g.base₀, (isoSymm (pullIso W₀.base₀ g.base₀.symm)).map_lagrangian⟩
  let e₁ : V₁.base₁.Iso U.base₁ :=
    ⟨g.base₁, (isoSymm (pullIso V₁.base₁ g.base₁.symm)).map_lagrangian⟩
  have law := E.τ_gluing (W₀ := W₀) (W₁ := V₁) (W := U) f' g e₀ e₁ rfl rfl
    ⟨e₀.map_lagrangian, e₁.map_lagrangian, β, hβ, rfl⟩
  let r := XCobordism.XHomeomorph.refl W.toXCobordism
  let r' := XCobordism.XHomeomorph.refl W₁.toXCobordism
  refine LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← transfer_transfer hV (B := U.base₀) (M := W.base₀) e₀.toXHomeomorph r.base₀ g.base₀ (fun _ => rfl),
    transfer_iso hV e₀, transfer_τ hV (W := U) (W' := W) r]
  refine (congrArg (transfer hV _) (LinearMap.congr_fun law z)).trans ?_
  rw [← transfer_transfer hV (B := V₁.base₀) (M := W₁.base₀) f'.toXHomeomorph r'.base₀ f (fun _ => rfl),
    transfer_iso hV f', transfer_τ hV (W := V₁) (W' := W₁) r']
  refine Eq.trans ?_ (transfer_transfer hV (A := V₁.base₁) (B := W₁.base₁) (M := W.base₁)
    r'.base₁ g.base₁ g.base₁ (fun _ => rfl) _).symm
  refine (congrArg (transfer hV (A := U.base₁) (B := W.base₁) r.base₁)
    (LinearEquiv.congr_fun (transfer_iso hV e₁) _).symm).trans ?_
  exact transfer_transfer hV (B := U.base₁) (M := W.base₁) e₁.toXHomeomorph r.base₁ g.base₁
    (fun _ => rfl) _

/-- Cylinders act as the identifications. -/
theorem τ_transfer_cylinder {M : ExtendedXSurface X x} {W : WeightedXCobordism X x}
    (c : M.toXManifold.Cylinder W.toXCobordism) :
    E.τ W ∘ₗ (transfer hV (B := W.base₀) c.base₀).toLinearMap =
      (transfer hV (B := W.base₁) c.base₁).toLinearMap := by
  let M₀ := pullSurface M c.base₀.symm
  let M₁ := pullSurface M c.base₁.symm
  let U : WeightedXCobordism X x :=
    ⟨W.toXCobordism, M₀.lagrangian, M₀.isLagrangian, M₁.lagrangian, M₁.isLagrangian, 0⟩
  let e₀ : M.Iso U.base₀ := ⟨c.base₀, (isoSymm (pullIso M c.base₀.symm)).map_lagrangian⟩
  let e₁ : M.Iso U.base₁ := ⟨c.base₁, (isoSymm (pullIso M c.base₁.symm)).map_lagrangian⟩
  let r := XCobordism.XHomeomorph.refl W.toXCobordism
  refine LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← transfer_transfer hV (B := U.base₀) (M := W.base₀) e₀.toXHomeomorph r.base₀ c.base₀ (fun _ => rfl),
    transfer_iso hV e₀, transfer_τ hV (W := U) (W' := W) r,
    ← transfer_transfer hV (B := U.base₁) (M := W.base₁) e₁.toXHomeomorph r.base₁ c.base₁ (fun _ => rfl),
    transfer_iso hV e₁]
  exact congrArg (transfer hV _) (LinearMap.congr_fun (E.τ_cylinder (W := U) c e₀ e₁ rfl rfl rfl) z)

/-- A homotopy of the map rel boundary keeps the map. -/
theorem τ_transfer_homotopy (W : WeightedXCobordism X x) (g : C(W.toXCobordism.W, X))
    (h₀ : ∀ p ∈ W.toXCobordism.base₀.basepoints, g (W.toXCobordism.incl₀ p) = x)
    (h₁ : ∀ p ∈ W.toXCobordism.base₁.basepoints, g (W.toXCobordism.incl₁ p) = x)
    (hg : W.toXCobordism.charMap.HomotopicRel g ((𝓡∂ 3).boundary W.toXCobordism.W))
    (W' : WeightedXCobordism X x)
    (F : (XCobordism.mk W.toXCobordism.toCobordism g h₀ h₁).XHomeomorph W'.toXCobordism)
    (e₀ : W.toXCobordism.xBase₀.XHomeomorph
      (XCobordism.mk W.toXCobordism.toCobordism g h₀ h₁).xBase₀)
    (e₁ : W.toXCobordism.xBase₁.XHomeomorph
      (XCobordism.mk W.toXCobordism.toCobordism g h₀ h₁).xBase₁)
    (he₀ : ∀ m, e₀.toDiffeomorph m = m) (he₁ : ∀ m, e₁.toDiffeomorph m = m)
    (a₀ : W.base₀.toXManifold.XHomeomorph W'.base₀.toXManifold)
    (a₁ : W.base₁.toXManifold.XHomeomorph W'.base₁.toXManifold)
    (ha₀ : ∀ m, a₀.toDiffeomorph m = F.base₀.toDiffeomorph (e₀.toDiffeomorph m))
    (ha₁ : ∀ m, a₁.toDiffeomorph m = F.base₁.toDiffeomorph (e₁.toDiffeomorph m)) :
    E.τ W' ∘ₗ (transfer hV a₀).toLinearMap = (transfer hV a₁).toLinearMap ∘ₗ E.τ W := by
  let U : WeightedXCobordism X x := ⟨XCobordism.mk W.toXCobordism.toCobordism g h₀ h₁,
    W.lagrangian₀, W.isLagrangian₀, W.lagrangian₁, W.isLagrangian₁, W.weight⟩
  have hid : ∀ {M : Type} [TopologicalSpace M] (u : C(M, M)), (∀ m, u m = m) →
      ∀ L : Submodule ℝ (singularCohomologyB ℝ M ℝ 1),
        L.map (singularCohomologyB.map ℝ ℝ 1 u) = L := by
    intro M _ u hu L
    rw [show u = ContinuousMap.id M from ContinuousMap.ext hu, singularCohomologyB.map_id,
      Submodule.map_id]
  let i₀ : W.base₀.Iso U.base₀ := ⟨e₀, hid _ he₀ _⟩
  let i₁ : W.base₁.Iso U.base₁ := ⟨e₁, hid _ he₁ _⟩
  refine LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← transfer_transfer hV (B := U.base₀) (M := W'.base₀) i₀.toXHomeomorph F.base₀ a₀ ha₀,
    transfer_iso hV i₀, transfer_τ hV (W := U) (W' := W') F,
    ← transfer_transfer hV (B := U.base₁) (M := W'.base₁) i₁.toXHomeomorph F.base₁ a₁ ha₁,
    transfer_iso hV i₁]
  exact congrArg (transfer hV _)
    (LinearMap.congr_fun (E.τ_homotopy W g h₀ h₁ hg i₀ i₁ he₀ he₁) z)

/-- **The theory without extension data**, on one chosen Lagrangian subspace of every surface. -/
def toHQFT : HQFT.{0} X x 2 k where
  space M := E.space (chosenExtension M)
  act {M N} f := transfer hV (A := chosenExtension M) (B := chosenExtension N) f
  τ W := E.τ (chosenWeighted W)
  projective _ := Module.Projective.of_free
  finite M := E.finite (chosenExtension M)
  act_comp {M N L} f g h hh := LinearEquiv.ext fun a => (transfer_transfer hV
    (A := chosenExtension M) (B := chosenExtension N) (M := chosenExtension L) f g h hh a).symm
  act_isotopic {M N} f g hfg :=
    transfer_isotopic hV (A := chosenExtension M) (B := chosenExtension N) f g hfg
  tensorIso {M N L} U := tensorExt hV (A := chosenExtension M) (B := chosenExtension N)
    (L := chosenExtension L) U
  tensorIso_natural {M N L M' N' L'} U U' f g h hi hj := LinearMap.ext
    (tensorExt_natural hV (A := chosenExtension M) (B := chosenExtension N)
      (L := chosenExtension L) (A' := chosenExtension M') (B' := chosenExtension N')
      (L' := chosenExtension L') U U' f g h hi hj)
  tensorIso_swap {M N L} U U' hi hj := tensorExt_swap hV (A := chosenExtension M)
    (B := chosenExtension N) (L := chosenExtension L) U U' hi hj
  tensorIso_assoc {M N P MN NP L} U₁ U₂ T₁ T₂ h₁ h₂ h₃ := tensorExt_assoc hV
    (A := chosenExtension M) (B := chosenExtension N) (P := chosenExtension P)
    (AB := chosenExtension MN) (BP := chosenExtension NP) (L := chosenExtension L)
    U₁ U₂ T₁ T₂ h₁ h₂ h₃
  unitIso M h := E.unitIso (chosenExtension M) h
  tensorIso_unit_right {M N L} U hN e he := tensorExt_unit_right hV (A := chosenExtension M)
    (B := chosenExtension N) (L := chosenExtension L) U hN e he
  tensorIso_unit_left {M N L} U hM e he := tensorExt_unit_left hV (A := chosenExtension M)
    (B := chosenExtension N) (L := chosenExtension L) U hM e he
  τ_natural {W W'} F := LinearMap.ext
    (transfer_τ hV (W := chosenWeighted W) (W' := chosenWeighted W') F)
  τ_disjointUnion {W₁ W₂ W} U := τ_tensorExt hV (W₁ := chosenWeighted W₁)
    (W₂ := chosenWeighted W₂) (W := chosenWeighted W) U
  τ_gluing {W₀ W₁ W} f g := τ_transfer_gluing hV (W₀ := chosenWeighted W₀)
    (W₁ := chosenWeighted W₁) (W := chosenWeighted W) f g
  τ_cylinder {M W} c :=
    τ_transfer_cylinder hV (M := chosenExtension M) (W := chosenWeighted W) c
  τ_homotopy W g h₀ h₁ hg e₀ e₁ he₀ he₁ :=
    τ_transfer_homotopy hV (chosenWeighted W) g h₀ h₁ hg
      (chosenWeighted (XCobordism.mk W.toCobordism g h₀ h₁)) (XCobordism.XHomeomorph.refl _)
      e₀ e₁ he₀ he₁ e₀ e₁ (fun _ => rfl) fun _ => rfl

/-- Forgetting the extension data gives back the theory with gluing anomaly. -/
theorem ofHQFT_toHQFT_isIsomorphic : (ExtendedHQFT.ofHQFT (toHQFT hV)).IsIsomorphic E := by
  let ρ : ∀ M : ExtendedXSurface X x, E.space (chosenExtension M.toXManifold) ≃ₗ[k] E.space M :=
    fun M => transfer hV (A := chosenExtension M.toXManifold) (B := M)
      (XManifold.XHomeomorph.refl M.toXManifold)
  have hact : ∀ {M N : ExtendedXSurface X x} (f : M.Iso N)
      (a : E.space (chosenExtension M.toXManifold)),
      ρ N (transfer hV (A := chosenExtension M.toXManifold) (B := chosenExtension N.toXManifold)
        f.toXHomeomorph a) = E.act f (ρ M a) := fun {M N} f a =>
    (transfer_transfer hV (A := chosenExtension M.toXManifold)
      (B := chosenExtension N.toXManifold) (M := N) _ _ f.toXHomeomorph (fun _ => rfl) a).trans
      ((LinearEquiv.congr_fun (transfer_iso hV f) (ρ M a)).symm.trans
        (transfer_transfer hV (A := chosenExtension M.toXManifold) (B := M) (M := N) _ _
          f.toXHomeomorph (fun _ => rfl) a)).symm
  have htensor : ∀ {M N L : ExtendedXSurface X x} (De : M.DisjointUnion N L)
      (a : E.space (chosenExtension L.toXManifold)),
      E.tensorIso De (ρ L a) = TensorProduct.map (ρ M).toLinearMap (ρ N).toLinearMap
        (tensorExt hV (A := chosenExtension M.toXManifold) (B := chosenExtension N.toXManifold)
          (L := chosenExtension L.toXManifold) De.toDisjointUnion a) := fun {M N L} De a => by
    refine (congrArg (E.tensorIso De) (transfer_transfer hV
      (A := chosenExtension L.toXManifold)
      (B := unionSurface (chosenExtension M.toXManifold) (chosenExtension N.toXManifold)
        De.toDisjointUnion) (M := L) (XManifold.XHomeomorph.refl L.toXManifold)
      (XManifold.XHomeomorph.refl L.toXManifold) (XManifold.XHomeomorph.refl L.toXManifold)
      (fun _ => rfl) a).symm).trans ?_
    exact transfer_tensorIso hV (A := chosenExtension M.toXManifold)
      (B := chosenExtension N.toXManifold) (A' := M) (B' := N) (L' := L)
      (unionData (chosenExtension M.toXManifold) (chosenExtension N.toXManifold)
        De.toDisjointUnion) De (XManifold.XHomeomorph.refl M.toXManifold)
      (XManifold.XHomeomorph.refl N.toXManifold) (XManifold.XHomeomorph.refl L.toXManifold)
      (fun _ => rfl) (fun _ => rfl) _
  exact ⟨ρ, fun f => LinearMap.ext (hact f),
    fun W => LinearMap.ext fun a => (transfer_τ hV (W := chosenWeighted W.toXCobordism) (W' := W)
      (XCobordism.XHomeomorph.refl W.toXCobordism) a).symm,
    fun De => LinearMap.ext (htensor De),
    fun M h => LinearMap.ext (transfer_unitIso hV (A := chosenExtension M.toXManifold) (B := M)
      (XManifold.XHomeomorph.refl M.toXManifold) h h)⟩

end PlainVectors

/-- **Being the surgery theory is invariant under isomorphisms.** -/
theorem isSurgeryExtendedHQFT_of_isIsomorphic {E' : ExtendedHQFT X x k} (h : E'.IsIsomorphic E)
    (hE : IsSurgeryExtendedHQFT S D φ E) : IsSurgeryExtendedHQFT S D φ E' := by
  obtain ⟨ρ, hact, hτ, htensor, hunit⟩ := h
  obtain ⟨hX, hS, hD, v, hspan, hglue, hunion, hclosed⟩ := hE
  have hact' : ∀ {M N : ExtendedXSurface X x} (f : M.Iso N) (a : E.space M),
      E'.act f ((ρ M).symm a) = (ρ N).symm (E.act f a) := fun {M N} f a => by
    rw [LinearEquiv.eq_symm_apply]
    exact (LinearMap.congr_fun (hact f) _).trans
      (congrArg (E.act f) ((ρ M).apply_symm_apply a))
  have hτ' : ∀ W (a : E.space W.base₀),
      E'.τ W ((ρ W.base₀).symm a) = (ρ W.base₁).symm (E.τ W a) := fun W a => by
    rw [LinearEquiv.eq_symm_apply]
    exact (LinearMap.congr_fun (hτ W) _).trans
      (congrArg (E.τ W) ((ρ W.base₀).apply_symm_apply a))
  refine ⟨hX, hS, hD, fun P => (ρ P.surface).symm (v P), fun M => ?_,
    fun P W Q f g e F he hb hmap hgl => ?_,
    fun P P' Q D₀ D₁ F F' hi hj hc hw => ?_,
    fun P h hc Q N R hR => ?_⟩
  · refine top_le_iff.1 (le_trans ?_ (Submodule.span_mono (s := (ρ M).symm.toLinearMap ''
      {y | ∃ (P : ExtendedFilling S φ) (e : P.surface.Iso M), y = E.act e (v P)}) ?_))
    · rw [Submodule.span_image, hspan M, Submodule.map_top, LinearEquiv.range]
    · rintro _ ⟨_, ⟨P, e, rfl⟩, rfl⟩
      exact ⟨P, e, (hact' e (v P)).symm⟩
  · show (ρ Q.surface).symm (v Q) = _
    rw [hact', hτ', hact', hglue P W Q f g e F he hb hmap hgl]
  · refine (TensorProduct.congr (ρ _) (ρ _)).injective ?_
    refine ((LinearMap.congr_fun (htensor D₁) _).symm.trans ?_).trans
      (TensorProduct.congr_tmul (ρ _) (ρ _) _ _).symm
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact hunion P P' Q D₀ D₁ F F' hi hj hc hw
  · exact (LinearMap.congr_fun (hunit _ h) _).symm.trans
      ((congrArg (E.unitIso _ h) ((ρ _).apply_symm_apply _)).trans (hclosed P h hc Q N R hR))

/-- **Without anomaly the extension data can be dropped**: if both Gauss sums of the neutral
component are the rank, a surgery theory with gluing anomaly is isomorphic to a surgery theory
that comes from an HQFT. -/
theorem exists_hqft_of_gaussSum_eq [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C]
    (hE : IsSurgeryExtendedHQFT S D φ E)
    (hgauss : ∀ (N : ℕ) (I : Fin N → C) (hI : S.grading.IsRepresentativeSimples k 1 I),
      neutralGaussSum S I hI.mem true = D ∧ neutralGaussSum S I hI.mem false = D) :
    ∃ H : HQFT.{0} X x 2 k, IsSurgeryExtendedHQFT S D φ (ExtendedHQFT.ofHQFT H) ∧
      (ExtendedHQFT.ofHQFT H).IsIsomorphic E := by
  obtain ⟨V⟩ := exists_plainVectors hE hgauss
  have hV : V.IsWeightFree := V.eq_of_weight (rank_ne_zero hE.2.1 hE.2.2.1) hE.2.1.1
  exact ⟨PlainVectors.toHQFT hV,
    isSurgeryExtendedHQFT_of_isIsomorphic (PlainVectors.ofHQFT_toHQFT_isIsomorphic hV) hE,
    PlainVectors.ofHQFT_toHQFT_isIsomorphic hV⟩

end ShortProofs.SurgeryHQFT

end
