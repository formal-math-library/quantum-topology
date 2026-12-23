/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Contraction
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Slices
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Space

/-!
# The intertwiners of a disjoint union

For a family of intertwiners, the intertwiners of a disjoint union are the tensor products of
those of the pieces: they contain the products by the union law, and contracting one piece with a
filling of its reverse shows that their slices are intertwiners of the other.

## Main definitions

* `ShortProofs.SurgeryHQFT.unionHom`: two linear maps joined over a disjoint union.
* `ShortProofs.SurgeryHQFT.IsIntertwiningFamily.unionEquiv`: the identification of the spaces.

## Main results

* `ShortProofs.SurgeryHQFT.IsIntertwiningFamily.range_unionHom`: the spaces agree.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
open scoped TensorProduct

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {V H : ExtendedHQFT X x k} {M N L : ExtendedXSurface X x}

variable (V H) in
/-- Linear maps between tensor products read on a disjoint union. -/
def unionArrow (D : M.DisjointUnion N L) :
    (V.space L →ₗ[k] H.space L) ≃ₗ[k]
      (V.space M ⊗[k] V.space N →ₗ[k] H.space M ⊗[k] H.space N) :=
  (V.tensorIso D).arrowCongr (H.tensorIso D)

variable (Φ : ∀ P : ExtendedFilling S φ, V.space P.surface →ₗ[k] H.space P.surface)

/-- Two intertwiners joined over a disjoint union. -/
def unionHom (D : M.DisjointUnion N L) :
    intertwiners Φ M ⊗[k] intertwiners Φ N →ₗ[k] (V.space L →ₗ[k] H.space L) :=
  (unionArrow V H D).symm.toLinearMap ∘ₗ homTensor _ _

/-- Two intertwiners joined, on a vector. -/
theorem tensorIso_unionHom (D : M.DisjointUnion N L) (T : intertwiners Φ M)
    (T' : intertwiners Φ N) (y : V.space L) :
    H.tensorIso D (unionHom Φ D (T ⊗ₜ T') y) = TensorProduct.map (T : V.space M →ₗ[k] H.space M)
      (T' : V.space N →ₗ[k] H.space N) (V.tensorIso D y) := by
  simp [unionHom, unionArrow, LinearEquiv.arrowCongr_symm_apply]

/-- Joining is injective. -/
theorem injective_unionHom (D : M.DisjointUnion N L) : Function.Injective (unionHom Φ D) :=
  haveI := V.finite M
  haveI := V.finite N
  (unionArrow V H D).symm.injective.comp (injective_homTensor _ _)

variable {Φ} in
/-- Carried intertwiners joined are the carried intertwiner of a filling of the union whose own
intertwiner is the tensor product. -/
theorem unionHom_eq_conjIso {P P' Q : ExtendedFilling S φ}
    {D₁ : P.surface.DisjointUnion P'.surface Q.surface} (D : M.DisjointUnion N L)
    (e : P.surface.Iso M) (e' : P'.surface.Iso N) (h : Q.surface.Iso L)
    (hhi : ∀ m, h.toXHomeomorph.toDiffeomorph (D₁.toDisjointUnion.i m) =
      D.toDisjointUnion.i (e.toXHomeomorph.toDiffeomorph m))
    (hhj : ∀ m, h.toXHomeomorph.toDiffeomorph (D₁.toDisjointUnion.j m) =
      D.toDisjointUnion.j (e'.toXHomeomorph.toDiffeomorph m))
    (hQ : ∀ y, H.tensorIso D₁ (Φ Q y) = TensorProduct.map (Φ P) (Φ P') (V.tensorIso D₁ y)) :
    unionHom Φ D (⟨_, conjIso_mem P e⟩ ⊗ₜ ⟨_, conjIso_mem P' e'⟩) = conjIso V H h (Φ Q) := by
  refine LinearMap.ext fun y => (H.tensorIso D).injective ?_
  rw [tensorIso_unionHom]
  show _ = H.tensorIso D (H.act h (Φ Q ((V.act h).symm y)))
  obtain ⟨y, rfl⟩ := (V.act h).surjective y
  rw [LinearEquiv.symm_apply_apply]
  refine Eq.trans ?_ (LinearMap.congr_fun (H.tensorIso_natural D₁ D e e' h hhi hhj) (Φ Q y)).symm
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hQ]
  rw [show V.tensorIso D (V.act h y) = _ from
    LinearMap.congr_fun (V.tensorIso_natural D₁ D e e' h hhi hhj) y]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  generalize V.tensorIso D₁ y = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp [conjIso, LinearEquiv.arrowCongr_apply]

variable {Φ} in
/-- If a family keeps disjoint unions, two carried intertwiners joined are a carried intertwiner
of a union of the fillings. -/
theorem exists_carried_union
    (hunion : ∀ (P P' Q : ExtendedFilling S φ)
      (D₀ : XCobordism.DisjointUnion P.toFilling.bare P'.toFilling.bare Q.toFilling.bare)
      (D₁ : P.surface.DisjointUnion P'.surface Q.surface)
      (F : P.toFilling.GraphImage Q.toFilling D₀.i)
      (F' : P'.toFilling.GraphImage Q.toFilling D₀.j),
      (∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m) →
      (∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m) →
      IsCompl (Set.range F.index) (Set.range F'.index) →
      Q.weight = P.weight + P'.weight →
      ∀ y, H.tensorIso D₁ (Φ Q y) = TensorProduct.map (Φ P) (Φ P') (V.tensorIso D₁ y))
    (D : M.DisjointUnion N L) (P : ExtendedFilling S φ) (e : P.surface.Iso M)
    (P' : ExtendedFilling S φ) (e' : P'.surface.Iso N) :
    ∃ (Q : ExtendedFilling S φ) (h : Q.surface.Iso L),
      unionHom Φ D (⟨_, conjIso_mem P e⟩ ⊗ₜ ⟨_, conjIso_mem P' e'⟩) = conjIso V H h (Φ Q) := by
  obtain ⟨Q, D₀, D₁, F, F', hi, hj, hc, hw⟩ := exists_extendedFilling_sum P P'
  obtain ⟨h, hhi, hhj⟩ := exists_iso_of_unions D₁ D e e'
  exact ⟨Q, h, unionHom_eq_conjIso D e e' h hhi hhj (hunion P P' Q D₀ D₁ F F' hi hj hc hw)⟩

variable [RightRigidCategory C] [PivotalCategoryB C] {D' : k} {Φ}
  (hΦ : IsIntertwiningFamily V H D' Φ)
include hΦ

/-- The joined intertwiners of two fillings are the intertwiner of their union. -/
theorem IsIntertwiningFamily.exists_union (D : M.DisjointUnion N L) (P : ExtendedFilling S φ)
    (e : P.surface.Iso M) (P' : ExtendedFilling S φ) (e' : P'.surface.Iso N) :
    ∃ (Q : ExtendedFilling S φ) (h : Q.surface.Iso L),
      unionHom Φ D (⟨_, conjIso_mem P e⟩ ⊗ₜ ⟨_, conjIso_mem P' e'⟩) = conjIso V H h (Φ Q) :=
  exists_carried_union hΦ.union D P e P' e'

/-- Joined intertwiners are intertwiners of the union. -/
theorem IsIntertwiningFamily.range_unionHom_le (D : M.DisjointUnion N L) :
    LinearMap.range (unionHom Φ D) ≤ intertwiners Φ L := by
  have h : (intertwiners Φ L).mkQ ∘ₗ unionHom Φ D = 0 := by
    refine TensorProduct.ext (intertwiners_hom_ext fun P e => intertwiners_hom_ext fun P' e' => ?_)
    obtain ⟨Q, h, he⟩ := hΦ.exists_union D P e P' e'
    exact (Submodule.Quotient.mk_eq_zero _).2
      ((congrArg (· ∈ intertwiners Φ L) he).mpr (conjIso_mem Q h))
  rintro _ ⟨t, rfl⟩
  exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun h t)

/-- **Slices of intertwiners of a disjoint union are intertwiners.** -/
theorem IsIntertwiningFamily.slice_mem (D : M.DisjointUnion N L) {T : V.space L →ₗ[k] H.space L}
    (hT : T ∈ intertwiners Φ L) (y : V.space N) (ξ : Module.Dual k (H.space N)) :
    (TensorProduct.rid k (H.space M)).toLinearMap ∘ₗ TensorProduct.map LinearMap.id ξ ∘ₗ
      unionArrow V H D T ∘ₗ (TensorProduct.mk k (V.space M) (V.space N)).flip y ∈
        intertwiners Φ M := by
  -- it is linear in the map and in the functional
  let sl : Module.Dual k (H.space N) →ₗ[k] (V.space L →ₗ[k] H.space L) →ₗ[k]
      (V.space M →ₗ[k] H.space M) :=
    LinearMap.mk₂ k (fun ξ T => (TensorProduct.rid k (H.space M)).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id ξ ∘ₗ unionArrow V H D T ∘ₗ
        (TensorProduct.mk k (V.space M) (V.space N)).flip y)
      (fun _ _ _ => by simp [TensorProduct.map_add_right, LinearMap.comp_add, LinearMap.add_comp])
      (fun _ _ _ => by simp [TensorProduct.map_smul_right, LinearMap.comp_smul, LinearMap.smul_comp])
      (fun _ _ _ => by simp [LinearMap.comp_add, LinearMap.add_comp])
      fun _ _ _ => by simp [LinearMap.comp_smul, LinearMap.smul_comp]
  show sl ξ T ∈ intertwiners Φ M
  refine intertwiners_le (R := (intertwiners Φ M).comap (sl ξ)) (fun P e => ?_) hT
  show sl.flip (conjIso V H e (Φ P)) ξ ∈ intertwiners Φ M
  suffices h : ⊤ ≤ (intertwiners Φ M).comap (sl.flip (conjIso V H e (Φ P))) from
    h Submodule.mem_top
  rw [← span_capPair_eq_top H N, iSup_le_iff]
  rintro n _ ⟨z, rfl⟩
  suffices h : ⊤ ≤ ((intertwiners Φ M).comap (sl.flip (conjIso V H e (Φ P)))).comap
      (capPair H N n) from h (Submodule.mem_top (x := z))
  rw [← hΦ.span_eq_top (revSurface N), Submodule.span_le]
  rintro _ ⟨P', e', y', rfl⟩
  -- contract with the filling `P'` of the reverse of `N`
  obtain ⟨D₂, h₁, h₂, h₃⟩ := exists_union_assoc D
    (unionData N (revSurface N) (FieldTheoryResults.HQFTUnique.capUnion N.toXManifold))
    (sumW₀ (cylW M 0) (capW N n))
  obtain ⟨j, hj⟩ := exists_contractIso M N n
  obtain ⟨Q, h, hQ⟩ := hΦ.exists_union D₂ P e P' e'
  obtain ⟨Q', a, hglued⟩ := exists_isGlued Q (contractW M N n) h
  let R := conjIso V H (isoSymm j) (conjIso V H (isoSymm a) (Φ Q'))
  have hR : R ∈ intertwiners Φ M := by
    show conjIso V H (isoSymm j) _ ∈ _
    rw [← conjIso_isoTrans]
    exact conjIso_mem Q' _
  let w := V.act e' y'
  have key : ∀ l : V.space L,
      TensorProduct.rid k (H.space M) (TensorProduct.map LinearMap.id
        (capPair H N n (H.act e' (Φ P' y'))) (H.tensorIso D (conjIso V H e (Φ P) l))) =
      R (TensorProduct.rid k (V.space M)
        (TensorProduct.map LinearMap.id (capPair V N n w) (V.tensorIso D l))) := by
    intro l
    rw [← act_τ_contract V D n D₂ h₁ h₂ h₃ j hj l w,
      ← act_τ_contract H D n D₂ h₁ h₂ h₃ j hj]
    have hu : conjIso V H h (Φ Q) ((V.tensorIso D₂).symm (l ⊗ₜ w)) =
        (H.tensorIso D₂).symm (conjIso V H e (Φ P) l ⊗ₜ H.act e' (Φ P' y')) := by
      rw [← hQ]
      refine ((H.tensorIso D₂).eq_symm_apply).2 ?_
      rw [tensorIso_unionHom, LinearEquiv.apply_symm_apply, TensorProduct.map_tmul]
      simp [w, conjIso, LinearEquiv.arrowCongr_apply]
    have hi := hΦ.transfer_intertwines (contractW M N n) ⟨_, conjIso_mem Q h⟩
      ((V.tensorIso D₂).symm (l ⊗ₜ w))
    rw [hΦ.transfer_apply hglued] at hi
    simp only [← hu]
    refine (congrArg (H.act j).symm hi.symm).trans ?_
    simp [R, conjIso, LinearEquiv.arrowCongr_apply, act_isoSymm]
  show sl (capPair H N n (H.act e' (Φ P' y'))) (conjIso V H e (Φ P)) ∈ intertwiners Φ M
  have : sl (capPair H N n (H.act e' (Φ P' y'))) (conjIso V H e (Φ P)) =
      capPair V N n w y • R := by
    refine LinearMap.ext fun a => (key ((V.tensorIso D).symm (a ⊗ₜ y))).trans ?_
    simp
  rw [this]
  exact Submodule.smul_mem _ _ hR

/-- **The intertwiners of a disjoint union are those joined from the pieces.** -/
theorem IsIntertwiningFamily.range_unionHom (D : M.DisjointUnion N L) :
    LinearMap.range (unionHom Φ D) = intertwiners Φ L := by
  refine le_antisymm (hΦ.range_unionHom_le D) fun T hT => ?_
  have := V.finite M
  have := V.finite N
  have := H.finite M
  have := H.finite N
  obtain ⟨t, ht⟩ := mem_range_homTensor (intertwiners Φ M) (intertwiners Φ N)
    (unionArrow V H D T) (fun y ξ => hΦ.slice_mem D hT y ξ) fun a η => by
      refine (congrArg (· ∈ intertwiners Φ N) (LinearMap.ext fun b => ?_)).mp
        (hΦ.slice_mem (swapUnion D) hT a η)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, unionArrow,
        LinearEquiv.arrowCongr_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
      have hsV : (V.tensorIso (swapUnion D)).symm (b ⊗ₜ a) = (V.tensorIso D).symm (a ⊗ₜ b) := by
        refine (LinearEquiv.symm_apply_eq _).2 (Eq.symm ?_)
        exact (LinearMap.congr_fun (V.tensorIso_swap D (swapUnion D) (fun _ => rfl) fun _ => rfl)
          ((V.tensorIso D).symm (a ⊗ₜ b))).trans (by simp)
      rw [hsV, show ∀ v, H.tensorIso (swapUnion D) v = _ from fun v => LinearMap.congr_fun
        (H.tensorIso_swap D (swapUnion D) (fun _ => rfl) fun _ => rfl) v]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      generalize H.tensorIso D (T ((V.tensorIso D).symm (a ⊗ₜ b))) = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | tmul p q => simp
  exact ⟨t, (congrArg (unionArrow V H D).symm ht).trans ((unionArrow V H D).symm_apply_apply T)⟩

/-- The identification of the intertwiners of a disjoint union with the tensor product. -/
def IsIntertwiningFamily.unionEquiv (D : M.DisjointUnion N L) :
    intertwiners Φ L ≃ₗ[k] intertwiners Φ M ⊗[k] intertwiners Φ N :=
  ((LinearEquiv.ofInjective _ (injective_unionHom Φ D)).trans
    (LinearEquiv.ofEq _ _ (hΦ.range_unionHom D))).symm

/-- The identification undoes joining. -/
theorem IsIntertwiningFamily.unionHom_unionEquiv (D : M.DisjointUnion N L)
    (T : intertwiners Φ L) : unionHom Φ D (hΦ.unionEquiv D T) = T := by
  obtain ⟨t, rfl⟩ := (hΦ.unionEquiv D).symm.surjective T
  rw [LinearEquiv.apply_symm_apply]
  rfl

end ShortProofs.SurgeryHQFT

end
