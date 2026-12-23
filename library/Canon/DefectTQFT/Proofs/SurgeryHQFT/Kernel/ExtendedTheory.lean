/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Kernel.ExtendedKernel
import Canon.Bridge.Proofs.BHMV.LagrangianExists

/-!
# The theories of a kernel on extended X-surfaces

The spaces and maps of a kernel form a homotopy quantum field theory with gluing anomaly.  If the
laws of the kernel need no condition on Lagrangian subspaces and weights, a choice of a Lagrangian
subspace for every X-surface gives a homotopy quantum field theory without extension data, and
forgetting the extension data in it gives an isomorphic theory.

## Main definitions

* `DefectTQFT.SurgeryHQFT.ExtendedKernel.toExtendedHQFT`: the theory with gluing anomaly.
* `DefectTQFT.SurgeryHQFT.ExtendedKernel.toHQFT`: the theory without extension data.

## Main statements

* `DefectTQFT.SurgeryHQFT.ExtendedKernel.ofHQFT_toHQFT_isIsomorphic`: they are isomorphic.
* `DefectTQFT.SurgeryHQFT.ExtendedKernel.toExtendedHQFT_closed_value`,
  `DefectTQFT.SurgeryHQFT.ExtendedKernel.toHQFT_closed_value`: values of closed cobordisms.
-/

open scoped Manifold ContDiff TensorProduct
open AlgebraicTopology HQFT

universe v w s

noncomputable section

namespace DefectTQFT.SurgeryHQFT.ExtendedKernel

variable {X : Type v} [TopologicalSpace X] {x : X} {K : Type w} [Field K]
  (Z : ExtendedKernel.{v, w, s} X x K) {M N L : ExtendedXSurface X x}

/-- The inclusion of the tensor product of two spaces. -/
def pairIncl (M N : ExtendedXSurface X x) :
    Z.space M ⊗[K] Z.space N →ₗ[K] Z.Space (Z.mark M) ⊗[K] Z.Space (Z.mark N) :=
  TensorProduct.map (Z.space M).subtype (Z.space N).subtype

/-- The projection to the tensor product of two spaces. -/
def pairProj (M N : ExtendedXSurface X x) :
    Z.Space (Z.mark M) ⊗[K] Z.Space (Z.mark N) →ₗ[K] Z.space M ⊗[K] Z.space N :=
  TensorProduct.map (Z.proj M) (Z.proj N)

/-- The projection undoes the inclusion. -/
theorem pairProj_pairIncl (z : Z.space M ⊗[K] Z.space N) :
    Z.pairProj M N (Z.pairIncl M N z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp [pairProj, pairIncl, proj_coe]

/-- The inclusion is injective. -/
theorem pairIncl_injective (M N : ExtendedXSurface X x) : Function.Injective (Z.pairIncl M N) :=
  Function.LeftInverse.injective Z.pairProj_pairIncl

/-- The inclusion after the projection is the pair of the idempotents. -/
theorem pairIncl_pairProj (z : Z.Space (Z.mark M) ⊗[K] Z.Space (Z.mark N)) :
    Z.pairIncl M N (Z.pairProj M N z) = TensorProduct.map (Z.idem M) (Z.idem N) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => rfl

variable (D : M.toXManifold.DisjointUnion N.toXManifold L.toXManifold)
  (hD : Z.free ∨ IsDirectSum M N L D)

/-- The mark of a disjoint union made of the chosen marks of the pieces. -/
abbrev unionMark : Z.Mark L :=
  Z.union D hD (Z.mark M) (Z.mark N)

/-- A vector of a disjoint union in the tensor product of the spaces of the pieces. -/
def split : Z.Space (Z.mark L) →ₗ[K] Z.Space (Z.mark M) ⊗[K] Z.Space (Z.mark N) :=
  (Z.unionEquiv D hD _ _).toLinearMap ∘ₗ
    Z.act (XManifold.XHomeomorph.refl L.toXManifold) (Z.mark L) (Z.unionMark D hD)

/-- The pair of the idempotents fixes the image of a union. -/
theorem map_idem_split (y : Z.Space (Z.mark L)) :
    TensorProduct.map (Z.idem M) (Z.idem N) (Z.split D hD y) = Z.split D hD y := by
  have h := LinearMap.congr_fun (Z.act_union D hD D hD (XManifold.XHomeomorph.refl M.toXManifold)
    (XManifold.XHomeomorph.refl N.toXManifold) (XManifold.XHomeomorph.refl L.toXManifold)
    (fun _ => rfl) (fun _ => rfl) (Z.admissible_refl M) (Z.admissible_refl N) (Z.admissible_refl L)
    (Z.mark M) (Z.mark N) (Z.mark M) (Z.mark N))
    (Z.act (XManifold.XHomeomorph.refl L.toXManifold) (Z.mark L) (Z.unionMark D hD) y)
  refine h.symm.trans ?_
  exact congrArg (Z.unionEquiv D hD _ _)
    (Z.act_act_refl _ (Z.admissible_refl L) _ _ _ _)

/-- The identification of the space of a disjoint union with the tensor product. -/
def tensorEquiv : Z.space L ≃ₗ[K] Z.space M ⊗[K] Z.space N :=
  LinearEquiv.ofLinearMap (Z.pairProj M N ∘ₗ Z.split D hD ∘ₗ (Z.space L).subtype)
    (Z.proj L ∘ₗ Z.act (XManifold.XHomeomorph.refl L.toXManifold) (Z.unionMark D hD) (Z.mark L) ∘ₗ
      (Z.unionEquiv D hD _ _).symm.toLinearMap ∘ₗ Z.pairIncl M N)
    (LinearMap.ext fun z => Z.pairIncl_injective M N <| by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_coe]
      rw [Z.pairIncl_pairProj, Z.map_idem_split D hD]
      show Z.unionEquiv D hD _ _ (Z.act _ _ _ (Z.idem L (Z.act _ _ _ _))) = _
      rw [idem, Z.refl_act_act _ (Z.admissible_refl L), Z.refl_act_act _ (Z.admissible_refl L)]
      have h := LinearMap.congr_fun (Z.act_union D hD D hD
        (XManifold.XHomeomorph.refl M.toXManifold) (XManifold.XHomeomorph.refl N.toXManifold)
        (XManifold.XHomeomorph.refl L.toXManifold) (fun _ => rfl) (fun _ => rfl)
        (Z.admissible_refl M) (Z.admissible_refl N) (Z.admissible_refl L)
        (Z.mark M) (Z.mark N) (Z.mark M) (Z.mark N))
        ((Z.unionEquiv D hD _ _).symm (Z.pairIncl M N z))
      refine h.trans ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      exact ((Z.pairIncl_pairProj _).symm.trans
        (congrArg (Z.pairIncl M N) (Z.pairProj_pairIncl z))))
    (LinearMap.ext fun y => Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_coe]
      rw [Z.pairIncl_pairProj, Z.map_idem_split D hD]
      change Z.idem L (Z.act _ _ _ ((Z.unionEquiv D hD _ _).symm
        (Z.unionEquiv D hD _ _ (Z.act _ _ _ (y : Z.Space (Z.mark L)))))) = _
      rw [LinearEquiv.symm_apply_apply, idem, Z.refl_act_act _ (Z.admissible_refl L),
        Z.refl_act_act _ (Z.admissible_refl L)]
      exact Z.idem_coe y)

/-- The identification of the space of a disjoint union, in the spaces of the chosen marks. -/
theorem pairIncl_tensorEquiv (y : Z.space L) :
    Z.pairIncl M N (Z.tensorEquiv D hD y) = Z.split D hD y :=
  (Z.pairIncl_pairProj _).trans (Z.map_idem_split D hD y)

/-- The identification is natural. -/
theorem tensorEquiv_natural {M' N' L' : ExtendedXSurface X x}
    (D' : M'.toXManifold.DisjointUnion N'.toXManifold L'.toXManifold)
    (hD' : Z.free ∨ IsDirectSum M' N' L' D') (f : M.toXManifold.XHomeomorph M'.toXManifold)
    (g : N.toXManifold.XHomeomorph N'.toXManifold) (h : L.toXManifold.XHomeomorph L'.toXManifold)
    (hi : ∀ a, h.toDiffeomorph (D.i a) = D'.i (f.toDiffeomorph a))
    (hj : ∀ b, h.toDiffeomorph (D.j b) = D'.j (g.toDiffeomorph b))
    (hf : Z.free ∨ RespectsLagrangian M M' f) (hg : Z.free ∨ RespectsLagrangian N N' g)
    (hh : Z.free ∨ RespectsLagrangian L L' h) :
    (Z.tensorEquiv D' hD').toLinearMap ∘ₗ (Z.spaceEquiv h hh).toLinearMap =
      TensorProduct.map (Z.spaceEquiv f hf).toLinearMap (Z.spaceEquiv g hg).toLinearMap ∘ₗ
        (Z.tensorEquiv D hD).toLinearMap := by
  refine LinearMap.ext fun y => Z.pairIncl_injective M' N' ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [Z.pairIncl_tensorEquiv]
  have hleft : Z.pairIncl M' N' ∘ₗ
      TensorProduct.map (Z.spaceEquiv f hf).toLinearMap (Z.spaceEquiv g hg).toLinearMap =
        TensorProduct.map (Z.act f (Z.mark M) (Z.mark M')) (Z.act g (Z.mark N) (Z.mark N')) ∘ₗ
          Z.pairIncl M N :=
    TensorProduct.ext' fun a b => by
      simp [pairIncl, coe_spaceEquiv]
  refine Eq.trans ?_ (LinearMap.congr_fun hleft _).symm
  rw [LinearMap.comp_apply, Z.pairIncl_tensorEquiv, Z.coe_spaceEquiv]
  refine Eq.trans ?_ (LinearMap.congr_fun
    (Z.act_union D hD D' hD' f g h hi hj hf hg hh _ _ _ _) _)
  exact congrArg (Z.unionEquiv D' hD' _ _) ((Z.refl_act_act h hh _ _ _ _).trans
    (Z.act_act_refl h hh _ _ _ _).symm)

/-- The identification with the pieces exchanged. -/
theorem tensorEquiv_swap (D' : N.toXManifold.DisjointUnion M.toXManifold L.toXManifold)
    (hD' : Z.free ∨ IsDirectSum N M L D') (hi : ∀ b, D'.i b = D.j b) (hj : ∀ a, D'.j a = D.i a) :
    (Z.tensorEquiv D' hD').toLinearMap =
      (TensorProduct.comm K (Z.space M) (Z.space N)).toLinearMap ∘ₗ
        (Z.tensorEquiv D hD).toLinearMap := by
  refine LinearMap.ext fun y => Z.pairIncl_injective N M ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [Z.pairIncl_tensorEquiv]
  have hright : ∀ z, Z.pairIncl N M (TensorProduct.comm K (Z.space M) (Z.space N) z) =
      TensorProduct.comm K (Z.Space (Z.mark M)) (Z.Space (Z.mark N)) (Z.pairIncl M N z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => rfl
  rw [hright, Z.pairIncl_tensorEquiv]
  have h := Z.act_swap D hD D' hD' hi hj (Z.mark M) (Z.mark N)
    (Z.act (XManifold.XHomeomorph.refl L.toXManifold) (Z.mark L) (Z.unionMark D hD) y)
  rw [Z.refl_act_act _ (Z.admissible_refl L), Z.refl_act_act _ (Z.admissible_refl L)] at h
  exact h

/-- The identifications are associative. -/
theorem tensorEquiv_assoc {M N P MN NP L : ExtendedXSurface X x}
    (D₁ : M.toXManifold.DisjointUnion N.toXManifold MN.toXManifold)
    (hD₁ : Z.free ∨ IsDirectSum M N MN D₁)
    (D₂ : MN.toXManifold.DisjointUnion P.toXManifold L.toXManifold)
    (hD₂ : Z.free ∨ IsDirectSum MN P L D₂)
    (E₁ : N.toXManifold.DisjointUnion P.toXManifold NP.toXManifold)
    (hE₁ : Z.free ∨ IsDirectSum N P NP E₁)
    (E₂ : M.toXManifold.DisjointUnion NP.toXManifold L.toXManifold)
    (hE₂ : Z.free ∨ IsDirectSum M NP L E₂)
    (h₁ : ∀ a, D₂.i (D₁.i a) = E₂.i a) (h₂ : ∀ b, D₂.i (D₁.j b) = E₂.j (E₁.i b))
    (h₃ : ∀ c, D₂.j c = E₂.j (E₁.j c)) :
    (TensorProduct.assoc K (Z.space M) (Z.space N) (Z.space P)).toLinearMap ∘ₗ
        TensorProduct.map (Z.tensorEquiv D₁ hD₁).toLinearMap LinearMap.id ∘ₗ
          (Z.tensorEquiv D₂ hD₂).toLinearMap =
      TensorProduct.map LinearMap.id (Z.tensorEquiv E₁ hE₁).toLinearMap ∘ₗ
        (Z.tensorEquiv E₂ hE₂).toLinearMap := by
  refine LinearMap.ext fun y => Function.LeftInverse.injective
    (g := TensorProduct.map (Z.proj M) (Z.pairProj N P))
    (f := TensorProduct.map (Z.space M).subtype (Z.pairIncl N P)) (fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a b => simp [pairProj_pairIncl, proj_coe]) ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  have hl : ∀ z : Z.space MN ⊗[K] Z.space P,
      TensorProduct.map (Z.space M).subtype (Z.pairIncl N P)
          (TensorProduct.assoc K (Z.space M) (Z.space N) (Z.space P)
            (TensorProduct.map (Z.tensorEquiv D₁ hD₁).toLinearMap LinearMap.id z)) =
        TensorProduct.assoc K (Z.Space (Z.mark M)) (Z.Space (Z.mark N)) (Z.Space (Z.mark P))
          (TensorProduct.map (Z.split D₁ hD₁) LinearMap.id (Z.pairIncl MN P z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe, pairIncl,
        Submodule.coe_subtype]
      rw [← Z.pairIncl_tensorEquiv D₁ hD₁ a]
      generalize Z.tensorEquiv D₁ hD₁ a = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a a' ha ha' => simp only [map_add, TensorProduct.add_tmul, ha, ha']
      | tmul a a' => simp [pairIncl]
  have hr : ∀ z : Z.space M ⊗[K] Z.space NP,
      TensorProduct.map (Z.space M).subtype (Z.pairIncl N P)
          (TensorProduct.map LinearMap.id (Z.tensorEquiv E₁ hE₁).toLinearMap z) =
        TensorProduct.map LinearMap.id (Z.split E₁ hE₁) (Z.pairIncl M NP z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      simp only [pairIncl, TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe]
      exact congrArg (_ ⊗ₜ[K] ·) (Z.pairIncl_tensorEquiv E₁ hE₁ b)
  rw [hl, hr, Z.pairIncl_tensorEquiv, Z.pairIncl_tensorEquiv]
  let rM := XManifold.XHomeomorph.refl M.toXManifold
  let rN := XManifold.XHomeomorph.refl N.toXManifold
  let rP := XManifold.XHomeomorph.refl P.toXManifold
  let rL := XManifold.XHomeomorph.refl L.toXManifold
  have hu : ∀ (t : Z.Mark MN),
      TensorProduct.map (Z.act (XManifold.XHomeomorph.refl MN.toXManifold) (Z.mark MN) t) (Z.idem P)
          (Z.split D₂ hD₂ y) =
        Z.unionEquiv D₂ hD₂ t (Z.mark P) (Z.act rL (Z.mark L) _ y) := fun t =>
    (LinearMap.congr_fun (Z.act_union D₂ hD₂ D₂ hD₂ _ rP rL (fun _ => rfl) (fun _ => rfl)
      (Z.admissible_refl MN) (Z.admissible_refl P) (Z.admissible_refl L) _ _ _ _) _).symm.trans
      (congrArg (Z.unionEquiv D₂ hD₂ t (Z.mark P))
        (Z.act_act_refl _ (Z.admissible_refl L) _ _ _ _))
  have hv : ∀ (t : Z.Mark NP),
      TensorProduct.map (Z.idem M) (Z.act (XManifold.XHomeomorph.refl NP.toXManifold) (Z.mark NP) t)
          (Z.split E₂ hE₂ y) =
        Z.unionEquiv E₂ hE₂ (Z.mark M) t (Z.act rL (Z.mark L) _ y) := fun t =>
    (LinearMap.congr_fun (Z.act_union E₂ hE₂ E₂ hE₂ rM _ rL (fun _ => rfl) (fun _ => rfl)
      (Z.admissible_refl M) (Z.admissible_refl NP) (Z.admissible_refl L) _ _ _ _) _).symm.trans
      (congrArg (Z.unionEquiv E₂ hE₂ (Z.mark M) t)
        (Z.act_act_refl _ (Z.admissible_refl L) _ _ _ _))
  have h := Z.act_assoc D₁ hD₁ D₂ hD₂ E₁ hE₁ E₂ hE₂ h₁ h₂ h₃ (Z.mark M) (Z.mark N) (Z.mark P)
    (Z.act rL (Z.mark L) (Z.union D₂ hD₂ (Z.unionMark D₁ hD₁) (Z.mark P)) y)
  have ha : ∀ c : Z.Mark L, Z.act rL _ c
      (Z.act rL (Z.mark L) (Z.union D₂ hD₂ (Z.unionMark D₁ hD₁) (Z.mark P)) y) =
        Z.act rL (Z.mark L) c y := fun c => Z.act_act_refl rL (Z.admissible_refl L) _ _ _ _
  rw [unionMark] at ha
  simp only [unionMark] at h
  rw [ha, ha] at h
  rw [← hu, ← hv] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · refine congrArg _ ?_
    conv_lhs => rw [← Z.map_idem_split D₂ hD₂]
    simp only [TensorProduct.map_map]
    refine LinearMap.congr_fun (congrArg₂ TensorProduct.map ?_ ?_) _
    · refine LinearMap.ext fun t => ?_
      simp only [split, LinearMap.comp_apply, LinearEquiv.coe_coe]
      exact congrArg _ (Z.act_act_refl _ (Z.admissible_refl MN) _ _ _ _)
    · rfl
  · conv_rhs => rw [← Z.map_idem_split E₂ hE₂]
    simp only [TensorProduct.map_map]
    refine LinearMap.congr_fun (congrArg₂ TensorProduct.map ?_ ?_) _
    · rfl
    · refine LinearMap.ext fun t => ?_
      simp only [split, LinearMap.comp_apply, LinearEquiv.coe_coe]
      exact congrArg _ (Z.act_act_refl _ (Z.admissible_refl NP) _ _ _ _).symm

omit D hD

/-- The idempotent of an empty extended X-surface is the identity. -/
theorem idem_of_isEmpty (h : IsEmpty M.toXManifold.M) (y : Z.Space (Z.mark M)) : Z.idem M y = y :=
  (Z.unit h (Z.mark M)).injective (Z.act_empty h h _ _ _ y)

/-- The space of an empty extended X-surface is the line. -/
def unitEquiv (h : IsEmpty M.toXManifold.M) : Z.space M ≃ₗ[K] K :=
  (LinearEquiv.ofTop (Z.space M) (Submodule.eq_top_iff'.2 fun y => ⟨y, Z.idem_of_isEmpty h y⟩)).trans
    (Z.unit h (Z.mark M))

/-- The unit on the space of an empty extended X-surface is that of the chosen mark. -/
theorem unitEquiv_apply (h : IsEmpty M.toXManifold.M) (y : Z.space M) :
    Z.unitEquiv h y = Z.unit h (Z.mark M) y :=
  rfl

/-- An empty second piece undoes the inclusion of the first. -/
theorem tensorEquiv_unit_right (D : M.toXManifold.DisjointUnion N.toXManifold L.toXManifold)
    (hD : Z.free ∨ IsDirectSum M N L D) (hN : IsEmpty N.toXManifold.M)
    (e : M.toXManifold.XHomeomorph L.toXManifold) (he : ∀ a, e.toDiffeomorph a = D.i a)
    (hr : Z.free ∨ RespectsLagrangian M L e) :
    (TensorProduct.rid K (Z.space M)).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (Z.unitEquiv hN).toLinearMap ∘ₗ
          (Z.tensorEquiv D hD).toLinearMap =
      (Z.spaceEquiv e hr).symm.toLinearMap := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨z, rfl⟩ := (Z.spaceEquiv e hr).surjective y
  have hz : Z.tensorEquiv D hD (Z.spaceEquiv e hr z) = z ⊗ₜ (Z.unitEquiv hN).symm 1 := by
    refine Z.pairIncl_injective M N ?_
    rw [Z.pairIncl_tensorEquiv, Z.coe_spaceEquiv]
    refine (congrArg (Z.unionEquiv D hD _ _) (Z.refl_act_act e hr _ _ _ _)).trans ?_
    refine (Z.act_union_empty D hD hN e he hr _ _ _).trans ?_
    have h₁ : (Z.unit hN (Z.mark N)).symm 1 =
        ((Z.unitEquiv hN).symm 1 : Z.Space (Z.mark N)) := by
      rw [LinearEquiv.symm_apply_eq, ← Z.unitEquiv_apply hN, LinearEquiv.apply_symm_apply]
    rw [h₁]
    exact congrArg (· ⊗ₜ[K] _) (Z.idem_coe z)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [hz, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, one_smul]

/-- An empty first piece undoes the inclusion of the second. -/
theorem tensorEquiv_unit_left (D : M.toXManifold.DisjointUnion N.toXManifold L.toXManifold)
    (hD : Z.free ∨ IsDirectSum M N L D) (hM : IsEmpty M.toXManifold.M)
    (e : N.toXManifold.XHomeomorph L.toXManifold) (he : ∀ a, e.toDiffeomorph a = D.j a)
    (hr : Z.free ∨ RespectsLagrangian N L e) :
    (TensorProduct.lid K (Z.space N)).toLinearMap ∘ₗ
        TensorProduct.map (Z.unitEquiv hM).toLinearMap LinearMap.id ∘ₗ
          (Z.tensorEquiv D hD).toLinearMap =
      (Z.spaceEquiv e hr).symm.toLinearMap := by
  rw [← Z.tensorEquiv_unit_right D.symm (hD.imp_right IsDirectSum.symm) hM e he hr,
    Z.tensorEquiv_swap D hD D.symm (hD.imp_right IsDirectSum.symm) (fun _ => rfl) (fun _ => rfl)]
  refine LinearMap.ext fun y => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  generalize Z.tensorEquiv D hD y = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp

/-- The map of a disjoint union of weighted X-cobordisms is the tensor product of the maps. -/
theorem cobordismMap_union {W₁ W₂ W : WeightedXCobordism X x}
    (D : W₁.toXCobordism.DisjointUnion W₂.toXCobordism W.toXCobordism)
    (h₀ : Z.free ∨ IsDirectSum W₁.base₀ W₂.base₀ W.base₀ D.base₀)
    (h₁ : Z.free ∨ IsDirectSum W₁.base₁ W₂.base₁ W.base₁ D.base₁)
    (hw : Z.free ∨ W.weight = W₁.weight + W₂.weight) :
    (Z.tensorEquiv (M := W₁.base₁) (N := W₂.base₁) (L := W.base₁) D.base₁ h₁).toLinearMap ∘ₗ
        Z.cobordismMap W =
      TensorProduct.map (Z.cobordismMap W₁) (Z.cobordismMap W₂) ∘ₗ
        (Z.tensorEquiv (M := W₁.base₀) (N := W₂.base₀) (L := W.base₀) D.base₀ h₀).toLinearMap := by
  refine LinearMap.ext fun y => Z.pairIncl_injective W₁.base₁ W₂.base₁ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  erw [Z.pairIncl_tensorEquiv, Z.coe_cobordismMap W]
  have hleft : Z.pairIncl W₁.base₁ W₂.base₁ ∘ₗ
      TensorProduct.map (Z.cobordismMap W₁) (Z.cobordismMap W₂) =
        TensorProduct.map (Z.mat W₁ (Z.mark W₁.base₀) (Z.mark W₁.base₁))
          (Z.mat W₂ (Z.mark W₂.base₀) (Z.mark W₂.base₁)) ∘ₗ Z.pairIncl W₁.base₀ W₂.base₀ :=
    TensorProduct.ext' fun a b => by
      simp only [pairIncl, LinearMap.comp_apply, TensorProduct.map_tmul, Submodule.coe_subtype,
        coe_cobordismMap]
  refine Eq.trans ?_ (LinearMap.congr_fun hleft _).symm
  refine Eq.trans ?_ (congrArg (TensorProduct.map (Z.mat W₁ (Z.mark W₁.base₀) (Z.mark W₁.base₁))
    (Z.mat W₂ (Z.mark W₂.base₀) (Z.mark W₂.base₁)))
    (Z.pairIncl_tensorEquiv (M := W₁.base₀) (N := W₂.base₀) (L := W.base₀) D.base₀ h₀ y)).symm
  refine Eq.trans ?_ (LinearMap.congr_fun (Z.mat_union D h₀ h₁ hw _ _ _ _) _)
  exact congrArg (Z.unionEquiv (M := W₁.base₁) (N := W₂.base₁) (L := W.base₁) D.base₁ h₁ _ _)
    (Z.refl_mat W _ _ _ _ _).symm

/-- The theory with gluing anomaly of a kernel. -/
def toExtendedHQFT : ExtendedHQFT X x K where
  space M := ModuleCat.of K (Z.space M)
  act f := Z.spaceEquiv f.toXHomeomorph (Or.inr f.map_lagrangian)
  τ W := Z.cobordismMap W
  finite M := inferInstanceAs (Module.Finite K (Z.space M))
  act_comp _ _ _ hh := Z.spaceEquiv_trans _ _ _ hh _ _ _
  act_isotopic _ _ hfg := Z.spaceEquiv_isotopic _ _ hfg _ _
  tensorIso D := Z.tensorEquiv D.toDisjointUnion (Or.inr D.lagrangian_eq)
  tensorIso_natural _ _ _ _ _ hi hj := Z.tensorEquiv_natural _ _ _ _ _ _ _ hi hj _ _ _
  tensorIso_swap _ _ hi hj := Z.tensorEquiv_swap _ _ _ _ hi hj
  tensorIso_assoc _ _ _ _ h₁ h₂ h₃ := Z.tensorEquiv_assoc _ _ _ _ _ _ _ _ h₁ h₂ h₃
  unitIso M h := Z.unitEquiv h
  tensorIso_unit_right _ hN _ he := Z.tensorEquiv_unit_right _ _ hN _ he _
  tensorIso_unit_left _ hM _ he := Z.tensorEquiv_unit_left _ _ hM _ he _
  τ_natural F := Z.cobordismMap_natural F.toXHomeomorph (Or.inr F.map_lagrangian₀)
    (Or.inr F.map_lagrangian₁) (Or.inr F.weight_eq)
  τ_disjointUnion D D₀ D₁ h₀ h₁ hw := by
    obtain ⟨D₀, hD₀⟩ := D₀
    obtain ⟨D₁, hD₁⟩ := D₁
    obtain rfl : D₀ = D.base₀ := h₀
    obtain rfl : D₁ = D.base₁ := h₁
    exact Z.cobordismMap_union D (Or.inr hD₀) (Or.inr hD₁) (Or.inr hw)
  τ_gluing f g e₀ e₁ h₀ h₁ hg := by
    obtain ⟨e₀, he₀⟩ := e₀
    obtain ⟨e₁, he₁⟩ := e₁
    obtain rfl : e₀ = g.base₀ := h₀
    obtain rfl : e₁ = g.base₁ := h₁
    exact Z.cobordismMap_gluing f.toXHomeomorph g (Or.inr he₀) (Or.inr he₁)
      (Or.inr f.map_lagrangian) (Or.inr ⟨f.map_lagrangian, hg⟩)
  τ_cylinder C e₀ e₁ h₀ h₁ hw := by
    obtain ⟨e₀, he₀⟩ := e₀
    obtain ⟨e₁, he₁⟩ := e₁
    obtain rfl : e₀ = C.base₀ := h₀
    obtain rfl : e₁ = C.base₁ := h₁
    exact Z.cobordismMap_cylinder C (Or.inr he₀) (Or.inr he₁) (Or.inr hw)
  τ_homotopy W g h₀ h₁ hg e₀ e₁ he₀ he₁ := LinearMap.ext fun y => Subtype.ext <| by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    erw [Z.coe_cobordismMap, Z.coe_spaceEquiv, Z.coe_spaceEquiv, Z.coe_cobordismMap W]
    exact LinearMap.congr_fun (Z.mat_homotopy W g h₀ h₁ hg e₀.toXHomeomorph e₁.toXHomeomorph
      he₀ he₁ _ _ _ _) _

/-- The value of the theory with gluing anomaly on a weighted X-cobordism with empty bases. -/
theorem toExtendedHQFT_closed_value (W : WeightedXCobordism X x)
    (h₀ : IsEmpty W.base₀.toXManifold.M) (h₁ : IsEmpty W.base₁.toXManifold.M)
    (a : Z.Mark W.base₀) (b : Z.Mark W.base₁) :
    Z.toExtendedHQFT.value W h₀ h₁ = Z.unit h₁ b (Z.mat W a b ((Z.unit h₀ a).symm 1)) := by
  change Z.unit h₁ (Z.mark W.base₁)
    (Z.cobordismMap W ((Z.unitEquiv h₀).symm 1) : Z.Space (Z.mark W.base₁)) = _
  rw [Z.coe_cobordismMap W]
  have h : ((Z.unitEquiv h₀).symm 1 : Z.Space (Z.mark W.base₀)) =
      Z.act (XManifold.XHomeomorph.refl W.base₀.toXManifold) a _ ((Z.unit h₀ a).symm 1) := by
    refine (Z.unit h₀ (Z.mark W.base₀)).injective ?_
    rw [Z.act_empty h₀ h₀, LinearEquiv.apply_symm_apply, ← Z.unitEquiv_apply h₀,
      LinearEquiv.apply_symm_apply]
  rw [h, Z.refl_mat W a _ b _, Z.act_empty h₁ h₁]

/-- The Lagrangian subspace chosen on an X-surface. -/
def chosenExtension (M : XManifold.{0} X x 2) : ExtendedXSurface X x :=
  ⟨M, _, (BordismB.ClosedOrientedManifold.exists_isLagrangianB (toClosedSurface M)).choose_spec⟩

/-- An X-cobordism with the chosen Lagrangian subspaces and weight zero. -/
def chosenWeighted (W : XCobordism.{0} X x 2) : WeightedXCobordism X x :=
  ⟨W, (chosenExtension W.xBase₀).lagrangian, (chosenExtension W.xBase₀).isLagrangian,
    (chosenExtension W.xBase₁).lagrangian, (chosenExtension W.xBase₁).isLagrangian, 0⟩

/-- A homotopy of the map rel boundary keeps the map of an X-cobordism with chosen Lagrangian
subspaces. -/
theorem homotopy_chosen (hZ : Z.free) (W : XCobordism.{0} X x 2) (g : C(W.W, X))
    (h₀ : ∀ p ∈ W.base₀.basepoints, g (W.incl₀ p) = x)
    (h₁ : ∀ p ∈ W.base₁.basepoints, g (W.incl₁ p) = x)
    (hg : W.charMap.HomotopicRel g ((𝓡∂ 3).boundary W.W))
    (e₀ : W.xBase₀.XHomeomorph (XCobordism.mk W.toCobordism g h₀ h₁).xBase₀)
    (e₁ : W.xBase₁.XHomeomorph (XCobordism.mk W.toCobordism g h₀ h₁).xBase₁)
    (he₀ : ∀ m, e₀.toDiffeomorph m = m) (he₁ : ∀ m, e₁.toDiffeomorph m = m)
    (y : Z.space (chosenWeighted W).base₀) :
    (Z.cobordismMap (chosenWeighted (XCobordism.mk W.toCobordism g h₀ h₁))
        (Z.spaceEquiv (M := (chosenWeighted W).base₀)
          (N := (chosenWeighted (XCobordism.mk W.toCobordism g h₀ h₁)).base₀) e₀ (Or.inl hZ) y) :
        Z.Space (Z.mark (chosenWeighted (XCobordism.mk W.toCobordism g h₀ h₁)).base₁)) =
      (Z.spaceEquiv (M := (chosenWeighted W).base₁)
          (N := (chosenWeighted (XCobordism.mk W.toCobordism g h₀ h₁)).base₁) e₁ (Or.inl hZ)
        (Z.cobordismMap (chosenWeighted W) y) : Z.Space _) := by
  erw [Z.coe_cobordismMap, Z.coe_spaceEquiv, Z.coe_spaceEquiv, Z.coe_cobordismMap]
  have hmat := fun a b a' b' => LinearMap.congr_fun
    (Z.mat_homotopy (chosenWeighted W) g h₀ h₁ hg e₀ e₁ he₀ he₁ a b a' b')
  have hnat := fun a b a' b' => LinearMap.congr_fun
    (Z.mat_natural (W := WeightedXCobordism.mk (XCobordism.mk W.toCobordism g h₀ h₁)
        (chosenWeighted W).lagrangian₀ (chosenWeighted W).isLagrangian₀
        (chosenWeighted W).lagrangian₁ (chosenWeighted W).isLagrangian₁ 0)
      (W' := chosenWeighted (XCobordism.mk W.toCobordism g h₀ h₁))
      (XCobordism.XHomeomorph.refl (XCobordism.mk W.toCobordism g h₀ h₁))
      (Or.inl hZ) (Or.inl hZ) (Or.inl hZ) a b a' b')
  refine (congrArg (Z.mat _ _ _) (Z.act_act (M := (chosenWeighted W).base₀)
    (N := (WeightedXCobordism.mk (XCobordism.mk W.toCobordism g h₀ h₁)
      (chosenWeighted W).lagrangian₀ (chosenWeighted W).isLagrangian₀
      (chosenWeighted W).lagrangian₁ (chosenWeighted W).isLagrangian₁ 0).base₀)
    (L := (chosenWeighted (XCobordism.mk W.toCobordism g h₀ h₁)).base₀) e₀
    (XManifold.XHomeomorph.refl _) e₀ (fun _ => rfl)
    (Or.inl hZ) (Or.inl hZ) _ (Z.mark _) _ _).symm).trans ?_
  refine (hnat _ (Z.mark _) _ _ _).trans ?_
  refine (congrArg (Z.act _ _ _) (hmat _ (Z.mark _) _ _ _)).trans ?_
  exact Z.act_act (M := (chosenWeighted W).base₁)
    (N := (WeightedXCobordism.mk (XCobordism.mk W.toCobordism g h₀ h₁)
      (chosenWeighted W).lagrangian₀ (chosenWeighted W).isLagrangian₀
      (chosenWeighted W).lagrangian₁ (chosenWeighted W).isLagrangian₁ 0).base₁)
    (L := (chosenWeighted (XCobordism.mk W.toCobordism g h₀ h₁)).base₁) e₁
    (XManifold.XHomeomorph.refl _) e₁ (fun _ => rfl) (Or.inl hZ) (Or.inl hZ) _ _ _ _

/-- The theory without extension data of a kernel whose laws need no conditions. -/
def toHQFT (hZ : Z.free) : HQFT.{0} X x 2 K where
  space M := ModuleCat.of K (Z.space (chosenExtension M))
  act {M N} f := Z.spaceEquiv (M := chosenExtension M) (N := chosenExtension N) f (Or.inl hZ)
  τ W := Z.cobordismMap (chosenWeighted W)
  projective M := inferInstanceAs (Module.Projective K (Z.space (chosenExtension M)))
  finite M := inferInstanceAs (Module.Finite K (Z.space (chosenExtension M)))
  act_comp _ _ _ hh := Z.spaceEquiv_trans _ _ _ hh _ _ _
  act_isotopic _ _ hfg := Z.spaceEquiv_isotopic _ _ hfg _ _
  tensorIso {M N L} D := Z.tensorEquiv (M := chosenExtension M) (N := chosenExtension N)
    (L := chosenExtension L) D (Or.inl hZ)
  tensorIso_natural _ _ _ _ _ hi hj := Z.tensorEquiv_natural _ _ _ _ _ _ _ hi hj _ _ _
  tensorIso_swap _ _ hi hj := Z.tensorEquiv_swap _ _ _ _ hi hj
  tensorIso_assoc _ _ _ _ h₁ h₂ h₃ := Z.tensorEquiv_assoc _ _ _ _ _ _ _ _ h₁ h₂ h₃
  unitIso M h := Z.unitEquiv (M := chosenExtension M) h
  tensorIso_unit_right _ hN _ he := Z.tensorEquiv_unit_right _ _ hN _ he _
  tensorIso_unit_left _ hM _ he := Z.tensorEquiv_unit_left _ _ hM _ he _
  τ_natural {W W'} F := Z.cobordismMap_natural (W := chosenWeighted W) (W' := chosenWeighted W') F
    (Or.inl hZ) (Or.inl hZ) (Or.inl hZ)
  τ_disjointUnion {W₁ W₂ W} D := Z.cobordismMap_union (W₁ := chosenWeighted W₁)
    (W₂ := chosenWeighted W₂) (W := chosenWeighted W) D (Or.inl hZ) (Or.inl hZ) (Or.inl hZ)
  τ_gluing {W₀ W₁ W} f G := Z.cobordismMap_gluing (W₀ := chosenWeighted W₀)
    (W₁ := chosenWeighted W₁) (W := chosenWeighted W) f G (Or.inl hZ) (Or.inl hZ) (Or.inl hZ)
    (Or.inl hZ)
  τ_cylinder {M W} C := Z.cobordismMap_cylinder (M := chosenExtension M) (W := chosenWeighted W) C
    (Or.inl hZ) (Or.inl hZ) (Or.inl hZ)
  τ_homotopy W g h₀ h₁ hg e₀ e₁ he₀ he₁ := LinearMap.ext fun y => Subtype.ext <|
    Z.homotopy_chosen hZ W g h₀ h₁ hg e₀ e₁ he₀ he₁ y

/-- The theory without extension data gives back the theory with gluing anomaly. -/
theorem ofHQFT_toHQFT_isIsomorphic (hZ : Z.free) :
    (ExtendedHQFT.ofHQFT (Z.toHQFT hZ)).IsIsomorphic Z.toExtendedHQFT := by
  refine ⟨fun M => Z.spaceEquiv (M := chosenExtension M.toXManifold) (N := M)
    (XManifold.XHomeomorph.refl M.toXManifold) (Or.inl hZ), fun {M N} f => ?_, fun W => ?_,
    fun {M N L} D => ?_, fun M h => ?_⟩
  · refine congrArg LinearEquiv.toLinearMap
      ((Z.spaceEquiv_trans (M := chosenExtension M.toXManifold) (N := chosenExtension N.toXManifold)
        (L := N) f.toXHomeomorph (XManifold.XHomeomorph.refl N.toXManifold) f.toXHomeomorph
        (fun _ => rfl) (Or.inl hZ) (Or.inl hZ) (Or.inl hZ)).symm.trans
      (Z.spaceEquiv_trans (M := chosenExtension M.toXManifold) (N := M) (L := N)
        (XManifold.XHomeomorph.refl M.toXManifold) f.toXHomeomorph f.toXHomeomorph
        (fun _ => rfl) (Or.inl hZ) (Or.inl hZ) (Or.inl hZ)))
  · exact (Z.cobordismMap_natural (W := chosenWeighted W.toXCobordism) (W' := W)
      (XCobordism.XHomeomorph.refl W.toXCobordism) (Or.inl hZ) (Or.inl hZ) (Or.inl hZ)).symm
  · exact Z.tensorEquiv_natural (M := chosenExtension M.toXManifold)
      (N := chosenExtension N.toXManifold) (L := chosenExtension L.toXManifold)
      D.toDisjointUnion (Or.inl hZ) D.toDisjointUnion (Or.inr D.lagrangian_eq)
      (XManifold.XHomeomorph.refl M.toXManifold) (XManifold.XHomeomorph.refl N.toXManifold)
      (XManifold.XHomeomorph.refl L.toXManifold) (fun _ => rfl) (fun _ => rfl) (Or.inl hZ)
      (Or.inl hZ) (Or.inl hZ)
  · refine LinearMap.ext fun y => ?_
    exact (congrArg (Z.unit h _) (Z.coe_spaceEquiv _ (Or.inl hZ) y)).trans
      (Z.act_empty (M := chosenExtension M.toXManifold) h h _ _ _ _)

/-- The value of the theory without extension data on an X-cobordism with empty bases. -/
theorem toHQFT_closed_value (hZ : Z.free) (W : WeightedXCobordism X x)
    (h₀ : IsEmpty W.base₀.toXManifold.M) (h₁ : IsEmpty W.base₁.toXManifold.M) :
    (Z.toHQFT hZ).unitIso W.toXCobordism.xBase₁ h₁ ((Z.toHQFT hZ).τ W.toXCobordism
        (((Z.toHQFT hZ).unitIso W.toXCobordism.xBase₀ h₀).symm 1)) =
      Z.toExtendedHQFT.value W h₀ h₁ := by
  obtain ⟨ρ, -, hτ, -, hu⟩ := Z.ofHQFT_toHQFT_isIsomorphic hZ
  have h₀' : ρ W.base₀ (((Z.toHQFT hZ).unitIso W.toXCobordism.xBase₀ h₀).symm 1) =
      (Z.toExtendedHQFT.unitIso W.base₀ h₀).symm 1 := by
    rw [LinearEquiv.eq_symm_apply]
    exact (LinearMap.congr_fun (hu W.base₀ h₀) _).trans (LinearEquiv.apply_symm_apply _ 1)
  change _ = Z.toExtendedHQFT.unitIso W.base₁ h₁
    (Z.toExtendedHQFT.τ W ((Z.toExtendedHQFT.unitIso W.base₀ h₀).symm 1))
  rw [← h₀', ← LinearEquiv.coe_coe (ρ W.base₀)]
  refine Eq.trans ?_ (congrArg (Z.toExtendedHQFT.unitIso W.base₁ h₁) (LinearMap.congr_fun (hτ W) _))
  exact (LinearMap.congr_fun (hu W.base₁ h₁) _).symm

end DefectTQFT.SurgeryHQFT.ExtendedKernel

end
