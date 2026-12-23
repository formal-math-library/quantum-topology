/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.SimpleFamily
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.AdjunctionWeight
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.Colift

/-!
# Decompositions of pipes by lifts and colifts

For a decomposition of the object of `C` under a simple `R x` of `C_A`, the lifts of the
projections, with the weight `ω⁻²` before them, and the colifts of the inclusions, scaled by
`φ⁴ tr ψ⁴ dim x / dim a`, decompose the pipes around the simple objects `a` into the `R x`.  In
the compression by them the weights cancel: it is a power of `φ⁴` times the sum of the operator
between the lifts of the projections and the colifts of the inclusions.

## Main definitions

* `FieldTheoryResults.Orbifold.pipeBasis`, `FieldTheoryResults.Orbifold.pipeDual`: the decompositions.

## Main results

* `FieldTheoryResults.Orbifold.pipeBasis_pipeDual`: they are dual.
* `FieldTheoryResults.Orbifold.sum_pipeDual_pipeBasis`: they decompose the pipes.
* `FieldTheoryResults.Orbifold.compressedFamily_pipeBasis`: the compression.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum TensorCat
open CategoryTheory.Semisimple

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

omit [BraidedCategory C] [RightRigidCategory C] in
/-- A slot map of scaled maps is the scaled slot map. -/
theorem slotsMap_smul_univ : ∀ {n : ℕ} {a b : Fin n → C} (c : Fin n → k)
    (f : ∀ s, a s ⟶ b s), slotsMap (fun s => c s • f s) = (∏ s, c s) • slotsMap f
  | 0, _, _, _, _ => by simp [slotsMap]
  | n + 1, a, b, c, f => by
    change (c 0 • f 0) ⊗ₘ slotsMap (fun s : Fin n => c s.succ • f s.succ) = _
    rw [slotsMap_smul_univ (fun s => c s.succ) fun s => f s.succ, Fin.prod_univ_succ]
    change _ = (c 0 * _) • (f 0 ⊗ₘ slotsMap fun s => f s.succ)
    simp [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, smul_smul, mul_comm]

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

/-- The inverse of the weight `ω²`. -/
def weightSqInv (X : D.CrossingObject) : X.X ⟶ X.X :=
  actRightBy X.bimodule.actRight (D.psi.inv ≫ D.psi.inv) ≫
    actLeftBy X.bimodule.actLeft (D.psi.inv ≫ D.psi.inv)

/-- The weight undoes its inverse. -/
theorem weightSq_weightSqInv (X : D.CrossingObject) : X.weightSq ≫ weightSqInv X = 𝟙 X.X := by
  have hb := D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv
  simp only [weightSqInv, CrossingObject.weightSq, Category.assoc]
  rw [reassoc_of% actRightBy_comp X.bimodule.actRight_mul _ hb.mul_left]
  simp [actRightBy_id X.bimodule.actRight_one, actLeftBy_comp X.bimodule.mul_actLeft _ hb.mul_right,
    actLeftBy_id X.bimodule.one_actLeft]

section Bases

variable [IsAlgClosed k] [IsIdempotentComplete C] [TensorCat.IsFusion k C] {I : Type*} [Fintype I]
  (R : I → D.CrossingObject)
  (d : ∀ x, Decomposition (fun a : TensorCat.SimpleClass C => a.out) (R x).X)

/-- The lift of a projection, with the inverse weight before it. -/
def pipeBasis (a : TensorCat.SimpleClass C) (x : I) (i : {j : Fin (d x).n // (d x).idx j = a}) :
    R x ⟶ pipeObject D a.out :=
  pipeLift (weightSqInv (R x) ≫ (d x).proj a i)

/-- The colift of an inclusion, scaled to be dual to `pipeBasis`. -/
def pipeDual (a : TensorCat.SimpleClass C) (x : I) (i : {j : Fin (d x).n // (d x).idx j = a}) :
    pipeObject D a.out ⟶ R x :=
  (((D.phi ^ 4 : kˣ) : k) * (endScalar k (ribbonTrace θ
      (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)) *
        ribbonScalarDim k (orbifoldTwist D) (R x)) * (ribbonScalarDim k θ a.out)⁻¹) •
    pipeColift ((d x).incl a i)

variable [Fintype (TensorCat.SimpleClass C)] [DecidableEq (TensorCat.SimpleClass C)] (σ : I ≃ TensorCat.SimpleClass D.CrossingObject) (e : ∀ x, R x ≅ (σ x).out)

omit [Fintype I] [Fintype (TensorCat.SimpleClass C)] [DecidableEq (TensorCat.SimpleClass C)] in
include σ e in
/-- The bases and their duals are dual. -/
theorem pipeBasis_pipeDual (hC : IsPremodular k θ) (hD : D.IsSimple) (a : TensorCat.SimpleClass C)
    (x : I) (i i' : {j : Fin (d x).n // (d x).idx j = a}) :
    pipeBasis R d a x i ≫ pipeDual R d a x i' = if i = i' then 𝟙 (R x) else 0 := by
  classical
  have := isFusion_crossingObject D hD
  have := hC.1
  have := (CrossingObject.isFiniteAbelian D).toIsLocallyFinite
  have hR : Function.Bijective (algebraMap k (End (R x))) :=
    bijective_algebraMap_end_of_iso (IsLocallyFinite.bijective_algebraMap_end k (σ x).out)
      (e x).symm
  set t₀ := endScalar k (ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom))
  set da := ribbonScalarDim k θ a.out
  have hda : da ≠ 0 := ribbonScalarDim_ne_zero k _ _
  let f := pipeLift (weightSqInv (R x) ≫ (d x).proj a i) ≫ pipeColift ((d x).incl a i')
  obtain ⟨β, hβ⟩ := exists_smul_id_eq hR f
  -- the weighted trace of the average
  have tr : ((D.phi ^ 4 : kˣ) : k) * (t₀ * (β * ribbonScalarDim k (orbifoldTwist D) (R x))) =
      if i = i' then da else 0 := by
    have hf : CrossingObject.averageMap ((weightSqInv (R x) ≫ (d x).proj a i) ≫ (d x).incl a i') =
        ((D.phi ^ 4 : kˣ) : k) • f :=
      Subtype.ext (pipeLift_colift _ _).symm
    have key := CrossingObject.ribbonTrace_averageMap
      ((weightSqInv (R x) ≫ (d x).proj a i) ≫ (d x).incl a i')
    rw [hf, ← smul_ribbonTrace_psi_eq hD, ← hβ] at key
    replace key := congrArg (endScalar k) key
    rw [endScalar_smul TensorCat.IsFusion.unit_end, TensorCat.ribbonTrace_smul,
      TensorCat.ribbonTrace_smul, endScalar_smul TensorCat.IsFusion.unit_end,
      endScalar_smul TensorCat.IsFusion.unit_end] at key
    rw [Category.assoc, TensorCat.ribbonTrace_comm θ (weightSqInv (R x) ≫ (d x).proj a i)] at key
    simp only [Category.assoc] at key
    rw [reassoc_of% weightSq_weightSqInv (R x), (d x).incl_proj a i' i] at key
    by_cases h : i = i'
    · rw [if_pos h]
      rw [if_pos h.symm] at key
      refine Eq.trans ?_ key
      simp only [ribbonScalarDim, ribbonDim, t₀]
      ring
    · rw [if_neg h]
      rw [if_neg (Ne.symm h), TensorCat.ribbonTrace_zero, endScalar_zero] at key
      refine Eq.trans ?_ key
      simp only [ribbonScalarDim, ribbonDim, t₀]
      ring
  have hv : pipeBasis R d a x i ≫ pipeDual R d a x i' =
      ((((D.phi ^ 4 : kˣ) : k) * (t₀ * (β * ribbonScalarDim k (orbifoldTwist D) (R x)))) * da⁻¹) •
        𝟙 (R x) := by
    change pipeLift _ ≫ (_ • pipeColift _) = _
    rw [Linear.comp_smul, show pipeLift _ ≫ pipeColift ((d x).incl a i') = f from rfl, ← hβ, smul_smul]
    congr 1
    simp only [t₀, da]
    ring
  rw [hv, tr]
  by_cases h : i = i' <;> simp [h, hda]

include σ e in
/-- **The bases and their duals decompose the pipes.** -/
theorem sum_pipeDual_pipeBasis (hC : IsPremodular k θ) (hD : D.IsSimple)
    (a : TensorCat.SimpleClass C) :
    ∑ x, ∑ i, pipeDual R d a x i ≫ pipeBasis R d a x i = 𝟙 (pipeObject D a.out) := by
  classical
  have := isFusion_crossingObject D hD
  have := hC.1
  have := (CrossingObject.isFiniteAbelian D).toIsLocallyFinite
  have := CrossingObject.isSemisimple D
  have : Limits.HasKernels D.CrossingObject := by
    obtain ⟨a', ha'⟩ := IsLocallyFinite.abelian (k := k) (C := D.CrossingObject)
    rw [← ha']
    exact a'.has_kernels
  have : Limits.HasKernels C := by
    obtain ⟨a', ha'⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    rw [← ha']
    exact a'.has_kernels
  have o : HomOrthogonal R := fun x y hxy =>
    Subsingleton.intro fun f g => by
      have h : ∀ f : R x ⟶ R y, (e x).inv ≫ f ≫ (e y).hom = 0 := fun f =>
        TensorCat.SimpleClass.homOrthogonal_out.eq_zero (fun h => hxy (σ.injective h)) _
      rw [← cancel_epi (e x).inv, ← cancel_mono (e y).hom, Category.assoc, h, Category.assoc, h]
  obtain ⟨P⟩ := nonempty_decomposition_out k (pipeObject D a.out)
  let P' : Decomposition R (pipeObject D a.out) :=
    { n := P.n
      idx := fun j => σ.symm (P.idx j)
      ι := fun j => (e _).hom ≫ eqToHom (congrArg _ (σ.apply_symm_apply _)) ≫ P.ι j
      π := fun j => P.π j ≫ eqToHom (congrArg _ (σ.apply_symm_apply _).symm) ≫ (e _).inv
      ι_π := fun j => by simp [reassoc_of% P.ι_π]
      ι_π_ne := fun j j' h => by simp [reassoc_of% P.ι_π_ne j j' h]
      total := by simpa using P.total }
  refine P'.sum_comp_eq_id (k := k) o (pipeBasis R d a) (pipeDual R d a)
    (fun x => pipeBasis_pipeDual R d σ e hC hD a x) fun y f => ?_
  refine ⟨fun i => endScalar k ((d y).incl a i ≫ (R y).weightSq ≫ pipeHomEquiv D a.out (R y) f), ?_⟩
  let h := pipeHomEquiv D a.out (R y) f
  have hh : (R y).weightSq ≫ h =
      ∑ i, endScalar k ((d y).incl a i ≫ (R y).weightSq ≫ h) • (d y).proj a i := by
    have hs : ∀ g : a.out ⟶ a.out, endScalar k g • 𝟙 a.out = g :=
      endScalar_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k a.out)
    conv_lhs => rw [← Category.id_comp ((R y).weightSq ≫ h), ← (d y).sum_proj_incl,
      Preadditive.sum_comp]
    rw [Finset.sum_eq_single a]
    · rw [Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [Category.assoc, ← hs ((d y).incl a i ≫ (R y).weightSq ≫ h),
        Linear.comp_smul, Category.comp_id]
    · intro b _ hb
      rw [Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Category.assoc, TensorCat.SimpleClass.homOrthogonal_out.eq_zero hb
        ((d y).incl b i ≫ (R y).weightSq ≫ h), Limits.comp_zero]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  refine (pipeHomEquiv D a.out (R y)).injective ?_
  rw [map_sum]
  have hinv : weightSqInv (R y) ≫ (R y).weightSq = 𝟙 _ := by
    have hb := D.isCentralEnd_psi.comp D.isCentralEnd_psi
    simp only [weightSqInv, CrossingObject.weightSq, Category.assoc]
    rw [reassoc_of% actLeftBy_comp (R y).bimodule.mul_actLeft _ hb.mul_right]
    simp [actRightBy_comp (R y).bimodule.actRight_mul _ hb.mul_left,
      actLeftBy_id (R y).bimodule.one_actLeft, actRightBy_id (R y).bimodule.actRight_one]
  calc
    _ = weightSqInv (R y) ≫ (R y).weightSq ≫ h := by rw [reassoc_of% hinv]
    _ = _ := by
      conv_lhs => rw [hh, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, Linear.comp_smul]
      exact congrArg (fun z : (R y).X ⟶ a.out =>
          endScalar k ((d y).incl a i ≫ (R y).weightSq ≫ h) • z)
        ((pipeHomEquiv D a.out (R y)).apply_symm_apply (weightSqInv (R y) ≫ (d y).proj a i)).symm

omit [Fintype I] in
include σ e in
/-- **The compression by lifts and colifts**: the weights cancel. -/
theorem compressedFamily_pipeBasis (hD : D.IsSimple) {N : ℕ}
    (K : ∀ a : Fin N → TensorCat.SimpleClass C,
      slotsObj (fun j => pipeObject D (a j).out) ⟶ slotsObj fun j => pipeObject D (a j).out)
    (x : Fin N → I) :
    compressedFamily (fun a => pipeObject D a.out)
        (fun a => weightEndo (pipeHomEquiv D a.out)) (fun a => ribbonScalarDim k θ a.out) R
        (T := fun a x => {j : Fin (d x).n // (d x).idx j = a})
        (pipeBasis R d) (pipeDual R d)
        (fun x => endScalar k (ribbonTrace θ
            (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)) *
          ribbonScalarDim k (orbifoldTwist D) (R x)) K x =
      ((D.phi ^ 4 : kˣ) : k) ^ N •
        ∑ r : ∀ i, Σ a, {j : Fin (d (x i)).n // (d (x i)).idx j = a},
          slotsMap (a := fun i => R (x i)) (b := fun i => pipeObject D (r i).1.out)
              (fun i => pipeLift ((d (x i)).proj (r i).1 (r i).2)) ≫
            K (fun i => (r i).1) ≫
              slotsMap (a := fun i => pipeObject D (r i).1.out) (b := fun i => R (x i))
                fun i => pipeColift ((d (x i)).incl (r i).1 (r i).2) := by
  classical
  have := isFusion_crossingObject D hD
  have := (CrossingObject.isFiniteAbelian D).toIsLocallyFinite
  rw [compressedFamily, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hι : ∀ i, pipeBasis R d (r i).1 (x i) (r i).2 ≫ weightEndo (pipeHomEquiv D (r i).1.out) =
      pipeLift ((d (x i)).proj (r i).1 (r i).2) := fun i => by
    refine (pipeHomEquiv D (r i).1.out (R (x i))).injective ?_
    rw [map_comp_weightEndo (pipeHomEquiv D (r i).1.out) fun X Y u f => pipeHomEquiv_naturality u f]
    refine (congrArg ((R (x i)).weightSq ≫ ·) ((pipeHomEquiv D (r i).1.out (R (x i))).apply_symm_apply _)).trans ?_
    rw [reassoc_of% weightSq_weightSqInv]
    exact ((pipeHomEquiv D (r i).1.out (R (x i))).apply_symm_apply _).symm
  rw [compressedBlock, funext hι]
  simp only [pipeDual]
  rw [slotsMap_smul_univ, Linear.comp_smul, Linear.comp_smul, smul_smul, smul_smul]
  congr 1
  have ht : ∀ i, endScalar k (ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)) *
      ribbonScalarDim k (orbifoldTwist D) (R (x i)) ≠ 0 := fun i =>
    mul_ne_zero hD.endScalar_psi_ne_zero (by
      rw [ribbonScalarDim_eq_of_iso k _ (e (x i))]; exact ribbonScalarDim_ne_zero k _ _)
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rw [← Fin.prod_const N ((D.phi ^ 4 : kˣ) : k)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hda : ribbonScalarDim k θ (r i).1.out ≠ 0 := ribbonScalarDim_ne_zero k _ _
  field_simp [ht i, hda]
  exact div_self (ht i)

end Bases

end FieldTheoryResults.Orbifold

end
