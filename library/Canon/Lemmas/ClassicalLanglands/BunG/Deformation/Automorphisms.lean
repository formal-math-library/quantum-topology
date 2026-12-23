/-
Naturality of the infinitesimal automorphisms of torsors on a two-chart curve.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Deformation.FirstOrder

/-!
# Infinitesimal automorphisms are linear in the space

A map of split lifts over `k ⊕ φ` that keeps the base change maps carries the automorphism of a
tensor `u` of sections to that of `φ u`.  For `φ` a scalar this is the linearity of the bijection.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.SplitLift.map_comp_autSections`
-/

noncomputable section

open HopfAlgebra RightComodule TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

/-- The projection of a tensor of a subspace of a product commutes with a map of the space. -/
theorem lTensor_comp_subtype_rTensor {k : Type u} [Field k] {M N P Q R : Type u} [AddCommMonoid M]
    [Module k M] [AddCommMonoid N] [Module k N] [AddCommMonoid P] [Module k P] [AddCommMonoid Q]
    [Module k Q] [AddCommMonoid R] [Module k R] (g : Q →ₗ[k] R) (f : P →ₗ[k] Q) (φ : M →ₗ[k] N)
    (u : M ⊗[k] P) : g.lTensor N (f.lTensor N (φ.rTensor P u)) =
      φ.rTensor R (g.lTensor M (f.lTensor M u)) := by
  rw [lTensor_rTensor_comm, lTensor_rTensor_comm]

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {M : Type u} [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]
  {N : Type u} [AddCommGroup N] [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N]
  {A : Type u} [CommRing A] [Algebra k A] {T₀ : AffineTorsor k H (k ⊗[k] A)}
  {E : AffineTorsor k H (TrivSqZeroExt k M ⊗[k] A)}
  {E' : AffineTorsor k H (TrivSqZeroExt k N ⊗[k] A)} (φ : M →ₗ[k] N)
  (c : AffineTorsor.Hom
    (Algebra.TensorProduct.map (Algebra.ofId k (TrivSqZeroExt k M)) (AlgHom.id k A)) T₀ E)
  (c' : AffineTorsor.Hom
    (Algebra.TensorProduct.map (Algebra.ofId k (TrivSqZeroExt k N)) (AlgHom.id k A)) T₀ E')
  (q : AffineTorsor.Hom
    (Algebra.TensorProduct.map (TrivSqZeroExt.fstHom k k M) (AlgHom.id k A)) E T₀)
  (q' : AffineTorsor.Hom
    (Algebra.TensorProduct.map (TrivSqZeroExt.fstHom k k N) (AlgHom.id k A)) E' T₀)
  (g : AffineTorsor.Hom
    (Algebra.TensorProduct.map (TrivSqZeroExt.map φ) (AlgHom.id k A)) E E')
  (hg : ∀ a, g.toAlgHom (c.toAlgHom a) = c'.toAlgHom a)

include hg in
/-- A map that keeps the sections keeps the closed fibre. -/
theorem apply_proj_of_apply_incl (hq : ∀ a, q.toAlgHom (c.toAlgHom a) = a)
    (hq' : ∀ a, q'.toAlgHom (c'.toAlgHom a) = a) (x : E) :
    q'.toAlgHom (g.toAlgHom x) = q.toAlgHom x := by
  have e : q'.comp g (χ := Algebra.TensorProduct.map (TrivSqZeroExt.fstHom k k M) (AlgHom.id k A))
      (fun y ↦ (map_fst_map φ A y).symm) = q := c.ext_of_apply fun a ↦
    (congrArg q'.toAlgHom (hg a)).trans ((hq' a).trans (hq a).symm)
  exact DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom e) x

include hg in
/-- Split forms on a chart are natural in the space. -/
theorem mapForms_splitForms_chart
    (hJ : ∀ i ∈ q.ker, g.toAlgHom i ∈ q'.ker) (t : M ⊗[k] adjointForms T₀.coaction ⊤) :
    g.mapForms hJ (c.splitForms q (chartInr M A) (map_fst_chartInr M A) t) =
      c'.splitForms q' (chartInr N A) (map_fst_chartInr N A) (φ.rTensor _ t) := by
  induction t with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul m δ =>
    refine Subtype.ext (LinearMap.ext fun h ↦ ?_)
    show g.toAlgHom (algebraMap _ E.A (chartInr M A m) * c.toAlgHom (δ.1 h)) =
      algebraMap _ E'.A (chartInr N A (φ m)) * c'.toAlgHom (δ.1 h)
    rw [map_mul, g.map_algebraMap, ← hg]
    congr 2
    simp

include hg in
/-- A map keeping the sections commutes with the twists by split forms. -/
theorem apply_twist_splitForms (hq : ∀ a, q.toAlgHom (c.toAlgHom a) = a)
    (hq' : ∀ a, q'.toAlgHom (c'.toAlgHom a) = a) (hI : q.ker ^ 2 = ⊥) (hI' : q'.ker ^ 2 = ⊥)
    (t : M ⊗[k] adjointForms T₀.coaction ⊤) (x : E) :
    g.toAlgHom (((AffineTorsor.Hom.id E).twist hI
        (c.splitForms q (chartInr M A) (map_fst_chartInr M A) t)).toAlgHom x) =
      ((AffineTorsor.Hom.id E').twist hI'
        (c'.splitForms q' (chartInr N A) (map_fst_chartInr N A) (φ.rTensor _ t))).toAlgHom
          (g.toAlgHom x) := by
  have hJ : ∀ i ∈ q.ker, g.toAlgHom i ∈ q'.ker := fun i hi ↦
    (apply_proj_of_apply_incl φ c c' q q' g hg hq hq' i).trans hi
  exact (AffineTorsor.Hom.apply_id_twist hI' g hI hJ _ x).trans <|
    (congrArg (fun δ ↦ (g.twist hI' δ).toAlgHom x)
      (mapForms_splitForms_chart φ c c' q q' g hg hJ t)).trans
      (AffineTorsor.Hom.id_twist_apply hI' g _ x).symm

namespace SplitLift

variable {T : TwoChartTorsor H C k} [Algebra.FiniteType k H] {n : ℕ}
  (b : Module.Basis (Fin n) k (PointDerivation k H)) {a : Fin n → Fin n → H}
  (ha : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ a i j)
  [Module.Finite k M] [Module.Finite k N]

/-- The automorphisms of tensors of sections are natural in the space. -/
theorem map_comp_autSections (S : SplitLift M T) (S' : SplitLift N T)
    (d : Hom (TrivSqZeroExt.map φ) S.obj S'.obj)
    (hd₀ : ∀ x, d.map₀ (S.incl.map₀ x) = S'.incl.map₀ x)
    (hd₁ : ∀ x, d.map₁ (S.incl.map₁ x) = S'.incl.map₁ x)
    (u : M ⊗[k] T.sections (fun i l ↦ antipode k (a l i)) 0) :
    (∀ x, d.map₀ ((S.autSections b ha u).1.map₀ x) =
      (S'.autSections b ha (φ.rTensor _ u)).1.map₀ (d.map₀ x)) ∧
    ∀ x, d.map₁ ((S.autSections b ha u).1.map₁ x) =
      (S'.autSections b ha (φ.rTensor _ u)).1.map₁ (d.map₁ x) := by
  have hS := S.proj.isSquareZero TrivSqZeroExt.fst_surjective (ker_fstHom_sq M)
  have hS' := S'.proj.isSquareZero TrivSqZeroExt.fst_surjective (ker_fstHom_sq N)
  constructor
  · intro x
    refine (apply_twist_splitForms φ S.incl.hom₀ S'.incl.hom₀ S.proj.hom₀ S'.proj.hom₀ d.hom₀ hd₀
      S.proj_incl₀ S'.proj_incl₀ hS.sq₀ hS'.sq₀ _ x).trans ?_
    refine congrArg (fun t ↦ ((AffineTorsor.Hom.id S'.obj.P₀).twist hS'.sq₀
      (S'.incl.hom₀.splitForms S'.proj.hom₀ (chartInr N C.A₀) (map_fst_chartInr N C.A₀) t)).toAlgHom
        (d.map₀ x)) ?_
    exact (lTensor_rTensor_comm _ φ _).symm.trans
      (congrArg _ (lTensor_comp_subtype_rTensor _ _ φ u).symm)
  · intro x
    refine (apply_twist_splitForms φ S.incl.hom₁ S'.incl.hom₁ S.proj.hom₁ S'.proj.hom₁ d.hom₁ hd₁
      S.proj_incl₁ S'.proj_incl₁ hS.sq₁ hS'.sq₁ _ x).trans ?_
    refine congrArg (fun t ↦ ((AffineTorsor.Hom.id S'.obj.P₁).twist hS'.sq₁
      (S'.incl.hom₁.splitForms S'.proj.hom₁ (chartInr N C.A₁) (map_fst_chartInr N C.A₁) t)).toAlgHom
        (d.map₁ x)) ?_
    exact (lTensor_rTensor_comm _ φ _).symm.trans
      (congrArg _ (lTensor_comp_subtype_rTensor _ _ φ u).symm)

end SplitLift

end ClassicalLanglands.BunG.TwoChartTorsor
