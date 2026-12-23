import Canon.AlgebraicTopology.EllipticCohomology.TMF.AdamsSpectralSequence.HomotopyRing
import Canon.Lemmas.ComplementaryLemmas.GradedVectorSpaces.TensorElements
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Graded algebras as ring objects

A graded algebra is a ring object in the category of graded vector spaces, and its homotopy ring is
the algebra itself.
-/

universe u

open CategoryTheory Limits MonoidalCategory TensorProduct
open scoped MonObj

noncomputable section

namespace ComplementaryLemmas.GradedVectorSpaces

variable {k : Type u} [Field k] {I : Type} [AddCommGroup I] [DecidableEq I] {A : Type u} [Ring A]
  [Algebra k A] (𝒜 : I → Submodule k A) [GradedAlgebra 𝒜] (b : I)

/-- A graded algebra as a graded vector space. -/
def ofGrading : GradedVectorSpaces k b := fun t => ModuleCat.of k (𝒜 t)

/-- The product of two homogeneous elements of a graded algebra. -/
def gradedMul {i j t : I} (h : i + j = t) : 𝒜 i →ₗ[k] 𝒜 j →ₗ[k] 𝒜 t :=
  LinearMap.mk₂ k (fun x y => ⟨x * y, h ▸ SetLike.mul_mem_graded x.2 y.2⟩)
    (fun _ _ _ => Subtype.ext (add_mul _ _ _)) (fun _ _ _ => Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (mul_add _ _ _)) (fun _ _ _ => Subtype.ext (mul_smul_comm _ _ _))

/-- The unit of a graded algebra. -/
def unitHom : 𝟙_ (GradedVectorSpaces k b) ⟶ ofGrading 𝒜 b :=
  ofParts fun t => if ht : t = 0 then
      (LinearMap.toSpanSingleton k (𝒜 t) ⟨1, ht ▸ SetLike.one_mem_graded 𝒜⟩) ∘ₗ
        (partUnit ht).toLinearMap
    else 0

theorem partMap_unitHom : partMap (unitHom 𝒜 b) 0 ((partUnit rfl).symm 1) =
    (⟨1, SetLike.one_mem_graded 𝒜⟩ : 𝒜 0) := by
  let e : (𝟙_ (GradedVectorSpaces k b)).part 0 ≃ₗ[k] k := partUnit rfl
  refine (LinearMap.congr_fun (dif_pos rfl) (e.symm 1)).trans ?_
  change e (e.symm 1) • (⟨1, SetLike.one_mem_graded 𝒜⟩ : 𝒜 0) = _
  rw [e.apply_symm_apply, one_smul]

/-- The product of a graded algebra. -/
def mulHom : ofGrading 𝒜 b ⊗ ofGrading 𝒜 b ⟶ ofGrading 𝒜 b :=
  ofParts fun _ => (tensorDesc fun _ _ h => ModuleCat.ofHom (TensorProduct.lift
    (gradedMul 𝒜 h))).hom

theorem partMap_mulHom {i j t : I} (h : i + j = t) (x : 𝒜 i) (y : 𝒜 j) :
    partMap (mulHom 𝒜 b) t (tmul (X := ofGrading 𝒜 b) (Y := ofGrading 𝒜 b) h x y) =
      gradedMul 𝒜 h x y :=
  congrArg (fun g : ModuleCat.of k (𝒜 i) ⊗ ModuleCat.of k (𝒜 j) ⟶ ModuleCat.of k (𝒜 t) =>
    g.hom (x ⊗ₜ[k] y)) (summand_tensorDesc (X := ofGrading 𝒜 b) (Y := ofGrading 𝒜 b) _ h)

instance : MonObj (ofGrading 𝒜 b) where
  one := unitHom 𝒜 b
  mul := mulHom 𝒜 b
  one_mul := by
    rw [← cancel_epi (λ_ (ofGrading 𝒜 b)).inv, Iso.inv_hom_id]
    refine hom_ext fun t => LinearMap.ext fun x => ?_
    refine (congrArg (partMap (mulHom 𝒜 b) t) ((partMap_whiskerRight_tmul _ _ _ _ _).trans
      (congrArg (tmul _ · x) (partMap_unitHom 𝒜 b)))).trans ?_
    exact (partMap_mulHom 𝒜 b _ _ _).trans (Subtype.ext (one_mul _))
  mul_one := by
    rw [← cancel_epi (ρ_ (ofGrading 𝒜 b)).inv, Iso.inv_hom_id]
    refine hom_ext fun t => LinearMap.ext fun x => ?_
    refine (congrArg (partMap (mulHom 𝒜 b) t) ((partMap_whiskerLeft_tmul _ _ _ _ _).trans
      (congrArg (tmul _ x ·) (partMap_unitHom 𝒜 b)))).trans ?_
    exact (partMap_mulHom 𝒜 b _ _ _).trans (Subtype.ext (mul_one _))
  mul_assoc := by
    refine hom_ext fun t => linearMap_ext_tmul₃ fun i j l s hs ht x y z => ?_
    refine (congrArg (partMap (mulHom 𝒜 b) t) ((partMap_whiskerRight_tmul _ _ _ _ _).trans
      (congrArg (tmul _ · z) (partMap_mulHom 𝒜 b hs x y)))).trans ?_
    refine .trans ?_ (congrArg (partMap (mulHom 𝒜 b) t) ((congrArg (partMap
      (ofGrading 𝒜 b ◁ mulHom 𝒜 b) t) (partMap_associator_tmul _ _ _ hs rfl ht
        (by rw [← ht, ← hs, add_assoc]) x y z)).trans ((partMap_whiskerLeft_tmul _ _ _ _ _).trans
          (congrArg (tmul _ x ·) (partMap_mulHom 𝒜 b rfl y z))))).symm
    exact (partMap_mulHom 𝒜 b _ _ _).trans ((Subtype.ext (mul_assoc _ _ _)).trans
      (partMap_mulHom 𝒜 b _ _ _).symm)

/-- The element of the algebra that is given by an element of a part. -/
def val {t : I} : (ofGrading 𝒜 b).part t →ₗ[k] A := (𝒜 t).subtype

omit [GradedAlgebra 𝒜] in
theorem val_partMap {n : ℤ} (y : (𝟙_ (GradedVectorSpaces k b))⟦n⟧ ⟶ ofGrading 𝒜 b) {s : I}
    (hs : s + n • b = 0) :
    val 𝒜 b (partMap y s ((partUnit hs).symm 1)) = val 𝒜 b (homUnitEquiv (ofGrading 𝒜 b) n y) := by
  obtain rfl : s = -(n • b) := eq_neg_of_add_eq_zero_left hs
  rfl

theorem val_partMap_unitHom {t : I} (ht : t = 0) :
    val 𝒜 b (partMap (unitHom 𝒜 b) t ((partUnit ht).symm 1)) = 1 := by
  subst ht
  exact congrArg (val 𝒜 b) (partMap_unitHom 𝒜 b)

theorem homUnitEquiv_homotopyProduct {m n l : ℤ} (h : m + n = l)
    (x : (𝟙_ (GradedVectorSpaces k b))⟦m⟧ ⟶ ofGrading 𝒜 b)
    (y : (𝟙_ (GradedVectorSpaces k b))⟦n⟧ ⟶ ofGrading 𝒜 b) :
    val 𝒜 b (homUnitEquiv (ofGrading 𝒜 b) l (homotopyProduct h x y)) =
      val 𝒜 b (homUnitEquiv (ofGrading 𝒜 b) m x) *
        val 𝒜 b (homUnitEquiv (ofGrading 𝒜 b) n y) := by
  have ht : -(l • b) + m • b + n • b = 0 := by
    rw [← h, add_assoc, ← add_zsmul, neg_add_cancel]
  have h₁ : partMap ((shiftFunctorAdd' (GradedVectorSpaces k b) n m l (by omega)).hom.app (𝟙_ _))
      (-(l • b)) ((partUnit (neg_add_cancel (l • b))).symm 1) = (partUnit ht).symm 1 :=
    (congrArg (fun g => ModuleCat.Hom.hom g ((partUnit (neg_add_cancel (l • b))).symm 1))
      (shiftFunctorAdd'_hom_app_apply (𝟙_ (GradedVectorSpaces k b)) _ (-(l • b)))).trans
        (partEq_partUnit _ _)
  have h₂ (v : (ofGrading 𝒜 b).part (-(l • b) + m • b)) :
      partMap (((tensorRight (ofGrading 𝒜 b)).commShiftIso m).inv.app
        (𝟙_ (GradedVectorSpaces k b))) (-(l • b)) (partMap (λ_ (ofGrading 𝒜 b)).inv
          (-(l • b) + m • b) v) =
      tmul (X := (𝟙_ (GradedVectorSpaces k b))⟦m⟧) (i := -(m • b)) (j := -(l • b) + m • b)
        (by abel) ((partUnit (neg_add_cancel (m • b))).symm 1) v :=
    (congrArg _ ((congrArg (tmul _ · v) (partEq_partUnit (neg_add_cancel (m • b)) _).symm).trans
      (tmul_partEq _ _ _ v))).trans (partMap_commShiftIso_inv _ _ m _ _ v)
  rw [← val_partMap 𝒜 b y ht]
  refine (congrArg (fun v => val 𝒜 b (partMap (mulHom 𝒜 b) _ (partMap (x ▷ ofGrading 𝒜 b) _
    (partMap (((tensorRight (ofGrading 𝒜 b)).commShiftIso m).inv.app
      (𝟙_ (GradedVectorSpaces k b))) (-(l • b)) (partMap (λ_ (ofGrading 𝒜 b)).inv
          (-(l • b) + m • b) (partMap y (-(l • b) + m • b) v)))))) h₁).trans ?_
  refine (congrArg (fun v => val 𝒜 b (partMap (mulHom 𝒜 b) _ (partMap (x ▷ ofGrading 𝒜 b) _ v)))
    (h₂ _)).trans ?_
  exact (congrArg (fun v => val 𝒜 b (partMap (mulHom 𝒜 b) _ v))
    (partMap_whiskerRight_tmul x _ _ _ _)).trans (congrArg _ (partMap_mulHom 𝒜 b _ _ _))

/-- The homotopy ring of a graded algebra is the algebra. -/
def homotopyRingIso :
    HomotopyRingIso (ofGrading 𝒜 b) fun n : ℤ => (𝒜 (-(n • b))).toAddSubgroup where
  iso n := homUnitEquiv (ofGrading 𝒜 b) n
  iso_one := by
    refine (congrArg (fun v => val 𝒜 b (partMap (unitHom 𝒜 b) _ v)) ((congrArg (fun g =>
      ModuleCat.Hom.hom g ((partUnit (neg_add_cancel ((0 : ℤ) • b))).symm 1))
        (shiftFunctorZero_hom_app_apply (𝟙_ (GradedVectorSpaces k b)) _)).trans
          (partEq_partUnit _ _))).trans ?_
    exact val_partMap_unitHom 𝒜 b _
  iso_mul := homUnitEquiv_homotopyProduct 𝒜 b

/-- The homotopy ring of a ring with a grading by the integers. -/
def homotopyRingIsoInt (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜] :
    HomotopyRingIso (ofGrading 𝒜 (-1)) fun n : ℤ => (𝒜 n).toAddSubgroup :=
  (funext fun n => by simp : (fun n : ℤ => (𝒜 (-(n • (-1 : ℤ)))).toAddSubgroup) =
    fun n : ℤ => (𝒜 n).toAddSubgroup) ▸ homotopyRingIso 𝒜 (-1)

end ComplementaryLemmas.GradedVectorSpaces
