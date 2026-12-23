/-
Pullback along equivariant morphisms with free functions.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Pullback
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Totalisation
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.FreeValues
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Pullback along equivariant morphisms with free functions

If on every open the functions of the source are free over those of the target on homogeneous
elements, as for a projection of a product, the bimodule of the morphism has free values, so
pullback is exact and the derived pullback is the pullback applied termwise.

## Main definitions

* `GradedRingDiagram.Map.HasFreeFunctions`: free on homogeneous elements on every open; it holds
  for the two projections of a product and composites.

## Main results

* `GradedRingDiagram.derivedPullbackIsoTensor`
-/

open CategoryTheory CategoryTheory.Linear LaurentPolynomial LaurentCoaction TensorProduct

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q S : Type} [Preorder P] [Preorder Q] [Preorder S] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} {Z : GradedRingDiagram S}

/-- The functions on an open have a basis of homogeneous elements. -/
theorem exists_homogeneous_basis (X : GradedRingDiagram P) (U : P) :
    ∃ (ι : Type) (w : ι → ℤ) (b : Module.Basis ι ℂ (X.ring U)), ∀ i, b i ∈ X.piece U (w i) := by
  classical
  exact ⟨_, fun i => i.1,
    (isInternal_piece (X.isCoaction U)).collectedBasis
      fun d => Module.Basis.ofVectorSpace ℂ (X.piece U d),
    fun i => DirectSum.IsInternal.collectedBasis_mem _ _ i⟩

namespace Map

variable (φ : Map X Y)

/-- `c ↦ ∑ c i • u i`, the functions of the target acting through the pullback. -/
def freeSum {ι : Type} {U : P} (u : ι → X.ring U) :
    (ι →₀ Y.ring (φ.base U)) →ₗ[ℂ] X.ring U :=
  Finsupp.lsum ℂ fun i => LinearMap.mulRight ℂ (u i) ∘ₗ (φ.app U).toLinearMap

theorem freeSum_single {ι : Type} {U : P} (u : ι → X.ring U) (i : ι) (f : Y.ring (φ.base U)) :
    φ.freeSum u (Finsupp.single i f) = φ.app U f * u i := by
  rw [freeSum, Finsupp.lsum_single]
  rfl

/-- **On every open the functions are free on homogeneous elements over those of the target.** -/
class HasFreeFunctions : Prop where
  exists_basis : ∀ U, ∃ (ι : Type) (w : ι → ℤ) (u : ι → X.ring U),
    (∀ i, u i ∈ X.piece U (w i)) ∧ Function.Bijective (φ.freeSum u)

instance [φ.HasFreeFunctions] : RightModule.HasFreeValues φ.bimodule where
  exists_basis B := by
    classical
    obtain ⟨ι, w, u, hu, hbij⟩ := HasFreeFunctions.exists_basis (φ := φ) B.pos
    let a : ι → Y.Site := fun i => ⟨φ.base B.pos, B.wt - w i⟩
    have hmem (i : ι) : u i ∈ φ.homTo (a i) B :=
      ⟨by rw [show B.wt - (a i).wt = w i from sub_sub_cancel _ _]; exact hu i,
        fun h => absurd le_rfl h⟩
    refine ⟨ι, inferInstance, a, fun i => ⟨u i, hmem i⟩, fun A => ?_⟩
    set L := DirectSum.toModule ℂ ι ((φ.bimodule.obj (Opposite.op A)).obj.obj B) fun i =>
      (RightModule.leftActLin φ.bimodule A (a i) B).comp
        ((TensorProduct.mk ℂ _ _).flip ⟨u i, hmem i⟩)
    by_cases hA : A.pos ≤ φ.base B.pos
    swap
    · have h0 (i : ι) (f : A ⟶ a i) : f = 0 := Subtype.ext (f.2.2 hA)
      refine ⟨fun c c' _ => ?_, fun g => ⟨0, ?_⟩⟩
      · have h (c : DirectSum ι fun i => (A ⟶ a i)) : c = 0 :=
          DirectSum.ext_component ℂ fun i => (h0 i _).trans (map_zero _).symm
        rw [h c, h c']
      · rw [map_zero]
        exact Subtype.ext (g.2.2 hA).symm
    let incl : (DirectSum ι fun i => (A ⟶ a i)) →ₗ[ℂ] (ι →₀ Y.ring (φ.base B.pos)) :=
      DirectSum.toModule ℂ ι _ fun i =>
        Finsupp.lsingle i ∘ₗ (Site.homSubmodule A (a i)).subtype
    have hL (c : DirectSum ι fun i => (A ⟶ a i)) : (L c).1 = φ.freeSum u (incl c) := by
      refine LinearMap.congr_fun (f := (φ.homTo A B).subtype ∘ₗ L) (g := φ.freeSum u ∘ₗ incl) ?_ c
      refine DirectSum.linearMap_ext ℂ fun i => LinearMap.ext fun f => ?_
      show (L (DirectSum.lof ℂ ι _ i f)).1 = φ.freeSum u (incl (DirectSum.lof ℂ ι _ i f))
      erw [DirectSum.toModule_lof, DirectSum.toModule_lof]
      show φ.pullFun f B.pos * u i = φ.freeSum u (Finsupp.single i f.1)
      rw [freeSum_single, φ.pullFun_of_le f (show (a i).pos ≤ φ.base B.pos from le_rfl)]
      exact congrArg (fun x => φ.app B.pos x * u i) (Y.res_self _ _)
    refine ⟨fun c c' h => DirectSum.ext_component ℂ fun i => Subtype.ext ?_, fun g => ?_⟩
    · have h' : incl c = incl c' := hbij.1 (by rw [← hL, ← hL, h])
      have hc (c : DirectSum ι fun i => (A ⟶ a i)) :
          incl c i = (DirectSum.component ℂ ι _ i c).1 := by
        refine LinearMap.congr_fun (f := Finsupp.lapply i ∘ₗ incl)
          (g := (Site.homSubmodule A (a i)).subtype ∘ₗ DirectSum.component ℂ ι _ i) ?_ c
        refine DirectSum.linearMap_ext ℂ fun j => LinearMap.ext fun f => ?_
        show incl (DirectSum.lof ℂ ι _ j f) i = (DirectSum.component ℂ ι _ i
          (DirectSum.lof ℂ ι (fun i => (A ⟶ a i)) j f)).1
        erw [DirectSum.toModule_lof]
        show Finsupp.single j f.1 i = _
        by_cases hij : j = i
        · subst hij
          rw [Finsupp.single_eq_same, DirectSum.component.lof_self]
        · rw [Finsupp.single_eq_of_ne (Ne.symm hij), DirectSum.component.of, dif_neg hij]
          rfl
      rw [← hc, ← hc, h']
    · obtain ⟨c, hc⟩ := hbij.2 g.1
      let R : (ι →₀ Y.ring (φ.base B.pos)) →ₗ[ℂ] DirectSum ι fun i => (A ⟶ a i) :=
        Finsupp.lsum ℂ fun i =>
          DirectSum.lof ℂ ι (fun i => (A ⟶ a i)) i ∘ₗ
            homComponent (X := Y) hA A.wt (B.wt - w i)
      refine ⟨R c, Subtype.ext ?_⟩
      have key : ∀ c, φ.freeSum u (incl (R c)) =
          (X.coaction B.pos (φ.freeSum u c)).coeff (B.wt - A.wt) := fun c => by
        induction c using Finsupp.induction_linear with
        | zero => simp
        | add c c' h h' =>
          simp only [map_add, h, h', AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        | single i f =>
          rw [freeSum_single, Finsupp.lsum_single, LinearMap.comp_apply]
          erw [DirectSum.toModule_lof]
          rw [mul_comm (φ.app B.pos f) (u i), coeff_coaction_mul (hu i), φ.equivariant,
            coeff_eval₂_C_comp, mul_comm (u i), show B.wt - A.wt - w i = B.wt - w i - A.wt by ring]
          exact φ.freeSum_single u i _
      rw [hL, key c, hc, (mem_piece _).1 g.2.1, coeff_C_mul_T, if_pos rfl]

instance hasFreeFunctions_fst (X : GradedRingDiagram P) (Y : GradedRingDiagram Q) :
    (Map.fst X Y).HasFreeFunctions where
  exists_basis U := by
    classical
    obtain ⟨ι, w, b, hb⟩ := exists_homogeneous_basis Y U.2
    refine ⟨ι, w, fun i => (1 : X.ring U.1) ⊗ₜ[ℂ] b i, fun i => ?_, ?_⟩
    · refine (mem_piece _).2 ((prodCoaction_tmul (one_mem_piece _) (hb i)).trans ?_)
      rw [zero_add]
      rfl
    · have h : (Map.fst X Y).freeSum (fun i => (1 : X.ring U.1) ⊗ₜ[ℂ] b i) =
          (TensorProduct.equivFinsuppOfBasisRight (M := X.ring U.1) b).symm.toLinearMap := by
        refine Finsupp.lhom_ext fun i f => ?_
        refine ((Map.fst X Y).freeSum_single _ i f).trans
          (Eq.trans ?_ (equivFinsuppOfBasisRight_symm_apply (M := X.ring U.1) b (Finsupp.single i f)).symm)
        erw [Finsupp.sum_single_index (by simp)]
        exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by erw [mul_one, one_mul])
      rw [h]
      exact LinearEquiv.bijective _

instance hasFreeFunctions_snd (X : GradedRingDiagram P) (Y : GradedRingDiagram Q) :
    (Map.snd X Y).HasFreeFunctions where
  exists_basis U := by
    classical
    obtain ⟨ι, w, b, hb⟩ := exists_homogeneous_basis X U.1
    refine ⟨ι, w, fun i => b i ⊗ₜ[ℂ] (1 : Y.ring U.2), fun i => ?_, ?_⟩
    · refine (mem_piece _).2 ((prodCoaction_tmul (hb i) (one_mem_piece _)).trans ?_)
      rw [add_zero]
      rfl
    · have h : (Map.snd X Y).freeSum (fun i => b i ⊗ₜ[ℂ] (1 : Y.ring U.2)) =
          (TensorProduct.equivFinsuppOfBasisLeft (N := Y.ring U.2) b).symm.toLinearMap := by
        refine Finsupp.lhom_ext fun i f => ?_
        refine ((Map.snd X Y).freeSum_single _ i f).trans
          (Eq.trans ?_ (equivFinsuppOfBasisLeft_symm_apply (N := Y.ring U.2) b (Finsupp.single i f)).symm)
        erw [Finsupp.sum_single_index (by simp)]
        exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by erw [mul_one, one_mul])
      rw [h]
      exact LinearEquiv.bijective _

instance hasFreeFunctions_comp (ψ : Map Y Z) [φ.HasFreeFunctions] [ψ.HasFreeFunctions] :
    (φ.comp ψ).HasFreeFunctions where
  exists_basis U := by
    obtain ⟨ι, w, u, hu, hbij⟩ := HasFreeFunctions.exists_basis (φ := φ) U
    obtain ⟨κ, w', v, hv, hbij'⟩ := HasFreeFunctions.exists_basis (φ := ψ) (φ.base U)
    refine ⟨ι × κ, fun p => w' p.2 + w p.1, fun p => φ.app U (v p.2) * u p.1,
      fun p => mul_mem_piece (φ.app_mem_piece (hv p.2)) (hu p.1), ?_⟩
    have h : (φ.comp ψ).freeSum (fun p : ι × κ => φ.app U (v p.2) * u p.1) = φ.freeSum u ∘ₗ
        (Finsupp.mapRange.linearMap (ψ.freeSum v)) ∘ₗ
          (Finsupp.curryLinearEquiv ℂ).toLinearMap := by
      refine Finsupp.lhom_ext fun p f => ?_
      obtain ⟨i, j⟩ := p
      refine ((φ.comp ψ).freeSum_single _ _ f).trans ?_
      show φ.app U (ψ.app (φ.base U) f) * (φ.app U (v j) * u i) =
        φ.freeSum u (Finsupp.mapRange.linearMap (ψ.freeSum v)
          ((Finsupp.curryLinearEquiv ℂ) (Finsupp.single (i, j) f)))
      refine Eq.trans ?_ (congrArg (fun c => φ.freeSum u (Finsupp.mapRange.linearMap (ψ.freeSum v) c))
        (Finsupp.curry_single (i, j) f)).symm
      refine Eq.trans ?_ (congrArg (φ.freeSum u) (Finsupp.mapRange_single
        (hf := map_zero _) (a := i) (b := Finsupp.single j f))).symm
      erw [φ.freeSum_single u i, ψ.freeSum_single v j f, map_mul, mul_assoc]
    rw [h]
    show Function.Bijective (φ.freeSum u ∘ Finsupp.mapRange (ψ.freeSum v) (map_zero _) ∘
      (Finsupp.curryLinearEquiv ℂ))
    refine hbij.comp (Function.Bijective.comp
      (g := Finsupp.mapRange (ψ.freeSum v) (map_zero _)) ⟨?_, ?_⟩ (LinearEquiv.bijective _))
    · exact Finsupp.mapRange_injective _ (map_zero _) hbij'.1
    · exact Finsupp.mapRange_surjective _ (map_zero _) hbij'.2

end Map

/-- **Derived pullback along a morphism with free functions is pullback applied termwise.** -/
def derivedPullbackIsoTensor (φ : Map X Y) [φ.HasFreeFunctions] :
    derivedPullback φ ≅ (RightModule.tensorWith φ.bimodule).mapDerivedCategory :=
  RightModule.derivedTotalisationBarIso φ.bimodule

end AlgebraicGeometry.GradedRingDiagram

end
