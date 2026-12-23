import Canon.Lemmas.ClassicalLanglands.SquareRoot.InducedBaseChange
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.StrictPath
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Base change of levels

Along a map of levels in which the kernel of the retraction generates that of the target, the
classical fibre maps flatly when `C` does, and, when `B` maps flatly, the conormal module is
extended by base change.

## Main results

* `RingHom.Flat.quotientMap_map`: flat maps modulo an ideal;
* `RingHom.Flat.isBaseChangeMap_ideal`: an ideal along a flat map;
* `DerivedGeometry.SupportConditions.ClassicalFibre.map_flat`;
* `DerivedGeometry.SupportConditions.isBaseChangeMap_conormalMap`.
-/

universe u

open scoped TensorProduct

namespace RingHom.Flat

variable {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* S}

/-- A flat map stays flat modulo an ideal and the ideal it generates. -/
theorem quotientMap_map (hφ : φ.Flat) (J : Ideal R) :
    (Ideal.quotientMap (J.map φ) φ Ideal.le_comap_map).Flat := by
  let := φ.toAlgebra
  have : Module.Flat R S := hφ
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor S J
  have h : Module.Flat (R ⧸ J) (S ⧸ J.map (algebraMap R S)) :=
    Module.Flat.of_linearEquiv e.toLinearEquiv
  have hf := RingHom.flat_algebraMap_iff.2 h
  have : algebraMap (R ⧸ J) (S ⧸ J.map (algebraMap R S)) =
      Ideal.quotientMap (J.map φ) φ Ideal.le_comap_map :=
    Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)
  exact this ▸ hf

/-- Along a flat map an ideal has the generated ideal as base change. -/
theorem isBaseChangeMap_ideal (hφ : φ.Flat) (I : Ideal R) (I' : Ideal S) (hI : I' = I.map φ)
    (u : I →+ I') (hu : ∀ x : I, (u x : S) = φ x) : φ.IsBaseChangeMap u := by
  subst hI
  let := φ.toAlgebra
  have : Module.Flat R S := hφ
  let f : I →ₗ[R] I.map φ :=
    { toFun := u
      map_add' := map_add u
      map_smul' := fun r x => Subtype.ext ((hu _).trans ((map_mul φ r x.1).trans
        ((congrArg (φ r * ·) (hu x).symm).trans (Algebra.smul_def r (u x : S)).symm))) }
  refine RingHom.IsBaseChangeMap.of_isBaseChange (S := S) (f := f) ?_ rfl fun _ => rfl
  let l : S ⊗[R] I →ₗ[S] I.map φ :=
    TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton S (I →ₗ[R] I.map φ) f)
  refine IsBaseChange.of_equiv (LinearEquiv.ofBijective l ⟨?_, ?_⟩) fun x => ?_
  · have hinj : Function.Injective (I.subtype.lTensor S) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
    have hcomp : ∀ z, (l z : S) = TensorProduct.rid R S (I.subtype.lTensor S z) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, Submodule.coe_add, ha, hb]
      | tmul s x =>
        refine (congrArg (s * ·) (hu x)).trans ?_
        rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Algebra.smul_def, mul_comm]
        rfl
    exact fun a b h => hinj ((TensorProduct.rid R S).injective
      ((hcomp a).symm.trans ((congrArg Subtype.val h).trans (hcomp b))))
  · rintro ⟨y, hy⟩
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨1 ⊗ₜ ⟨x, hx⟩, Subtype.ext ((one_mul _).trans (hu ⟨x, hx⟩))⟩
    | zero => exact ⟨0, map_zero l⟩
    | add a b _ _ ha hb =>
      obtain ⟨za, hza⟩ := ha
      obtain ⟨zb, hzb⟩ := hb
      exact ⟨za + zb, by rw [map_add, hza, hzb]; rfl⟩
    | smul s a _ ha =>
      obtain ⟨za, hza⟩ := ha
      exact ⟨s • za, by rw [map_smul, hza]; rfl⟩
  · exact one_smul S (f x)

end RingHom.Flat

namespace DerivedGeometry.SupportConditions

variable {k : Type u} [CommRing k] {A B C A' B' C' : Type u} [CommRing A] [CommRing B] [CommRing C]
  [CommRing A'] [CommRing B'] [CommRing C'] [Algebra k A] [Algebra k B] [Algebra k C]
  [Algebra k A'] [Algebra k B'] [Algebra k C'] {ε : B →ₐ[k] A} {γ : B →ₐ[k] C}
  {ε' : B' →ₐ[k] A'} {γ' : B' →ₐ[k] C'} {fA : A →ₐ[k] A'} {fB : B →ₐ[k] B'} {fC : C →ₐ[k] C'}
  (hε : ∀ b, ε' (fB b) = fA (ε b)) (hγ : ∀ b, γ' (fB b) = fC (γ b))
  (hker : RingHom.ker ε' = (RingHom.ker ε).map fB)

include hker in
/-- **The classical fibres map flatly** when `C` does. -/
theorem ClassicalFibre.map_flat (hC : fC.toRingHom.Flat) :
    (ClassicalFibre.map hε hγ).toRingHom.Flat := by
  have hJ : (RingHom.ker ε').map γ' = ((RingHom.ker ε).map γ).map fC.toRingHom := by
    rw [hker]
    refine (Ideal.map_map fB.toRingHom γ'.toRingHom).trans
      (Eq.trans ?_ (Ideal.map_map γ.toRingHom fC.toRingHom).symm)
    exact congrArg (fun g => Ideal.map g (RingHom.ker ε)) (RingHom.ext hγ)
  have h : (Ideal.quotEquivOfEq hJ.symm).toRingHom.Flat :=
    RingHom.Flat.of_bijective (Ideal.quotEquivOfEq hJ.symm).bijective
  have he : (ClassicalFibre.map hε hγ).toRingHom =
      (Ideal.quotEquivOfEq hJ.symm).toRingHom.comp (Ideal.quotientMap _ fC.toRingHom
        (Ideal.le_comap_map (I := (RingHom.ker ε).map γ))) :=
    Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)
  exact he ▸ (hC.quotientMap_map _).comp h

include hker in
/-- **The conormal module is extended by base change** along a flat map of `B`. -/
theorem isBaseChangeMap_conormalMap (hB : fB.toRingHom.Flat) :
    (ClassicalFibre.map hε hγ).toRingHom.IsBaseChangeMap (conormalMap hε hγ) where
  map_smul c x := conormalMap_smul hε hγ c x
  existsUnique P _ _ v hv := by
    let φ := ClassicalFibre.map hε hγ
    let : Module B' P := Module.compHom P (algebraMap B' (ClassicalFibre ε' γ'))
    have : IsScalarTower B' (ClassicalFibre ε' γ') P := .of_algebraMap_smul fun _ _ => rfl
    let u : RingHom.ker ε →+ RingHom.ker ε' :=
      AddMonoidHom.mk' (fun i => ⟨fB i.1, mem_ker_of_mem_ker hε i.2⟩)
        fun i j => Subtype.ext (map_add fB i.1 j.1)
    let v₁ : RingHom.ker ε →+ P :=
      AddMonoidHom.mk' (fun i => v (1 ⊗ₜ i)) fun i j => by rw [TensorProduct.tmul_add, map_add]
    have hv₁ : ∀ (b : B) i, v₁ (b • i) = fB b • v₁ i := fun b i => by
      show v (1 ⊗ₜ (b • i)) = algebraMap B' (ClassicalFibre ε' γ') (fB b) • v (1 ⊗ₜ i)
      rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul (ClassicalFibre ε γ) b, hv]
      exact congrArg (· • v (1 ⊗ₜ i)) (ClassicalFibre.map_algebraMap hε hγ b)
    obtain ⟨w₀, hw₀, hu₀⟩ :=
      (hB.isBaseChangeMap_ideal _ _ hker u fun _ => rfl).existsUnique P v₁ hv₁
    let W : Conormal ε' γ' →ₗ[ClassicalFibre ε' γ'] P :=
      TensorProduct.AlgebraTensorModule.lift
        (LinearMap.toSpanSingleton (ClassicalFibre ε' γ') (RingHom.ker ε' →ₗ[B'] P) w₀)
    refine ⟨W, fun x => ?_, fun W' hW' => ?_⟩
    · induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul c i =>
        have hc : v (c ⊗ₜ i) = φ c • v (1 ⊗ₜ i) := by
          refine (congrArg v ?_).trans (hv c (1 ⊗ₜ i))
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [conormalMap_tmul, hc]
        exact congrArg (φ c • ·) (hw₀ i)
    · refine TensorProduct.AlgebraTensorModule.ext fun c i => ?_
      have h : (W'.restrictScalars B').comp
          (TensorProduct.mk B' (ClassicalFibre ε' γ') (RingHom.ker ε') 1) = w₀ := hu₀ _ fun i => by
        refine Eq.trans ?_ (hW' (1 ⊗ₜ i))
        refine congrArg W' ?_
        rw [conormalMap_tmul, map_one (ClassicalFibre.map hε hγ)]
        rfl
      have hi : W' (1 ⊗ₜ i) = w₀ i := LinearMap.congr_fun h i
      rw [show c ⊗ₜ[B'] i = c • ((1 : ClassicalFibre ε' γ') ⊗ₜ[B'] i) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, map_smul, hi]
      exact congrArg (c • ·) (one_smul _ _).symm

end DerivedGeometry.SupportConditions
