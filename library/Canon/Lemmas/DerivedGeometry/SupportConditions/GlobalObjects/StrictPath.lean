import Canon.Lemmas.DerivedGeometry.Cells.PolynomialExtension
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.PathForms
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.ExteriorMap
import Canon.Lemmas.DerivedGeometry.SupportConditions.KoszulChart
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Derivation.Basic

/-!
# The strict path of a section

Let `σ : A → B` have the retraction `ε : B → A`, with kernel `I`, and let `γ : B → C` be a map.
The exterior algebra `L`, in degree one, of `W = C̄ ⊗_B I` over `C̄ = C / γ(I)` receives `A` and
`C`, and the two composites out of `B` are joined by the path `b ↦ b̄ + [b - σ ε b] dt`, natural
in the data.

* `DerivedGeometry.SupportConditions.ClassicalFibre ε γ`, `Conormal ε γ`: the ring and the module;
* `DerivedGeometry.SupportConditions.conormalDerivation`: the class of `b - σ ε b`;
* `DerivedGeometry.SupportConditions.strictPath`: the path;
* `DerivedGeometry.SupportConditions.exists_strictPath_cells`: the path on cells killing the
  kernel of `ε`;
* `DerivedGeometry.SupportConditions.levelDiagram`: the diagram of a diagram of levels.
-/

universe u

open CategoryTheory CommDGAlgCat
open scoped TensorProduct

namespace DerivedGeometry.SupportConditions

variable {k : Type u} [CommRing k]

/-- Paths linear in the time: the constants plus a speed times the differential of time. -/
theorem linearPath_mul {S : CommDGAlgCat.{u} k} {p p' q q' : S.obj.carrier}
    (hp' : p' ∈ S.obj.deg 0) (hq : q ∈ S.obj.deg 1)
    (hq' : q' ∈ S.obj.deg 1) :
    ((PathForms.const S).hom.toAlgHom p + (PathForms.const S).hom.toAlgHom q * PathForms.tau S) *
      ((PathForms.const S).hom.toAlgHom p' +
        (PathForms.const S).hom.toAlgHom q' * PathForms.tau S) =
      (PathForms.const S).hom.toAlgHom (p * p') +
        (PathForms.const S).hom.toAlgHom (p * q' + p' * q) * PathForms.tau S := by
  have h₁ : PathForms.tau S * (PathForms.const S).hom.toAlgHom p' =
      (PathForms.const S).hom.toAlgHom p' * PathForms.tau S := by
    simpa using (PathForms.obj S).property PathForms.tau_mem ((PathForms.const S).hom.map_mem hp')
  have h₂ : PathForms.tau S * (PathForms.const S).hom.toAlgHom q' =
      -((PathForms.const S).hom.toAlgHom q' * PathForms.tau S) := by
    simpa using (PathForms.obj S).property PathForms.tau_mem ((PathForms.const S).hom.map_mem hq')
  have h₃ : q * p' = p' * q := by simpa using S.property hq hp'
  have hc : (PathForms.const S).hom.toAlgHom q * (PathForms.const S).hom.toAlgHom p' =
      (PathForms.const S).hom.toAlgHom p' * (PathForms.const S).hom.toAlgHom q := by
    rw [← map_mul, h₃, map_mul]
  simp only [add_mul, mul_add, map_add, map_mul, mul_assoc, h₁]
  rw [← mul_assoc (PathForms.tau S) ((PathForms.const S).hom.toAlgHom q'), h₂, neg_mul,
    mul_assoc, PathForms.tau_mul_tau, mul_zero, neg_zero, mul_zero, add_zero,
    ← mul_assoc ((PathForms.const S).hom.toAlgHom q), hc, mul_assoc]
  abel

/-- A path linear in the time out of cycles is a cycle of degree zero. -/
theorem linearPath_mem {S : CommDGAlgCat.{u} k} {p q : S.obj.carrier} (hp : p ∈ S.zeroCycles)
    (hq : q ∈ S.obj.deg 1) (hdq : S.obj.d q = 0) :
    (PathForms.const S).hom.toAlgHom p + (PathForms.const S).hom.toAlgHom q * PathForms.tau S ∈
      zeroCycles (PathForms.obj S) := by
  have h : (PathForms.const S).hom.toAlgHom q * PathForms.tau S ∈
      (PathForms.obj S).obj.deg ((1 : ℤ) + -1) :=
    SetLike.mul_mem_graded ((PathForms.const S).hom.map_mem hq) PathForms.tau_mem
  rw [add_neg_cancel] at h
  refine ⟨add_mem ((PathForms.const S).hom.map_mem hp.1) h, ?_⟩
  rw [map_add, ← (PathForms.const S).hom.map_d, hp.2,
    (PathForms.obj S).obj.d_mul _ ((PathForms.const S).hom.map_mem hq),
    ← (PathForms.const S).hom.map_d, hdq, PathForms.d_tau, map_zero, zero_mul, mul_zero,
    smul_zero, add_zero, add_zero]

section Level

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra k A] [Algebra k B]
  [Algebra k C] (σ : A →ₐ[k] B) (ε : B →ₐ[k] A) (γ : B →ₐ[k] C)

/-- The ring `C / γ (ker ε)`. -/
def ClassicalFibre : Type u :=
  C ⧸ (RingHom.ker ε).map γ

noncomputable instance : CommRing (ClassicalFibre ε γ) :=
  inferInstanceAs (CommRing (C ⧸ (RingHom.ker ε).map γ))

noncomputable instance : Algebra k (ClassicalFibre ε γ) :=
  inferInstanceAs (Algebra k (C ⧸ (RingHom.ker ε).map γ))

/-- The map from `C`. -/
noncomputable def ClassicalFibre.mk : C →ₐ[k] ClassicalFibre ε γ :=
  Ideal.Quotient.mkₐ k _

noncomputable instance : Algebra B (ClassicalFibre ε γ) :=
  ((ClassicalFibre.mk ε γ).comp γ).toRingHom.toAlgebra

instance : IsScalarTower k B (ClassicalFibre ε γ) :=
  IsScalarTower.of_algebraMap_eq fun r => (((ClassicalFibre.mk ε γ).comp γ).commutes r).symm

/-- Elements with the same value under `ε` agree in the classical fibre. -/
theorem ClassicalFibre.algebraMap_eq_of_eq {b b' : B} (h : ε b = ε b') :
    algebraMap B (ClassicalFibre ε γ) b = algebraMap B (ClassicalFibre ε γ) b' := by
  show Ideal.Quotient.mk _ (γ b) = Ideal.Quotient.mk _ (γ b')
  rw [Ideal.Quotient.eq, ← map_sub]
  exact Ideal.mem_map_of_mem γ (RingHom.mem_ker.2 (by rw [map_sub, h, sub_self]))

/-- The module `C̄ ⊗_B ker ε`. -/
abbrev Conormal : Type u :=
  ClassicalFibre ε γ ⊗[B] RingHom.ker ε

variable (hσ : ∀ a, ε (σ a) = a)

/-- The element `b - σ ε b` of the kernel of `ε`. -/
def kernelPart (b : B) : RingHom.ker ε :=
  ⟨b - σ (ε b), by rw [RingHom.mem_ker, map_sub, hσ, sub_self]⟩

/-- The class of `b - σ ε b`, a derivation. -/
noncomputable def conormalDerivation : Derivation k B (Conormal ε γ) :=
  Derivation.mk'
    { toFun := fun b => 1 ⊗ₜ[B] kernelPart σ ε hσ b
      map_add' := fun b c => by
        rw [← TensorProduct.tmul_add]
        exact congrArg (fun x => (1 : ClassicalFibre ε γ) ⊗ₜ[B] x) (Subtype.ext (by
          show b + c - σ (ε (b + c)) = b - σ (ε b) + (c - σ (ε c))
          rw [map_add, map_add]
          ring))
      map_smul' := fun r b => by
        rw [RingHom.id_apply, ← TensorProduct.tmul_smul]
        exact congrArg (fun x => (1 : ClassicalFibre ε γ) ⊗ₜ[B] x) (Subtype.ext (by
          show r • b - σ (ε (r • b)) = r • (b - σ (ε b))
          rw [map_smul, map_smul, smul_sub])) }
    fun b c => by
      have h : (σ (ε b) • (1 : ClassicalFibre ε γ)) = b • (1 : ClassicalFibre ε γ) := by
        rw [Algebra.smul_def, Algebra.smul_def,
          ClassicalFibre.algebraMap_eq_of_eq ε γ (hσ (ε b))]
      show (1 : ClassicalFibre ε γ) ⊗ₜ[B] kernelPart σ ε hσ (b * c) =
        b • ((1 : ClassicalFibre ε γ) ⊗ₜ[B] kernelPart σ ε hσ c) +
          c • ((1 : ClassicalFibre ε γ) ⊗ₜ[B] kernelPart σ ε hσ b)
      conv_rhs => rw [TensorProduct.smul_tmul', ← h, TensorProduct.smul_tmul,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul, ← TensorProduct.tmul_add]
      exact congrArg (fun x => (1 : ClassicalFibre ε γ) ⊗ₜ[B] x) (Subtype.ext (by
        show b * c - σ (ε (b * c)) = σ (ε b) * (c - σ (ε c)) + c * (b - σ (ε b))
        rw [map_mul, map_mul]
        ring))

variable (k) in
/-- The exterior algebra of the conormal module, in degree one. -/
noncomputable abbrev levelAlgebra : CommDGAlgCat.{u} k :=
  exteriorDG k (ClassicalFibre ε γ) (Conormal ε γ)

/-- The scalars, as cycles of degree zero. -/
noncomputable def scalarCycles : ClassicalFibre ε γ →ₐ[k] (levelAlgebra k ε γ).zeroCycles :=
  (IsScalarTower.toAlgHom k (ClassicalFibre ε γ) _).codRestrict _ fun c =>
    ⟨show algebraMap (ClassicalFibre ε γ) (ExteriorAlgebra _ (Conormal ε γ)) c ∈
        exteriorDeg k (ClassicalFibre ε γ) (Conormal ε γ) ((0 : ℕ) : ℤ) from
      mem_exteriorDeg.2 (SetLike.algebraMap_mem_graded _ c), rfl⟩

/-- The map from `C`. -/
noncomputable def fromTarget : ofAlgebra k C ⟶ levelAlgebra k ε γ :=
  ofZeroCyclesHom ((scalarCycles ε γ).comp (ClassicalFibre.mk ε γ))

/-- The map from `A`. -/
noncomputable def fromBase : ofAlgebra k A ⟶ levelAlgebra k ε γ :=
  ofZeroCyclesHom (((scalarCycles ε γ).comp (IsScalarTower.toAlgHom k B _)).comp σ)

/-- The map from `B`. -/
noncomputable def fromTotal : ofAlgebra k B ⟶ levelAlgebra k ε γ :=
  ofZeroCyclesHom ((scalarCycles ε γ).comp (IsScalarTower.toAlgHom k B _))

theorem fromTotal_apply (b : B) : (fromTotal ε γ).hom.toAlgHom b =
    algebraMap (ClassicalFibre ε γ) (ExteriorAlgebra _ (Conormal ε γ))
      (algebraMap B (ClassicalFibre ε γ) b) := rfl

theorem fromTarget_map (b : B) :
    (fromTarget ε γ).hom.toAlgHom (γ b) = (fromTotal ε γ).hom.toAlgHom b := rfl

include hσ in
theorem fromBase_map (b : B) :
    (fromBase σ ε γ).hom.toAlgHom (ε b) = (fromTotal ε γ).hom.toAlgHom b :=
  congrArg (algebraMap (ClassicalFibre ε γ) (ExteriorAlgebra (ClassicalFibre ε γ) (Conormal ε γ)))
    (ClassicalFibre.algebraMap_eq_of_eq ε γ (hσ (ε b)))

/-- The class of `b - σ ε b` as a generator of degree one. -/
noncomputable def pathSpeed : B →ₗ[k] (levelAlgebra k ε γ).obj.carrier :=
  ((ExteriorAlgebra.ι (ClassicalFibre ε γ)).restrictScalars k).comp
    ((conormalDerivation σ ε γ hσ : B →ₗ[k] Conormal ε γ))

theorem pathSpeed_apply (b : B) : pathSpeed σ ε γ hσ b =
    ExteriorAlgebra.ι (ClassicalFibre ε γ) (conormalDerivation σ ε γ hσ b) := rfl

theorem pathSpeed_mem (b : B) : pathSpeed σ ε γ hσ b ∈ (levelAlgebra k ε γ).obj.deg 1 :=
  ι_mem_exteriorDG _

theorem pathSpeed_mul (b c : B) : pathSpeed σ ε γ hσ (b * c) =
    (fromTotal ε γ).hom.toAlgHom b * pathSpeed σ ε γ hσ c +
      (fromTotal ε γ).hom.toAlgHom c * pathSpeed σ ε γ hσ b := by
  rw [pathSpeed_apply, pathSpeed_apply, pathSpeed_apply, Derivation.leibniz, fromTotal_apply,
    fromTotal_apply, ← IsScalarTower.algebraMap_smul (ClassicalFibre ε γ) b,
    ← IsScalarTower.algebraMap_smul (ClassicalFibre ε γ) c, map_add, map_smul, map_smul,
    Algebra.smul_def, Algebra.smul_def]

/-- The value of the path. -/
noncomputable def pathValue : B →ₗ[k] (PathForms.obj (levelAlgebra k ε γ)).obj.carrier :=
  (PathForms.const _).hom.toAlgHom.toLinearMap.comp (fromTotal ε γ).hom.toAlgHom.toLinearMap +
    (LinearMap.mulRight k (PathForms.tau _)).comp
      ((PathForms.const _).hom.toAlgHom.toLinearMap.comp (pathSpeed σ ε γ hσ))

theorem pathValue_mem (b : B) :
    pathValue σ ε γ hσ b ∈ zeroCycles (PathForms.obj (levelAlgebra k ε γ)) := by
  exact linearPath_mem (mem_zeroCycles_of_hom (fromTotal ε γ) b) (pathSpeed_mem σ ε γ hσ b) rfl

theorem pathValue_one : pathValue σ ε γ hσ 1 = 1 := by
  have h : pathSpeed σ ε γ hσ 1 = 0 := by
    rw [pathSpeed_apply, Derivation.map_one_eq_zero]
    exact map_zero _
  show (PathForms.const (levelAlgebra k ε γ)).hom.toAlgHom ((fromTotal ε γ).hom.toAlgHom 1) +
    (PathForms.const (levelAlgebra k ε γ)).hom.toAlgHom (pathSpeed σ ε γ hσ 1) *
      PathForms.tau (levelAlgebra k ε γ) = 1
  rw [h, map_zero, zero_mul, add_zero, map_one, map_one]

theorem pathValue_mul (b c : B) :
    pathValue σ ε γ hσ (b * c) = pathValue σ ε γ hσ b * pathValue σ ε γ hσ c := by
  show (PathForms.const _).hom.toAlgHom ((fromTotal ε γ).hom.toAlgHom (b * c)) +
    (PathForms.const _).hom.toAlgHom (pathSpeed σ ε γ hσ (b * c)) * PathForms.tau _ = _
  rw [map_mul (fromTotal ε γ).hom.toAlgHom b c, pathSpeed_mul]
  exact (linearPath_mul
    ((fromTotal ε γ).hom.map_mem (mem_degreeZeroDeg_zero c)) (pathSpeed_mem σ ε γ hσ b)
    (pathSpeed_mem σ ε γ hσ c)).symm

/-- **The strict path** from the composite through `C` to the composite through `A`. -/
noncomputable def strictPath : ofAlgebra k B ⟶ PathForms.obj (levelAlgebra k ε γ) :=
  ofZeroCyclesHom ((AlgHom.ofLinearMap (pathValue σ ε γ hσ) (pathValue_one σ ε γ hσ)
    (pathValue_mul σ ε γ hσ)).codRestrict _ (pathValue_mem σ ε γ hσ))

theorem strictPath_apply (b : B) : (strictPath σ ε γ hσ).hom.toAlgHom b =
    (PathForms.const _).hom.toAlgHom ((fromTotal ε γ).hom.toAlgHom b) +
      (PathForms.const _).hom.toAlgHom (pathSpeed σ ε γ hσ b) * PathForms.tau _ := rfl

/-- Both ends of the path are the map from `B`. -/
theorem strictPath_eval (v : Fin 2) :
    strictPath σ ε γ hσ ≫ PathForms.eval _ v = fromTotal ε γ := by
  refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun b => ?_))
  show (PathForms.eval _ v).hom.toAlgHom ((strictPath σ ε γ hσ).hom.toAlgHom b) = _
  rw [strictPath_apply, map_add, map_mul, PathForms.eval_tau, mul_zero, add_zero,
    PathForms.eval_const]

/-- **The path on cells.** A model of `B` with cells of degree one killing cycles whose values lie
in the kernel of `ε` carries the path on, with end at the composite through `A` zero on the cells
and end at the composite through `C` their classes in degree one. -/
theorem exists_strictPath_cells [Algebra ℚ k] {U : CommDGAlgCat.{u} k}
    (q : U ⟶ ofAlgebra k B) {n : ℕ} (t : Fin n → U.zeroCycles)
    (ht : ∀ j, ε (q.hom.toAlgHom (t j).1) = 0) :
    ∃ H : (chartCells t).total ⟶ PathForms.obj (levelAlgebra k ε γ),
      (chartCells t).incl ≫ H = q ≫ strictPath σ ε γ hσ ∧
      (∀ j, (PathForms.eval _ 1).hom.toAlgHom (H.hom.toAlgHom ((chartCells t).gen (ULift.up j))) =
        0) ∧
      ∀ j, (PathForms.eval _ 0).hom.toAlgHom (H.hom.toAlgHom ((chartCells t).gen (ULift.up j))) =
        pathSpeed σ ε γ hσ (q.hom.toAlgHom (t j).1) := by
  let S := levelAlgebra k ε γ
  let w : ULift.{u} (Fin n) → (PathForms.obj S).obj.carrier := fun j =>
    (PathForms.const S).hom.toAlgHom (pathSpeed σ ε γ hσ (q.hom.toAlgHom (t j.down).1)) *
      (1 - PathForms.coord S)
  have hc : ∀ j, (1 - PathForms.coord S) ∈ (PathForms.obj S).obj.deg 0 ∧
      (PathForms.const S).hom.toAlgHom (pathSpeed σ ε γ hσ (q.hom.toAlgHom (t j).1)) ∈
        (PathForms.obj S).obj.deg 1 := fun j =>
    ⟨sub_mem (SetLike.one_mem_graded _) PathForms.coord_mem,
      (PathForms.const S).hom.map_mem (pathSpeed_mem σ ε γ hσ _)⟩
  have hw : ∀ j, w j ∈ (PathForms.obj S).obj.deg (((chartCells t).degree j : ℕ) : ℤ) := fun j => by
    show w j ∈ (PathForms.obj S).obj.deg ((1 : ℕ) : ℤ)
    simpa using SetLike.mul_mem_graded (hc j.down).2 (hc j.down).1
  let H : (chartCells t).total ⟶ PathForms.obj S :=
    CellExtension.lift (q ≫ strictPath σ ε γ hσ) hw fun j => by
      rw [show (chartCells t).val j =
        FreeExtension.monomial U (chartCells t).degree 0 (t j.down).1 from rfl,
        CellExtension.extend_coeff]
      show (PathForms.obj S).obj.d (w j) =
        (strictPath σ ε γ hσ).hom.toAlgHom (q.hom.toAlgHom (t j.down).1)
      have h0 : (fromTotal ε γ).hom.toAlgHom (q.hom.toAlgHom (t j.down).1) = 0 := by
        rw [← fromBase_map σ ε γ hσ, ht, map_zero]
      rw [strictPath_apply, h0, map_zero, zero_add, (PathForms.obj S).obj.d_mul _ (hc j.down).2,
        ← (PathForms.const S).hom.map_d, map_sub, DGAlgCat.d_unit, PathForms.d_coord]
      show (PathForms.const S).hom.toAlgHom 0 * _ + _ = _
      simp
      rfl
  refine ⟨H, CellExtension.incl_lift _ _ _, fun j => ?_, fun j => ?_⟩
  · rw [CellExtension.lift_gen]
    show (PathForms.eval S 1).hom.toAlgHom (w (ULift.up j)) = 0
    rw [map_mul, map_sub, map_one, PathForms.eval_coord, if_pos rfl, sub_self, mul_zero]
  · rw [CellExtension.lift_gen]
    show (PathForms.eval S 0).hom.toAlgHom (w (ULift.up j)) = _
    rw [map_mul, map_sub, map_one, PathForms.eval_coord, PathForms.eval_const,
      if_neg (by decide), sub_zero, mul_one]

end Level

section Map

variable {A B C A' B' C' : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing A']
  [CommRing B']
  [CommRing C'] [Algebra k A] [Algebra k B] [Algebra k C] [Algebra k A'] [Algebra k B']
  [Algebra k C'] {ε : B →ₐ[k] A} {γ : B →ₐ[k] C} {ε' : B' →ₐ[k] A'} {γ' : B' →ₐ[k] C'}
  {fA : A →ₐ[k] A'} {fB : B →ₐ[k] B'} {fC : C →ₐ[k] C'}
  (hε : ∀ b, ε' (fB b) = fA (ε b)) (hγ : ∀ b, γ' (fB b) = fC (γ b))

include hε in
theorem mem_ker_of_mem_ker {b : B} (hb : b ∈ RingHom.ker ε) : fB b ∈ RingHom.ker ε' := by
  rw [RingHom.mem_ker, hε, RingHom.mem_ker.1 hb, map_zero]

/-- The map of classical fibres. -/
noncomputable def ClassicalFibre.map : ClassicalFibre ε γ →ₐ[k] ClassicalFibre ε' γ' :=
  Ideal.Quotient.liftₐ _ ((ClassicalFibre.mk ε' γ').comp fC) fun c hc => by
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨b, hb, rfl⟩ := hc
      show Ideal.Quotient.mk _ (fC (γ b)) = 0
      rw [← hγ, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem γ' (mem_ker_of_mem_ker hε hb)
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [smul_eq_mul, map_mul, hx, mul_zero]

theorem ClassicalFibre.map_mk (c : C) :
    ClassicalFibre.map hε hγ (ClassicalFibre.mk ε γ c) = ClassicalFibre.mk ε' γ' (fC c) := rfl

theorem ClassicalFibre.map_algebraMap (b : B) :
    ClassicalFibre.map hε hγ (algebraMap B _ b) = algebraMap B' _ (fB b) :=
  (ClassicalFibre.map_mk hε hγ (γ b)).trans (congrArg (ClassicalFibre.mk ε' γ') (hγ b).symm)

/-- The map of conormal modules, additively. -/
noncomputable def conormalMap : Conormal ε γ →+ Conormal ε' γ' :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun c => AddMonoidHom.mk'
      (fun i : RingHom.ker ε => ClassicalFibre.map hε hγ c ⊗ₜ[B']
        (⟨fB i.1, mem_ker_of_mem_ker hε i.2⟩ : RingHom.ker ε'))
      fun i j => by
        rw [← TensorProduct.tmul_add]
        exact congrArg _ (Subtype.ext (map_add fB i.1 j.1)))
      fun c d => AddMonoidHom.ext fun i => by
        show ClassicalFibre.map hε hγ (c + d) ⊗ₜ[B'] _ = _
        rw [map_add, TensorProduct.add_tmul]
        rfl)
    fun b c i => by
      show ClassicalFibre.map hε hγ (b • c) ⊗ₜ[B'] _ = ClassicalFibre.map hε hγ c ⊗ₜ[B'] _
      rw [Algebra.smul_def, map_mul, ClassicalFibre.map_algebraMap, ← Algebra.smul_def,
        TensorProduct.smul_tmul]
      exact congrArg _ (Subtype.ext (map_mul fB b i.1).symm)

/-- The map of conormal modules is semilinear. -/
theorem conormalMap_smul (c : ClassicalFibre ε γ) (x : Conormal ε γ) :
    conormalMap hε hγ (c • x) = ClassicalFibre.map hε hγ c • conormalMap hε hγ x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | tmul d i =>
    show ClassicalFibre.map hε hγ (c • d) ⊗ₜ[B'] _ = _
    rw [smul_eq_mul, map_mul]
    rfl

theorem conormalMap_tmul (c : ClassicalFibre ε γ) (i : RingHom.ker ε) :
    conormalMap hε hγ (c ⊗ₜ[B] i) = ClassicalFibre.map hε hγ c ⊗ₜ[B']
      (⟨fB i.1, mem_ker_of_mem_ker hε i.2⟩ : RingHom.ker ε') := rfl

/-- The map of the exterior algebras of two levels. -/
noncomputable def levelMap : levelAlgebra k ε γ ⟶ levelAlgebra k ε' γ' :=
  exteriorMap (ClassicalFibre.map hε hγ) (conormalMap hε hγ) (conormalMap_smul hε hγ)

variable {σ : A →ₐ[k] B} {σ' : A' →ₐ[k] B'} (hσ : ∀ a, ε (σ a) = a) (hσ' : ∀ a, ε' (σ' a) = a)
  (hfσ : ∀ a, σ' (fA a) = fB (σ a))

theorem fromTarget_levelMap (c : C) :
    (levelMap hε hγ).hom.toAlgHom ((fromTarget ε γ).hom.toAlgHom c) =
      (fromTarget ε' γ').hom.toAlgHom (fC c) :=
  exteriorAlgHom_algebraMap _ _ (conormalMap_smul hε hγ) _

theorem fromTotal_levelMap (b : B) :
    (levelMap hε hγ).hom.toAlgHom ((fromTotal ε γ).hom.toAlgHom b) =
      (fromTotal ε' γ').hom.toAlgHom (fB b) :=
  (exteriorAlgHom_algebraMap _ _ (conormalMap_smul hε hγ) _).trans
    (congrArg _ (ClassicalFibre.map_algebraMap hε hγ b))

include hfσ in
theorem fromBase_levelMap (a : A) :
    (levelMap hε hγ).hom.toAlgHom ((fromBase σ ε γ).hom.toAlgHom a) =
      (fromBase σ' ε' γ').hom.toAlgHom (fA a) :=
  (fromTotal_levelMap hε hγ (σ a)).trans
    (congrArg (fromTotal ε' γ').hom.toAlgHom (hfσ a).symm)

include hfσ in
theorem pathSpeed_levelMap (b : B) :
    (levelMap hε hγ).hom.toAlgHom (pathSpeed σ ε γ hσ b) = pathSpeed σ' ε' γ' hσ' (fB b) := by
  refine (exteriorAlgHom_ι _ _ (conormalMap_smul hε hγ) _).trans (congrArg (ExteriorAlgebra.ι _) ?_)
  show conormalMap hε hγ ((1 : ClassicalFibre ε γ) ⊗ₜ[B] kernelPart σ ε hσ b) =
    (1 : ClassicalFibre ε' γ') ⊗ₜ[B'] kernelPart σ' ε' hσ' (fB b)
  rw [conormalMap_tmul, map_one]
  exact congrArg _ (Subtype.ext (by
    show fB (b - σ (ε b)) = fB b - σ' (ε' (fB b))
    rw [map_sub, hε, hfσ]))

include hfσ in
/-- **The path is natural.** -/
theorem strictPath_levelMap (b : B) :
    (PathForms.map (levelMap hε hγ)).hom.toAlgHom ((strictPath σ ε γ hσ).hom.toAlgHom b) =
      (strictPath σ' ε' γ' hσ').hom.toAlgHom (fB b) := by
  rw [strictPath_apply, map_add, map_mul, PathForms.map_const, PathForms.map_const,
    PathForms.map_tau, fromTotal_levelMap, pathSpeed_levelMap hε hγ hσ hσ' hfσ, strictPath_apply]

theorem ClassicalFibre.map_eq_id {gA : A →ₐ[k] A} {gB : B →ₐ[k] B} {gC : C →ₐ[k] C}
    (hε₀ : ∀ b, ε (gB b) = gA (ε b)) (hγ₀ : ∀ b, γ (gB b) = gC (γ b)) (hC : ∀ c, gC c = c)
    (c : ClassicalFibre ε γ) : ClassicalFibre.map hε₀ hγ₀ c = c := by
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mkₐ_surjective k ((RingHom.ker ε).map γ) c
  exact congrArg (ClassicalFibre.mk ε γ) (hC c)

theorem conormalMap_eq_id {gA : A →ₐ[k] A} {gB : B →ₐ[k] B} {gC : C →ₐ[k] C}
    (hε₀ : ∀ b, ε (gB b) = gA (ε b)) (hγ₀ : ∀ b, γ (gB b) = gC (γ b)) (hB : ∀ b, gB b = b)
    (hC : ∀ c, gC c = c) (x : Conormal ε γ) : conormalMap hε₀ hγ₀ x = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact map_zero _
  | add x y hx hy => rw [map_add, hx, hy]
  | tmul c i =>
    rw [conormalMap_tmul, ClassicalFibre.map_eq_id hε₀ hγ₀ hC]
    exact congrArg _ (Subtype.ext (hB i.1))

theorem levelMap_eq_id {gA : A →ₐ[k] A} {gB : B →ₐ[k] B} {gC : C →ₐ[k] C}
    (hε₀ : ∀ b, ε (gB b) = gA (ε b)) (hγ₀ : ∀ b, γ (gB b) = gC (γ b)) (hB : ∀ b, gB b = b)
    (hC : ∀ c, gC c = c) : levelMap hε₀ hγ₀ = 𝟙 (levelAlgebra k ε γ) :=
  exteriorMap_id _ _ _ (ClassicalFibre.map_eq_id hε₀ hγ₀ hC)
    (conormalMap_eq_id hε₀ hγ₀ hB hC)

section Comp

variable {A'' B'' C'' : Type u} [CommRing A''] [CommRing B''] [CommRing C'']
  [Algebra k A''] [Algebra k B''] [Algebra k C''] {ε'' : B'' →ₐ[k] A''} {γ'' : B'' →ₐ[k] C''}
  {gA : A' →ₐ[k] A''} {gB : B' →ₐ[k] B''} {gC : C' →ₐ[k] C''}
  {hA : A →ₐ[k] A''} {hB : B →ₐ[k] B''} {hC : C →ₐ[k] C''}
  (hε' : ∀ b, ε'' (gB b) = gA (ε' b)) (hγ' : ∀ b, γ'' (gB b) = gC (γ' b))
  (hε'' : ∀ b, ε'' (hB b) = hA (ε b)) (hγ'' : ∀ b, γ'' (hB b) = hC (γ b))

theorem ClassicalFibre.map_comp_apply (hCe : ∀ c, hC c = gC (fC c)) (c : ClassicalFibre ε γ) :
    ClassicalFibre.map hε'' hγ'' c =
      ClassicalFibre.map hε' hγ' (ClassicalFibre.map hε hγ c) := by
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mkₐ_surjective k ((RingHom.ker ε).map γ) c
  exact congrArg (ClassicalFibre.mk ε'' γ'') (hCe c)

theorem conormalMap_comp_apply (hBe : ∀ b, hB b = gB (fB b)) (hCe : ∀ c, hC c = gC (fC c))
    (x : Conormal ε γ) :
    conormalMap hε'' hγ'' x = conormalMap hε' hγ' (conormalMap hε hγ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c i =>
    rw [conormalMap_tmul, conormalMap_tmul, conormalMap_tmul,
      ClassicalFibre.map_comp_apply hε hγ hε' hγ' hε'' hγ'' hCe]
    exact congrArg _ (Subtype.ext (hBe i.1))

theorem levelMap_comp (hBe : ∀ b, hB b = gB (fB b)) (hCe : ∀ c, hC c = gC (fC c)) :
    levelMap hε hγ ≫ levelMap hε' hγ' = levelMap hε'' hγ'' :=
  exteriorMap_comp _ _ _ _ _ _ _
    (ClassicalFibre.map_comp_apply hε hγ hε' hγ' hε'' hγ'' hCe)
    (conormalMap_comp_apply hε hγ hε' hγ' hε'' hγ'' hBe hCe)

end Comp

end Map

section Diagram

variable {J : Type*} [Category J] {FA FB FC : J ⥤ CommAlgCat.{u} k} (ε : FB ⟶ FA) (γ : FB ⟶ FC)

theorem naturality_apply {F G : J ⥤ CommAlgCat.{u} k} (α : F ⟶ G) {i j : J} (f : i ⟶ j)
    (x : F.obj i) : (α.app j).hom ((F.map f).hom x) = (G.map f).hom ((α.app i).hom x) :=
  congrArg (fun m : F.obj i ⟶ G.obj j => m.hom x) (α.naturality f)

/-- The exterior algebras of the levels, as a diagram. -/
noncomputable def levelDiagram : J ⥤ CommDGAlgCat.{u} k where
  obj j := levelAlgebra k (ε.app j).hom (γ.app j).hom
  map f := levelMap (fA := (FA.map f).hom) (fB := (FB.map f).hom) (fC := (FC.map f).hom)
    (naturality_apply ε f) (naturality_apply γ f)
  map_id j := levelMap_eq_id _ _
    (fun b => congrArg (fun m : FB.obj j ⟶ FB.obj j => m.hom b) (FB.map_id j))
    fun c => congrArg (fun m : FC.obj j ⟶ FC.obj j => m.hom c) (FC.map_id j)
  map_comp {i _ l} f g := (levelMap_comp _ _ _ _ _ _
    (fun b => congrArg (fun m : FB.obj i ⟶ FB.obj l => m.hom b) (FB.map_comp f g))
    fun c => congrArg (fun m : FC.obj i ⟶ FC.obj l => m.hom c) (FC.map_comp f g)).symm

end Diagram

end DerivedGeometry.SupportConditions
