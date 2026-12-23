import Canon.Topology.VectorBundle.Flat
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Lie.Classical
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RepresentationTheory.Basic


open CategoryTheory MonoidalCategory Filter Topology

universe u v

noncomputable section

namespace FlatVectorBundleCore

variable {R B F ι : Type*} [NontriviallyNormedField R] [TopologicalSpace B] [NormedAddCommGroup F]
  [NormedSpace R F] (Z : FlatVectorBundleCore R B F ι)

def flatSectionsAlong {T : Type*} [TopologicalSpace T] (σ : C(T, B)) : Submodule R (T → F) where
  carrier := {s | ∀ (i : ι) (t : T), σ t ∈ Z.baseSet i → ∀ᶠ t' in 𝓝 t,
    Z.coordChange (Z.indexAt (σ t')) i (σ t') (s t') =
      Z.coordChange (Z.indexAt (σ t)) i (σ t) (s t)}
  add_mem' ha hb i t ht := ((ha i t ht).and (hb i t ht)).mono fun _ h => by
    simp only [Pi.add_apply, map_add, h.1, h.2]
  zero_mem' _ _ _ := Eventually.of_forall fun _ => by simp only [Pi.zero_apply, map_zero]
  smul_mem' c _ hs i t ht := (hs i t ht).mono fun _ h => by simp only [Pi.smul_apply, map_smul, h]

def flatSections (U : TopologicalSpace.Opens B) : Submodule R (U → F) :=
  Z.flatSectionsAlong ⟨Subtype.val, continuous_subtype_val⟩

end FlatVectorBundleCore

namespace LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]
  (L : FundamentalGroupoid X ⥤ ModuleCat.{v} R)

local notation "Δ^" n:max => stdSimplex ℝ (Fin (n + 1))
local notation "e₀" => stdSimplex.vertex 0
local notation "⟦" γ "⟧ₚ" => FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ)

def simplexMap {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) : C(Δ^m, Δ^n) :=
  ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩

def transport {n : ℕ} (σ : C(Δ^n, X)) (p q : Δ^n) : L.obj ⟨σ p⟩ →ₗ[R] L.obj ⟨σ q⟩ :=
  (L.map ((FundamentalGroupoid.map σ).map ⟦PathConnectedSpace.somePath p q⟧ₚ)).hom

abbrev Chain (n : ℕ) := Π₀ σ : C(Δ^n, X), L.obj ⟨σ e₀⟩

abbrev Cochain (n : ℕ) := ∀ σ : C(Δ^n, X), L.obj ⟨σ e₀⟩

open scoped Classical in
def boundary (n : ℕ) : Chain L (n + 1) →ₗ[R] Chain L n :=
  DFinsupp.lsum R fun σ => ∑ i : Fin (n + 2), ((-1 : R) ^ (i : ℕ)) •
    DFinsupp.lsingle (σ.comp (simplexMap i.succAbove)) ∘ₗ
      transport L σ e₀ (simplexMap i.succAbove e₀)

def coboundary (n : ℕ) : Cochain L n →ₗ[R] Cochain L (n + 1) :=
  LinearMap.pi fun σ => ∑ i : Fin (n + 2), ((-1 : R) ^ (i : ℕ)) •
    transport L σ (simplexMap i.succAbove e₀) e₀ ∘ₗ
      (LinearMap.proj (σ.comp (simplexMap i.succAbove)) : Cochain L n →ₗ[R] _)

variable {L} {L₁ L₂ L₃ : FundamentalGroupoid X ⥤ ModuleCat.{v} R}

def cup (κ : L₁ ⊗ L₂ ⟶ L₃) (k l : ℕ) :
    Cochain L₁ k →ₗ[R] Cochain L₂ l →ₗ[R] Cochain L₃ (k + l) :=
  let front : C(Δ^k, Δ^(k + l)) := simplexMap fun i => ⟨i, by have := i.isLt; omega⟩
  let back : C(Δ^l, Δ^(k + l)) := simplexMap fun j => ⟨k + j, by have := j.isLt; omega⟩
  let c := fun σ : C(Δ^(k + l), X) =>
    ((TensorProduct.mk R (L₁.obj ⟨σ e₀⟩) (L₂.obj ⟨σ e₀⟩)).compr₂ (κ.app ⟨σ e₀⟩).hom).compl₁₂
      (transport L₁ σ (front e₀) e₀ ∘ₗ
        (LinearMap.proj (σ.comp front) : Cochain L₁ k →ₗ[R] _))
      (transport L₂ σ (back e₀) e₀ ∘ₗ
        (LinearMap.proj (σ.comp back) : Cochain L₂ l →ₗ[R] _))
  LinearMap.mk₂ R (fun α β σ => c σ α β) (fun _ _ _ => funext fun σ => (c σ).map_add₂ _ _ _)
    (fun _ _ _ => funext fun σ => (c σ).map_smul₂ _ _ _)
    (fun _ _ _ => funext fun σ => (c σ _).map_add _ _)
    (fun _ _ _ => funext fun σ => (c σ _).map_smul _ _)

open scoped Classical in
def cap (κ : L₁ ⊗ L₂ ⟶ L₃) (k m : ℕ) :
    Cochain L₁ k →ₗ[R] Chain L₂ (k + m) →ₗ[R] Chain L₃ m :=
  let front : C(Δ^k, Δ^(k + m)) := simplexMap fun i => ⟨i, by have := i.isLt; omega⟩
  let back : C(Δ^m, Δ^(k + m)) := simplexMap fun j => ⟨k + j, by have := j.isLt; omega⟩
  (DFinsupp.lsum R (M := fun σ : C(Δ^(k + m), X) => L₂.obj ⟨σ e₀⟩)
    (N := Chain L₃ m)).toLinearMap ∘ₗ LinearMap.pi fun σ =>
    ((TensorProduct.mk R (L₁.obj ⟨σ (back e₀)⟩) (L₂.obj ⟨σ (back e₀)⟩)).compr₂
      (DFinsupp.lsingle (σ.comp back) ∘ₗ (κ.app ⟨σ (back e₀)⟩).hom)).compl₁₂
      (transport L₁ σ (front e₀) (back e₀) ∘ₗ
        (LinearMap.proj (σ.comp front) : Cochain L₁ k →ₗ[R] _))
      (transport L₂ σ e₀ (back e₀))

variable (L)

variable {L}

def loopSimplex {p : X} (α : Path p p) : C(Δ^1, X) :=
  α.toContinuousMap.comp ⟨_, stdSimplexHomeomorphUnitInterval.continuous⟩

open scoped Classical in
def curveCycle {p : X} (α : Path p p) :
    LinearMap.eqLocus (L.map ⟦α⟧ₚ).hom LinearMap.id →ₗ[R] Chain L 1 :=
  DFinsupp.lsingle (loopSimplex α) ∘ₗ (L.map (eqToHom (congrArg FundamentalGroupoid.mk
    (α.source.symm.trans (congrArg α (Subtype.ext (by
      simp only [Set.Icc.coe_zero, Nat.reduceAdd, Fin.isValue, ContinuousMap.coe_mk,
        stdSimplexHomeomorphUnitInterval_zero]))))))).hom ∘ₗ Submodule.subtype _

def ofRep [PathConnectedSpace X] (x₀ : X) {V : Type v} [AddCommGroup V] [Module R V]
    (ρ : Representation R (FundamentalGroup X x₀) V) : FundamentalGroupoid X ⥤ ModuleCat.{v} R :=
  let c := fun x : FundamentalGroupoid X =>
    Groupoid.inv ⟦PathConnectedSpace.somePath x₀ x₀⟧ₚ ≫ ⟦PathConnectedSpace.somePath x₀ x.as⟧ₚ
  { obj _ := ModuleCat.of R V
    map {x y} γ := ModuleCat.ofHom (ρ (c x ≫ γ ≫ Groupoid.inv (c y)))
    map_id x := by
      rw [Category.id_comp, Groupoid.comp_inv, ← End.one_def, map_one, Module.End.one_eq_id,
        ModuleCat.ofHom_id]
    map_comp {x y z} γ δ := by
      rw [← ModuleCat.ofHom_comp]; congr 1
      rw [← Module.End.mul_eq_comp, ← map_mul, End.mul_def]
      simp only [Groupoid.inv_eq_inv, Category.assoc, IsIso.inv_hom_id_assoc] }

def adSL2 (k : Type*) [CommRing k] : Representation k (Matrix.SpecialLinearGroup (Fin 2) k)
    (LieAlgebra.SpecialLinear.sl (Fin 2) k) where
  toFun g :=
    { toFun := fun A : LieAlgebra.SpecialLinear.sl (Fin 2) k => ⟨(g : Matrix (Fin 2) (Fin 2) k) *
          A.1 * ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) k) : Matrix (Fin 2) (Fin 2) k), by
        have hA : Matrix.trace A.1 = 0 := A.2
        show Matrix.trace (_ : Matrix (Fin 2) (Fin 2) k) = 0
        rw [Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, one_mul, hA]⟩
      map_add' A B := Subtype.ext (by
        simp only [AddMemClass.coe_add, mul_add, Matrix.SpecialLinearGroup.coe_inv, add_mul,
          AddMemClass.mk_add_mk])
      map_smul' c A := Subtype.ext (by
        simp only [SetLike.val_smul, Algebra.mul_smul_comm, Matrix.SpecialLinearGroup.coe_inv,
          Algebra.smul_mul_assoc, RingHom.id_apply, SetLike.mk_smul_mk]) }
  map_one' := LinearMap.ext fun A => Subtype.ext (by
    simp only [Matrix.SpecialLinearGroup.coe_one, one_mul, inv_one, mul_one, Subtype.coe_eta,
      LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply])
  map_mul' g h := LinearMap.ext fun A => Subtype.ext (by
    simp only [Matrix.SpecialLinearGroup.coe_mul, mul_assoc, mul_inv_rev,
      Matrix.SpecialLinearGroup.coe_inv, LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply])

abbrev adjointCochain [PathConnectedSpace X] {k : Type v} [CommRing k] (x₀ : X)
    (ρ : FundamentalGroup X x₀ →* Matrix.SpecialLinearGroup (Fin 2) k) (n : ℕ) :=
  Cochain (ofRep x₀ ((adSL2 k).comp ρ)) n

end LocalCoefficients
