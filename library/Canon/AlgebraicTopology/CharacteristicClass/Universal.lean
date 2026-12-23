import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.AlgebraTower
import Canon.AlgebraicTopology.Manifold.PoincareDuality
import Canon.Topology.VectorBundle.Classifying
import Canon.AlgebraicTopology.CharacteristicClass.StiefelWhitney


open CategoryTheory Opposite Bundle TopPair Module
open scoped Manifold ContDiff

structure Bundle.CharacteristicClass (𝕜 : Type) [RCLike 𝕜] (k : CohomologyTheory.{0}) (n : ℕ)
    (q : ℤ) where
  toFun {B : Type} [TopologicalSpace B] (E : B → Type) [∀ b, AddCommMonoid (E b)]
    [∀ b, Module 𝕜 (E b)] [TopologicalSpace (TotalSpace (EuclideanSpace 𝕜 (Fin n)) E)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle (EuclideanSpace 𝕜 (Fin n)) E]
    [VectorBundle 𝕜 (EuclideanSpace 𝕜 (Fin n)) E] : (incl.op ⋙ k.A q).obj (op (TopCat.of B))
  map_bundleMap {B₁ B₂ : Type} [TopologicalSpace B₁] [TopologicalSpace B₂] (E₁ : B₁ → Type)
    (E₂ : B₂ → Type) [∀ b, AddCommMonoid (E₁ b)] [∀ b, Module 𝕜 (E₁ b)]
    [TopologicalSpace (TotalSpace (EuclideanSpace 𝕜 (Fin n)) E₁)] [∀ b, TopologicalSpace (E₁ b)]
    [FiberBundle (EuclideanSpace 𝕜 (Fin n)) E₁] [VectorBundle 𝕜 (EuclideanSpace 𝕜 (Fin n)) E₁]
    [∀ b, AddCommMonoid (E₂ b)] [∀ b, Module 𝕜 (E₂ b)]
    [TopologicalSpace (TotalSpace (EuclideanSpace 𝕜 (Fin n)) E₂)] [∀ b, TopologicalSpace (E₂ b)]
    [FiberBundle (EuclideanSpace 𝕜 (Fin n)) E₂] [VectorBundle 𝕜 (EuclideanSpace 𝕜 (Fin n)) E₂]
    (g : BundleMap 𝕜 (EuclideanSpace 𝕜 (Fin n)) E₁ (EuclideanSpace 𝕜 (Fin n)) E₂)
    (hg : Continuous g.baseMap) :
    ((incl.op ⋙ k.A q).map (TopCat.ofHom ⟨g.baseMap, hg⟩).op).hom (toFun E₂) = toFun E₁

def ComplexInfinity : Type := ℕ →₀ ℂ

noncomputable instance : AddCommGroup ComplexInfinity := inferInstanceAs (AddCommGroup (ℕ →₀ ℂ))

noncomputable instance : Module ℂ ComplexInfinity := inferInstanceAs (Module ℂ (ℕ →₀ ℂ))

noncomputable instance : Module ℝ ComplexInfinity := inferInstanceAs (Module ℝ (ℕ →₀ ℂ))

instance : IsScalarTower ℝ ℂ ComplexInfinity := inferInstanceAs (IsScalarTower ℝ ℂ (ℕ →₀ ℂ))

noncomputable def ComplexInfinity.realify : ComplexInfinity ≃ₗ[ℝ] RealInfinity :=
  (Finsupp.mapRange.linearEquiv Complex.basisOneI.repr).trans
    ((Finsupp.curryLinearEquiv ℝ).symm.trans (Finsupp.domLCongr (Nat.divModEquiv 2).symm))

noncomputable instance : TopologicalSpace ComplexInfinity :=
  TopologicalSpace.induced ComplexInfinity.realify inferInstance

abbrev BU (n : ℕ) : Type := Grassmannian ℂ ComplexInfinity n

/-- The classifying space `BSO(n)`: the oriented Grassmannian of oriented `n`-planes in `ℝ^∞`, a
topological space with the quotient topology of the `n`-frames of `ℝ^∞` under the changes of frame
of positive determinant.  It is the base of `BSO.universalBundle`.

See more: standard textbooks
Convention: a topological space through the instances in scope: `ℝ^∞` has the direct limit topology (`RealInfinity`), frames the subspace topology of the product of `n` copies, and the classes of frames Mathlib's quotient topology of `Quot`, in which a set is open exactly when the frames of its members form an open set. For `n = 0` it is one point. -/
abbrev BSO (n : ℕ) : Type := OrientedGrassmannian RealInfinity n

/-- The oriented plane of a frame: the class of the frame `v` in `BSO n`. -/
def BSO.mk {n : ℕ} (v : StiefelManifold ℝ RealInfinity n) : BSO n := Quot.mk _ v

abbrev BU.universalBundle (n : ℕ) : BU n → Type := Grassmannian.Tautological ℂ ComplexInfinity n

noncomputable def BSO.toBO (n : ℕ) : C(BSO n, Grassmannian ℝ RealInfinity n) :=
  ⟨OrientedGrassmannian.proj, continuous_quot_lift _ continuous_coinduced_rng⟩

abbrev BSO.universalBundle (n : ℕ) : BSO n → Type :=
  ⇑(BSO.toBO n) *ᵖ (Grassmannian.Tautological ℝ RealInfinity n)

noncomputable def BSO.orientation {n : ℕ} (P : BSO n) :
    Orientation ℝ (BSO.universalBundle n P) (Fin n) :=
  ((Basis.span P.out.2).map (LinearEquiv.ofEq _ _
    (congrArg Subtype.val (congrArg (BSO.toBO n) (Quot.out_eq P))))).orientation

noncomputable def BU.realification {n : ℕ} (W : BU n) : BSO (2 * n) :=
  haveI := FiniteDimensional.of_rank_eq_nat W.2
  let b := Module.finBasisOfFinrankEq ℂ W.1 (Module.finrank_eq_of_rank_eq W.2)
  let e : Fin (2 * n) ≃ Fin n × Fin 2 := (finCongr (Nat.mul_comm 2 n)).trans finProdFinEquiv.symm
  let f : W.1 →ₗ[ℝ] RealInfinity :=
    ComplexInfinity.realify.toLinearMap ∘ₗ W.1.subtype.restrictScalars ℝ
  Quot.mk _ ⟨fun j => f (Complex.basisOneI (e j).2 • b (e j).1),
    ((linearIndependent_smul Complex.basisOneI.linearIndependent b.linearIndependent).comp
      (fun j => (e j).swap) (Prod.swap_injective.comp e.injective)).map' f
      (LinearMap.ker_eq_bot.2 (ComplexInfinity.realify.injective.comp Subtype.val_injective))⟩

noncomputable def Grassmannian.complexification {n : ℕ} (X : Grassmannian ℝ RealInfinity n) :
    BU n :=
  haveI := FiniteDimensional.of_rank_eq_nat X.2
  let b := Module.finBasisOfFinrankEq ℝ X.1 (Module.finrank_eq_of_rank_eq X.2)
  let v : Fin n → ℕ →₀ ℝ := fun j => (b j : RealInfinity)
  let ι : (ℕ →₀ ℝ) →ₗ[ℝ] ℕ →₀ ℂ := Finsupp.mapRange.linearMap Complex.ofRealAm.toLinearMap
  StiefelManifold.span ⟨fun j => ι (v j), by
    have hv : LinearIndependent ℝ v :=
      b.linearIndependent.map' X.1.subtype (Submodule.ker_subtype _)
    have key (φ : ℂ →ₗ[ℝ] ℝ) (g : Fin n → ℂ) (hg : ∑ i, g i • ι (v i) = 0) :
        ∑ i, φ (g i) • v i = 0 := by
      have hφ (z : ℂ) (x : ℝ) : φ (z * x) = φ z * x := by
        rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
      ext k
      simpa only [ι, Finsupp.finsetSum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Finsupp.coe_zero, Pi.zero_apply, Finsupp.mapRange.linearMap_apply, AlgHom.coe_toLinearMap,
        Complex.ofRealAm_coe, Finsupp.mapRange_apply, map_sum, hφ, map_zero]
        using congrArg (fun z : ℕ →₀ ℂ => φ (z k)) hg
    refine Fintype.linearIndependent_iff.2 fun g hg j => Complex.ext ?_ ?_
    · exact Fintype.linearIndependent_iff.1 hv _ (key Complex.reLm g hg) j
    · exact Fintype.linearIndependent_iff.1 hv _ (key Complex.imLm g hg) j⟩
