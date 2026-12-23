import Canon.Geometry.Manifold.LieGroup.CartanInvolution
import Canon.AlgebraicGeometry.HodgeStructure.Polarization
import Canon.Algebra.Central.Involution
import Canon.AlgebraicGeometry.Shimura.Datum
import Canon.Geometry.Manifold.Complex.HermitianSymmetricDomain
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Trace.Defs


noncomputable section

open CategoryTheory MeasureTheory TensorProduct

namespace ShimuraDatum.DeligneHom

open AlgebraicGeometry.AffineGroupScheme (lieAlgebra)

variable {G Gad : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}}

def IsAdWeightVector (h : DeligneHom G) (χ : ℂˣ × ℂˣ →* ℂˣ)
    (x : lieAlgebra (CommAlgCat.restrictScalarsAlgebraMap ℚ ℂ ⋙ G)) : Prop :=
  ∀ t, ((CommAlgCat.restrictScalarsAlgebraMap ℚ ℂ ⋙ G).map
      (CommAlgCat.ofHom (Algebra.ofId ℂ (DualNumber ℂ)))).hom (h.complex t) * x.1 *
    (((CommAlgCat.restrictScalarsAlgebraMap ℚ ℂ ⋙ G).map
      (CommAlgCat.ofHom (Algebra.ofId ℂ (DualNumber ℂ)))).hom (h.complex t))⁻¹ =
    ((χ t : ℂ) • x).1

def SV1 (h : DeligneHom G) : Prop :=
  ∀ x : lieAlgebra (CommAlgCat.restrictScalarsAlgebraMap ℚ ℂ ⋙ G), ∃ a b c,
    IsAdWeightVector h (MonoidHom.fst ℂˣ ℂˣ / MonoidHom.snd ℂˣ ℂˣ) a ∧ IsAdWeightVector h 1 b ∧
      IsAdWeightVector h (MonoidHom.snd ℂˣ ℂˣ / MonoidHom.fst ℂˣ ℂˣ) c ∧ x = a * b * c

def SV2 (ad : G ⟶ Gad) (h : DeligneHom G) : Prop :=
  let g := (ad.app (.of ℚ ℝ)).hom (h.toFun (Units.mk0 Complex.I Complex.I_ne_zero))
  AlgebraicGeometry.AffineGroupScheme.IsCartanInvolution (restrictScalarsReal ⋙ Gad)
    { app := fun R => GrpCat.ofHom (MulAut.conj (((restrictScalarsReal ⋙ Gad).map
        (CommAlgCat.ofHom (Algebra.ofId ℝ R))).hom g)).toMonoidHom
      naturality := fun R S f => by
        have e : CommAlgCat.ofHom (Algebra.ofId ℝ R) ≫ f = CommAlgCat.ofHom (Algebra.ofId ℝ S) :=
          CommAlgCat.hom_ext (AlgHom.ext fun r => f.hom.commutes r)
        ext x
        rw [← e, Functor.map_comp]
        simp only [GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply,
          MulEquiv.toMonoidHom_eq_coe, ConcreteCategory.hom_ofHom, MonoidHom.coe_coe,
          MulAut.conj_apply, map_mul, map_inv]
        rfl }

def SV3 (ad : G ⟶ Gad) (h : DeligneHom G) : Prop :=
  ∀ (H : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) (π : Gad ⟶ H), (H ⋙ forget GrpCat).IsCorepresentable →
    (∀ (R : CommAlgCat.{0} ℚ) (y : H.obj R), ∃ (S : CommAlgCat.{0} ℚ) (f : R ⟶ S),
      f.hom.toRingHom.FaithfullyFlat ∧ f.hom.toRingHom.FinitePresentation ∧
        ∃ g : Gad.obj S, (π.app S).hom g = (H.map f).hom y) →
    (∀ (R : CommAlgCat.{0} ℝ) s, (π.app _).hom ((ad.app _).hom ((h.hom.app R).hom s)) = 1) →
    ∀ R, Subsingleton (H.obj R)

end ShimuraDatum.DeligneHom

namespace AlgebraicGeometry.AffineGroupScheme.Representation

variable {G : CommAlgCat.{0} ℝ ⥤ GrpCat.{0}} {V : Type} [AddCommGroup V] [Module ℝ V]

structure IsCPolarization (ρ : Representation G V) (C : G.obj (.of ℝ ℝ))
    (φ : LinearMap.BilinForm ℝ V) : Prop where
  invariant : ∀ (R : CommAlgCat.{0} ℝ) (g : G.obj R) (x y : R ⊗[ℝ] V),
    φ.baseChange R (((ρ.app R).hom g).val x) (((ρ.app R).hom g).val y) = φ.baseChange R x y
  symm : ∀ u v : V, φ u (TensorProduct.lid ℝ V (((ρ.app _).hom C).val (1 ⊗ₜ v))) =
    φ v (TensorProduct.lid ℝ V (((ρ.app _).hom C).val (1 ⊗ₜ u)))
  pos : ∀ v : V, v ≠ 0 → 0 < φ v (TensorProduct.lid ℝ V (((ρ.app _).hom C).val (1 ⊗ₜ v)))

end AlgebraicGeometry.AffineGroupScheme.Representation

namespace Algebra

variable (R : Type*) {B : Type*} [CommRing R] [StarRing R] [TrivialStar R] [Ring B] [StarRing B]
  [Algebra R B] [StarModule R B]

def traceFormStar (b : B) : LinearMap.BilinForm R B :=
  LinearMap.mk₂ R (fun x y => (LinearMap.trace R B ∘ₗ (lmul R B).toLinearMap) (x * b * star y))
    (fun x x' y => by rw [add_mul, add_mul, map_add])
    (fun c x y => by rw [smul_mul_assoc, smul_mul_assoc, map_smul])
    (fun x y y' => by rw [star_add, mul_add, map_add])
    (fun c x y => by rw [star_smul, star_trivial, mul_smul_comm, map_smul])

end Algebra

namespace AddChar

variable {F K : Type*} [Field F] [CommRing K] [Algebra F K] [TopologicalSpace K]
  [MeasurableSpace K]

abbrev traceFourier (ψ : AddChar F Circle) (μ : Measure K) (Φ : K → ℂ) (x : K) : ℂ :=
  VectorFourier.fourierIntegral ψ μ (-Algebra.traceForm F K) Φ x

structure IsWeilConstant (ψ : AddChar F Circle) (μ : Measure K) (γ : ℂ) : Prop where
  selfDual : ∀ Φ : K → ℂ, Continuous Φ → HasCompactSupport Φ →
    Integrable (traceFourier ψ μ Φ) μ → ∀ x, traceFourier ψ μ (traceFourier ψ μ Φ) x = Φ (-x)
  functionalEq : ∀ Φ : K → ℂ, Continuous Φ → HasCompactSupport Φ →
    Integrable (fun y => ∫ z, Φ z * (ψ (Algebra.norm F (y - z)) : ℂ) ∂μ) μ → ∀ x,
      traceFourier ψ μ (fun y => ∫ z, Φ z * (ψ (Algebra.norm F (y - z)) : ℂ) ∂μ) x =
        γ * (ψ (-Algebra.norm F x) : ℂ) * traceFourier ψ μ Φ x

variable (K) in
open Classical in
def weilIndex (ψ : AddChar F Circle) : ℂ :=
  if h : ∃ (μ : Measure K) (γ : ℂ), μ.IsAddHaarMeasure ∧ IsWeilConstant ψ μ γ then
    h.choose_spec.choose else 0

end AddChar

namespace AlgebraicGroup

variable {O : Type} [CommRing O] {G : CommAlgCat.{0} O ⥤ GrpCat.{0}}
  {T : CommAlgCat.{0} O ⥤ CommGrpCat.{0}}

structure RootPairSubgroup (ι : T ⋙ forget₂ CommGrpCat GrpCat ⟶ G) (O' : CommAlgCat.{0} O) where
  carrier : ∀ R, Subgroup (G.obj R)
  map_le : ∀ {R S} (f : R ⟶ S), (carrier R).map (G.map f).hom ≤ carrier S
  cover : (algebraMap O O').FaithfullyFlat ∧ (algebraMap O O').FinitePresentation
  mem_iff_baseChange : ∀ (R : CommAlgCat.{0} O) g, g ∈ carrier R ↔
    (G.map (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft (S := O) (A := R) (B := O')))).hom
      g ∈ carrier (.of O (R ⊗[O] O'))
  α : ∀ R : CommAlgCat.{0} O, (O' ⟶ R) → T.obj R →* (R : Type)ˣ
  root : ∀ R : CommAlgCat.{0} O, (O' ⟶ R) → Bool → Multiplicative R →* G.obj R
  root_injective : ∀ R i b, Function.Injective (root R i b)
  conj_root : ∀ R i (t : T.obj R) b (x : R), (ι.app R).hom t * root R i b (.ofAdd x) *
    ((ι.app R).hom t)⁻¹ = root R i b (.ofAdd (((α R i t) ^ (if b then (1 : ℤ) else -1) : Rˣ) * x))
  α_natural : ∀ (R S : CommAlgCat.{0} O) (i : O' ⟶ R) (f : R ⟶ S) (t : T.obj R),
    α S (i ≫ f) ((T.map f).hom t) = Units.map f.hom.toRingHom.toMonoidHom (α R i t)
  root_natural : ∀ (R S : CommAlgCat.{0} O) (i : O' ⟶ R) (f : R ⟶ S) (b : Bool) (x : R),
    (G.map f).hom (root R i b (.ofAdd x)) = root S (i ≫ f) b (.ofAdd (f.hom x))
  mem_iff : ∀ R (i : O' ⟶ R) g, g ∈ carrier R ↔ ∃ (S : CommAlgCat.{0} O) (f : R ⟶ S),
    f.hom.toRingHom.FaithfullyFlat ∧ f.hom.toRingHom.FinitePresentation ∧
      (G.map f).hom g ∈ Subgroup.closure
        (Set.range (ι.app S).hom ∪ ⋃ b, Set.range (root S (i ≫ f) b))

structure RootPairSubgroup.RankOneQuotient {ι : T ⋙ forget₂ CommGrpCat GrpCat ⟶ G}
    {O' : CommAlgCat.{0} O} (P : RootPairSubgroup ι O') where
  A : CommAlgCat.{0} O ⥤ CommGrpCat.{0}
  corepresentable : (A ⋙ forget CommGrpCat).IsCorepresentable
  q : T ⟶ A
  ker_eq : ∀ R t, (q.app R).hom t = 1 ↔ (ι.app R).hom t ∈ centerOf G P.carrier R
  locally_surjective : ∀ R (a : A.obj R), ∃ (S : CommAlgCat.{0} O) (f : R ⟶ S),
    f.hom.toRingHom.FaithfullyFlat ∧ f.hom.toRingHom.FinitePresentation ∧
      ∃ t, (q.app S).hom t = (A.map f).hom a
  split : ∃ e : ∀ R : CommAlgCat.{0} O, (O' ⟶ R) → (A.obj R ≃* (R : Type)ˣ),
    (∀ R i t, e R i ((q.app R).hom t) = P.α R i t) ∧
      ∀ (R S : CommAlgCat.{0} O) (i : O' ⟶ R) (f : R ⟶ S) (a : A.obj R),
        e S (i ≫ f) ((A.map f).hom a) = Units.map f.hom.toRingHom.toMonoidHom (e R i a)

end AlgebraicGroup
