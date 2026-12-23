import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.Projective
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.Ideal.Cotangent

universe u

open CategoryTheory AlgebraicGeometry Coalgebra TensorProduct

noncomputable section

namespace Bialgebra

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Bialgebra R A]

/-- The ideal `I = ker(ε : A → R)` of the zero section `e : X → N`, for `N = Spec A`, `X = Spec R`.
See more: milne-adt, p. 266, prose, unnumbered.
Catalogue: nt-con-first-order-infinitesimal-neighbourhood-of-the-zero-section. -/
def augmentationIdeal : Ideal A := RingHom.ker (counitAlgHom R A)

/-- The coordinate ring `O_N/I²` of the first order infinitesimal neighbourhood of `e`.
See more: milne-adt, p. 266, prose, unnumbered.
Catalogue: nt-con-first-order-infinitesimal-neighbourhood-of-the-zero-section. -/
abbrev FirstInfNbhdRing : Type u := A ⧸ augmentationIdeal R A ^ 2

/-- `Inf¹_X(N) = Spec(O_N/I²)`, the first order neighbourhood of the zero section, an `X`-scheme.
See more: milne-adt, p. 266, prose, unnumbered.
Catalogue: nt-con-first-order-infinitesimal-neighbourhood-of-the-zero-section. -/
def firstInfNbhd : Over (Spec (.of R)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R (FirstInfNbhdRing R A))))

/-- The cotangent space `ω_N = I/I²` of `N` along its zero section (an `O_N/I = R`-module).
See more: milne-adt, p. 266, prose, unnumbered.
Catalogue: nt-def-cotangent-space-of-a-group-scheme. -/
abbrev CotangentSpace : Type u := (augmentationIdeal R A).Cotangent

/-- The class map `I → I/I² = ω_N`.
See more: milne-adt, p. 266, prose, unnumbered.
Catalogue: nt-def-cotangent-space-of-a-group-scheme. -/
abbrev CotangentSpace.mk : augmentationIdeal R A →ₗ[A] CotangentSpace R A :=
  (augmentationIdeal R A).toCotangent

/-- The projection `π : O_N → ω_N`, `a ↦ [a - ε(a)·1]` (the class in `I/I²` of `a` minus its value
at the zero section); on `I` it is the class map.
See more: milne-adt, p. 266, prose, unnumbered.
Catalogue: nt-con-the-canonical-map-n-n-d-n. -/
def CotangentSpace.proj : A →ₗ[R] CotangentSpace R A where
  toFun a := CotangentSpace.mk R A ⟨a - algebraMap R A (counit a), by
    simp only [augmentationIdeal, RingHom.mem_ker, map_sub, counitAlgHom_apply,
      AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]⟩
  map_add' a b := by
    rw [← map_add]
    congr 1
    ext
    simp only [map_add, Submodule.coe_add]
    ring
  map_smul' r a := by
    rw [RingHom.id_apply, ← LinearMap.map_smul_of_tower]
    congr 1
    apply Subtype.ext
    show r • a - algebraMap R A (counit (r • a)) = r • (a - algebraMap R A (counit a))
    rw [LinearMap.map_smul (counit (R := R) (A := A)) r a, smul_sub,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one (counit a), smul_assoc]

end Bialgebra

/-- `λ(N) : N^D → ω_N` on `R`-points: a character `g` of `N` (a group-like unit of `A`, i.e. a
point of `N^D`) restricted to `Inf¹(N)` is `1 + t` with `t ∈ I/I²`; `λ(N)(g) = t = [g - 1]`. On
`B`-points, and as a homomorphism of group functors, see `HopfAlgebra.cartierDualToVectorGroup`.
See more: milne-adt, p. 266, prose, unnumbered.
Catalogue: nt-con-the-canonical-map-n-n-d-n. -/
def HopfAlgebra.cartierDualToCotangent (R : Type u) [CommRing R] (A : Type u) [CommRing A]
    [HopfAlgebra R A] (g : Additive (GroupLike R A)) : Bialgebra.CotangentSpace R A :=
  Bialgebra.CotangentSpace.mk R A ⟨(g.toMul : A) - 1, by
    simp only [Bialgebra.augmentationIdeal, RingHom.mem_ker, Bialgebra.counitAlgHom_apply, map_sub,
      GroupLike.isGroupLikeElem_val, IsGroupLikeElem.counit_eq_one, Bialgebra.counit_one, sub_self]⟩

namespace Module

variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]

/-- The vector group `V(M)` of an `R`-module `M`, by its functor of points on commutative
`R`-algebras: `B ↦ Hom_R(M^∨, B) = Hom_{R-alg}(Sym M^∨, B)`; for `M = ω_N` locally free of finite
rank this is `ω_N ⊗ B`, Milne's `ω_N` regarded as a vector group.
See more: milne-adt, p. 266, prose, unnumbered.
Catalogue: nt-not-n-as-the-vector-group-v-n. -/
def vectorGroup : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u} where
  obj B := AddCommGrpCat.of (Module.Dual R M →ₗ[R] B)
  map f := AddCommGrpCat.ofHom
    (LinearMap.llcomp R (Module.Dual R M) _ _ f.hom.toLinearMap).toAddMonoidHom
  map_id _ := rfl
  map_comp _ _ := rfl

variable (p : ℕ) [Fact p.Prime] [CharP R p]

/-- The relative Frobenius `φ₁ : V(M) → V(M^(p))` on `B`-points: `t ↦ (y ↦ t(y)ᵖ)`, a
`p`-semilinear map `M^∨ → B`, i.e. a `B`-point of `V(M^(p))` (`M` locally free of finite rank).
See more: milne-adt, p. 266, prose, unnumbered.
Catalogue: nt-con-the-map-0-1-n-n-p. -/
def vectorGroupRelFrobenius (B : CommAlgCat.{u} R) : (Module.Dual R M →ₗ[R] B) →+
    (Module.Dual R M →ₛₗ[(algebraMap R B).comp (frobenius R p)] B) :=
  have hB : (p : B) = 0 := by rw [← map_natCast (algebraMap R B), CharP.cast_eq_zero, map_zero]
  have hadd (x y : B) : (x + y) ^ p = x ^ p + y ^ p := by
    rw [add_pow_prime_eq (Fact.out : p.Prime), hB]; ring
  { toFun t :=
      { toFun y := t y ^ p
        map_add' y z := by rw [map_add, hadd]
        map_smul' r y := by
          simp only [map_smul, Algebra.smul_def, mul_pow, RingHom.coe_comp, Function.comp_apply,
            frobenius_def, map_pow, Algebra.algebraMap_self, RingHom.id_apply] }
    map_zero' := by
      ext
      simp only [LinearMap.zero_apply, zero_pow (Fact.out : p.Prime).ne_zero, LinearMap.coe_mk,
        AddHom.coe_mk]
    map_add' t t' := by
      ext
      simp only [LinearMap.add_apply, hadd, LinearMap.coe_mk, AddHom.coe_mk] }

/-- `φ₀ : V(M) → V(M^(p))` on `B`-points, from the transpose `ψ : M^∨ → M^∨` (`p`-semilinear) of
a linear map `M → M^(p)`: `t ↦ t ∘ ψ`.
See more: milne-adt, p. 266, prose, unnumbered.
Catalogue: nt-con-the-map-0-1-n-n-p. -/
def vectorGroupPhiZero (ψ : Module.Dual R M →ₛₗ[frobenius R p] Module.Dual R M)
    (B : CommAlgCat.{u} R) : (Module.Dual R M →ₗ[R] B) →+
    (Module.Dual R M →ₛₗ[(algebraMap R B).comp (frobenius R p)] B) where
  toFun t :=
    { toFun y := t (ψ y)
      map_add' y z := by simp only [map_add]
      map_smul' r y := by
        simp only [LinearMap.map_smulₛₗ, map_smul, Algebra.smul_def, RingHom.coe_comp,
          Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply] }
  map_zero' := by ext; simp only [LinearMap.zero_apply, LinearMap.coe_mk, AddHom.coe_mk]
  map_add' t t' := by ext; simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]

/-- `φ = φ₀ - φ₁ : V(M) → V(M^(p))` on `B`-points (Milne: `M = ω_N`, `φ₀` induced by the
Verschiebung, `φ₁` the relative Frobenius of the vector group `ω_N`).
See more: milne-adt, p. 266, prose, unnumbered.
Catalogue: nt-con-the-map-0-1-n-n-p. -/
def vectorGroupPhi (ψ : Module.Dual R M →ₛₗ[frobenius R p] Module.Dual R M)
    (B : CommAlgCat.{u} R) : (Module.Dual R M →ₗ[R] B) →+
    (Module.Dual R M →ₛₗ[(algebraMap R B).comp (frobenius R p)] B) :=
  vectorGroupPhiZero R M p ψ B - vectorGroupRelFrobenius R M p B

/-- The group `Ker(φ₀ - φ₁) ⊆ V(M)` recovered from the pair `(M, φ₀)` (`φ₀` given by its transpose
`ψ`), as a functor on commutative `R`-algebras: `B ↦ {t | t ∘ ψ = tᵖ}`.
See more: milne-adt, III, Remark 5.5.
Catalogue: nt-con-recovering-n-from-the-pair-n-0. -/
def vectorGroupPhiKernel (ψ : Module.Dual R M →ₛₗ[frobenius R p] Module.Dual R M) :
    CommAlgCat.{u} R ⥤ AddCommGrpCat.{u} where
  obj B := AddCommGrpCat.of (vectorGroupPhi R M p ψ B).ker
  map {B B'} f := AddCommGrpCat.ofHom
    { toFun t := ⟨f.hom.toLinearMap ∘ₗ t.1, by
        have ht := t.2
        simp only [AddMonoidHom.mem_ker] at ht ⊢
        ext y
        simpa only [vectorGroupPhi, vectorGroupPhiZero, vectorGroupRelFrobenius,
          AddMonoidHom.sub_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearMap.coe_comp,
          AlgHom.coe_toLinearMap, Function.comp_apply, LinearMap.sub_apply, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.zero_apply, map_sub, map_pow, map_zero] using
          congrArg f.hom (DFunLike.congr_fun ht y)⟩
      map_zero' := by
        ext
        simp only [ZeroMemClass.coe_zero, LinearMap.comp_zero, LinearMap.zero_apply]
      map_add' t t' := by
        ext
        simp only [AddSubgroup.coe_add, LinearMap.coe_comp, AlgHom.coe_toLinearMap,
          Function.comp_apply, LinearMap.add_apply, map_add, AddMemClass.mk_add_mk] }

end Module

namespace HopfAlgebra

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [HopfAlgebra R A]

/-- The functor of points of the Cartier dual `N^D`, `B ↦ Hom_B(N_B, G_m) = GroupLike B (B ⊗ A)`,
written additively, with base change `f ⊗ id` on morphisms.
See more: milne-adt, p. 266, prose, unnumbered.
Catalogue: nt-con-the-canonical-map-n-n-d-n. -/
def cartierDualPoints : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u} where
  obj B := AddCommGrpCat.of (Additive (GroupLike B (B ⊗[R] A)))
  map {B B'} f := AddCommGrpCat.ofHom (MonoidHom.toAdditive
    { toFun g := ⟨Algebra.TensorProduct.map f.hom (AlgHom.id R A) g.1, by
        have isGroupLikeElem_map_tensor {x : B ⊗[R] A} (hx : IsGroupLikeElem B x) :
            IsGroupLikeElem B' (Algebra.TensorProduct.map f.hom (AlgHom.id R A) x) := by
          set φ := Algebra.TensorProduct.map f.hom (AlgHom.id R A)
          have hε : ∀ z : B ⊗[R] A, counit (R := B') (φ z) = f.hom (counit (R := B) z) := by
            intro z
            induction z using TensorProduct.induction_on with
            | zero => simp only [map_zero]
            | tmul b a =>
              simp only [φ, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, counit_tmul,
                CommSemiring.counit_apply, map_smul]
            | add z z' hz hz' => simp only [map_add, hz, hz']
          let Ψ : (B ⊗[R] A) ⊗[B] (B ⊗[R] A) →ₗ[R] (B' ⊗[R] A) ⊗[B'] (B' ⊗[R] A) :=
            LinearMap.restrictScalars R
                (AlgebraTensorModule.cancelBaseChange R B' B' (B' ⊗[R] A) A).symm.toLinearMap ∘ₗ
              TensorProduct.map φ.toLinearMap LinearMap.id ∘ₗ
              LinearMap.restrictScalars R
                (AlgebraTensorModule.cancelBaseChange R B B (B ⊗[R] A) A).toLinearMap
          have hΨ : ∀ u v : B ⊗[R] A, Ψ (u ⊗ₜ v) = φ u ⊗ₜ φ v := by
            intro u v
            induction v using TensorProduct.induction_on with
            | zero => simp only [tmul_zero, map_zero]
            | tmul b a =>
              simp only [Ψ, LinearMap.coe_comp, Function.comp_apply,
                LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
                AlgebraTensorModule.cancelBaseChange_tmul, TensorProduct.map_tmul,
                AlgHom.toLinearMap_apply, LinearMap.id_coe, id_eq,
                AlgebraTensorModule.cancelBaseChange_symm_tmul]
              simp only [φ, Algebra.smul_def, map_mul, Algebra.TensorProduct.algebraMap_apply,
                Algebra.TensorProduct.map_tmul, Algebra.algebraMap_self, RingHom.id_apply,
                AlgHom.coe_id, id_eq]
              have e : f.hom b ⊗ₜ[R] (1 : A) * Algebra.TensorProduct.map f.hom (AlgHom.id R A) u =
                  f.hom b • Algebra.TensorProduct.map f.hom (AlgHom.id R A) u := by
                rw [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply,
                  Algebra.algebraMap_self, RingHom.id_apply]
              rw [e, TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
            | add v v' hv hv' => simp only [tmul_add, map_add, hv, hv']
          have hΔ : ∀ z : B ⊗[R] A, comul (R := B') (φ z) = Ψ (comul (R := B) z) := by
            intro z
            induction z using TensorProduct.induction_on with
            | zero => simp only [map_zero]
            | tmul b a =>
              simp only [φ, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, comul_tmul,
                CommSemiring.comul_apply]
              induction comul (R := R) a using TensorProduct.induction_on with
              | zero => simp only [tmul_zero, map_zero]
              | tmul a₁ a₂ =>
                simp only [AlgebraTensorModule.tensorTensorTensorComm_tmul, hΨ, φ,
                  Algebra.TensorProduct.map_tmul, map_one, AlgHom.coe_id, id_eq]
              | add w w' hw hw' => simp only [tmul_add, map_add, hw, hw']
            | add z z' hz hz' => simp only [map_add, hz, hz']
          exact ⟨by rw [hε, hx.counit_eq_one, map_one], by rw [hΔ, hx.comul_eq_tmul_self, hΨ]⟩
        exact isGroupLikeElem_map_tensor g.2⟩
      map_one' := GroupLike.ext (map_one _)
      map_mul' _ _ := GroupLike.ext (map_mul _ _ _) })
  map_id B := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun g => GroupLike.ext
    (congrArg (fun φ : B ⊗[R] A →ₐ[R] B ⊗[R] A => φ g.toMul.1) Algebra.TensorProduct.map_id))
  map_comp f f' := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun g => GroupLike.ext
    (congrArg (fun φ => φ g.toMul.1)
      (Algebra.TensorProduct.map_comp f'.hom f.hom (AlgHom.id R A) (AlgHom.id R A))))

/-- `λ(N) : N^D → V(ω_N)`, a homomorphism of group functors: on `B`-points a character `g` of `N_B`
(group-like in `B ⊗ A`) restricted to `Inf¹(N)` is `1 + t`, and `λ(N)(g) = t`, the point
`y ↦ (id_B ⊗ (y ∘ π))(g)` of `V(ω_N)(B) = Hom_R(ω_N^∨, B)`, where `π a = [a - ε(a)·1]`.
See more: milne-adt, p. 266, prose, unnumbered.
Catalogue: nt-con-the-canonical-map-n-n-d-n. -/
def cartierDualToVectorGroup :
    cartierDualPoints R A ⟶ Module.vectorGroup R (Bialgebra.CotangentSpace R A) where
  app B := AddCommGrpCat.ofHom
    { toFun g :=
        { toFun y := AlgebraTensorModule.rid R B B
            (LinearMap.baseChange B (y ∘ₗ Bialgebra.CotangentSpace.proj R A) g.toMul.1)
          map_add' y z := by
            simp only [LinearMap.add_comp, LinearMap.baseChange_add, LinearMap.add_apply, map_add]
          map_smul' r y := by
            rw [LinearMap.smul_comp, LinearMap.baseChange_smul, LinearMap.smul_apply,
              RingHom.id_apply]
            exact (AlgebraTensorModule.rid R B B).toLinearMap.map_smul_of_tower r _ }
      map_zero' := by
        refine LinearMap.ext fun y => ?_
        have h1 : Bialgebra.CotangentSpace.proj R A 1 = 0 := by
          simp only [Bialgebra.CotangentSpace.proj, LinearMap.coe_mk, AddHom.coe_mk,
            Bialgebra.counit_one, map_one, sub_self]
          exact map_zero _
        change AlgebraTensorModule.rid R B B (LinearMap.baseChange B _ (1 : B ⊗[R] A)) = 0
        rw [Algebra.TensorProduct.one_def, LinearMap.baseChange_tmul, LinearMap.comp_apply, h1,
          map_zero, tmul_zero, map_zero]
      map_add' g h := by
        have proj_mul (a b : A) :
            Bialgebra.CotangentSpace.proj R A (a * b) =
              counit (R := R) a • Bialgebra.CotangentSpace.proj R A b +
                counit (R := R) b • Bialgebra.CotangentSpace.proj R A a := by
          have ha : a - algebraMap R A (counit a) ∈ Bialgebra.augmentationIdeal R A := by
            simp only [Bialgebra.augmentationIdeal, RingHom.mem_ker, map_sub,
              Bialgebra.counitAlgHom_apply, AlgHom.commutes, Algebra.algebraMap_self,
              RingHom.id_apply, sub_self]
          have hb : b - algebraMap R A (counit b) ∈ Bialgebra.augmentationIdeal R A := by
            simp only [Bialgebra.augmentationIdeal, RingHom.mem_ker, map_sub,
              Bialgebra.counitAlgHom_apply, AlgHom.commutes, Algebra.algebraMap_self,
              RingHom.id_apply, sub_self]
          simp only [Bialgebra.CotangentSpace.proj, LinearMap.coe_mk, AddHom.coe_mk]
          rw [← algebraMap_smul A (counit (R := R) a), ← algebraMap_smul A (counit (R := R) b),
            ← map_smul, ← map_smul, ← map_add, Bialgebra.CotangentSpace.mk,
            Ideal.toCotangent_eq, pow_two]
          convert Ideal.mul_mem_mul ha hb using 1
          simp only [Submodule.coe_add, SetLike.val_smul, smul_eq_mul, Bialgebra.counit_mul,
            map_mul]
          ring
        have rid_baseChange_mul (d : A →ₗ[R] R)
            (hd : ∀ a b : A, d (a * b) = counit (R := R) a * d b + counit (R := R) b * d a)
            (x z : B ⊗[R] A) :
            AlgebraTensorModule.rid R B B (LinearMap.baseChange B d (x * z)) =
              counit (R := B) x * AlgebraTensorModule.rid R B B (LinearMap.baseChange B d z) +
                counit (R := B) z *
                  AlgebraTensorModule.rid R B B (LinearMap.baseChange B d x) := by
          induction x using TensorProduct.induction_on with
          | zero => simp only [zero_mul, map_zero, add_zero, mul_zero]
          | add x x' hx hx' => simp only [add_mul, map_add, hx, hx', mul_add]; ring
          | tmul b a =>
            induction z using TensorProduct.induction_on with
            | zero => simp only [mul_zero, map_zero, zero_mul, add_zero]
            | add z z' hz hz' => simp only [mul_add, map_add, hz, hz', add_mul]; ring
            | tmul b' a' =>
              simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul,
                AlgebraTensorModule.rid_tmul, counit_tmul, CommSemiring.counit_apply, hd,
                Algebra.smul_def, map_add, map_mul]
              ring
        refine LinearMap.ext fun y => ?_
        change AlgebraTensorModule.rid R B B
            (LinearMap.baseChange B _ ((g.toMul.1 : B ⊗[R] A) * h.toMul.1)) = _ + _
        rw [rid_baseChange_mul _ (fun a b => by
            simp only [LinearMap.comp_apply, proj_mul, map_add, map_smul, smul_eq_mul]),
          g.toMul.2.counit_eq_one, h.toMul.2.counit_eq_one, one_mul, one_mul, add_comm]
        rfl }
  naturality B B' f := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun g => LinearMap.ext fun y => ?_)
    change AlgebraTensorModule.rid R B' B' (LinearMap.baseChange B' _
        (Algebra.TensorProduct.map f.hom (AlgHom.id R A) g.toMul.1)) =
      f.hom (AlgebraTensorModule.rid R B B (LinearMap.baseChange B _ g.toMul.1))
    induction g.toMul.1 using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x x' hx hx' => simp only [map_add, hx, hx']
    | tmul b a =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, LinearMap.baseChange_tmul,
        AlgebraTensorModule.rid_tmul, map_smul]

end HopfAlgebra

/-- A (commutative) p-Lie algebra `(V, φ)` on `Y = Spec R`, `p = 0` in `R`: a finitely presented
(coherent) `R`-module `V` with an additive `φ : V → V`, `φ(a x) = aᵖ φ(x)`.
See more: milne-adt, p. 315, prose, in the proof of Proposition B.4.
Catalogue: nt-def-restricted-lie-algebra. -/
structure PLieAlgebra (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] where
  /-- The underlying `R`-module `V`. -/
  carrier : ModuleCat.{u} R
  /-- `V` is coherent (finitely presented). -/
  finitePresentation : Module.FinitePresentation R carrier
  /-- The `p`-map `φ`, `p`-semilinear. -/
  pMap : carrier →ₛₗ[frobenius R p] carrier

namespace PLieAlgebra

variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]

/-- The restricted enveloping algebra `u(V) = Sym V / (xᵖ - φ(x))` of a p-Lie algebra.
See more: milne-adt, p. 315, prose, in the proof of Proposition B.4.
Catalogue: nt-con-finite-flat-group-scheme-g-v-of-height-1-associated-with-a-l. -/
abbrev RestrictedEnvelopingAlgebra (L : PLieAlgebra R p) : Type u :=
  SymmetricAlgebra R L.carrier ⧸ Ideal.span (Set.range fun v : L.carrier =>
    SymmetricAlgebra.ι R L.carrier v ^ p - SymmetricAlgebra.ι R L.carrier (L.pMap v))

/-- The canonical map `V → u(V)`.
See more: milne-adt, p. 315, prose, in the proof of Proposition B.4.
Catalogue: nt-con-finite-flat-group-scheme-g-v-of-height-1-associated-with-a-l. -/
def restrictedι (L : PLieAlgebra R p) : L.carrier →ₗ[R] L.RestrictedEnvelopingAlgebra :=
  (Ideal.Quotient.mkₐ R _).toLinearMap ∘ₗ SymmetricAlgebra.ι R L.carrier

/-- `G(V)`: a finite flat (projective) group scheme `N = Spec A` of height `≤ 1` over `Spec R` with
the Demazure–Gabriel identification `u(V) ≅ A^∨` of algebras (`A^∨` with convolution) sending
each `x ∈ V` to an `ε`-derivation `A → R` (a tangent vector at `e`).
See more: milne-adt, p. 315, prose, in the proof of Proposition B.4.
Catalogue: nt-con-finite-flat-group-scheme-g-v-of-height-1-associated-with-a-l. -/
structure AssociatedGroupScheme (L : PLieAlgebra R p) where
  /-- The coordinate ring `A` of `N`. -/
  CoordRing : Type u
  /-- `A` is a commutative ring. -/
  [commRing : CommRing CoordRing]
  /-- The Hopf `R`-algebra structure of `A` (the group law of `N`). -/
  [hopfAlgebra : HopfAlgebra R CoordRing]
  /-- `N → Spec R` is finite: `A` is a finite `R`-module. -/
  finite : Module.Finite R CoordRing
  /-- `N → Spec R` is flat: `A` is a projective `R`-module. -/
  projective : Module.Projective R CoordRing
  /-- `u(V) ≅ A^∨`. -/
  dualEquiv : L.RestrictedEnvelopingAlgebra ≃ₐ[R] WithConv (CoordRing →ₗ[R] R)
  /-- Each `v ∈ V` goes to an `ε`-derivation `A → R`: `D(ab) = ε(a) D(b) + ε(b) D(a)`. -/
  isDerivation (v : L.carrier) (a b : CoordRing) :
    dualEquiv (L.restrictedι v) (a * b) =
      counit (R := R) a * dualEquiv (L.restrictedι v) b +
        counit (R := R) b * dualEquiv (L.restrictedι v) a

attribute [instance] AssociatedGroupScheme.commRing AssociatedGroupScheme.hopfAlgebra

end PLieAlgebra
