import Canon.AlgebraicGeometry.FarguesFontaine.PhiBundle.Point
import Canon.AlgebraicGeometry.FarguesFontaine.Relative
import Canon.RingTheory.WittVector.Isocrystal.Kottwitz
import Mathlib.LinearAlgebra.ExteriorPower.Basic


noncomputable section

open CategoryTheory TensorProduct
open scoped Isocrystal

set_option hygiene false in
local notation "L₀" => WittVector.FractionRing.frobeniusFixedField p k

namespace FarguesFontaine

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
  {R : Type*} [CommRing R] [Algebra K(p, k) R] (σR : R ≃+* R)
  (hσ : ∀ a, σR (algebraMap K(p, k) R a) = algebraMap K(p, k) R (φ(p, k) a))
  (V : Type*) [AddCommGroup V] [WittVector.Isocrystal p k V]

def isocrystalFrobenius : R ⊗[K(p, k)] V ≃+ R ⊗[K(p, k)] V :=
  (TensorProduct.congr
    { toFun := σR, invFun := σR.symm, left_inv := σR.left_inv, right_inv := σR.right_inv
      map_add' := map_add σR
      map_smul' := fun a r => by simp only [Algebra.smul_def, map_mul, hσ] :
      R ≃ₛₗ[φ(p, k)] R}
    (Φ(p, k) : V ≃ᶠˡ[p, k] V)).toAddEquiv

@[simp] lemma isocrystalFrobenius_tmul (r : R) (v : V) :
    isocrystalFrobenius σR hσ V (r ⊗ₜ v) = σR r ⊗ₜ @DFunLike.coe (V ≃ᶠˡ[p, k] V) V (fun _ => V)
      (@EquivLike.toFunLike _ _ _ (DFinsupp.instEquivLikeLinearEquiv _ V V)) Φ(p, k) v := rfl

def ofIsocrystal [FiniteDimensional K(p, k) V] : PhiModule σR (R ⊗[K(p, k)] V) where
  finite := inferInstance
  projective := inferInstance
  frob := isocrystalFrobenius σR hσ V
  frob_smul a x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | tmul r v => simp only [smul_tmul', isocrystalFrobenius_tmul, smul_eq_mul, map_mul]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]

def lineBundle (d : ℤ) : PhiModule σR (R ⊗[K(p, k)] WittVector.StandardOneDimIsocrystal p k (-d)) :=
  letI : FiniteDimensional K(p, k) (WittVector.StandardOneDimIsocrystal p k (-d)) :=
    inferInstanceAs (FiniteDimensional K(p, k) K(p, k))
  ofIsocrystal σR hσ _

variable (p k) in
def IsOfDegree {M : Type*} [AddCommGroup M] [Module R M] (Φ : M →+ M) (d : ℤ) : Prop :=
  ∃ e : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R, ∀ v : Fin (Module.finrank R M) → M,
    e (exteriorPower.ιMulti R _ (Φ ∘ v)) =
      algebraMap K(p, k) R ((p : K(p, k)) ^ (-d)) * σR (e (exteriorPower.ιMulti R _ v))

structure HarderNarasimhanFiltration {M : Type*} [AddCommGroup M] [Module R M]
    (E : PhiModule σR M) where
  length : ℕ
  step : Fin (length + 1) → Submodule R M
  strictMono : StrictMono step
  step_zero : step 0 = ⊥
  step_last : step (Fin.last length) = ⊤
  frob_mem : ∀ i, ∀ x ∈ step i, E.frob x ∈ step i
  projective : ∀ i, Module.Projective R (M ⧸ step i)
  degree : Fin (length + 1) → ℤ
  isOfDegree : ∀ i, IsOfDegree p k σR (M := step i)
    (AddMonoidHom.restrict (M' := (step i).toAddSubmonoid) (N' := (step i).toAddSubmonoid)
      (f := E.frob.toAddMonoidHom) (frob_mem i)) (degree i)
  slope : Fin length → ℚ
  slope_strictAnti : StrictAnti slope
  degree_succ : ∀ i : Fin length, ((degree i.succ - degree i.castSucc : ℤ) : ℚ) =
    slope i * ((Module.finrank R (step i.succ) - Module.finrank R (step i.castSucc) : ℤ) : ℚ)
  semistable : ∀ (i : Fin length) (F : Submodule R M) (hF : ∀ x ∈ F, E.frob x ∈ F),
    step i.castSucc ≤ F → F ≤ step i.succ → Module.Projective R (M ⧸ F) → ∀ d : ℤ,
    IsOfDegree p k σR (M := F) (AddMonoidHom.restrict (M' := F.toAddSubmonoid)
      (N' := F.toAddSubmonoid) (f := E.frob.toAddMonoidHom) hF) d →
      ((d - degree i.castSucc : ℤ) : ℚ) ≤
        slope i * ((Module.finrank R F - Module.finrank R (step i.castSucc) : ℤ) : ℚ)

variable (p k) (G : CommAlgCat.{0} L₀ ⥤ GrpCat.{0})

open ComplementaryLemmas Published2.GroupFunctor

/-- A **`G`-bundle** on the Fargues–Fontaine curve: an exact tensor functor from the
finite-dimensional representations of `G` to the vector bundles on the curve. The curve is given by
the ring `R` of functions on its covering space `Y` and by the Frobenius `σR` of `R`; a vector
bundle on it is a finite projective `R`-module with a `σR`-semilinear automorphism, and a sequence
of vector bundles is exact when it is exact as a sequence of `R`-modules. The functor is linear over
the fixed field `L₀` of Frobenius, over which `G` is defined, and it respects the symmetry of tensor
products.

See more: standard textbooks
Convention: `R` is any `L₀`-algebra with an automorphism and `G` any group functor over `L₀`; the source has a linear algebraic group over `ℚ_p` and the curve of a perfectoid field. -/
structure GBundle (R : Type) [CommRing R] [Algebra L₀ R] (σR : R ≃ₐ[L₀] R) extends
    FinRep G ⥤ PhiBundle σR where
  /-- The functor is symmetric monoidal. -/
  [braided : toFunctor.Braided]
  [additive : toFunctor.Additive]
  /-- The functor is linear over the fixed field of Frobenius. -/
  [linear : toFunctor.Linear L₀]
  /-- The functor takes short exact sequences to short exact sequences. -/
  exact {U V W : FinRep G} (f : U ⟶ V) (g : V ⟶ W) :
    Function.Injective (Rep.Hom.toLinearMap f.hom) →
    Function.Exact (Rep.Hom.toLinearMap f.hom) (Rep.Hom.toLinearMap g.hom) →
    Function.Surjective (Rep.Hom.toLinearMap g.hom) →
    Function.Injective (PhiBundle.Hom.toLinearMap (map f)) ∧
      Function.Exact (PhiBundle.Hom.toLinearMap (map f)) (PhiBundle.Hom.toLinearMap (map g)) ∧
      Function.Surjective (PhiBundle.Hom.toLinearMap (map g))

end FarguesFontaine

namespace ComplementaryLemmas.GBundle

open FarguesFontaine Published2.GroupFunctor

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
  {G : CommAlgCat.{0} L₀ ⥤ GrpCat.{0}} {R : Type} [CommRing R] [Algebra L₀ R] {σR : R ≃ₐ[L₀] R}

instance instBraided (B : GBundle p k G R σR) : B.toFunctor.Braided := B.braided

instance instAdditive (B : GBundle p k G R σR) : B.toFunctor.Additive := B.additive

instance instLinear (B : GBundle p k G R σR) : B.toFunctor.Linear L₀ := B.linear

/-- A morphism of `G`-bundles: a monoidal natural transformation. -/
structure Hom (B B' : GBundle p k G R σR) where
  /-- The natural transformation. -/
  toNatTrans : B.toFunctor ⟶ B'.toFunctor
  [isMonoidal : toNatTrans.IsMonoidal]

instance instIsMonoidal {B B' : GBundle p k G R σR} (α : Hom B B') : α.toNatTrans.IsMonoidal :=
  α.isMonoidal

/-- The category of `G`-bundles on the curve. -/
instance : Category (GBundle p k G R σR) where
  Hom := Hom
  id B := ⟨𝟙 B.toFunctor⟩
  comp α β := ⟨α.toNatTrans ≫ β.toNatTrans⟩

theorem hom_ext {B B' : GBundle p k G R σR} {α β : B ⟶ B'} (h : α.toNatTrans = β.toNatTrans) :
    α = β := by
  cases α
  cases β
  cases h
  rfl

/-- The map of vector bundles that a morphism of `G`-bundles gives for the representation `V`. -/
def Hom.app {B B' : GBundle p k G R σR} (α : B ⟶ B') (V : FinRep G) :
    (B.obj V).carrier →ₗ[R] (B'.obj V).carrier :=
  PhiBundle.Hom.toLinearMap (α.toNatTrans.app V)

end ComplementaryLemmas.GBundle

namespace FarguesFontaine

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
  {G : CommAlgCat.{0} L₀ ⥤ GrpCat.{0}} {R : Type} [CommRing R] [Algebra L₀ R]

/-- The **`G`-bundle `E_b`** of an element `b` of `G(L)`: a representation `V` goes to `R ⊗ V` with
the Frobenius `b (σR ⊗ 1)`, where `b` acts through the embedding `ι` of `L` in `R`, which commutes
with the Frobenius automorphisms. -/
@[nolint unusedArguments]
def GBundle.ofElement (σR : R ≃ₐ[L₀] R) (ι : K(p, k) →ₐ[L₀] R)
    (_hι : ∀ a, σR (ι a) = ι (φ(p, k) a)) (b : G.obj (CommAlgCat.of L₀ K(p, k))) :
    GBundle p k G R σR where
  toFunctor := ComplementaryLemmas.pointBundle σR ((G.map (CommAlgCat.ofHom ι)).hom b)
  exact := ComplementaryLemmas.pointBundle_exact _

end FarguesFontaine
