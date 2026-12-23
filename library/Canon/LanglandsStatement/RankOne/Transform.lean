import Canon.DerivedGeometry.IntegralTransform
import Canon.InfinityCat.IntegralTransform
import Canon.InfinityCat.RightAdjointValueAt
import Canon.LanglandsStatement.RankOne.Poincare
import Canon.LanglandsStatement.TwistedCohomology

/-!
# The transform with the Poincaré bundle as kernel

Quasi-coherent sheaves on a prestack are a DG category by the action of the sheaves on the
point.  The Fourier transform of a curve is the functor that has a Poincaré bundle as its kernel,
from `QCoh(Bun_T)` to `QCoh(Bun_Ť)` or, for D-modules, from `QCoh(LS)` to `QCoh(Pic_dR)`.

## Main definitions

* `DerivedGeometry.Prestack.pointMonoidal k`: `QCoh(pt)` with its tensor product.
* `DerivedGeometry.Prestack.tensoredQCoh Y`: `QCoh(Y)` tensored over `QCoh(pt)`.
* `DerivedGeometry.Prestack.IsSkyscraper σ s`: `s` is the push-forward of the unit along a point.
* `DerivedGeometry.Prestack.IsImageOf F s d`: the linear functor `F` takes `s` to `d`.
* `DerivedGeometry.Prestack.IsGivenByKernel P F`: `F` is the functor `M ↦ p_*(q^* M ⊗ P)`.
* `LanglandsStatement.IsFourierTransform L a m F`: `F` is the transform of a Poincaré bundle.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet AlgebraicGeometry DerivedGeometry InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Where a monoidal infinity-category is expected, a symmetric monoidal one stands for the monoidal
one underlying it. -/
instance coeAssociativeMonoidal {V : SSet.{u}} (q : V ⟶ NFin.{u}) :
    CoeDep (V ⟶ NFin.{u}) q (associativeMonoidalTotal q ⟶ NDelta.{u} 1) :=
  ⟨associativeMonoidal q⟩

/-- The symmetric monoidal infinity-category `Vect` of complexes over the ground ring: the sheaves
on the point with their tensor product.  DG categories are the modules over it, that is, over the
monoidal infinity-category `associativeMonoidal (pointMonoidal k)` underlying it.

See more: gaitsgory-rozenblyum-vol1 p.126
See more: gaitsgory-rozenblyum-vol1 p.124
See more: gaitsgory-rozenblyum-vol1 p.180
Convention: Vect is taken as the sheaves on the point, over a ring containing ℚ as well as a field. -/
abbrev pointMonoidal (k : Type u) [CommRing k] [Algebra ℚ k] :
    (QCohTensor (point k) : SSet.{u + 1}) ⟶ NFin.{u + 1} :=
  qcohProj (point k)

/-- `QCoh(Y)` as an infinity-category tensored over `QCoh(pt)`, through pullback along
`Y ⟶ pt`: the DG category of sheaves on `Y`.

See more: gaitsgory-rozenblyum-vol1 p.180
Convention: a tensored infinity-category is given by a total space and its map to that of QCoh(pt): here the map is `tensoredQCohAlgebra Y`, declared apart; presentability and continuity of the action in each variable are properties, not part of the definition. -/
def tensoredQCoh (Y : Prestack k) : SSet.{u + 1} :=
  leftModuleOfFunctor (associativeMonoidal (qcohProj Y)) (monoidalPullback (toPoint Y))

/-- The structure map of `tensoredQCoh Y` as a category tensored over `QCoh(pt)`.

See more: gaitsgory-rozenblyum-vol1 p.126
See more: gaitsgory-rozenblyum-vol1 p.180
Convention: QCoh(Y) as a module over Vect is the total space `tensoredQCoh Y` together with this map, which keeps an object's family of sheaves on the point; it is a component of that module, not the functor QCoh^* itself. -/
def tensoredQCohAlgebra (Y : Prestack k) :
    tensoredQCoh Y ⟶ associativeMonoidalTotal (qcohProj (point k)) :=
  leftModuleOfFunctor.toAlgebra _ _

/-- The sheaf of a vertex of `tensoredQCoh Y`: its marked entry with the family. -/
def tensoredQCoh.sheaf (Y : Prestack k) : tensoredQCoh Y ⟶ (QCohTensor Y : SSet.{u + 1}) :=
  leftModuleOfFunctor.source _ _ ≫ Limits.pullback.fst _ _

/-- A sheaf `s` on `Y` is the **skyscraper** at the point `σ : pt ⟶ Y` if it is the value at the
unit of a right adjoint of pullback along `σ`: the push-forward `σ_* k`.

See more: standard textbooks
Convention: fixed up to equivalence by the universal property; it is pushed forward from the point itself, not from its residual gerbe. -/
def IsSkyscraper {Y : Prestack k} (σ : point k ⟶ Y) (s : (QCoh Y : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∃ o : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌, IsTensorOf (qcohProj (point k)) ![] o.1 ∧
    IsRightAdjointValueAt (underlyingPullback σ) o s

/-- The functor `F` from `QCoh(Y)` to `QCoh(W)`, linear over `QCoh(pt)`, takes the sheaf `s` to the
sheaf `d`: its value `F(s)` is equivalent to `d`.

See more: standard textbooks
Convention: d ≃ F(s), where F is linear over QCoh(pt) and F(s) is the value of its functor of underlying infinity-categories: the objects of the tensored category `tensoredQCoh Y` over the empty family are the sheaves on Y up to equivalence, so some object whose sheaf is equivalent to s goes to one whose sheaf is equivalent to d. -/
def IsImageOf {Y W : Prestack k} (F : tensoredQCoh Y ⟶ tensoredQCoh W)
    (s : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (d : (QCoh W : SSet.{u + 1}) _⦋0⦌) : Prop :=
  IsLinearFunctor (pointMonoidal k) (tensoredQCohAlgebra Y) (tensoredQCohAlgebra W) F ∧
    ∃ (b : (tensoredUnderlying (pointMonoidal k) (tensoredQCohAlgebra Y) : SSet.{u + 1}) _⦋0⦌)
      (s' : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (d' : (QCoh W : SSet.{u + 1}) _⦋0⦌),
      (tensoredQCoh.sheaf Y).app _ b.1 = s'.1 ∧ (tensoredQCoh.sheaf W).app _ (F.app _ b.1) = d'.1 ∧
        Nonempty (hoObj s' ≅ hoObj s) ∧ Nonempty (hoObj d' ≅ hoObj d)

/-- A functor `F` from `QCoh(Y)` to `QCoh(W)`, linear over `QCoh(pt)`, is **given by the kernel**
`P`, a sheaf on `Y × W`, if it is the functor `M ↦ p_*(q^* M ⊗ P)`, `q` and `p` being the
projections to `Y` and to `W`: the value at `P` of the integral transform.

See more: ben-zvi-francis-nadler-integral-transforms p.34
Convention: the source's base stack is a point here, so that functors are linear over QCoh(pt); the kernel stands on the right; F is fixed up to equivalence, and every functor equivalent to F is given by P; no map is assumed perfect: where p_* is not linear or does not keep colimits, P may give no functor. -/
def IsGivenByKernel {Y W : Prestack k} (P : (QCoh (prod Y W) : SSet.{u + 1}) _⦋0⦌)
    (F : tensoredQCoh Y ⟶ tensoredQCoh W) : Prop :=
  ∃ (Φ : (deltaUnderlying 1 (associativeMonoidal (qcohProj (prod Y W))) : SSet.{u + 1}) ⟶
      cocontinuousLinearFunctors.{u} (associativeMonoidal (pointMonoidal k)) _ _)
    (K : (deltaUnderlying 1 (associativeMonoidal (qcohProj (prod Y W))) : SSet.{u + 1}) _⦋0⦌),
    IsIntegralTransform.{u} (associativeMonoidal (pointMonoidal k))
        (associativeMonoidal (qcohProj Y))
        (monoidalPullback (toPoint Y)) (monoidalPullback (toPoint W))
        (monoidalPullback (prod.fst Y W)) (monoidalPullback (prod.snd Y W))
        (monoidalPullback_proj (prod.snd Y W)) Φ ∧
      (associativeUnderlying _).app _ K = P ∧ F = (homVertexEquiv _ _).symm (Φ.app _ K).1

/-- A functor `F` from `QCoh(Y)` to `QCoh(W)`, linear over `QCoh(pt)` and preserving colimits, that
on sheaves is `M ↦ p_*(q^* M ⊗ P)`.  This is `IsGivenByKernel P F` without a condition at other
kernels than `P`.  If `Y` has infinitely many components, as the stack of line bundles on a curve
has, `p_*` does not preserve colimits, and some kernels give no functor although `P` does. -/
def IsTransformBy {Y W : Prestack k} (P : (QCoh (prod Y W) : SSet.{u + 1}) _⦋0⦌)
    (F : tensoredQCoh Y ⟶ tensoredQCoh W) : Prop :=
  ∃ (h : IsLinearFunctor (pointMonoidal k) (tensoredQCohAlgebra Y) (tensoredQCohAlgebra W) F)
    (s : (tensoredUnderlying _ (tensoredQCohAlgebra Y) : SSet.{u + 1}) ⟶ QCoh Y)
    (d : (tensoredUnderlying _ (tensoredQCohAlgebra W) : SSet.{u + 1}) ⟶ QCoh W)
    (T : (tensoredUnderlying _ (tensoredQCohAlgebra Y) : SSet.{u + 1}) ⟶ QCoh (prod Y W)),
    s ≫ (QCoh Y).ι = Subcomplex.ι _ ≫ tensoredQCoh.sheaf Y ∧
      d ≫ (QCoh W).ι = Subcomplex.ι _ ≫ tensoredQCoh.sheaf W ∧
      SSet.PreservesSmallColimits.{u} h.underlying ∧
      LanglandsStatement.IsTensorWith P (s ≫ underlyingPullback (prod.fst Y W)) T ∧
      LanglandsStatement.IsRightAdjointOn (underlyingPullback (prod.snd Y W)) T (h.underlying ≫ d)

end DerivedGeometry.Prestack

namespace LanglandsStatement

open ClassicalLanglands

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : Over (Spec (CommRingCat.of k))}
  {Z : Prestack k}

/-- The **Fourier transform** of a curve `X` for the torus `𝔾_m` is the functor with a Poincaré
bundle `P` as its kernel: `F` is `M ↦ p_*(q^* M ⊗ P)`, from `QCoh(Maps(D X, Z))` to `QCoh(D Pic)`,
`q` and `p` being the projections.  Here `Z` is the classifying stack `pt/𝔾_m`, `Pic` is the stack
of line bundles on `X`, that is, of `𝔾_m`-bundles, and `D` is one of two functors:

* `D Y = Y`: this is the Fourier–Mukai transform `QCoh(Bun_T) ⟶ QCoh(Bun_Ť)`;
* `D Y = Y_dR`: this is the transform `QCoh(LS) ⟶ D-mod(Bun_T)` of Laumon and Rothstein, `LS` being
  the stack of `𝔾_m`-local systems on `X` and `QCoh(Pic_dR)` the category of D-modules on `Pic`.

As `P` is a Poincaré bundle, `L` generates the line bundles on `Z`, `a` is an Abel–Jacobi map and
`m` is the tensor product of line bundles.

This is wider than in the sources: `k` is any commutative `ℚ`-algebra, not an algebraically closed
field of characteristic zero; `X` is any scheme over `k` with an Abel–Jacobi map, not only a smooth
projective curve; and `L` is either generator, so that `P` may be the dual of the Poincaré bundle.
The torus `𝔾_m^n` is the case of `n` copies of a curve.

See more: arinkin-gaitsgory-singular-support p.105
See more: gaitsgory-recent-progress-bourbaki p.11
See more: glc-i-construction-functor p.13
Convention: only T = 𝔾_m, as in Remark 11.2.7 of Arinkin–Gaitsgory, and 𝔾_m^n for n copies of X; D Y = Y gives FM (1.5.1), D Y = Y_dR its D-module form QCoh(LS) → D-mod(Bun_T), inverse to FMenh (1.5.2) up to dual kernel and shift; Z, L, a, m are pt/𝔾_m, its generator, the Abel–Jacobi map, the tensor product; the direction for D-modules is that of Arinkin–Gaitsgory 11.2.6, as sources differ; there the kernel is the Poincaré bundle on LS × Pic_dR with its connection along Pic, not one on Bun_T × Bun_Ť and a square with oblvʳ, and the product is strict; D-modules are left crystals on Pic; QCoh(LS) stands for QC^!(LS), as a torus has no nilpotent directions; p_* is fixed by its universal property; F is linear over QCoh(pt), and the kernel fixes it as a functor on sheaves; the source of F is the first factor. -/
def IsFourierTransform {D : ClassicalPrestack k → Prestack k}
    (L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌)
    (a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
    (m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
    (F : Prestack.tensoredQCoh (⟨mappingFibration (D (schemePrestack X)).obj Z.obj,
        leftFibrations_maps _ Z⟩ : Prestack k) ⟶
      Prestack.tensoredQCoh (D (picardPrestack X)))
    (t : D = ClassicalPrestack.toPrestack ⊕' D = ClassicalPrestack.deRham := by
      first | (exact .inr rfl) | (exact .inl rfl)) : Prop :=
  ∃ (η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj) (P : _),
    IsClassifyingStack k (AddMonoidAlgebra k ℤ) η ∧ IsPoincareBundle L a m P t ∧
      Prestack.IsTransformBy P F

end LanglandsStatement

end
