/-
Extension of scalars and isomorphisms of prefactorization algebras.
-/
import Canon.FieldTheory.Prefactorization
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.Additive
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Extension of scalars of prefactorization algebras

A ring homomorphism `φ : R → S` turns a prefactorization algebra `F` in complexes of `R`-modules
into one in complexes of `S`-modules, whose value on an open subset is `S ⊗ F U`.  For the constant
coefficient `ℝ[[ħ]] → ℝ` this is the reduction of `F` modulo `ħ`.

## Main definitions

* `FurtherNotions.PrefactorizationAlgebra.scalarExtension`: the extension of scalars.
* `FurtherNotions.PrefactorizationAlgebra.toScalarExtension`: the canonical map of the values.
* `FurtherNotions.PrefactorizationAlgebra.Iso`: isomorphisms of prefactorization algebras.
-/

universe v s u w

open CategoryTheory TopologicalSpace TensorProduct ModuleCat
open scoped ChangeOfRings

noncomputable section

namespace FurtherNotions.PrefactorizationAlgebra

section Bilinear

variable {R : Type u} [CommRing R] {S : Type s} [CommRing S] {φ : R →+* S}
  {M N P M' N' P' K L : ModuleCat.{v} R}

theorem extendScalars_preservesZeroMorphisms :
    (extendScalars.{u, s, v} φ).PreservesZeroMorphisms :=
  ⟨fun _ _ => ExtendScalars.hom_ext fun _ => letI := φ.toAlgebra; tmul_zero _ _⟩

/-- Linear maps on an extension of scalars are equal if they agree on all `1 ⊗ a`. -/
theorem extendScalars_ext {Q : Type*} [AddCommGroup Q] [Module S Q]
    {f g : (extendScalars φ).obj M →ₗ[S] Q}
    (h : ∀ a : M, f ((1 : S) ⊗ₜ[R,φ] a) = g ((1 : S) ⊗ₜ[R,φ] a)) : f = g := by
  let := φ.toAlgebra
  let := Module.compHom Q φ
  have : IsScalarTower R S Q := ⟨fun r s n => by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  let e : (M →ₗ[R] Q) ≃ₗ[S] (S ⊗[R] M →ₗ[S] Q) := LinearMap.liftBaseChangeEquiv S
  exact e.symm.injective (LinearMap.ext h)

variable (φ) in
/-- The extension `(s ⊗ a, t ⊗ b) ↦ s t ⊗ B a b` of a bilinear map. -/
def extendBilinear (B : M →ₗ[R] N →ₗ[R] P) :
    (extendScalars φ).obj M →ₗ[S] (extendScalars φ).obj N →ₗ[S] (extendScalars φ).obj P :=
  letI := φ.toAlgebra
  (LinearMap.baseChangeHom R S N P ∘ₗ B).liftBaseChange S

theorem extendBilinear_tmul (B : M →ₗ[R] N →ₗ[R] P) (s t : S) (a : M) (b : N) :
    extendBilinear φ B (s ⊗ₜ[R,φ] a) (t ⊗ₜ[R,φ] b) = (s * t) ⊗ₜ[R,φ] B a b :=
  rfl

theorem tmul_units_smul (u : ℤˣ) (s : S) (a : M) :
    (s ⊗ₜ[R,φ] (u • a) : (extendScalars φ).obj M) = u • (s ⊗ₜ[R,φ] a) :=
  letI := φ.toAlgebra
  map_zsmul (TensorProduct.mk R S M s) (u : ℤ) a

/-- A Leibniz rule passes to extensions of scalars. -/
theorem extendBilinear_leibniz {B : M →ₗ[R] N →ₗ[R] P} {B₁ : M' →ₗ[R] N →ₗ[R] P'}
    {B₂ : M →ₗ[R] N' →ₗ[R] P'} {d : P ⟶ P'} {d₁ : M ⟶ M'} {d₂ : N ⟶ N'} {u : ℤˣ}
    (h : ∀ a b, d (B a b) = B₁ (d₁ a) b + u • B₂ a (d₂ b)) (x y) :
    (extendScalars φ).map d (extendBilinear φ B x y) =
      extendBilinear φ B₁ ((extendScalars φ).map d₁ x) y +
        u • extendBilinear φ B₂ x ((extendScalars φ).map d₂ y) :=
  LinearMap.congr_fun₂ (f := (extendBilinear φ B).compr₂ ((extendScalars φ).map d).hom)
    (g := extendBilinear φ B₁ ∘ₗ ((extendScalars φ).map d₁).hom +
      u • (extendBilinear φ B₂).compl₂ ((extendScalars φ).map d₂).hom)
    (extendScalars_ext fun a => extendScalars_ext fun b =>
      letI := φ.toAlgebra
      (congrArg ((1 * 1 : S) ⊗ₜ[R] ·) (h a b)).trans
        ((tmul_add _ _ _).trans (congrArg (_ + ·) (tmul_units_smul _ _ _)))) x y

theorem map_extendBilinear {B : M →ₗ[R] N →ₗ[R] P} {B' : M →ₗ[R] N →ₗ[R] P'} {k : P ⟶ P'}
    (h : ∀ a b, k (B a b) = B' a b) (x y) :
    (extendScalars φ).map k (extendBilinear φ B x y) = extendBilinear φ B' x y :=
  LinearMap.congr_fun₂ (f := (extendBilinear φ B).compr₂ ((extendScalars φ).map k).hom)
    (g := extendBilinear φ B') (extendScalars_ext fun a => extendScalars_ext fun b =>
      congrArg ((1 * 1 : S) ⊗ₜ[R,φ] ·) (h a b)) x y

theorem extendBilinear_map {B : M →ₗ[R] N →ₗ[R] P} {B' : M' →ₗ[R] N' →ₗ[R] P} {f : M' ⟶ M}
    {g : N' ⟶ N} (h : ∀ a b, B (f a) (g b) = B' a b) (x y) :
    extendBilinear φ B ((extendScalars φ).map f x) ((extendScalars φ).map g y) =
      extendBilinear φ B' x y :=
  LinearMap.congr_fun₂ (f := (extendBilinear φ B).compl₁₂ ((extendScalars φ).map f).hom
      ((extendScalars φ).map g).hom)
    (g := extendBilinear φ B') (extendScalars_ext fun a => extendScalars_ext fun b =>
      congrArg ((1 * 1 : S) ⊗ₜ[R,φ] ·) (h a b)) x y

theorem extendBilinear_comm {B : M →ₗ[R] N →ₗ[R] P} {B' : N →ₗ[R] M →ₗ[R] P} {u : ℤˣ}
    (h : ∀ a b, B a b = u • B' b a) (x y) :
    extendBilinear φ B x y = u • extendBilinear φ B' y x :=
  LinearMap.congr_fun₂ (g := u • (extendBilinear φ B').flip)
    (extendScalars_ext fun a => extendScalars_ext fun b =>
      (congrArg ((1 * 1 : S) ⊗ₜ[R,φ] ·) (h a b)).trans (tmul_units_smul _ _ _)) x y

theorem extendBilinear_assoc {B : M →ₗ[R] N →ₗ[R] K} {B' : K →ₗ[R] P →ₗ[R] P'}
    {C : N →ₗ[R] P →ₗ[R] L} {C' : M →ₗ[R] L →ₗ[R] P'} (h : ∀ a b c, B' (B a b) c = C' a (C b c))
    (x y z) : extendBilinear φ B' (extendBilinear φ B x y) z =
      extendBilinear φ C' x (extendBilinear φ C y z) :=
  LinearMap.congr_fun (LinearMap.congr_fun₂
    (f := (extendBilinear φ B).compr₂ (extendBilinear φ B'))
    (g := (LinearMap.llcomp S _ _ _).compl₁₂ (extendBilinear φ C') (extendBilinear φ C))
    (extendScalars_ext fun a => extendScalars_ext fun b => extendScalars_ext fun c =>
      congrArg₂ (· ⊗ₜ[R,φ] ·) (mul_assoc (1 : S) 1 1) (h a b c)) x y) z

theorem extendBilinear_one {B : M →ₗ[R] N →ₗ[R] P} {k : N ⟶ P} {m : M} (h : ∀ b, B m b = k b)
    (y) : extendBilinear φ B ((1 : S) ⊗ₜ[R,φ] m) y = (extendScalars φ).map k y :=
  LinearMap.congr_fun (g := ((extendScalars φ).map k).hom) (extendScalars_ext fun b =>
    (congrArg ((1 * 1 : S) ⊗ₜ[R,φ] ·) (h b)).trans (congrArg (· ⊗ₜ[R,φ] k b) (mul_one (1 : S)))) y

end Bilinear

variable {R : Type u} [CommRing R] {S : Type s} [CommRing S] {X : Type w} [TopologicalSpace X]

/-- The **extension of scalars** `S ⊗ F` of a prefactorization algebra `F` along a ring homomorphism
`φ : R → S`: its value on an open subset `U` is the complex `S ⊗ F U` of `S`-modules, its extension
maps and differentials are those of `F`, applied to the second factor, the product of `s ⊗ a` and
`t ⊗ b` is `s t ⊗ a b`, and the unit is `1 ⊗ 1`.  Every map from `F` to a prefactorization algebra
over `S` that is linear over `φ` factors uniquely through it:
`FurtherNotions.PrefactorizationAlgebra.existsUnique_scalarExtension_hom`.

See more: standard notion (extension of scalars of the values and of the structure maps of an algebra over a ring; the tensor product of observables with the constants over formal series) -/
def scalarExtension (φ : R →+* S) (F : PrefactorizationAlgebra.{v} R X) :
    PrefactorizationAlgebra.{max v s} S X :=
  haveI := extendScalars_preservesZeroMorphisms (φ := φ)
  let E := (extendScalars.{u, s, v} φ).mapHomologicalComplex (.up ℤ)
  { obj := fun U => E.obj (F.obj U)
    extend := fun h => E.map (F.extend h)
    extend_refl := fun U => by rw [F.extend_refl, E.map_id]
    extend_trans := fun h h' => by rw [← E.map_comp, F.extend_trans]
    mul := fun hU hV h _ _ _ hr => extendBilinear φ (F.mul hU hV h hr)
    one := (1 : S) ⊗ₜ[R,φ] F.one
    d_mul := fun hU hV h _ _ _ hr => extendBilinear_leibniz (F.d_mul hU hV h hr)
    extend_mul := fun hU hV h hW _ _ _ hr => map_extendBilinear (F.extend_mul hU hV h hW hr)
    mul_extend := fun hU' hV' hU hV h _ _ _ hr =>
      extendBilinear_map (F.mul_extend hU' hV' hU hV h hr)
    mul_comm := fun hU hV h _ _ _ hr => extendBilinear_comm (F.mul_comm hU hV h hr)
    mul_assoc := fun hU hV hUV hV' hW hVW hS hWT hSW hUT hS' hUS' _ _ _ _ _ _ hpq hqr ht =>
      extendBilinear_assoc (F.mul_assoc hU hV hUV hV' hW hVW hS hWT hSW hUT hS' hUS' hpq hqr ht)
    one_mul := fun hU _ => extendBilinear_one (F.one_mul hU) }

/-- The **canonical map** `a ↦ 1 ⊗ a` from the values of a prefactorization algebra to those of its
extension of scalars; for the reduction modulo `ħ` it takes an element to its class.  It is the
universal map from the algebra to one over `S`:
`FurtherNotions.PrefactorizationAlgebra.existsUnique_scalarExtension_hom`.

See more: standard notion (the canonical map from a module to its extension of scalars) -/
def toScalarExtension (φ : R →+* S) (F : PrefactorizationAlgebra.{v} R X) (U : Opens X) (p : ℤ)
    (a : (F.obj U).X p) : ((scalarExtension φ F).obj U).X p :=
  (1 : S) ⊗ₜ[R,φ] a

/-- An **isomorphism of prefactorization algebras**: an isomorphism of the complexes on each open
subset, such that these take the products of all finite families of pairwise disjoint open subsets
in `F` to those in `G`; so they take extension maps to extension maps and the unit to the unit.
These products are the structure maps of the source: `PrefactorizationAlgebra.finiteProducts_prod`.

See more: standard notion (isomorphisms of prefactorization algebras: they commute with all structure maps) -/
structure Iso (F G : PrefactorizationAlgebra.{v} R X) where
  /-- The isomorphism of the values on an open subset. -/
  app (U : Opens X) : F.obj U ≅ G.obj U
  app_prod {k : ℕ} (U : Fin k → Opens X) {W : Opens X} (hU : ∀ i, U i ≤ W)
    (h : Pairwise fun i j => Disjoint (U i) (U j)) {p : Fin k → ℤ} {r : ℤ} (hr : ∑ i, p i = r)
    (a : ∀ i, (F.obj (U i)).X (p i)) :
    (app W).hom.f r (F.prod U hU h hr a) =
      G.prod U hU h hr fun i => (app (U i)).hom.f (p i) (a i)

/-- Isomorphisms of complexes that respect the products of two open subsets and the unit form an
isomorphism of prefactorization algebras. -/
def Iso.ofMul {F G : PrefactorizationAlgebra.{v} R X} (app : ∀ U, F.obj U ≅ G.obj U)
    (app_mul : ∀ {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) {p q r : ℤ}
      (hr : p + q = r) (a : (F.obj U).X p) (b : (F.obj V).X q),
      (app W).hom.f r (F.mul hU hV h hr a b) =
        G.mul hU hV h hr ((app U).hom.f p a) ((app V).hom.f q b))
    (app_one : (app ⊥).hom.f 0 F.one = G.one) : Iso F G where
  app := app
  app_prod {k} U W hU h p r hr a := by
    have app_extend : ∀ {U W : Opens X} (hU : U ≤ W) {q : ℤ} (b : (F.obj U).X q),
        (app W).hom.f q ((F.extend hU).f q b) = (G.extend hU).f q ((app U).hom.f q b) :=
      fun hU _ b => by rw [← F.one_mul hU, app_mul, app_one, G.one_mul]
    induction k generalizing W r with
    | zero =>
      obtain rfl : r = 0 := hr.symm.trans Finset.sum_empty
      exact (app_extend bot_le F.one).trans (congrArg _ app_one)
    | succ k ih =>
      exact (app_mul _ _ _ _ _ _).trans (congrArg (G.mul _ _ _ _ _) (ih _ _ _ _ _ _ _ _))

end FurtherNotions.PrefactorizationAlgebra
