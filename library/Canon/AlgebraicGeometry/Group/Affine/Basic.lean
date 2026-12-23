import Canon.AlgebraicGeometry.FunctorOfPoints.AffineRing
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
import Mathlib.RingTheory.Spectrum.Prime.Topology

universe u

open CategoryTheory TensorProduct AlgebraicGeometry.FunctorOfPoints

namespace Module.End

variable {k : Type u} [CommRing k] {V : Type u} [AddCommGroup V] [Module k V]
  {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- Base change of `R`-linear endomorphisms of `R ⊗_k V` along a `k`-algebra map `φ : R → S`,
for an arbitrary `k`-module `V`: `f` goes to the `S`-linear endomorphism of `S ⊗_k V` with
`s ⊗ v ↦ s • (φ ⊗ 1)(f(1 ⊗ v))`. It is recorded as a monoid homomorphism: `1` and composition
are preserved. This is the functoriality that the source's Example 2.5 leaves implicit. One
universe `u` holds `k`, `V`, `R` and `S`.
Not claimed: additivity of `f ↦ baseChangeAlgHom φ f`; the identification with `S ⊗_R f` under
`S ⊗_R (R ⊗_k V) ≅ S ⊗_k V`; any hypothesis on `V` (the source takes `V` finite rank free).
This is not Mathlib's `Module.End.baseChangeHom`, the `R`-algebra map
`End_R M → End_A (A ⊗_R M)` for an `R`-algebra `A`: `AlgHom` in the name refers to `φ`.
Regime: the source assumes `V` finite rank free; here `V` is any `k`-module; recovered by
instantiating `V` with a module carrying `Module.Free k V` and `Module.Finite k V`.
See more: getz-hahn, Example 2.5.
Catalogue: nt-def-general-linear-group-of-a-module. -/
noncomputable def baseChangeAlgHom (φ : R →ₐ[k] S) :
    Module.End R (R ⊗[k] V) →* Module.End S (S ⊗[k] V) where
  toFun f := LinearMap.liftBaseChange S
    (φ.toLinearMap.rTensor V ∘ₗ f.restrictScalars k ∘ₗ TensorProduct.mk k R V 1)
  map_one' := by
    refine LinearMap.ext fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul s v =>
      simp only [LinearMap.liftBaseChange_tmul, LinearMap.coe_comp, LinearMap.coe_restrictScalars,
        Function.comp_apply, mk_apply, Module.End.one_apply, LinearMap.rTensor_tmul,
        AlgHom.toLinearMap_apply, map_one, smul_tmul', smul_eq_mul, mul_one]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  map_mul' f g := by
    have hsmul : ∀ (r : R) (y : R ⊗[k] V),
        φ.toLinearMap.rTensor V (r • y) = φ r • φ.toLinearMap.rTensor V y := by
      intro r y
      induction y using TensorProduct.induction_on with
      | zero => simp only [smul_zero, map_zero]
      | tmul a w =>
        simp only [smul_tmul', smul_eq_mul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
          map_mul]
      | add y z hy hz => rw [smul_add, map_add, map_add, hy, hz, smul_add]
    have key : ∀ (h : Module.End R (R ⊗[k] V)) (x : R ⊗[k] V),
        LinearMap.liftBaseChange S
          (φ.toLinearMap.rTensor V ∘ₗ h.restrictScalars k ∘ₗ TensorProduct.mk k R V 1)
          (φ.toLinearMap.rTensor V x) = φ.toLinearMap.rTensor V (h x) := by
      intro h x
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul r v =>
        have e : (r ⊗ₜ[k] v : R ⊗[k] V) = r • (1 ⊗ₜ v) := by rw [smul_tmul', smul_eq_mul, mul_one]
        rw [e, h.map_smul, hsmul]
        simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one, smul_tmul',
          smul_eq_mul, mul_one, LinearMap.liftBaseChange_tmul, LinearMap.coe_comp,
          LinearMap.coe_restrictScalars, Function.comp_apply, mk_apply, hsmul]
      | add x y hx hy => simp only [map_add, hx, hy]
    refine LinearMap.ext fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul s v =>
      simp only [Module.End.mul_apply, LinearMap.liftBaseChange_tmul, LinearMap.map_smul]
      exact congrArg (s • ·) (key f (g (1 ⊗ₜ v))).symm
    | add x y hx hy => rw [map_add, map_add, hx, hy]

end Module.End

namespace Module

/-- The general linear group `GL_V` of a `k`-module `V` as a group functor on commutative
`k`-algebras: `GL_V(R) = Aut_R(R ⊗_k V)`, the units of `End_R(R ⊗_k V)` under composition, and a
map `R → S` of `k`-algebras acts by base change (`Module.End.baseChangeAlgHom`). The source takes
`V` free of finite rank and writes `Aut_R(V)`; the definition is stated for every `k`-module `V`.
One universe `u` holds `k`, `V` and the `k`-algebras.
See more: getz-hahn, Example 2.5.
Catalogue: nt-def-general-linear-group-of-a-module. -/
noncomputable def generalLinearGroupFunctor (k : Type u) [CommRing k] (V : Type u)
    [AddCommGroup V] [Module k V] : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (LinearMap.GeneralLinearGroup R (R ⊗[k] V))
  map φ := GrpCat.ofHom (Units.map (Module.End.baseChangeAlgHom φ.hom))
  map_id R := GrpCat.hom_ext <| MonoidHom.ext fun f => Units.ext <| LinearMap.ext fun x => by
    induction x using TensorProduct.induction_on with
    | zero =>
      simp only [CommAlgCat.hom_id, ConcreteCategory.hom_ofHom, Units.coe_map, map_zero,
        GrpCat.hom_id, MonoidHom.id_apply]
    | tmul s v =>
      simp only [Module.End.baseChangeAlgHom, CommAlgCat.hom_id, AlgHom.toLinearMap_id,
        LinearMap.rTensor_id, LinearMap.id_comp, ConcreteCategory.hom_ofHom, Units.coe_map,
        MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.liftBaseChange_tmul, LinearMap.coe_comp,
        LinearMap.coe_restrictScalars, Function.comp_apply, mk_apply, GrpCat.hom_id,
        MonoidHom.id_apply]
      rw [← LinearMap.map_smul, smul_tmul', smul_eq_mul, mul_one]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  map_comp φ ψ := GrpCat.hom_ext <| MonoidHom.ext fun f => Units.ext <| LinearMap.ext fun x => by
    induction x using TensorProduct.induction_on with
    | zero =>
      simp only [CommAlgCat.hom_comp, ConcreteCategory.hom_ofHom, Units.coe_map, map_zero,
        GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply]
    | tmul s v =>
      simp only [Module.End.baseChangeAlgHom, CommAlgCat.hom_comp, AlgHom.comp_toLinearMap,
        ConcreteCategory.hom_ofHom, Units.coe_map, MonoidHom.coe_mk, OneHom.coe_mk,
        LinearMap.liftBaseChange_tmul, LinearMap.coe_comp, LinearMap.coe_restrictScalars,
        Function.comp_apply, mk_apply, LinearMap.rTensor_comp_apply, GrpCat.hom_comp,
        MonoidHom.coe_comp, one_smul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

end Module

namespace AlgebraicGeometry.AffineGroupScheme

variable {k : Type u} [CommRing k]

/-- The comorphism `O(G) → O(H)` of a morphism `f : H → G` of affine schemes over `k`
(corepresentable functors `CommAlgCat k ⥤ Type u`): the `k`-algebra map corresponding under
Yoneda to the image in `G(O(H))` of the universal point of `H`. The source writes
`O(G) → O(H)` without constructing it. One universe `u` holds `k` and the `k`-algebras.
Not claimed: functoriality in `f`; independence of the chosen corepresenting objects `O(G)`
and `O(H)`, which are unique up to unique isomorphism (`CorepresentableBy.uniqueUpToIso`).
See more: getz-hahn, Definition 2.6.
Catalogue: nt-def-closed-embedding-of-affine-group-schemes. -/
noncomputable def comorphism {H G : CommAlgCat.{u} k ⥤ Type u} [H.IsCorepresentable]
    [G.IsCorepresentable] (f : H ⟶ G) : ringOfFunctions G ⟶ ringOfFunctions H :=
  G.corepresentableBy.homEquiv.symm (f.app _ H.coreprx)

/-- A morphism `f : H → G` of affine group schemes over a commutative ring `k` is an embedding
(a closed embedding) if the comorphism `O(G) → O(H)` of the underlying morphism of affine
schemes is surjective. One universe `u` holds `k` and the `k`-algebras.
Not claimed: the source's gloss `H = Spec(O(G)/I)`; injectivity of `H(R) → G(R)` (Remark 2.7);
agreement with Mathlib's `AlgebraicGeometry.IsClosedImmersion` for `Spec O(H) → Spec O(G)`.
This is not Mathlib's `Topology.IsClosedEmbedding`, which is about maps of topological spaces.
See more: getz-hahn, Definition 2.6.
Catalogue: nt-def-closed-embedding-of-affine-group-schemes. -/
def IsClosedEmbedding {H G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    [(H ⋙ forget GrpCat).IsCorepresentable] [(G ⋙ forget GrpCat).IsCorepresentable]
    (f : H ⟶ G) : Prop :=
  Function.Surjective (comorphism (Functor.whiskerRight f (forget GrpCat))).hom

/-- A representation of a group functor `G` over `k` on a `k`-module `V`: a morphism of group
functors `G → GL_V`, i.e. group homomorphisms `G(R) → Aut_R(R ⊗_k V)` natural in the
`k`-algebra `R`. The source takes `G` an affine group and `V` finite rank free (Example 2.5);
here `G` is any group functor and `V` any `k`-module (wider). One universe `u` holds `k`, `V`
and the `k`-algebras.
Not claimed: that `G` or `GL_V` is affine; the correspondence with `O(G)`-comodules.
This is not Mathlib's `Representation k G V`, a monoid homomorphism from an abstract group `G`.
Regime: the source assumes `G` an affine group; here `G` is any group functor; recovered by
adding the instance argument `[(G ⋙ forget GrpCat).IsCorepresentable]`, as
`Representation.IsFaithful` does.
See more: getz-hahn, Definition 2.8.
Catalogue: nt-def-representation-of-an-affine-group-scheme. -/
abbrev Representation (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (V : Type u) [AddCommGroup V]
    [Module k V] :=
  G ⟶ Module.generalLinearGroupFunctor k V

/-- A representation `ρ : G → GL_V` is faithful when it is a closed embedding of affine group
schemes, that is, when the induced map of coordinate rings `O(GL_V) → O(G)` is onto.

See more: getz-hahn p.8
See more: getz-hahn p.8
Convention: stated for every module `V` whose `GL_V` is affine, given as an instance; every free `V` of finite rank, the source's case, has this instance, and there the notion is `IsFaithfulRepresentation`.
-/
def Representation.IsFaithful {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {V : Type u} [AddCommGroup V]
    [Module k V] [(G ⋙ forget GrpCat).IsCorepresentable]
    [(Module.generalLinearGroupFunctor k V ⋙ forget GrpCat).IsCorepresentable]
    (ρ : Representation G V) : Prop :=
  IsClosedEmbedding ρ

/-- An affine group scheme `G` over a commutative ring `k` is linear if it admits a faithful
representation `G → GL_V` on some finite free `k`-module `V`, the `V` for which Example 2.5
defines `GL_V`; `V = 0` is allowed. `V` ranges over `Type u`, the universe of `k`. That `GL_V`
is affine is part of the existential, as a proposition.
Not claimed: that `GL_V` is affine for every finite free `V` (the result
`nt-ex-general-linear-group-scheme`); finite generation of `O(G)`, the condition of
`IsAlgebraicGroup`; Theorem 2.13 (over a field every algebraic group is linear).
See more: getz-hahn, Definition 2.9.
Catalogue: nt-def-linear-algebraic-group-2. -/
def IsLinear (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable] :
    Prop :=
  ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : Module.Free k V)
    (_ : Module.Finite k V)
    (_ : (Module.generalLinearGroupFunctor k V ⋙ forget GrpCat).IsCorepresentable)
    (ρ : Representation G V), ρ.IsFaithful

/-- An (affine) algebraic group over a field `K`: an affine group scheme `G` over `K` whose ring
`O(G)` is a finitely generated `K`-algebra, i.e. of finite type (Mathlib's
`Algebra.FiniteType`). One universe `u` holds `K` and the `K`-algebras.
Not claimed: that `G` is smooth or reduced (see `IsSmooth`); the presentation of `O(G)` as a
quotient of `K[x_1, …, x_n]` (`Algebra.FiniteType.iff_quotient_mvPolynomial''`).
Poonen's ⸢linear algebraic group⸣ is also cited for this notion. Murnaghan (the Clay source)
works over an algebraically closed base with affine varieties, which is narrower: the reduced
case over such a base.
See more: getz-hahn, Definition 2.12.
See more: clay-harmonic-analysis-trace-formula, §1, prose.
Original citation: Poonen (2017), Rational points on varieties, p. 126.
See more: Brion, Some structure theorems for algebraic groups, arXiv:1509.03059, Definition 2.1.5;
Ciappara, Williamson, Lectures on the geometry and modular representation theory of algebraic
groups, arXiv:2004.14791, Definition 1.3.
Catalogue: nt-def-algebraic-group-2. -/
def IsAlgebraicGroup {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] : Prop :=
  Algebra.FiniteType K (ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat))

/-- An affine group scheme `G` over a field `K` is smooth, in the source's ad hoc sense, if it
is an algebraic group (`IsAlgebraicGroup G`) and is geometrically reduced: `K̄ ⊗_K O(G)` has no
nonzero nilpotents (Mathlib's `Algebra.IsGeometricallyReduced K O(G)`). The source states this
as Theorem 2.16 and uses it as the definition. One universe `u` holds `K` and the `K`-algebras.
Not claimed: agreement with Mathlib's `Algebra.Smooth K O(G)`, or with
`AlgebraicGeometry.Smooth` for `Spec O(G) → Spec K` (Theorem 2.16 read as a theorem).
See more: getz-hahn, Theorem 2.16.
Catalogue: nt-def-smooth-algebraic-group. -/
def IsSmooth {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] : Prop :=
  IsAlgebraicGroup G ∧ Algebra.IsGeometricallyReduced K
    (ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat))

/-- A group functor `G` over `k` with a coordinate ring `O(G)` is connected when the topological
space `Spec O(G)` is connected. For `k ≠ 0` the unit section makes `O(G)` nonzero, so this says
that `0` and `1` are the only idempotents of `O(G)`, which is
`AlgebraicGeometry.AffineGroupScheme.IsIdempotentConnected`.

See more: getz-hahn p.9
See more: getz-hahn p.9
Convention: Definition 2.17 stands in §2.3, where the base is a field; there connected spectrum and trivial idempotents agree. Stated for any ring `k`; the default outside, for `k = 0`: never connected, as the spectrum is empty.
-/
def IsConnected (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable] :
    Prop :=
  ConnectedSpace (PrimeSpectrum (ringOfFunctions (C := CommAlgCat.{u} k) (G ⋙ forget GrpCat)))

end AlgebraicGeometry.AffineGroupScheme
