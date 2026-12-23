/-
Supermanifolds with complex valued functions.
-/
import Canon.Supergeometry.Supermanifold

/-!
# Supermanifolds with complex functions

Field theories of dimension `2|1` live on supermanifolds whose functions form a sheaf of commutative
superalgebras over `ℂ`, locally that of the complex valued smooth functions on `ℝ^p` with odd
generators `θ₁, …, θ_q`.

## Main definitions

* `FurtherTheory.ComplexSuperalgebra`: commutative superalgebras over `ℂ`.
* `FurtherTheory.CSManifold`: supermanifolds with complex functions.
* `FurtherTheory.CSManifold.Hom`: their morphisms.
* `FurtherTheory.CSManifold.HasValue`: the value of a function at a point.
* `FurtherTheory.CSManifold.SmoothMap`: smooth maps to an ordinary manifold.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory

/-- A commutative superalgebra over `ℂ`: a real one whose scalar multiplication extends to the
complex numbers, the parity being complex linear.

See more: stolz-teichner-supersymmetric-field-theories p.45 -/
structure ComplexSuperalgebra : Type (u + 1) extends SuperCommAlgebra.{u} where
  [complexAlgebra : Algebra ℂ carrier]
  coe_smul : ∀ (r : ℝ) (a : carrier), (r : ℂ) • a = r • a
  parity_smul : ∀ (c : ℂ) (a : carrier), parity (c • a) = c • parity a

namespace ComplexSuperalgebra

instance : CoeSort ComplexSuperalgebra.{u} (Type u) := ⟨fun A => A.carrier⟩

instance (A : ComplexSuperalgebra.{u}) : Algebra ℂ A.carrier := A.complexAlgebra

instance (A : ComplexSuperalgebra.{u}) : IsScalarTower ℝ ℂ A.carrier where
  smul_assoc r c a := by
    rw [Complex.real_smul, mul_smul, A.coe_smul]

theorem parity_algebraMap (A : ComplexSuperalgebra.{u}) (c : ℂ) :
    A.parity (algebraMap ℂ A c) = algebraMap ℂ A c := by
  rw [Algebra.algebraMap_eq_smul_one, A.parity_smul, map_one]

/-- A homomorphism of commutative superalgebras over `ℂ`: a complex linear algebra homomorphism that
preserves the parity.

See more: stolz-teichner-supersymmetric-field-theories p.45 -/
@[ext]
structure Hom (A B : ComplexSuperalgebra.{u}) extends A →ₐ[ℂ] B where
  map_parity : ∀ a, toAlgHom (A.parity a) = B.parity (toAlgHom a)

instance (A B : ComplexSuperalgebra.{u}) : CoeFun (Hom A B) (fun _ => A → B) :=
  ⟨fun f => f.toAlgHom⟩

/-- The identity homomorphism. -/
def Hom.id (A : ComplexSuperalgebra.{u}) : Hom A A where
  toAlgHom := AlgHom.id ℂ A
  map_parity _ := rfl

/-- The composite of two homomorphisms. -/
def Hom.comp {A B C : ComplexSuperalgebra.{u}} (g : Hom B C) (f : Hom A B) : Hom A C where
  toAlgHom := g.toAlgHom.comp f.toAlgHom
  map_parity a := (congrArg g.toAlgHom (f.map_parity a)).trans (g.map_parity _)

end ComplexSuperalgebra

/-- The basis of the exterior algebra of `ℂ^q` by the products of distinct generators. -/
def grassmannBasis (q : ℕ) : Module.Basis (Finset (Fin q)) ℂ (ExteriorAlgebra ℂ (Fin q → ℂ)) :=
  (Pi.basisFun ℂ (Fin q)).ExteriorAlgebra

theorem contMDiff_mul_complex {p : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))} {f g : W → ℂ}
    (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ, ℂ) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ, ℂ) ∞ g) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ, ℂ) ∞ fun x => f x * g x :=
  ContDiff.comp_contMDiff (g := fun z : ℂ × ℂ => z.1 * z.2) contDiff_mul (hf.prodMk_space hg)

/-- The algebra `C^∞(W, ℂ) ⊗ Λ[θ₁, …, θ_q]` of an open set `W` of `ℝ^p`: the maps from `W` to the
exterior algebra of `ℂ^q` whose coefficients in the products of generators are smooth. -/
def grassmannFunctions (p q : ℕ) (W : Opens (EuclideanSpace ℝ (Fin p))) :
    Subalgebra ℂ (W → ExteriorAlgebra ℂ (Fin q → ℂ)) where
  carrier := {f | ∀ s, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ, ℂ) ∞
    fun x => (grassmannBasis q).repr (f x) s}
  mul_mem' {f g} hf hg s := by
    have h : ∀ x, (grassmannBasis q).repr ((f * g) x) s = ∑ i, ∑ j,
        (grassmannBasis q).repr (f x) i * (grassmannBasis q).repr (g x) j *
          (grassmannBasis q).repr (grassmannBasis q i * grassmannBasis q j) s := fun x => by
      conv_lhs => rw [Pi.mul_apply, ← (grassmannBasis q).sum_repr (f x),
        ← (grassmannBasis q).sum_repr (g x)]
      simp only [Finset.sum_mul, Finset.mul_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
        smul_mul_assoc, mul_smul_comm, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [h]
    exact contMDiff_finsetSum fun i _ => contMDiff_finsetSum fun j _ =>
      contMDiff_mul_complex (contMDiff_mul_complex (hf i) (hg j)) contMDiff_const
  add_mem' {f g} hf hg s := by
    simp only [Pi.add_apply, map_add, Finsupp.coe_add]
    exact (hf s).add (hg s)
  algebraMap_mem' r s := by
    simpa only [Pi.algebraMap_apply] using contMDiff_const

/-- A trivialisation of the functions on an open set: a homeomorphism with an open set `W` of `ℝ^p`
and isomorphisms, compatible with restrictions and parities, of the functions with
`C^∞(W, ℂ) ⊗ Λ[θ₁, …, θ_q]`.

See more: stolz-teichner-supersymmetric-field-theories p.45
Convention: this is one local isomorphism with the model; `CSManifold` requires one near each point. -/
structure SuperTrivialization {X : Type u} [TopologicalSpace X]
    (functions : Opens X → ComplexSuperalgebra.{u})
    (restrict : ∀ {U V : Opens X}, U ≤ V → ComplexSuperalgebra.Hom (functions V) (functions U))
    (p q : ℕ) where
  /-- The open set. -/
  domain : Opens X
  /-- Its image. -/
  image : Opens (EuclideanSpace ℝ (Fin p))
  /-- The homeomorphism. -/
  chart : domain ≃ₜ image
  /-- The isomorphisms. -/
  triv : ∀ V : Opens (EuclideanSpace ℝ (Fin p)), V ≤ image →
    (functions (Supermanifold.chartPreimage chart V) ≃ₐ[ℂ] grassmannFunctions p q V)
  triv_parity : ∀ V (h : V ≤ image) a (x : V),
    (triv V h ((functions _).parity a)).1 x = CliffordAlgebra.involute ((triv V h a).1 x)
  triv_restrict : ∀ V V' (h : V ≤ V') (h' : V' ≤ image) a (x : V),
    (triv V (h.trans h') (restrict (Supermanifold.chartPreimage_mono chart h) a)).1 x =
      (triv V' h' a).1 ⟨x.1, h x.2⟩

/-- A supermanifold of dimension `p|q` (`p = evenDim`, `q = oddDim`) with complex functions, also
called a cs-manifold: a Hausdorff, second countable space, the reduced manifold, with a sheaf of
commutative superalgebras over `ℂ`, the functions, that is locally isomorphic to
`C^∞(ℝ^p, ℂ) ⊗ Λ[θ₁, …, θ_q]`.

See more: stolz-teichner-supersymmetric-field-theories p.45 -/
structure CSManifold : Type (u + 1) where
  /-- The points of the reduced manifold. -/
  space : Type u
  [topology : TopologicalSpace space]
  [t2Space : T2Space space]
  [secondCountable : SecondCountableTopology space]
  /-- The functions on an open set. -/
  functions : Opens space → ComplexSuperalgebra.{u}
  /-- The restriction of functions. -/
  restrict : ∀ {U V : Opens space}, U ≤ V → ComplexSuperalgebra.Hom (functions V) (functions U)
  restrict_refl : ∀ (U : Opens space) a, restrict (le_refl U) a = a
  restrict_restrict : ∀ {U V W : Opens space} (h : U ≤ V) (h' : V ≤ W) a,
    restrict h (restrict h' a) = restrict (h.trans h') a
  glue : ∀ {ι : Type u} (U : ι → Opens space) (s : ∀ i, functions (U i)),
    (∀ i j, restrict (inf_le_left : U i ⊓ U j ≤ U i) (s i) =
      restrict (inf_le_right : U i ⊓ U j ≤ U j) (s j)) →
      ∃! a : functions (iSup U), ∀ i, restrict (le_iSup U i) a = s i
  /-- The even dimension `p`. -/
  evenDim : ℕ
  /-- The odd dimension `q`. -/
  oddDim : ℕ
  locallyTrivial : ∀ x : space,
    ∃ t : SuperTrivialization functions restrict evenDim oddDim, x ∈ t.domain

namespace CSManifold

instance (M : CSManifold.{u}) : TopologicalSpace M.space := M.topology

instance (M : CSManifold.{u}) : T2Space M.space := M.t2Space

instance (M : CSManifold.{u}) : SecondCountableTopology M.space := M.secondCountable

/-- The trivialisations of the functions on a supermanifold. -/
abbrev Trivialization (M : CSManifold.{u}) (p q : ℕ) : Type u :=
  SuperTrivialization M.functions M.restrict p q

/-- A morphism of supermanifolds with complex functions: a morphism of spaces with sheaves of
superalgebras, given by a continuous map and the pullbacks of functions, natural in the open set.

See more: stolz-teichner-supersymmetric-field-theories p.45 -/
@[ext]
structure Hom (M N : CSManifold.{u}) where
  /-- The map of the reduced spaces. -/
  toContinuousMap : C(M.space, N.space)
  /-- The pullback of functions. -/
  pullback : ∀ V : Opens N.space,
    ComplexSuperalgebra.Hom (N.functions V) (M.functions (Opens.comap toContinuousMap V))
  pullback_restrict : ∀ {V V' : Opens N.space} (h : V ≤ V') a,
    pullback V (N.restrict h a) =
      M.restrict (OrderHomClass.mono (Opens.comap toContinuousMap) h) (pullback V' a)

instance (M N : CSManifold.{u}) : CoeFun (Hom M N) (fun _ => M.space → N.space) :=
  ⟨fun f => f.toContinuousMap⟩

/-- The identity morphism. -/
def Hom.id (M : CSManifold.{u}) : Hom M M where
  toContinuousMap := ContinuousMap.id M.space
  pullback V := ComplexSuperalgebra.Hom.id (M.functions V)
  pullback_restrict _ _ := rfl

/-- The composite of two morphisms. -/
def Hom.comp {L M N : CSManifold.{u}} (g : Hom M N) (f : Hom L M) : Hom L N where
  toContinuousMap := g.toContinuousMap.comp f.toContinuousMap
  pullback V := (f.pullback (Opens.comap g.toContinuousMap V)).comp (g.pullback V)
  pullback_restrict h a := (congrArg _ (g.pullback_restrict h a)).trans (f.pullback_restrict _ _)

/-- The pullback of global functions along a morphism. -/
def Hom.onGlobal {M N : CSManifold.{u}} (f : Hom M N) :
    ComplexSuperalgebra.Hom (N.functions ⊤) (M.functions ⊤) :=
  (M.restrict (map_top (Opens.comap f.toContinuousMap)).ge).comp (f.pullback ⊤)

/-- The flip of a supermanifold: the identity of the space, pulling a function back to its image
under the parity, so that odd functions change sign.

See more: stolz-teichner-supersymmetric-field-theories p.46 -/
def flip (M : CSManifold.{u}) : Hom M M where
  toContinuousMap := ContinuousMap.id M.space
  pullback V :=
    { toFun := (M.functions V).parity
      map_one' := map_one _
      map_mul' := map_mul _
      map_zero' := map_zero _
      map_add' := map_add _
      commutes' := (M.functions V).parity_algebraMap
      map_parity := fun _ => rfl }
  pullback_restrict h a := ((M.restrict h).map_parity a).symm

/-- A function `a` on an open set has the value `c` at the point `x`: for every number `d ≠ c` the
function `a - d` is invertible near `x`.

See more: standard textbooks -/
def HasValue (M : CSManifold.{u}) {U : Opens M.space} (a : M.functions U) (x : M.space) (c : ℂ) :
    Prop :=
  ∀ d : ℂ, d ≠ c → ∃ (V : Opens M.space) (h : V ≤ U), x ∈ V ∧
    IsUnit (M.restrict h a - algebraMap ℂ (M.functions V) d)

section SmoothMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]

/-- A smooth map from a supermanifold `S` with complex functions to a smooth manifold `X`, which is
finite dimensional, Hausdorff, second countable and without boundary, given by the pullback of
smooth real functions on `X` to even functions on `S`.

See more: stolz-teichner-supersymmetric-field-theories p.45
See more: stolz-teichner-supersymmetric-field-theories p.46
Convention: a morphism of ringed spaces into a manifold is given by the pullback of global functions, which determines it. -/
@[ext]
structure SmoothMap [FiniteDimensional ℝ E] (S : CSManifold.{u}) (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] (X : Type*) [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    [T2Space X] [SecondCountableTopology X] where
  /-- The pullback of functions. -/
  pullback : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ] S.functions ⊤
  parity_pullback : ∀ f, (S.functions ⊤).parity (pullback f) = pullback f

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {S T : CSManifold.{u}}
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y] [T2Space Y]
  [SecondCountableTopology Y]

/-- The composite of a smooth map with a morphism of supermanifolds. -/
def SmoothMap.comp (u : SmoothMap S I X) (f : Hom T S) : SmoothMap T I X where
  pullback := (f.onGlobal.toAlgHom.restrictScalars ℝ).comp u.pullback
  parity_pullback a :=
    (f.onGlobal.map_parity _).symm.trans (congrArg f.onGlobal.toAlgHom (u.parity_pullback a))

/-- The composite of a smooth map with a smooth map of manifolds. -/
def SmoothMap.push (u : SmoothMap S J Y) (g : C^∞⟮J, Y; I, X⟯) : SmoothMap S I X where
  pullback := u.pullback.comp
    { toFun := fun a => a.comp g
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  parity_pullback a := u.parity_pullback (a.comp g)

end SmoothMap

end CSManifold

end FurtherTheory
