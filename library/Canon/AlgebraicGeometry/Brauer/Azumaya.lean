import Canon.AlgebraicGeometry.Brauer.Basic
import Canon.Algebra.Central.Simple
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.KrullTopology
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Topology.LocallyConstant.Basic

universe u

open CategoryTheory Opposite
open scoped MatrixGroups

noncomputable section

namespace AlgebraicGeometry.Scheme

/-- An *`𝒪_X`-algebra*: a sheaf of (not necessarily commutative) rings `𝒜` on `X` with a morphism
of sheaves of rings `𝒪_X → 𝒜` whose image is central in every `𝒜(U)`.
Original citation: Poonen (2017), Rational points on varieties, Definition 6.6.12.
See more: Várilly-Alvarado, Arithmetic of del Pezzo surfaces, Definition 3.2; Stacks Project, Tag
0A2J; Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group.
Catalogue: nt-def-azumaya-algebra. -/
structure OAlgebra (X : Scheme.{u}) where
  /-- The underlying sheaf of rings `𝒜`. -/
  sheaf : TopCat.Sheaf RingCat.{u} X
  /-- The structure morphism `𝒪_X → 𝒜`. -/
  structureMap : X.ringCatSheaf ⟶ sheaf
  /-- The image of `𝒪_X(U)` is central in `𝒜(U)`. -/
  central : ∀ (U : X.Opens) (c : X.ringCatSheaf.presheaf.obj (op U))
    (a : sheaf.presheaf.obj (op U)),
    structureMap.hom.app (op U) c * a = a * structureMap.hom.app (op U) c

namespace OAlgebra

variable {X : Scheme.{u}} (A : X.OAlgebra)

/-- The ring of sections `𝒜(U)` of an `𝒪_X`-algebra over an open `U`.
Original citation: Poonen (2017), Rational points on varieties, Definition 6.6.12.
See more: Várilly-Alvarado, Arithmetic of del Pezzo surfaces, Definition 3.2; Stacks Project, Tag
0A2J; Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group.
Catalogue: nt-def-azumaya-algebra. -/
abbrev sections (U : X.Opens) : Type u := A.sheaf.presheaf.obj (op U)

/-- The restriction map `𝒜(U) → 𝒜(V)` for `V ⊆ U`.
Original citation: Poonen (2017), Rational points on varieties, Definition 6.6.12.
See more: Várilly-Alvarado, Arithmetic of del Pezzo surfaces, Definition 3.2; Stacks Project, Tag
0A2J; Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group.
Catalogue: nt-def-azumaya-algebra. -/
def res {U V : X.Opens} (h : V ≤ U) : A.sections U →+* A.sections V :=
  (A.sheaf.presheaf.map (homOfLE h).op).hom

/-- `𝒜(U)` is a `Γ(U, 𝒪_X)`-algebra through the central structure morphism.
Original citation: Poonen (2017), Rational points on varieties, Definition 6.6.12.
See more: Várilly-Alvarado, Arithmetic of del Pezzo surfaces, Definition 3.2; Stacks Project, Tag
0A2J; Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group.
Catalogue: nt-def-azumaya-algebra. -/
instance instAlgebraSections (U : X.Opens) : Algebra Γ(X, U) (A.sections U) :=
  RingHom.toAlgebra' (A.structureMap.hom.app (op U)).hom (A.central U)

/-- An `𝒪_X`-algebra is *quasi-coherent* if for every affine open `U` and `f ∈ Γ(U, 𝒪_X)` the
restriction `𝒜(U) → 𝒜(D(f))` is the localisation of `𝒜(U)` at the powers of the central `f`.
Original citation: Poonen (2017), Rational points on varieties, Definition 6.6.12.
See more: Várilly-Alvarado, Arithmetic of del Pezzo surfaces, Definition 3.2; Stacks Project, Tag
0A2J; Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group.
Catalogue: nt-def-azumaya-algebra. -/
def IsQuasicoherent : Prop :=
  ∀ (U : X.affineOpens) (f : Γ(X, U)),
    IsUnit (A.res (X.basicOpen_le f) (algebraMap Γ(X, U) (A.sections U) f)) ∧
    (∀ y : A.sections (X.basicOpen f), ∃ (a : A.sections U) (n : ℕ),
      A.res (X.basicOpen_le f) a = A.res (X.basicOpen_le f) (algebraMap _ _ (f ^ n)) * y) ∧
    ∀ a : A.sections U, A.res (X.basicOpen_le f) a = 0 →
      ∃ n : ℕ, algebraMap Γ(X, U) (A.sections U) (f ^ n) * a = 0

/-- An *Azumaya algebra* on `X`: a quasi-coherent `𝒪_X`-algebra `𝒜` such that `𝒜(U)` is an Azumaya
`Γ(U, 𝒪_X)`-algebra (finite projective faithful, `𝒜(U) ⊗ 𝒜(U)ᵒᵖ ≅ End 𝒜(U)`) for every affine open
`U`: `𝒜` is locally free, `𝒜_x ≠ 0` and `𝒜 ⊗ 𝒜ᵒᵖ → End_{𝒪_X}(𝒜)` is an isomorphism.
Original citation: Poonen (2017), Rational points on varieties, Definition 6.6.12.
See more: Várilly-Alvarado, Arithmetic of del Pezzo surfaces, Definition 3.2; Stacks Project, Tag
0A2J; Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group.
Catalogue: nt-def-azumaya-algebra. -/
def IsAzumaya : Prop :=
  A.IsQuasicoherent ∧ ∀ U : X.affineOpens, _root_.IsAzumaya Γ(X, U) (A.sections U)

/-- The structure sheaf `𝒪_X` as an `𝒪_X`-algebra.
Original citation: Poonen (2017), Rational points on varieties, Definition 6.6.14.
See more: Várilly-Alvarado, Arithmetic of del Pezzo surfaces, Definition 3.3; Stacks Project, Tag
0A2J.
Catalogue: nt-def-azumaya-brauer-group. -/
def unit (X : Scheme.{u}) : X.OAlgebra where
  sheaf := X.ringCatSheaf
  structureMap := 𝟙 _
  central U c a := mul_comm (G := Γ(X, U)) c a

/-- An identification of `𝒜` with the *endomorphism algebra* `End_{𝒪_X}(E)`: an action of `𝒜(U)`
on `E(U)` by `Γ(U, 𝒪_X)`-linear maps, compatible with restriction, bijective onto
`End_{Γ(U,𝒪_X)}(E(U))` for every affine open `U`. For quasi-coherent `E` (e.g. locally free) this
says `𝒜 ≅ End_{𝒪_X}(E) = Hom_{𝒪_X}(E, E)`.
Original citation: Poonen (2017), Rational points on varieties, §6.6.3.
See more: Stacks Project, Tag 0A2J.
Catalogue: nt-def-endomorphism-algebra-sheaf. -/
structure EndomorphismAction (E : X.Modules) where
  /-- The action `𝒜(U) → End_{Γ(U,𝒪_X)}(E(U))`. -/
  act : ∀ U : X.Opens, A.sections U →ₐ[Γ(X, U)] Module.End Γ(X, U) Γ(E, U)
  /-- The action commutes with restriction. -/
  act_res : ∀ {U V : X.Opens} (h : V ≤ U) (a : A.sections U) (x : Γ(E, U)),
    E.presheaf.map (homOfLE h).op (act U a x) =
      act V (A.res h a) (E.presheaf.map (homOfLE h).op x)
  /-- On affine opens the action is an isomorphism onto the endomorphism algebra. -/
  bijective : ∀ U : X.affineOpens, Function.Bijective (act U)

/-- An identification of `𝒞` with the tensor product `𝒜 ⊗_{𝒪_X} ℬ`: commuting `𝒪_X`-algebra maps
`𝒜 → 𝒞 ← ℬ`, compatible with restriction, with `𝒜(U) ⊗_{Γ(U,𝒪_X)} ℬ(U) ≅ 𝒞(U)` on affine `U`.
Original citation: Poonen (2017), Rational points on varieties, Definition 6.6.13.
See more: Stacks Project, Tag 0A2J.
Catalogue: nt-def-brauer-equivalence-similarity-of-azumaya-algebras. -/
structure TensorStructure (B C : X.OAlgebra) where
  /-- The map `𝒜 → 𝒞`. -/
  inl : ∀ U : X.Opens, A.sections U →ₐ[Γ(X, U)] C.sections U
  /-- The map `ℬ → 𝒞`. -/
  inr : ∀ U : X.Opens, B.sections U →ₐ[Γ(X, U)] C.sections U
  /-- The images of `𝒜` and `ℬ` commute. -/
  commute : ∀ (U : X.Opens) (a : A.sections U) (b : B.sections U), Commute (inl U a) (inr U b)
  /-- `𝒜 → 𝒞` commutes with restriction. -/
  inl_res : ∀ {U V : X.Opens} (h : V ≤ U) (a : A.sections U), C.res h (inl U a) = inl V (A.res h a)
  /-- `ℬ → 𝒞` commutes with restriction. -/
  inr_res : ∀ {U V : X.Opens} (h : V ≤ U) (b : B.sections U), C.res h (inr U b) = inr V (B.res h b)
  /-- On affine opens, `𝒜(U) ⊗ ℬ(U) → 𝒞(U)` is bijective. -/
  bijective : ∀ U : X.affineOpens,
    Function.Bijective (Algebra.TensorProduct.lift (inl U) (inr U) (commute U))

/-- An identification of `𝒜'` with the *opposite algebra* `𝒜ᵒᵖ`: `Γ(U, 𝒪_X)`-algebra isomorphisms
`𝒜'(U) ≅ 𝒜(U)ᵐᵒᵖ` on every open `U`, compatible with restriction.
Original citation: Poonen (2017), Rational points on varieties, Definition 6.6.14.
See more: Várilly-Alvarado, Arithmetic of del Pezzo surfaces, Definition 3.3; Stacks Project, Tag
0A2J.
Catalogue: nt-def-azumaya-brauer-group. -/
structure OpStructure (A' : X.OAlgebra) where
  /-- The isomorphism `𝒜'(U) ≅ 𝒜(U)ᵐᵒᵖ`. -/
  iso : ∀ U : X.Opens, A'.sections U ≃ₐ[Γ(X, U)] (A.sections U)ᵐᵒᵖ
  /-- The isomorphisms commute with restriction. -/
  iso_res : ∀ {U V : X.Opens} (h : V ≤ U) (a : A'.sections U),
    iso V (A'.res h a) = MulOpposite.op (A.res h (iso U a).unop)

/-- An identification of `𝒜` with the *cyclic algebra* `𝒪_Y[x]_σ/(xⁿ - a)` for `f : Y ⟶ X`, an
`X`-automorphism `σ` of `Y` with `σⁿ = 1` and `a ∈ Γ(X, 𝒪_X)ˣ`: ring maps `Γ(Y, f⁻¹U) → 𝒜(U)`
extending `𝒪_X → 𝒜` along `f^♯` and compatible with restriction, and `x ∈ 𝒜(X)` with
`x ℓ = σ(ℓ) x` and `xⁿ = a`, such that `(ℓ_i)_{i<n} ↦ Σ ℓ_i xⁱ` is a bijection
`Γ(Y, f⁻¹U)ⁿ ≅ 𝒜(U)` on every affine open `U` (the free basis `1, x, …, xⁿ⁻¹` over `f_*𝒪_Y`).
A standard treatment takes `Y → X` a `ℤ/nℤ`-torsor with `σ` the generator, so `n ≥ 1`, which is
`[NeZero n]`: at `n = 0` the bijection from `Fin 0 → Γ(Y, f⁻¹U)` would force every affine `𝒜(U)`
to be zero, while `𝒪_Y[x]_σ/(x⁰ - a)` is not.
Original citation: Poonen (2017), Rational points on varieties, §6.6.3.2.
See more: Wikipedia, Azumaya algebra.
Catalogue: nt-con-cyclic-algebra-3. -/
structure CyclicStructure {Y : Scheme.{u}} (f : Y ⟶ X) (σ : Aut Y) (hσ : σ.hom ≫ f = f) (n : ℕ)
    [NeZero n] (hσn : σ ^ n = 1) (a : Γ(X, ⊤)ˣ) where
  /-- The map `Γ(Y, f⁻¹U) → 𝒜(U)`. -/
  emb : ∀ U : X.Opens, Γ(Y, f ⁻¹ᵁ U) →+* A.sections U
  /-- The map extends the structure map `𝒪_X → 𝒜` along `f^♯`. -/
  emb_app : ∀ (U : X.Opens) (c : Γ(X, U)),
    emb U (f.app U c) = algebraMap Γ(X, U) (A.sections U) c
  /-- The map commutes with restriction. -/
  emb_res : ∀ {U V : X.Opens} (h : V ≤ U) (ℓ : Γ(Y, f ⁻¹ᵁ U)),
    A.res h (emb U ℓ) = emb V (Y.presheaf.map (homOfLE (f.preimage_mono h)).op ℓ)
  /-- The global section `x`. -/
  x : A.sections ⊤
  /-- `x ℓ = σ(ℓ) x`, with `σ` acting on `Γ(Y, f⁻¹U)` by `σ^♯`. -/
  x_mul : ∀ (U : X.Opens) (ℓ : Γ(Y, f ⁻¹ᵁ U)), A.res le_top x * emb U ℓ =
    emb U (σ.hom.appLE (f ⁻¹ᵁ U) (f ⁻¹ᵁ U) (congrArg (· ⁻¹ᵁ U) hσ.symm).le ℓ) *
      A.res le_top x
  /-- `xⁿ = a`. -/
  x_pow : x ^ n = algebraMap Γ(X, ⊤) (A.sections ⊤) a
  /-- On affine `U`, `(ℓ_i)_{i<n} ↦ Σ ℓ_i xⁱ` is bijective. -/
  bijective : ∀ U : X.affineOpens, Function.Bijective fun ℓ : Fin n → Γ(Y, f ⁻¹ᵁ U) =>
    ∑ i, emb U (ℓ i) * A.res le_top x ^ (i : ℕ)

end OAlgebra

/-- A sheaf of `𝒪_X`-modules `E` is *locally free of finite positive rank*: quasi-coherent, with
`E(U)` finite projective and faithful over `Γ(U, 𝒪_X)` (rank `≥ 1` at every point) on affine `U`.
Original citation: Poonen (2017), Rational points on varieties, Definition 6.6.13.
See more: Stacks Project, Tag 0A2J.
Catalogue: nt-def-brauer-equivalence-similarity-of-azumaya-algebras. -/
def Modules.IsLocallyFreeOfPosRank {X : Scheme.{u}} (E : X.Modules) : Prop :=
  (∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(E, U) ∧ Module.Projective Γ(X, U) Γ(E, U) ∧
    FaithfulSMul Γ(X, U) Γ(E, U)) ∧ SheafOfModules.IsQuasicoherent.{u} E

/-- *Similarity* (Brauer equivalence) `𝒜 ∼ 𝒜'`: there are locally free `E, E'` of finite positive
rank with `𝒜 ⊗_{𝒪_X} End(E) ≅ 𝒜' ⊗_{𝒪_X} End(E')` (both identified with one `𝒞`).
Original citation: Poonen (2017), Rational points on varieties, Definition 6.6.13.
See more: Stacks Project, Tag 0A2J.
Catalogue: nt-def-brauer-equivalence-similarity-of-azumaya-algebras. -/
def OAlgebra.Similar {X : Scheme.{u}} (A A' : X.OAlgebra) : Prop :=
  ∃ (E E' : X.Modules) (B B' C : X.OAlgebra), E.IsLocallyFreeOfPosRank ∧
    E'.IsLocallyFreeOfPosRank ∧ Nonempty (B.EndomorphismAction E) ∧
    Nonempty (B'.EndomorphismAction E') ∧ Nonempty (A.TensorStructure B C) ∧
    Nonempty (A'.TensorStructure B' C)

/-- The *Azumaya Brauer group* `BrAz X`: similarity classes of Azumaya algebras on `X`. Its group
law `[𝒜][ℬ] = [𝒜 ⊗ ℬ]`, `[𝒜]⁻¹ = [𝒜ᵒᵖ]`, unit `[𝒪_X]` is given by the relations `IsMul`, `IsInv`,
`IsOne` below.
Original citation: Poonen (2017), Rational points on varieties, Definition 6.6.14.
See more: Stacks Project, Tag 0A2J.
Catalogue: nt-def-azumaya-brauer-group. -/
def AzumayaBrauerGroup (X : Scheme.{u}) : Type (u + 1) :=
  Quot fun A B : {A : X.OAlgebra // A.IsAzumaya} => A.1.Similar B.1

namespace AzumayaBrauerGroup

variable {X : Scheme.{u}}

/-- The multiplication of `BrAz X` as a relation: `IsMul x y z` says `z = x · y`, i.e. `x, y, z`
have Azumaya representatives `𝒜, ℬ, 𝒞` with `𝒞 ≅ 𝒜 ⊗_{𝒪_X} ℬ`.
Original citation: Poonen (2017), Rational points on varieties, Definition 6.6.14.
See more: Stacks Project, Tag 0A2J.
Catalogue: nt-def-azumaya-brauer-group. -/
def IsMul (x y z : X.AzumayaBrauerGroup) : Prop :=
  ∃ A B C, (Quot.mk _ A : X.AzumayaBrauerGroup) = x ∧ (Quot.mk _ B : X.AzumayaBrauerGroup) = y ∧
    (Quot.mk _ C : X.AzumayaBrauerGroup) = z ∧
    Nonempty (OAlgebra.TensorStructure (Subtype.val A) (Subtype.val B) (Subtype.val C))

/-- The inverse of `BrAz X` as a relation: `IsInv x y` says `y = x⁻¹`, i.e. `x, y` have Azumaya
representatives `𝒜, 𝒜'` with `𝒜' ≅ 𝒜ᵒᵖ`.
Original citation: Poonen (2017), Rational points on varieties, Definition 6.6.14.
See more: Várilly-Alvarado, Arithmetic of del Pezzo surfaces, Definition 3.3; Stacks Project, Tag
0A2J.
Catalogue: nt-def-azumaya-brauer-group. -/
def IsInv (x y : X.AzumayaBrauerGroup) : Prop :=
  ∃ A A', (Quot.mk _ A : X.AzumayaBrauerGroup) = x ∧ (Quot.mk _ A' : X.AzumayaBrauerGroup) = y ∧
    Nonempty (OAlgebra.OpStructure (Subtype.val A) (Subtype.val A'))

/-- The identity of `BrAz X` as a predicate: `IsOne x` says `x` is the class `[𝒪_X]`.
Original citation: Poonen (2017), Rational points on varieties, Definition 6.6.14.
See more: Stacks Project, Tag 0A2J.
Catalogue: nt-def-azumaya-brauer-group. -/
def IsOne (x : X.AzumayaBrauerGroup) : Prop :=
  ∃ A, (Quot.mk _ A : X.AzumayaBrauerGroup) = x ∧ Subtype.val A = OAlgebra.unit X

end AzumayaBrauerGroup

end AlgebraicGeometry.Scheme

namespace groupCohomology

/-- The *connecting map* `δ : H¹(Gal(K/k), PGL_r(K)) → H²(Gal(K/k), Kˣ)` of a Galois extension `K/k`
on cochains, as a relation. All cochains are continuous, that is, locally constant: `Gal(K/k)` has
the Krull topology, and `GL_r(K)`, `PGL_r(K)` and `Kˣ` are discrete. `IsPGLConnectingCocycle r f c`
says that `f` has a continuous lift `f̃ : Gal(K/k) → GL_r(K)` with
`c(σ, τ) = f̃(σ) σ(f̃(τ)) f̃(στ)⁻¹` (a scalar matrix). It follows that `f` is a continuous 1-cocycle,
that `c` is a continuous 2-cocycle, and `δ[f] = [c]`. The usual map, to `H²(k, 𝔾_m)`, is the case
`K = k_s`. The usual `r ≥ 1` is `[NeZero r]`: `GL_0` is trivial, so at `r = 0` the trivial `f`
would be related to every `c`.
Original citation: Poonen (2017), Rational points on varieties.
See more: Stacks Project, Tag 03R1.
Catalogue: nt-con-connecting-map-h-1-gk-pglr-ks-h-2-gk-ks. -/
def IsPGLConnectingCocycle {k K : Type*} [Field k] [Field K] [Algebra k K] [IsGalois k K] (r : ℕ)
    [NeZero r] (f : (K ≃ₐ[k] K) → PGL(r, K)) (c : (K ≃ₐ[k] K) × (K ≃ₐ[k] K) → Kˣ) : Prop :=
  ∃ g : (K ≃ₐ[k] K) → GL (Fin r) K, IsLocallyConstant g ∧
    (∀ σ, Matrix.ProjGenLinGroup.mk (g σ) = f σ) ∧
    ∀ σ τ : K ≃ₐ[k] K, Matrix.GeneralLinearGroup.scalar (Fin r) (c (σ, τ)) =
      g σ * Matrix.GeneralLinearGroup.map σ.toRingEquiv.toRingHom (g τ) * (g (σ * τ))⁻¹

end groupCohomology
