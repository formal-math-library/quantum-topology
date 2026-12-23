import Canon.AlgebraicGeometry.CharacterVariety.Betti
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Constructions
import Mathlib.Topology.Instances.Matrix

universe u

open CategoryTheory

namespace AlgebraicGeometry.Space

variable {k : CommRingCat.{u}}

/-- The path isomorphism `T_γ : R_B(X, x, G) ≅ R_B(X, y, G)` for a path `γ` from `x` to `y`:
`ρ ↦ ρ ∘ γ_*⁻¹`, naturally in the test algebra, where `γ_* : π₁(X, x) ≅ π₁(X, y)` is
`ℓ ↦ γ⁻¹ ℓ γ`; `R_B(X, -, n)` for `G = GL_n`.
See more: simpson-moduli-ii, §6, unnumbered, 'Dependence on the base point', p. 25.
Catalogue: rt-con-path-isomorphism-between-betti-representation-varieties-diff. -/
noncomputable def bettiPathIso (X : Over (Spec (.of ℂ))) {x y : ComplexPoints X} (γ : Path x y)
    (G : CommAlgCat.{0} (CommRingCat.of ℂ) ⥤ GrpCat.{0}) :
    bettiRepresentationSpace X x G ≅ bettiRepresentationSpace X y G :=
  NatIso.ofComponents (fun _ => (MulEquiv.monoidHomCongrLeftEquiv
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ)).toIso) fun _ =>
      ConcreteCategory.hom_ext _ _ fun _ => MonoidHom.ext fun _ => rfl

variable (Γ : Type u) [Group Γ] {G 𝒬 : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- The twisted character prestack `Loc_{G^L,or} = Loc_{G^L} ×_{Loc_𝒬} {w}` of a morphism
`π : G^L → 𝒬` of group functors and a `𝒬`-local system `w : Γ → 𝒬(k)`: objects
`(A, ρ : Γ → G^L(A), z)` with `z ∈ 𝒬(A)` an isomorphism `π_*ρ ≅ w` of `𝒬`-local systems over
`Spec A` (`z π(ρ γ) z⁻¹ = w γ`).

In the source `𝒬` is the constant group scheme `ℤ/2`, `Γ = π₁(S)`, and `w` is the monodromy of the
orientation double cover `S̃`: see `ConstTwistedCharacterStack`. The constant functor `A ↦ ℤ/2` does
not serve: it is no group scheme, and an affine group scheme has only the trivial morphism to it. No
exactness of `1 → G^∨ → G^L → 𝒬 → 1` is imposed, and the source's derived stack is rendered as a
prestack on `k`-algebras.
See more: ben-zvi-nadler-betti, §3.1.2, unnumbered, pp. 9-10.
Catalogue: rt-def-loc-g-l-twisted-character-stack-unoriented-surface. -/
structure TwistedCharacterStack (π : G ⟶ 𝒬) (w : Γ →* 𝒬.obj (CommAlgCat.of k k)) where
  /-- The underlying `G^L`-local system `(A, ρ)`. -/
  toCharacterStack : CharacterStack Γ G
  /-- The isomorphism `z : π_*ρ ≅ w` of the induced `𝒬`-local system with `w`, over `A`. -/
  iso : 𝒬.obj toCharacterStack.base
  /-- `z⁻¹ w(γ) z = π(ρ γ)`, with `w(γ)` pulled back to `A`. -/
  iso_spec : ∀ γ, iso⁻¹ * 𝒬.map (CommAlgCat.ofHom (Algebra.ofId k toCharacterStack.base)) (w γ) *
    iso = π.app toCharacterStack.base (toCharacterStack.rep γ)

/-- Morphisms of `Loc_{G^L,or}`: a morphism `(f, g)` of `Loc_{G^L}` from `(A, ρ, z_ρ)` to
`(B, σ, z_σ)` compatible with the isomorphisms to `w`: `z_σ π(g) = f_*(z_ρ)` in `𝒬(B)`. This is the
condition of the 2-fibre product, not printed in the source.
See more: ben-zvi-nadler-betti, §3.1.2, unnumbered, pp. 9-10.
Catalogue: rt-def-loc-g-l-twisted-character-stack-unoriented-surface. -/
instance TwistedCharacterStack.instCategory {π : G ⟶ 𝒬} {w : Γ →* 𝒬.obj (CommAlgCat.of k k)} :
    Category (TwistedCharacterStack Γ π w) where
  Hom ρ σ := {m : ρ.toCharacterStack ⟶ σ.toCharacterStack //
    σ.iso⁻¹ * 𝒬.map (CharacterStack.Hom.base m) ρ.iso =
      π.app σ.toCharacterStack.base (CharacterStack.Hom.conj m)}
  id ρ := ⟨𝟙 _, by
    rw [show CharacterStack.Hom.conj (𝟙 ρ.toCharacterStack) = 1 from rfl, map_one,
      show CharacterStack.Hom.base (𝟙 ρ.toCharacterStack) = 𝟙 _ from rfl,
      CategoryTheory.Functor.map_id, GrpCat.id_apply, inv_mul_cancel]⟩
  comp m m' := ⟨m.1 ≫ m'.1, by
    rw [show CharacterStack.Hom.conj (m.1 ≫ m'.1) = CharacterStack.Hom.conj m'.1 *
      G.map (CharacterStack.Hom.base m'.1) (CharacterStack.Hom.conj m.1) from rfl, map_mul,
      NatTrans.naturality_apply, ← m'.2, ← m.2,
      show CharacterStack.Hom.base (m.1 ≫ m'.1) =
        CharacterStack.Hom.base m.1 ≫ CharacterStack.Hom.base m'.1 from rfl,
      Functor.map_comp, GrpCat.comp_apply, map_mul, map_inv]
    group⟩
  id_comp m := Subtype.ext (Category.id_comp m.1)
  comp_id m := Subtype.ext (Category.comp_id m.1)
  assoc m m' m'' := Subtype.ext (Category.assoc m.1 m'.1 m''.1)

end AlgebraicGeometry.Space

namespace TopCat

/-- `Loc(T)`: the category of local systems of arbitrary rank (locally constant sheaves of
`ℂ`-vector spaces, no finiteness condition) on the complex torus `T = (ℂˣ)ⁿ`.
See more: ben-zvi-nadler-betti, §2.1, unnumbered, p. 7.
Catalogue: rt-def-loc-local-systems-torus-loc-qc. -/
abbrev TorusLocalSystems (n : ℕ) : Type _ :=
  LocallyConstantSheaves ℂ (TopCat.of (Fin n → ℂˣ))

end TopCat

namespace groupCohomology

variable {𝔊 A : Type*} [Group 𝔊] [Group A]

/-- A (nonabelian) 1-cocycle of `𝔊` in the `𝔊`-group `A` (action `σ`): `c(gh) = c(g) · g(c(h))`.
See more: simpson-1992-higgs-local-systems, p. 20, prose.
See more: simpson-moduli-ii, p. 6, prose (Introduction).
Catalogue: rt-con-first-nonabelian-cohomology-set-1, rt-def-first-nonabelian-cohomology-set-h. -/
def IsNonabelianCocycle (σ : 𝔊 →* MulAut A) (c : 𝔊 → A) : Prop :=
  ∀ g h, c (g * h) = c g * σ g (c h)

/-- The first nonabelian cohomology set `H¹(𝔊, A)`: 1-cocycles modulo `c ~ c'` iff
`c'(g) = a⁻¹ c(g) g(a)` for some `a ∈ A`. For the trivial action: homomorphisms up to conjugation.
See more: simpson-1992-higgs-local-systems, p. 20, prose.
See more: simpson-moduli-ii, p. 6, prose (Introduction).
Catalogue: rt-con-first-nonabelian-cohomology-set-1, rt-def-first-nonabelian-cohomology-set-h. -/
def NonabelianH1 (σ : 𝔊 →* MulAut A) : Type _ :=
  Quot fun c c' : {c : 𝔊 → A // IsNonabelianCocycle σ c} =>
    ∃ a : A, ∀ g, c'.1 g = a⁻¹ * c.1 g * σ g a

variable {E G : Type*} [Group E] [Group G] (σE : 𝔊 →* MulAut E) (σG : 𝔊 →* MulAut G)
  (p : E →* G) (hp : ∀ g e, p (σE g e) = σG g (p e))

/-- The action of `𝔊` on the kernel `A = ker p` of an equivariant `p : E → G`.
See more: beilinson-drinfeld-hitchin, §4.5.3, formulas (224)-(225).
See more: beilinson-drinfeld-hitchin, §4.1.7, unnumbered.
See more: beilinson-drinfeld-hitchin, eq. (214)-(215), §4.4.9.
Catalogue: rt-con-canonical-homomorphism-g-1, rt-con-coboundary-morphism-g-h-1-s,
rt-con-coboundary-morphism-induced-z-structure-central-extensions-g. -/
def kerAction : 𝔊 →* MulAut p.ker where
  toFun g :=
    { toFun := fun a => ⟨σE g a, by rw [MonoidHom.mem_ker, hp, p.mem_ker.1 a.2, map_one]⟩
      invFun := fun a => ⟨σE g⁻¹ a, by rw [MonoidHom.mem_ker, hp, p.mem_ker.1 a.2, map_one]⟩
      left_inv := fun a => Subtype.ext (show σE g⁻¹ (σE g a) = (a : E) by
        rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply])
      right_inv := fun a => Subtype.ext (show σE g (σE g⁻¹ a) = (a : E) by
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply])
      map_mul' := fun a b => Subtype.ext (map_mul (σE g) (a : E) (b : E)) }
  map_one' := MulEquiv.ext fun a => Subtype.ext (by simp only [map_one, MulAut.one_apply,
    MulEquiv.coe_mk, Equiv.coe_fn_mk])
  map_mul' g h := MulEquiv.ext fun a => Subtype.ext (by simp only [map_mul, MulAut.mul_apply,
    MulEquiv.coe_mk, Equiv.coe_fn_mk])

@[simp] lemma kerAction_apply_coe (g : 𝔊) (a : p.ker) :
    ((kerAction σE σG p hp g a : p.ker) : E) = σE g a := rfl

/-- The coboundary `δ : G^𝔊 → H¹(𝔊, A)` of an equivariant surjection `p : E → G` with kernel `A`:
`δ(x) = [g ↦ x̃⁻¹ g(x̃)]` for a lift `x̃` of `x`. For `𝔊` a Galois group acting on the points of
a central extension (or finite covering) `A → G̃ → G`, the Galois-cohomology coboundary
`G(K) → H¹(K, A)` of (214), (224) and §4.1.7.
See more: beilinson-drinfeld-hitchin, §4.5.3, formulas (224)-(225).
See more: beilinson-drinfeld-hitchin, §4.1.7, unnumbered.
See more: beilinson-drinfeld-hitchin, eq. (214)-(215), §4.4.9.
Catalogue: rt-con-canonical-homomorphism-g-1, rt-con-coboundary-morphism-g-h-1-s,
rt-con-coboundary-morphism-induced-z-structure-central-extensions-g. -/
noncomputable def coboundary (hsurj : Function.Surjective p) (x : {x : G // ∀ g, σG g x = x}) :
    NonabelianH1 (kerAction σE σG p hp) :=
  Quot.mk _ ⟨fun g => ⟨(hsurj x).choose⁻¹ * σE g (hsurj x).choose, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hp, (hsurj x).choose_spec, x.2, inv_mul_cancel]⟩,
    fun g h => Subtype.ext (by
      simp only [Subgroup.coe_mul, kerAction_apply_coe, map_mul, map_inv, MulAut.mul_apply,
        mul_assoc, mul_inv_cancel_left])⟩

end groupCohomology

/-- `H¹(X, GL(n, ℂ))`: rank-`n` representations of `π₁(X, x)` up to conjugation (isomorphism),
the nonabelian `H¹` with trivial action.
See more: simpson-moduli-ii, p. 6, prose (Introduction).
See more: simpson-1992-higgs-local-systems, p. 20, prose.
Catalogue: rt-def-first-nonabelian-cohomology-set-h, rt-con-first-nonabelian-cohomology-set-1. -/
abbrev FundamentalGroup.NonabelianH1 (X : Type*) [TopologicalSpace X] (x : X) (n : ℕ) : Type _ :=
  groupCohomology.NonabelianH1
    (1 : FundamentalGroup X x →* MulAut (Matrix.GeneralLinearGroup (Fin n) ℂ))

namespace MonoidHom

variable {Γ : Type*} [Group Γ]

/-- `ρ : Γ → G` is rigid: every representation near `ρ` in `Hom(Γ, G)` (pointwise topology) is
`G`-conjugate to `ρ`, i.e. the conjugation orbit of `ρ` is a neighbourhood of `ρ`.
See more: simpson-1992-higgs-local-systems, §4, unnumbered (⸢Rigid representations⸣).
Catalogue: rt-def-rigid-representation. -/
def IsRigidRep {G : Type*} [Group G] [TopologicalSpace G] (ρ : Γ →* G) : Prop :=
  letI : TopologicalSpace (Γ →* G) := .induced DFunLike.coe inferInstance
  {σ | ∃ g : G, ∀ γ, σ γ = g * ρ γ * g⁻¹} ∈ nhds ρ

/-- `ρ : Γ → GL_n(ℂ)` is properly rigid: reductive (`ℂⁿ` a semisimple `ℂ[Γ]`-module) and rigid
within the Zariski closure `H` of its image: every representation into `H` near `ρ` is
`H`-conjugate to `ρ`.
See more: simpson-1992-higgs-local-systems, §4, unnumbered (Rigid representations).
Catalogue: rt-def-properly-rigid-representation. -/
def IsProperlyRigid {n : ℕ} (ρ : Γ →* Matrix.GeneralLinearGroup (Fin n) ℂ) : Prop :=
  let H : Set (Matrix.GeneralLinearGroup (Fin n) ℂ) :=
    {g | Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℂ) ∈
    Module.End.zariskiClosure (Set.range fun γ => Matrix.toLin' (ρ γ : Matrix (Fin n) (Fin n) ℂ))}
  IsSemisimpleModule (MonoidAlgebra ℂ Γ) (Representation.asModule
    ((Matrix.toLinAlgEquiv'.toRingEquiv.toMonoidHom).comp ((Units.coeHom _).comp ρ))) ∧
  letI : TopologicalSpace (Γ →* Matrix.GeneralLinearGroup (Fin n) ℂ) :=
    .induced DFunLike.coe inferInstance
  {σ | ∃ g ∈ H, ∀ γ, σ γ = g * ρ γ * g⁻¹} ∈ nhdsWithin ρ {σ | ∀ γ, σ γ ∈ H}

end MonoidHom
