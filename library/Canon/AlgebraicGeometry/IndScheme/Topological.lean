import Canon.AlgebraicGeometry.TateModule.Determinant
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.HahnSeries.Addition

open CategoryTheory Opposite Pointwise

universe u v w

noncomputable section

namespace AlgebraicGeometry

/-- A *topological `*`-sheaf* on a prestack `Y`: a linearly topologised topological `R`-module
`F_y`, separated and complete (FG §19.1), for every `R`-point `y`, with continuous semilinear
pullbacks `F_y → F_{f^*y}`, functorial up to the identifications `Y(𝟙) y = y`,
`Y(f ≫ g) y = Y(g) (Y(f) y)`, exhibiting `F_{f^*y}` as the completed base change `R' ⊗̂_R F_y`
(universal among maps with open kernel to `R'`-modules).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence, §19.2, prose (p. 113).
Catalogue: rt-def-topological-sheaf-ind-scheme. -/
structure TopologicalStarSheaf (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) where
  /-- The fibre at an `R`-point. -/
  fiber : ∀ R : CommRingCat.{u}, (AffineScheme.Spec.rightOp ⋙ Y).obj R → Type u
  /-- The additive group of a fibre. -/
  [addCommGroup : ∀ R y, AddCommGroup (fiber R y)]
  /-- The `R`-module structure of the fibre at an `R`-point. -/
  [module : ∀ (R : CommRingCat.{u}) y, Module R (fiber R y)]
  /-- The topology of a fibre. -/
  [topologicalSpace : ∀ R y, TopologicalSpace (fiber R y)]
  /-- Each fibre is a linearly topologised (open submodules a basis at `0`) topological group. -/
  isLinearTopology : ∀ (R : CommRingCat.{u}) y,
    IsTopologicalAddGroup (fiber R y) ∧ IsLinearTopology R (fiber R y)
  /-- Each fibre is separated: a vector in every open submodule is `0`. -/
  separated : ∀ (R : CommRingCat.{u}) y (v : fiber R y),
    (∀ U : Submodule R (fiber R y), IsOpen (U : Set (fiber R y)) → v ∈ U) → v = 0
  /-- Each fibre is complete: a compatible family in `lim_U F_y/U` comes from a vector. -/
  complete : ∀ (R : CommRingCat.{u}) y
    (x : ∀ U : {U : Submodule R (fiber R y) // IsOpen (U : Set (fiber R y))}, fiber R y ⧸ U.1),
    (∀ U U' : {U : Submodule R (fiber R y) // IsOpen (U : Set (fiber R y))}, ∀ h : U.1 ≤ U'.1,
      U.1.mapQ U'.1 LinearMap.id h (x U) = x U') →
    ∃ v : fiber R y, ∀ U, Submodule.Quotient.mk v = x U
  /-- The pullback along `f : R → R'`. -/
  pull : ∀ {R R' : CommRingCat.{u}} (f : R ⟶ R') (y),
    fiber R y →+ fiber R' ((AffineScheme.Spec.rightOp ⋙ Y).map f y)
  /-- The pullback is continuous. -/
  continuous_pull : ∀ {R R' : CommRingCat.{u}} (f : R ⟶ R') y, Continuous (pull f y)
  /-- The pullback along `f` is `f`-semilinear. -/
  pull_smul : ∀ {R R' : CommRingCat.{u}} (f : R ⟶ R') y (r : R) (m : fiber R y),
    pull f y (r • m) = f.hom r • pull f y m
  /-- Pullback along the identity is the identity (up to `HEq`). -/
  pull_id : ∀ (R : CommRingCat.{u}) y (m : fiber R y), pull (𝟙 R) y m ≍ m
  /-- Pullback along `f ≫ g` is pullback along `f`, then along `g` (up to `HEq`). -/
  pull_comp : ∀ {R R' R'' : CommRingCat.{u}} (f : R ⟶ R') (g : R' ⟶ R'') y (m : fiber R y),
    pull (f ≫ g) y m ≍ pull g _ (pull f y m)
  /-- `F_{f^*y} = R' ⊗̂_R F_y`: an `f`-semilinear map with open kernel to an `R'`-module factors
  uniquely through `pull f y` by an `R'`-linear map with open kernel. -/
  isCompletedBaseChange : ∀ {R R' : CommRingCat.{u}} (f : R ⟶ R') y (T : Type u)
    [AddCommGroup T] [Module R' T] (χ : fiber R y →+ T), IsOpen (χ ⁻¹' {0}) →
    (∀ (r : R) m, χ (r • m) = f.hom r • χ m) →
    ∃! χ' : fiber R' ((AffineScheme.Spec.rightOp ⋙ Y).map f y) →ₗ[R'] T,
      IsOpen (χ' ⁻¹' {0}) ∧ ∀ m, χ' (pull f y m) = χ m

attribute [instance] TopologicalStarSheaf.addCommGroup TopologicalStarSheaf.module
  TopologicalStarSheaf.topologicalSpace

/-- A morphism of topological `*`-sheaves: continuous `R`-linear fibre maps commuting with pullback.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence, §19.2, prose (p. 113).
Catalogue: rt-def-topological-sheaf-ind-scheme. -/
@[ext]
structure TopologicalStarSheaf.Hom {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u}
    (F F' : TopologicalStarSheaf Y) where
  /-- The fibre map at an `R`-point. -/
  app : ∀ (R : CommRingCat.{u}) y, F.fiber R y →ₗ[R] F'.fiber R y
  /-- Each fibre map is continuous. -/
  continuous_app : ∀ (R : CommRingCat.{u}) y, Continuous (app R y)
  /-- The fibre maps commute with pullback. -/
  app_pull : ∀ {R R' : CommRingCat.{u}} (f : R ⟶ R') y (m : F.fiber R y),
    app R' _ (F.pull f y m) = F'.pull f y (app R y m)

/-- The category `QCoh^{top,*}_Y` of topological `*`-sheaves on `Y`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence, §19.2, prose (p. 113).
Catalogue: rt-def-topological-sheaf-ind-scheme. -/
instance TopologicalStarSheaf.instCategory {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u} :
    Category (TopologicalStarSheaf Y) where
  Hom := TopologicalStarSheaf.Hom
  id F := ⟨fun _ _ => LinearMap.id, fun _ _ => continuous_id, fun _ _ _ => rfl⟩
  comp φ ψ := ⟨fun R y => (ψ.app R y).comp (φ.app R y),
    fun R y => (ψ.continuous_app R y).comp (φ.continuous_app R y),
    fun f y m => by simp only [LinearMap.comp_apply, φ.app_pull, ψ.app_pull]⟩

section Tangent
variable {k : Type u} [Field k] {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u}
  (p : Y ⟶ yoneda.obj (AffineScheme.Spec.obj (op (CommRingCat.of k))))
  (x : (AffineScheme.Spec.rightOp ⋙ Y).obj (CommRingCat.of k))

/-- The points `v ∈ Y(k ⊕ M)` (`M² = 0`) reducing to `x` and lying over `Spec k`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's system, §7.11.2, after Example (ii) (p. 302).
Catalogue: rt-def-tangent-space-reasonable-ind-scheme-tate-vector-space. -/
def tangentFiber (M : Type u) [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M] :
    Set ((AffineScheme.Spec.rightOp ⋙ Y).obj (CommRingCat.of (TrivSqZeroExt k M))) :=
  {v | (AffineScheme.Spec.rightOp ⋙ Y).map
      (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k M).toRingHom) v = x ∧
    p.app _ v = AffineScheme.Spec.map (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k M))).op}

/-- The map `Y(k ⊕ M) → Y(k ⊕ N)` induced by a linear `φ : M → N` (`ε ↦ φ ε`).
See more: Beilinson–Drinfeld, Quantization of Hitchin's system, §7.11.2, after Example (ii) (p. 302).
Catalogue: rt-def-tangent-space-reasonable-ind-scheme-tate-vector-space. -/
abbrev tangentPush {M N : Type u}
    [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]
    [AddCommGroup N] [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N] (φ : M →ₗ[k] N) :
    (AffineScheme.Spec.rightOp ⋙ Y).obj (CommRingCat.of (TrivSqZeroExt k M)) →
      (AffineScheme.Spec.rightOp ⋙ Y).obj (CommRingCat.of (TrivSqZeroExt k N)) :=
  (AffineScheme.Spec.rightOp ⋙ Y).map (CommRingCat.ofHom (TrivSqZeroExt.map φ).toRingHom)

/-- The *tangent space* `Θ_x` of `Y` (over `Spec k`) at `x ∈ Y(k)`: a `k`-vector space identified
with the `k[ε]`-points over `x`, `c • v` being `v` pushed along `ε ↦ cε`, and `v + w` the push of
any `k[ε₁, ε₂]`-point restricting to `v`, `w` along `ε₁, ε₂ ↦ ε` (one exists for every `v`, `w`).
See more: Beilinson–Drinfeld, Quantization of Hitchin's system, §7.11.2, after Example (ii) (p. 302).
Catalogue: rt-def-tangent-space-reasonable-ind-scheme-tate-vector-space. -/
structure TangentSpace where
  /-- The underlying type of `Θ_x`. -/
  carrier : Type u
  /-- The additive group of `Θ_x`. -/
  [addCommGroup : AddCommGroup carrier]
  /-- The vector space structure of `Θ_x`. -/
  [module : Module k carrier]
  /-- `Θ_x` is the set of `k[ε]`-points over `x`. -/
  toFiber : carrier ≃ tangentFiber p x k
  /-- Scalars act by `ε ↦ cε`. -/
  toFiber_smul : ∀ (c : k) (v : carrier),
    (toFiber (c • v)).1 = tangentPush (Y := Y) (c • LinearMap.id) (toFiber v).1
  /-- Sums are pushed along `ε₁, ε₂ ↦ ε` from `k[ε₁, ε₂]`-points over `x`. -/
  toFiber_add : ∀ (v w : carrier), ∀ z ∈ tangentFiber p x (k × k),
    tangentPush (LinearMap.fst k k k) z = (toFiber v).1 →
    tangentPush (LinearMap.snd k k k) z = (toFiber w).1 →
    tangentPush (LinearMap.fst k k k + LinearMap.snd k k k) z = (toFiber (v + w)).1
  /-- Every pair `v`, `w` comes from a `k[ε₁, ε₂]`-point over `x`. -/
  exists_pair : ∀ v w : carrier, ∃ z ∈ tangentFiber p x (k × k),
    tangentPush (LinearMap.fst k k k) z = (toFiber v).1 ∧
    tangentPush (LinearMap.snd k k k) z = (toFiber w).1

attribute [instance] TangentSpace.addCommGroup TangentSpace.module

variable {p x}

/-- The Tate topology of `Θ_x`, `IsReasonable` singling out the reasonable subschemes `Z → Y`: the
tangent spaces `Θ_x Z` of those through `x` are a basis of open subspaces.
See more: Beilinson–Drinfeld, Quantization of Hitchin's system, §7.11.2, after Example (ii) (p. 302).
Catalogue: rt-def-tangent-space-reasonable-ind-scheme-tate-vector-space. -/
@[instance_reducible] def TangentSpace.tateTopology (Θ : TangentSpace p x)
    (IsReasonable : ∀ ⦃Z : AffineScheme.{u}ᵒᵖ ⥤ Type u⦄, (Z ⟶ Y) → Prop) :
    TopologicalSpace Θ.carrier :=
  Submodule.linearTopologyOf k fun L => ∃ (Z : AffineScheme.{u}ᵒᵖ ⥤ Type u) (ι : Z ⟶ Y),
    IsReasonable ι ∧ x ∈ Set.range (ι.app _) ∧
      {v | (Θ.toFiber v).1 ∈ Set.range (ι.app _)} ⊆ (L : Set Θ.carrier)

end Tangent

end AlgebraicGeometry

section Truncation
variable (k : Type u) [Field k] {V : Type v} [AddCommGroup V] [Module k V] [TopologicalSpace V]

/-- The smallest closed subspace of `V` containing `S`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's system, §3.5.17, unnumbered (p. 89).
Catalogue: rt-not-truncation-notation-v-k-v-k-w-topological-der-o-modules. -/
def Submodule.closedSpan (S : Set V) : Submodule k V :=
  sInf {W | IsClosed (W : Set V) ∧ S ⊆ W}

variable {k}

/-- `V^{≤n}`: the smallest closed subspace containing every `v` with `L₀ v = m v`, `m ≤ n`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's system, §3.5.17, unnumbered (p. 89).
Catalogue: rt-not-truncation-notation-v-k-v-k-w-topological-der-o-modules. -/
def Module.End.truncLE (L₀ : Module.End k V) (n : ℤ) : Submodule k V :=
  Submodule.closedSpan k {v | ∃ m : ℤ, m ≤ n ∧ L₀ v = (m : k) • v}

/-- `V^{<n} := V^{≤n-1}`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's system, §3.5.17, unnumbered (p. 89).
Catalogue: rt-not-truncation-notation-v-k-v-k-w-topological-der-o-modules. -/
def Module.End.truncLT (L₀ : Module.End k V) (n : ℤ) : Submodule k V := L₀.truncLE (n - 1)

/-- `A·W`: the smallest closed subspace of the topological `A`-module `V` containing every `a • w`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's system, §3.5.17, unnumbered (p. 89).
Catalogue: rt-not-truncation-notation-v-k-v-k-w-topological-der-o-modules. -/
def Submodule.closedSMul (A : Type w) [Semiring A] [Module A V] (W : Submodule k V) :
    Submodule k V :=
  Submodule.closedSpan k {v | ∃ a : A, ∃ w ∈ W, v = a • w}

end Truncation

namespace LieAlgebra

/-- The Tate space `V = Γ(D_x^×, a(ǧ) ⊗ ω)`, in a coordinate `t`: the forms `∑_{n ≥ N} a_n tⁿ dt`,
`a_n ∈ ǧ` (written as the Hahn series `∑ a_n tⁿ`).
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §17.1.4.
Catalogue: rt-def-tate-vector-space-meromorphic-langlands-dual-lie-algebra-val. -/
def MeromorphicForms (k : Type u) [Field k] (g : Type v) [AddCommGroup g] [Module k g] : Type v :=
  HahnSeries ℤ g

variable (k : Type u) [Field k] (g : Type v) [AddCommGroup g] [Module k g]

/-- The additive group of `ǧ((t))dt`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §17.1.4.
Catalogue: rt-def-tate-vector-space-meromorphic-langlands-dual-lie-algebra-val. -/
instance MeromorphicForms.instAddCommGroup : AddCommGroup (MeromorphicForms k g) :=
  inferInstanceAs (AddCommGroup (HahnSeries ℤ g))

/-- The vector space structure of `ǧ((t))dt`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §17.1.4.
Catalogue: rt-def-tate-vector-space-meromorphic-langlands-dual-lie-algebra-val. -/
instance MeromorphicForms.instModule : Module k (MeromorphicForms k g) :=
  inferInstanceAs (Module k (HahnSeries ℤ g))

/-- The Tate topology of `ǧ((t))dt`: the `tᴺ ǧ[[t]]dt` form a basis of open subspaces.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §17.1.4.
Catalogue: rt-def-tate-vector-space-meromorphic-langlands-dual-lie-algebra-val. -/
instance MeromorphicForms.instTopologicalSpace : TopologicalSpace (MeromorphicForms k g) :=
  Submodule.linearTopologyOf k fun L => ∃ N : ℤ,
    ∀ f : HahnSeries ℤ g, (∀ n < N, f.coeff n = 0) → f ∈ L

/-- The standard lattice `L₀ = Γ(D_x, a(ǧ) ⊗ ω) = ǧ[[t]]dt`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §17.1.4.
Catalogue: rt-def-tate-vector-space-meromorphic-langlands-dual-lie-algebra-val. -/
def MeromorphicForms.regularLattice : Submodule k (MeromorphicForms k g) where
  carrier := {f | ∀ n < 0, HahnSeries.coeff (f : HahnSeries ℤ g) n = 0}
  zero_mem' _ _ := rfl
  add_mem' {f f'} hf hf' n hn := (HahnSeries.coeff_add (x := (f : HahnSeries ℤ g)) (y := f')
    (a := n)).trans (by rw [hf n hn, hf' n hn, add_zero])
  smul_mem' c f hf n hn := (HahnSeries.coeff_smul (r := c) (x := (f : HahnSeries ℤ g))
    (a := n)).trans (by rw [hf n hn, smul_zero])

variable {k g} {P : Type w} [AddAction (MeromorphicForms k g) P]

/-- `Op^L = L ×_{L₀} Op^reg ⊆ Op^mer` for a lattice `L ⊇ L₀`, `V` acting simply transitively on
`Op^mer` and `Op^reg ⊆ Op^mer` an `L₀`-orbit: the translates `l + o`, `l ∈ L`, `o ∈ Op^reg`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §17.1.4.
Catalogue: rt-def-tate-vector-space-meromorphic-langlands-dual-lie-algebra-val. -/
def MeromorphicForms.opersOfLattice (L : Submodule k (MeromorphicForms k g)) (reg : Set P) :
    Set P :=
  (L : Set (MeromorphicForms k g)) +ᵥ reg

/-- The global meromorphic opers attached to a lattice `L`: the preimage of
`MeromorphicForms.opersOfLattice L reg` along the evaluation `ev_x : Op^{mer,glob} → Op^mer`.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §17.1.4.
Catalogue: rt-def-tate-vector-space-meromorphic-langlands-dual-lie-algebra-val. -/
def MeromorphicForms.globalOpersOfLattice {Q : Type w} (ev : Q → P)
    (L : Submodule k (MeromorphicForms k g)) (reg : Set P) : Set Q :=
  ev ⁻¹' MeromorphicForms.opersOfLattice L reg

end LieAlgebra

/-- `Gr(V)(A)`: the `A`-families of lattices (BD's c-lattices) in `V ⊗̂ A`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's system, Example 7.11.2(iii) (p. 302).
See more: Zhu, An introduction to affine Grassmannians, Definition 1.5.4 (p. 19).
Catalogue: rt-con-affine-grassmannian-tate-vector-space. -/
def TateGrassmannian (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V]
    [TopologicalSpace V] (A : Type w) [CommRing A] [Algebra k A] : Type (max v w) :=
  {Λ : Submodule A (TensorProduct.completedTate k V A) // Λ.IsTateLatticeFamily}

end
