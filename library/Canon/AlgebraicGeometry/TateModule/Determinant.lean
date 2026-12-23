import Canon.Algebra.Lie.Clifford.Classical
import Canon.LinearAlgebra.TateVectorSpace.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Dual
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.Grassmannian

open CategoryTheory Opposite TensorProduct DirectSum Topology AlgebraicGeometry

universe u v w

noncomputable section

/-- A *Tate `R`-module*: a topological `R`-module isomorphic to `P ⊕ Q*`, `P`, `Q` direct sums of
finitely generated projective modules, `P` discrete, the `N^⊥ ⊆ Q*` (`N ⊆ Q` finitely generated) a
basis of neighbourhoods of `0` in `Q*`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
4.2.14, Definition (p. 145).
Catalogue: rt-def-tate-r-module. -/
def Module.IsTateModule (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    [TopologicalSpace M] : Prop :=
  IsTopologicalAddGroup M ∧ ∃ (ι κ : Type v) (P : ι → ModuleCat.{v} R) (Q : κ → ModuleCat.{v} R),
    (∀ i, Module.Finite R (P i) ∧ Module.Projective R (P i)) ∧
    (∀ j, Module.Finite R (Q j) ∧ Module.Projective R (Q j)) ∧
    ∃ e : M ≃ₗ[R] (⨁ i, P i) × Module.Dual R (⨁ j, Q j),
      (𝓝 (0 : M)).HasBasis (fun N : Submodule R (⨁ j, Q j) => N.FG)
        fun N => e ⁻¹' (({0} : Set (⨁ i, P i)) ×ˢ {φ | ∀ q ∈ N, φ q = 0})

section Family
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V] [TopologicalSpace V]
  {R : Type w} [CommRing R] [Algebra k R]
variable (R) in
/-- `L ⊗̂ R ⊆ V ⊗̂ R` for a lattice `L`, the kernel of the projection to `R ⊗ (V/L)`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
Definition 1.5.3 (p. 19).
Catalogue: rt-def-r-family-lattices. -/
def TensorProduct.completedTate.latticeTensor (L : {L : Submodule k V // L.IsTateLattice}) :
    Submodule R (TensorProduct.completedTate k V R) :=
  LinearMap.ker ((LinearMap.proj L).comp (TensorProduct.completedTate k V R).subtype)

/-- An *`R`-family of lattices* in `V`: an `R`-submodule `Λ ⊆ V ⊗̂ R`, open (`L ⊗̂ R ⊆ Λ` for a
lattice `L`) and bounded (`Λ ⊆ L ⊗̂ R` for a lattice `L`), with `(V ⊗̂ R)/Λ` projective.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
Definition 1.5.3 (p. 19).
Catalogue: rt-def-r-family-lattices. -/
structure Submodule.IsTateLatticeFamily (Λ : Submodule R (TensorProduct.completedTate k V R)) :
    Prop where
  /-- `Λ` contains `L ⊗̂ R` for some lattice `L`. -/
  isOpen : ∃ L, TensorProduct.completedTate.latticeTensor R L ≤ Λ
  /-- `Λ` is contained in `L ⊗̂ R` for some lattice `L`. -/
  isBounded : ∃ L, Λ ≤ TensorProduct.completedTate.latticeTensor R L
  /-- `(V ⊗̂ R)/Λ` is projective: `Λ` has a projective complement. -/
  projective : ∃ C : Submodule R (TensorProduct.completedTate k V R), IsCompl Λ C ∧
    Module.Projective R C

end Family

/-- A *Tate vector bundle* on a prestack `Y`: a Tate `R`-module `F_y` (a topological direct summand
of a Tate module, after Drinfeld) for every `R`-point `y`, with continuous semilinear pullbacks
`F_y → F_{f^*y}`, functorial, exhibiting `F_{f^*y}` as the completed base change `R' ⊗̂_R F_y`
(universal among maps to discrete `R'`-modules).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.2, prose (p. 113).
Catalogue: rt-def-tate-vector-bundle. -/
structure AlgebraicGeometry.TateVectorBundle (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) where
  /-- The fibre at an `R`-point. -/
  fiber : ∀ R : CommRingCat.{u}, (AffineScheme.Spec.rightOp ⋙ Y).obj R → Type u
  /-- The additive group structure of each fibre. -/
  [addCommGroup : ∀ R y, AddCommGroup (fiber R y)]
  /-- The `R`-module structure of the fibre at an `R`-point. -/
  [module : ∀ (R : CommRingCat.{u}) y, Module R (fiber R y)]
  /-- The topology of each fibre. -/
  [topologicalSpace : ∀ R y, TopologicalSpace (fiber R y)]
  /-- The fibre at an `R`-point is a Tate `R`-module in Drinfeld's sense: a topological direct
  summand (`p ∘ i = id`, `i`, `p` continuous and linear) of a Tate module `N` in BD's sense. -/
  isTate : ∀ (R : CommRingCat.{u}) y, ∃ (N : Type u) (_ : AddCommGroup N) (_ : Module R N)
    (_ : TopologicalSpace N) (i : fiber R y →ₗ[R] N) (p : N →ₗ[R] fiber R y),
    Module.IsTateModule R N ∧ Continuous i ∧ Continuous p ∧ p ∘ₗ i = LinearMap.id
  /-- The pullback along `f : R → R'`. -/
  pull : ∀ {R R' : CommRingCat.{u}} (f : R ⟶ R') (y),
    fiber R y →+ fiber R' ((AffineScheme.Spec.rightOp ⋙ Y).map f y)
  /-- The pullback is continuous. -/
  continuous_pull : ∀ {R R' : CommRingCat.{u}} (f : R ⟶ R') y, Continuous (pull f y)
  /-- The pullback along `f` is `f`-semilinear. -/
  pull_smul : ∀ {R R' : CommRingCat.{u}} (f : R ⟶ R') y (r : R) (m : fiber R y),
    pull f y (r • m) = f.hom r • pull f y m
  /-- The pullback along the identity is the identity (up to `HEq`: `Y.map (𝟙 R) y = y`). -/
  pull_id : ∀ (R : CommRingCat.{u}) y (m : fiber R y), pull (𝟙 R) y m ≍ m
  /-- Pullback along `f ≫ g` is pullback along `f`, then along `g` (up to `HEq`). -/
  pull_comp : ∀ {R R' R'' : CommRingCat.{u}} (f : R ⟶ R') (g : R' ⟶ R'') y (m : fiber R y),
    pull (f ≫ g) y m ≍ pull g _ (pull f y m)
  /-- `F_{f^*y}` is the completed base change `R' ⊗̂_R F_y`: every `f`-semilinear map with open
  kernel to an `R'`-module factors uniquely through `pull f y` by an `R'`-linear map with open
  kernel. -/
  isCompletedBaseChange : ∀ {R R' : CommRingCat.{u}} (f : R ⟶ R') y (T : Type u)
    [AddCommGroup T] [Module R' T] (χ : fiber R y →+ T), IsOpen (χ ⁻¹' {0}) →
    (∀ (r : R) m, χ (r • m) = f.hom r • χ m) →
    ∃! χ' : fiber R' ((AffineScheme.Spec.rightOp ⋙ Y).map f y) →ₗ[R'] T,
      IsOpen (χ' ⁻¹' {0}) ∧ ∀ m, χ' (pull f y m) = χ m

attribute [instance] AlgebraicGeometry.TateVectorBundle.addCommGroup
  AlgebraicGeometry.TateVectorBundle.module AlgebraicGeometry.TateVectorBundle.topologicalSpace

namespace AlgebraicGeometry.TateVectorBundle
variable {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u}

/-- A morphism `E → E'` of Tate vector bundles (a morphism of `Tate_Y`): continuous `R`-linear
fibre maps `E_y → E'_y`, commuting with the pullbacks.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.2, prose (p. 113).
Catalogue: rt-def-tate-vector-bundle. -/
@[ext]
structure Hom (E E' : TateVectorBundle Y) where
  /-- The fibre map at an `R`-point. -/
  app : ∀ (R : CommRingCat.{u}) y, E.fiber R y →ₗ[R] E'.fiber R y
  /-- Each fibre map is continuous. -/
  continuous_app : ∀ (R : CommRingCat.{u}) y, Continuous (app R y)
  /-- The fibre maps commute with pullback. -/
  app_pull : ∀ {R R' : CommRingCat.{u}} (f : R ⟶ R') y (m : E.fiber R y),
    app R' _ (E.pull f y m) = E'.pull f y (app R y m)

/-- The category `Tate_Y` of Tate vector bundles on `Y`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.2, prose (p. 113).
Catalogue: rt-def-tate-vector-bundle. -/
instance instCategory : Category (TateVectorBundle Y) where
  Hom := Hom
  id E := ⟨fun _ _ => LinearMap.id, fun _ _ => continuous_id, fun _ _ _ => rfl⟩
  comp φ ψ := ⟨fun R y => (ψ.app R y).comp (φ.app R y),
    fun R y => (ψ.continuous_app R y).comp (φ.continuous_app R y),
    fun f y m => by simp only [LinearMap.comp_apply, φ.app_pull, ψ.app_pull]⟩

end AlgebraicGeometry.TateVectorBundle

section Determinant
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

/-- The *relative determinant* `d(L', L) = det(L/U) ⊗ det(L'/U)^{⊗-1}`, `U = L ∩ L'`, where
`det M = ⋀^{dim M} M`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§4.3.15, unnumbered (p. 160).
Catalogue: rt-def-relative-determinant-pair-commensurable-lattices. -/
abbrev Submodule.RelDet (L' L : Submodule k V) :=
  ⋀[k]^(Module.finrank k (L ⧸ L'.comap L.subtype)) (L ⧸ L'.comap L.subtype) ⊗[k]
    Module.Dual k (⋀[k]^(Module.finrank k (L' ⧸ L.comap L'.subtype)) (L' ⧸ L.comap L'.subtype))

/-- The degree `dim(P'/U) - dim(P/U)`, `U = P ∩ P'`, of the fibre `λ_{(P,P')} = d(P', P)`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.13.16, unnumbered (p. 344).
Catalogue: rt-con-determinant-line-bundle-grassmannian-tate-vector-space. -/
def Submodule.relDetDegree (P P' : Submodule k V) : ℤ :=
  Module.finrank k (P' ⧸ P.comap P'.subtype) - Module.finrank k (P ⧸ P'.comap P.subtype)

end Determinant

namespace Module.Grassmannian
variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {a : ℕ}

/-- The fibre `⋀^a B` of the Plücker sheaf `L` at a point `M → B → 0` of `Grass(M, a)`.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety I, p. 62, prose (§ Grassmannians).
Catalogue: rt-con-grassmannian-quotients-determinant-polarization. -/
abbrev PlueckerLine (N : Module.Grassmannian R M a) :=
  ⋀[R]^a (M ⧸ N.toSubmodule)

/-- The action of `g ∈ GL(M)` on `Grass(M, a)`: the quotient `M/N → B` goes to `M/g(N)`.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety I, p. 62, prose (§ Grassmannians).
Catalogue: rt-con-grassmannian-quotients-determinant-polarization. -/
def mapLinearEquiv (g : M ≃ₗ[R] M) (N : Module.Grassmannian R M a) : Module.Grassmannian R M a where
  toSubmodule := N.toSubmodule.map (g : M →ₗ[R] M)
  finite_quotient := Module.Finite.equiv (Submodule.Quotient.equiv N.toSubmodule _ g rfl)
  projective_quotient := .of_equiv (Submodule.Quotient.equiv N.toSubmodule _ g rfl)
  rankAtStalk_eq p := (congrFun (Module.rankAtStalk_eq_of_equiv
    (Submodule.Quotient.equiv N.toSubmodule _ g rfl)).symm p).trans (N.rankAtStalk_eq p)

/-- The action of `g ∈ Sl(V)` (any `g ∈ GL(V)`) on `Grass(V ⊗ W, a)`, through `g ⊗ 1`.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety I, p. 62, prose (§ Grassmannians).
Catalogue: rt-con-grassmannian-quotients-determinant-polarization. -/
def tensorLeft {k : Type u} [Field k] {V W : Type v} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (g : V ≃ₗ[k] V) (N : Module.Grassmannian k (V ⊗[k] W) a) :
    Module.Grassmannian k (V ⊗[k] W) a :=
  N.mapLinearEquiv (TensorProduct.congr g (LinearEquiv.refl k W))

/-- The action of `g ∈ GL(M)` on the fibres of `L`: `⋀^a (M/N) → ⋀^a (M/g(N))`, the `a`-th
exterior power of the isomorphism `M/N ≃ M/g(N)` induced by `g`.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety I, p. 62, prose (§ Grassmannians).
Catalogue: rt-con-grassmannian-quotients-determinant-polarization. -/
def PlueckerLine.map (g : M ≃ₗ[R] M) (N : Module.Grassmannian R M a) :
    N.PlueckerLine →ₗ[R] (N.mapLinearEquiv g).PlueckerLine :=
  exteriorPower.map a (Submodule.Quotient.equiv N.toSubmodule _ g rfl).toLinearMap

end Module.Grassmannian

section Fock
variable (k : Type u) [Field k] (F : Type v) [AddCommGroup F] [Module k F] [TopologicalSpace F]
  [IsTopologicalAddGroup F]

/-- The hyperbolic form `(v, φ) ↦ φ v` on `F ⊕ F*`, whose Clifford algebra is `Cl_F`:
Mathlib's `QuadraticForm.dualProd` along `(v, φ) ↦ (φ, v)`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.13.16, unnumbered (p. 344).
Catalogue: rt-con-canonical-embedding-gr-projective-fock-space. -/
def Module.topDual.hyperbolicForm : QuadraticForm k (F × Module.topDual k F) :=
  (QuadraticForm.dualProd k F).comp
    (((Module.topDual k F).subtype.comp (LinearMap.snd k F _)).prod (LinearMap.fst k F _))

variable {k F}
local notation "ιC" =>
  CliffordAlgebra.ι (M := F × Module.topDual k F) (Module.topDual.hyperbolicForm k F)

/-- The orthogonal `P^⊥ ⊆ F*` of a subspace `P ⊆ F`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.13.16, unnumbered (p. 344).
Catalogue: rt-con-canonical-embedding-gr-projective-fock-space. -/
def Submodule.topDualAnnihilator (P : Submodule k F) : Submodule k (Module.topDual k F) :=
  P.dualAnnihilator.comap (Module.topDual k F).subtype

/-- The line `λ^C_P ⊆ C` of a `c`-lattice `P`: the vectors killed by the Clifford operators of `P`
and of `P^⊥`; `P ↦ λ^C_P` is the embedding `Gr(F) ↪ ℙ(C)`. Here
`C = Cl_F / Cl_F · (P₀ ⊕ P₀^⊥)` is the Fock space `CliffordAlgebra.FockSpace` of the Lagrangian
`P₀ ⊕ P₀^⊥`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.13.16, unnumbered (p. 344).
Catalogue: rt-con-canonical-embedding-gr-projective-fock-space. -/
def CliffordAlgebra.fockLine (P₀ P : Submodule k F) :
    Submodule k (CliffordAlgebra.FockSpace (M := F × Module.topDual k F)
      (Module.topDual.hyperbolicForm k F) (P₀.prod P₀.topDualAnnihilator)) where
  carrier := {c | ∀ x ∈ P.prod P.topDualAnnihilator, ιC x • c = 0}
  zero_mem' _ _ := smul_zero _
  add_mem' ha hb x hx := by rw [smul_add, ha x hx, hb x hx, add_zero]
  smul_mem' r c hc x hx := by rw [smul_comm, hc x hx, smul_zero]

end Fock

end
