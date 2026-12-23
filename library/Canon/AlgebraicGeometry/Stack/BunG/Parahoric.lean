import Canon.AlgebraicGeometry.Stack.BunG.BruhatTits
import Canon.AlgebraicGeometry.Curve.Pfaffian
import Canon.AlgebraicGeometry.AffineGrassmannian.LoopRotation
import Canon.AlgebraicGeometry.AffineGrassmannian.Singularities
import Canon.AlgebraicGeometry.DModule.DeRham
import Canon.AlgebraicGeometry.Modules.VectorBundle
import Canon.RingTheory.Coalgebra.Comodule
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.Kaehler.Basic

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite TensorProduct
open scoped Pointwise

namespace AlgebraicGeometry

variable {C : Scheme.{u}}

/-- The completed restriction `𝒢|_{Spec Ô_x}` of the group scheme `𝒢` to the formal disc at `x`,
as a group object over `Spec Ô_x` (the pullback carries the group law of `𝒢`).
See more: heinloth-uniformization-g-bundles, §Introduction, unnumbered (conditions (1)-(3)).
Catalogue: rt-def-bruhat-tits-group-scheme. -/
abbrev formalDiscRestriction (𝒢 : Over C) [GrpObj 𝒢] (x : C) :
    Grp (Over (Spec (.of (IsLocalRing.FormalDisc (C.presheaf.stalk x))))) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap (C.presheaf.stalk x)
    (IsLocalRing.FormalDisc (C.presheaf.stalk x)))) ≫ C.fromSpecStalk x)).mapGrp.obj (Grp.mk 𝒢)

/-- `𝒢` is a (parahoric) Bruhat–Tits group scheme over the irreducible `C`: smooth and affine,
with connected geometric fibres, semisimple generic fibre, and the group scheme `𝒢|_{Spec Ô_x}`
parahoric (`IsParahoric`, a predicate on group objects over `Spec O`, Bruhat–Tits 5.2.6) at each
`x ∈ Ram(𝒢)`; off `Ram(𝒢)` the fibre is semisimple and `𝒢|_{Spec Ô_x}` hyperspecial, so the
corresponding notion in Zhu's work is the same notion.
See more: heinloth-uniformization-g-bundles, §Introduction, unnumbered (conditions (1)-(3)).
Catalogue: rt-def-bruhat-tits-group-scheme. -/
structure IsBruhatTitsGroupScheme [IrreducibleSpace C]
    (IsParahoric : ∀ (O : Type u) [CommRing O], Grp (Over (Spec (.of O))) → Prop)
    (𝒢 : Over C) [GrpObj 𝒢] : Prop where
  smooth : Smooth 𝒢.hom
  isAffineHom : IsAffineHom 𝒢.hom
  connectedSpace_geometricFibre : ∀ x : C, ConnectedSpace (geometricFibre 𝒢 x).left
  genericPoint_not_mem : genericPoint C ∉ ramificationLocus 𝒢
  parahoric : ∀ x ∈ ramificationLocus 𝒢, IsParahoric _ (formalDiscRestriction 𝒢 x)

/-- Assumption 1 on `π : 𝒢 → C`, `C → S` with a section `s`, relative to the group schemes
`GLm E = GL(E) × 𝔾_m`: (1) a closed immersion of group schemes `ρ : 𝒢 → GL(E) × 𝔾_m`, `E` a vector
bundle (the library's `Scheme.Modules.IsVectorBundle`), whose quotient `q : GL(E) × 𝔾_m → Q` is
an fppf `𝒢`-torsor (right action through `ρ`) with `Q → C` quasi-affine; (2) Zariski-locally on
`C = ⋃ Spec Γ(U)`, with `𝒢|_U ≅ Spec B`, right `B`-comodules `E, I` (the library's
`RightComodule`, finite projective) and an exact equivariant `I ⊗ Sym E → Sym E → B → 0`.
See more: heinloth-uniformization-g-bundles, Assumption 1.
Catalogue: rt-def-assumption-1. -/
structure UniformizationAssumption {S : Scheme.{u}} (p : C ⟶ S) (s : S ⟶ C)
    (GLm : C.Modules → Over C) [∀ E, GrpObj (GLm E)] (𝒢 : Over C) [GrpObj 𝒢] : Prop where
  section_comp : s ≫ p = 𝟙 S
  faithful : ∃ (E : C.Modules) (ρ : 𝒢 ⟶ GLm E) (Q : Over C) (q : GLm E ⟶ Q),
    E.IsVectorBundle ∧ IsMonHom ρ ∧ IsClosedImmersion ρ.left ∧ Flat q.left ∧
    LocallyOfFinitePresentation q.left ∧ Surjective q.left ∧
    (∃ w : (fst (GLm E) 𝒢).left ≫ q.left = (GLm E ◁ ρ ≫ MonObj.mul).left ≫ q.left,
      IsIso (pullback.lift _ _ w)) ∧
    ∀ U : C.Opens, IsAffineOpen U → (Q.hom ⁻¹ᵁ U).toScheme.IsQuasiAffine
  comodule : ∀ x : C, ∃ (U : C.Opens) (hU : IsAffineOpen U), x ∈ U ∧
    ∃ (B : Type u) (_ : CommRing B) (_ : HopfAlgebra Γ(C, U) B)
      (_ : (Over.pullback (hU.isoSpec.inv ≫ U.ι)).mapGrp.obj (.mk 𝒢) ≅
        .mk ((Spec (.of B)).asOver (Spec Γ(C, U)))),
      ∃ (E I : Type u) (_ : AddCommGroup E) (_ : Module Γ(C, U) E)
        (_ : AddCommGroup I) (_ : Module Γ(C, U) I) (ρE : RightComodule Γ(C, U) B E)
        (ρI : RightComodule Γ(C, U) B I) (φ : E →ₗ[Γ(C, U)] B)
        (ψ : I →ₗ[Γ(C, U)] SymmetricAlgebra Γ(C, U) E),
        Module.Finite Γ(C, U) E ∧ Module.Projective Γ(C, U) E ∧ Module.Finite Γ(C, U) I ∧
        Module.Projective Γ(C, U) I ∧
        Coalgebra.comul ∘ₗ φ = φ.rTensor B ∘ₗ ρE.coact ∧
        (SymmetricAlgebra.lift ((SymmetricAlgebra.ι Γ(C, U) E).rTensor B ∘ₗ
          ρE.coact)).toLinearMap ∘ₗ ψ = ψ.rTensor B ∘ₗ ρI.coact ∧
        Function.Surjective (SymmetricAlgebra.lift φ) ∧
        RingHom.ker (SymmetricAlgebra.lift φ) = Ideal.span (Set.range ψ)

namespace Scheme

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (R : Type u) [CommRing R]
  [Algebra k R] (x : Spec (.of R) ⟶ X) (hx : x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R)))

/-- The graph `Γ_x : Spec R → X_R = X ×_k Spec R` of a `k`-point `x ∈ X(R)`.
See more: zhu-intro-affine-grassmannians, §3.1, prose.
Catalogue: rt-def-aut-torsor-x-sub-torsor-x-curve. -/
def pointGraph : Spec (.of R) ⟶ pullback f (Spec.map (CommRingCat.ofHom (algebraMap k R))) :=
  pullback.lift x (𝟙 _) (by rw [hx, Category.id_comp])

/-- The ring `Γ(V(Iⁿ⁺¹), O)` of the `n`-th infinitesimal neighbourhood of `Γ_x` (`I` its ideal).
See more: zhu-intro-affine-grassmannians, §3.1, prose.
Catalogue: rt-def-aut-torsor-x-sub-torsor-x-curve. -/
def graphNbhdRing (n : ℕ) : CommRingCat.{u} := Γ(((pointGraph f R x hx).ker ^ (n + 1)).subscheme, ⊤)

/-- The structure map `R → Γ(V(Iⁿ⁺¹), O)`, through `V(Iⁿ⁺¹) ⊆ X_R → Spec R`.
See more: zhu-intro-affine-grassmannians, §3.1, prose.
Catalogue: rt-def-aut-torsor-x-sub-torsor-x-curve. -/
def graphNbhdStructure (n : ℕ) : CommRingCat.of R ⟶ graphNbhdRing f R x hx n :=
  (ΓSpecIso (.of R)).inv ≫ ((((pointGraph f R x hx).ker ^ (n + 1)).subschemeι ≫
    pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k R)))).appTop)

/-- The completion `Ô_{Γ_x} = lim_n Γ(V(Iⁿ⁺¹), O)` of `X_R` along `Γ_x`.
See more: zhu-intro-affine-grassmannians, §3.1, prose.
Catalogue: rt-def-aut-torsor-x-sub-torsor-x-curve. -/
def graphCompletion : CommRingCat.{u} :=
  limit (Functor.ofOpSequence (X := graphNbhdRing f R x hx) fun n =>
    (IdealSheafData.inclusion (IdealSheafData.le_def.2 fun U => by
      simp only [IdealSheafData.ideal_pow, Pi.pow_apply]
      exact Ideal.pow_le_pow_right (by omega))).appTop)

/-- The projection `Ô_{Γ_x} → Γ(V(Iⁿ⁺¹), O)`.
See more: zhu-intro-affine-grassmannians, §3.1, prose.
Catalogue: rt-def-aut-torsor-x-sub-torsor-x-curve. -/
def graphCompletionπ (n : ℕ) : graphCompletion f R x hx ⟶ graphNbhdRing f R x hx n :=
  limit.π _ (op n)

/-- `α : Ô_{Γ_x} → R((t))` is a formal coordinate at `x`: an isomorphism onto `R[[t]]` of
`R`-algebras (the `a` with `α a = r` is `r` in each level) matching topologically nilpotent
elements (`a` nilpotent mod `I` ↔ `α a` has nilpotent constant term), hence a homeomorphism.
See more: zhu-intro-affine-grassmannians, §3.1, prose.
Catalogue: rt-def-aut-torsor-x-sub-torsor-x-curve. -/
structure IsFormalCoordinate (α : graphCompletion f R x hx →+* LaurentSeries R) : Prop where
  injective : Function.Injective α
  range_eq : Set.range α = LaurentSeries.orderGE R 0
  isNilpotent_iff : ∀ a, IsNilpotent (graphCompletionπ f R x hx 0 a) ↔ IsNilpotent ((α a).coeff 0)
  linear : ∀ (r : R) a, α a = algebraMap R _ r →
    ∀ n, graphCompletionπ f R x hx n a = graphNbhdStructure f R x hx n r

/-- `X̂(R)`: pairs `(x, α)`, `x ∈ X(R)` over `k` and `α : Ô_{Γ_x} ≅ R[[t]]` a formal coordinate.
See more: zhu-intro-affine-grassmannians, §3.1, prose.
Catalogue: rt-def-aut-torsor-x-sub-torsor-x-curve. -/
def FormalCoordinate : Type u :=
  Σ x : {x : Spec (.of R) ⟶ X // x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R))},
    {α : graphCompletion f R x.1 x.2 →+* LaurentSeries R // IsFormalCoordinate f R x.1 x.2 α}

variable {f R}

/-- The action `σ · (x, α) = (x, σ ∘ α)` of `Aut(D)(R) = discAut R` on `X̂(R)`, over `X(R)`.
See more: zhu-intro-affine-grassmannians, §3.1, prose.
Catalogue: rt-def-aut-torsor-x-sub-torsor-x-curve. -/
def FormalCoordinate.smul (σ : discAut R) (p : FormalCoordinate f R) : FormalCoordinate f R :=
  ⟨p.1, (σ.1 : LaurentSeries R ≃+* LaurentSeries R).toRingHom.comp p.2.1, by
    obtain ⟨hinj, hrange, hnil, hlin⟩ := p.2.2
    have hst := Subgroup.mem_inf.1 σ.2
    refine ⟨σ.1.injective.comp hinj, ?_, fun a => ?_, fun r a h => hlin r a ?_⟩
    · rw [RingHom.coe_comp, Set.range_comp, hrange]
      exact MulAction.mem_stabilizer_iff.1 hst.1
    · have h0 : p.2.1 a ∈ LaurentSeries.orderGE R 0 := hrange ▸ Set.mem_range_self a
      have h1 : σ.1 • p.2.1 a ∈ LaurentSeries.orderGE R 0 := by
        rw [← MulAction.mem_stabilizer_iff.1 hst.1]
        exact Set.smul_mem_smul_set h0
      have h2 := Set.smul_mem_smul_set_iff (a := σ.1) (x := p.2.1 a)
        (s := {g | g ∈ LaurentSeries.orderGE R 0 ∧ IsNilpotent (g.coeff 0)})
      rw [MulAction.mem_stabilizer_iff.1 hst.2] at h2
      rw [hnil a]
      exact ⟨fun h => (h2.2 ⟨h0, h⟩).2, fun h => (h2.1 ⟨h1, h⟩).2⟩
    · rw [← σ.1.symm_apply_apply (p.2.1 a), show σ.1 (p.2.1 a) = _ from h, AlgEquiv.commutes]⟩

/-- `X̂⁺(R) ⊆ X̂(R)`: the `α` restricting to the canonical `Γ_x ≅ Spec R`, i.e. `α(I) = tR[[t]]`.
See more: zhu-intro-affine-grassmannians, §3.1, prose.
Catalogue: rt-def-aut-torsor-x-sub-torsor-x-curve. -/
def FormalCoordinate.plus : Set (FormalCoordinate f R) :=
  {p | ∀ a, p.2.1 a ∈ LaurentSeries.orderGE R 1 ↔ graphCompletionπ f R p.1.1 p.1.2 0 a = 0}

end Scheme

namespace Scheme.OmegaOrthogonalBundle

variable {X : Scheme.{u}} {k : Type u} [Field k] [Invertible (2 : k)]
  {f : X ⟶ Spec (CommRingCat.of k)} (Q : OmegaOrthogonalBundle f)

/-- The stalk `Q_x`, a module over `O_x` (Mathlib's stalk of a presheaf of modules).
See more: beilinson-drinfeld-hitchin, 4.2.13, Example, equation (181).
Catalogue: rt-con-tate-lagrangian-triple-associated. -/
abbrev stalk (x : X) : Type u :=
  ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) Q.bundle.toCommPresheaf.presheaf x)

/-- `Q ⊗ K_x = K_x ⊗_{O_x} Q_x`, `K_x = Frac Ô_x` (sections of `Q` on the punctured disc).
See more: beilinson-drinfeld-hitchin, 4.2.13, Example, equation (181).
Catalogue: rt-con-tate-lagrangian-triple-associated. -/
abbrev laurentStalk (x : X) : Type u :=
  IsLocalRing.PuncturedFormalDisc (X.presheaf.stalk x) ⊗[X.presheaf.stalk x]
    Q.stalk x

/-- `L₊ = ⊕_{x ∈ S} Q ⊗ O_x ⊆ V = ⊕_{x ∈ S} Q ⊗ K_x`: the image of `Ô_x ⊗ Q_x` at each `x ∈ S`.
See more: beilinson-drinfeld-hitchin, 4.2.13, Example, equation (181).
Catalogue: rt-con-tate-lagrangian-triple-associated. -/
def tateLattice (S : Finset X) : AddSubgroup (∀ x : S, Q.laurentStalk x) :=
  AddSubgroup.pi Set.univ fun x => (LinearMap.range (LinearMap.rTensor
    (Q.stalk x)
    (IsScalarTower.toAlgHom (X.presheaf.stalk x) (IsLocalRing.FormalDisc (X.presheaf.stalk x))
      (IsLocalRing.PuncturedFormalDisc (X.presheaf.stalk x))).toLinearMap)).toAddSubgroup

/-- The triple (181) `(V; L₊, L₋)`, `S` closed finite non-empty: `L₋` is the image of the
restriction `Γ(X∖S, Q) → V`, pinned down by its germs (for `g • s = t` near `x`, `g ∈ Γ(U, O)`,
`t ∈ Γ(U, Q)`, `g · s_x = t_x`); the residue form `Σ_x Res_x(·, ·)` is not realised here.
See more: beilinson-drinfeld-hitchin, 4.2.13, Example, equation (181).
Catalogue: rt-con-tate-lagrangian-triple-associated. -/
structure TateTriple (S : Finset X) (hS : IsClosed (S : Set X)) (hne : S.Nonempty) where
  /-- The restriction `Γ(X ∖ S, Q) → V = ∏_{x ∈ S} K_x ⊗ Q_x`. -/
  restrict : Q.bundle.toCommPresheaf.obj (op ⟨_, hS.isOpen_compl⟩) →+ ∀ x : S, Q.laurentStalk x
  restrict_spec : ∀ (x : S) (U : X.Opens) (hx : (x : X) ∈ U) (g : Γ(X, U))
    (t : Q.bundle.toCommPresheaf.obj (op U))
    (s : Q.bundle.toCommPresheaf.obj (op ⟨_, hS.isOpen_compl⟩)),
    (show (X.presheaf ⋙ forget₂ CommRingCat RingCat).obj (op (U ⊓ ⟨_, hS.isOpen_compl⟩)) from
        X.presheaf.map (homOfLE inf_le_left).op g) •
          Q.bundle.toCommPresheaf.map (homOfLE inf_le_right).op s =
      Q.bundle.toCommPresheaf.map (homOfLE inf_le_left).op t →
    X.presheaf.germ U x hx g • restrict s x =
      1 ⊗ₜ TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) Q.bundle.toCommPresheaf.presheaf U x hx t

/-- `L₋ = Γ(X ∖ S, Q) ⊆ V`.
See more: beilinson-drinfeld-hitchin, 4.2.13, Example, equation (181).
Catalogue: rt-con-tate-lagrangian-triple-associated. -/
def TateTriple.minus {S : Finset X} {hS : IsClosed (S : Set X)} {hne : S.Nonempty}
    (T : Q.TateTriple S hS hne) : AddSubgroup (∀ x : S, Q.laurentStalk x) := T.restrict.range

end Scheme.OmegaOrthogonalBundle

end AlgebraicGeometry

namespace HopfAlgebra

variable (k : Type u) [Field k] (A : Type u) [CommRing A] [HopfAlgebra k A]

/-- `DR_H`, `H = Spec A`, as a DG coalgebra: the forms `⋀_A Ω_{A/k}`, the de Rham differential `d`
(`d a = da`, graded Leibniz, `d² = 0`), the comultiplication `Δ = m^*` into `DR_H ⊗_k DR_H` (the
`k`-module of Mathlib's graded tensor product `DR_H ⊗ᵍ DR_H`, identified with `DR_{H×H}` by
Künneth): `a ↦ Δa`, `da ↦ (d ⊗ 1 + 1 ⊗ d)(Δa)`, multiplicative for the Koszul sign rule
`(u ⊗ v)(c ⊗ w) = (-1)^{|v||c|} uc ⊗ vw` (`comul_algebraMap_mul`, `comul_ι_mul`, the latter with
`(-1)^{|c|}` the main involution), and the counit `e^*` (`a ↦ ε a`); the laws determine them, and
coassociativity, counitality and `Δ ∘ d = (d ⊗ 1 + (-1)^{deg} ⊗ d) ∘ Δ` are statable.
See more: frenkel-gaitsgory-local-geometric-langlands, §20.6, unnumbered.
Catalogue: rt-def-de-rham-complex-h-dg-coalgebra. -/
structure DeRhamDGCoalgebra where
  /-- The de Rham differential `d` on `DR_H = ⋀_A Ω_{A/k}`. -/
  d : ExteriorAlgebra A Ω[A⁄k] →ₗ[k] ExteriorAlgebra A Ω[A⁄k]
  d_algebraMap (a : A) :
    d (algebraMap A _ a) = ExteriorAlgebra.ι A (KaehlerDifferential.D k A a)
  d_mul (p : ℕ) (x : ⋀[A]^p Ω[A⁄k]) (y : ExteriorAlgebra A Ω[A⁄k]) :
    d (x * y) = d x * y + (-1 : ℤ) ^ p • ((x : ExteriorAlgebra A Ω[A⁄k]) * d y)
  d_comp_d : d ∘ₗ d = 0
  /-- The comultiplication `Δ = m^*` of `DR_H` into `DR_H ⊗_k DR_H`. -/
  comul : ExteriorAlgebra A Ω[A⁄k] →ₗ[k] ExteriorAlgebra A Ω[A⁄k] ⊗[k] ExteriorAlgebra A Ω[A⁄k]
  comul_algebraMap (a : A) : comul (algebraMap A _ a) =
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A _) (IsScalarTower.toAlgHom k A _)
      (Bialgebra.comulAlgHom k A a)
  comul_ι (a : A) : comul (ExteriorAlgebra.ι A (KaehlerDifferential.D k A a)) =
    TensorProduct.map (((ExteriorAlgebra.ι A).restrictScalars k) ∘ₗ
        (KaehlerDifferential.D k A).toLinearMap) (IsScalarTower.toAlgHom k A _).toLinearMap
        (Bialgebra.comulAlgHom k A a) +
      TensorProduct.map (IsScalarTower.toAlgHom k A _).toLinearMap
        (((ExteriorAlgebra.ι A).restrictScalars k) ∘ₗ (KaehlerDifferential.D k A).toLinearMap)
        (Bialgebra.comulAlgHom k A a)
  comul_algebraMap_mul (a : A) (x : ExteriorAlgebra A Ω[A⁄k]) :
    comul (algebraMap A _ a * x) = comul (algebraMap A _ a) * comul x
  comul_ι_mul (a : A) (x : ExteriorAlgebra A Ω[A⁄k]) :
    comul (ExteriorAlgebra.ι A (KaehlerDifferential.D k A a) * x) =
      TensorProduct.map (((ExteriorAlgebra.ι A).restrictScalars k) ∘ₗ
          (KaehlerDifferential.D k A).toLinearMap) (IsScalarTower.toAlgHom k A _).toLinearMap
          (Bialgebra.comulAlgHom k A a) * comul x +
        TensorProduct.map (IsScalarTower.toAlgHom k A _).toLinearMap
          (((ExteriorAlgebra.ι A).restrictScalars k) ∘ₗ (KaehlerDifferential.D k A).toLinearMap)
          (Bialgebra.comulAlgHom k A a) *
          Algebra.TensorProduct.map ((CliffordAlgebra.involute (Q := (0 : QuadraticForm A
            Ω[A⁄k]))).restrictScalars k) (AlgHom.id k _) (comul x)
  /-- The counit `e^* : DR_H → k`, extending the counit `ε` of `A`. -/
  counit : ExteriorAlgebra A Ω[A⁄k] →ₐ[k] k
  counit_algebraMap (a : A) : counit (algebraMap A _ a) = Bialgebra.counitAlgHom k A a

end HopfAlgebra
