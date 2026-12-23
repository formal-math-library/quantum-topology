import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Schema
import Canon.CategoryTheory.Monoidal.Fusion.Gauging
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.CompactOpen

universe v u u₂ v₂ u₃ v₃
noncomputable section
namespace CategoryTheory
open MonoidalCategory Limits
namespace MonoidalCategory
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tensor power `X^{⊗n}`, left-nested: `X^{⊗0} = 𝟙`, `X^{⊗(n+1)} = X^{⊗n} ⊗ X`.
The source prints x^{⊗n} without bracketing or the case n = 0; left-nesting from 𝟙,
so that X^{⊗1} = 𝟙 ⊗ X, is this library's choice. The notation x^{⊗n} is printed on p. 33,
in §5.3.1 item (1).
See more: Rowell–Wang, Mathematics of topological quantum computing, §5.3.1, unnumbered, p. 33.
Catalogue: qt-con-ground-state-manifold-v-n-x-t-of-n-anyons-of-type-x-with-tot. -/
def tensorPow (X : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => tensorPow X n ⊗ X

/-- `c : X ⊗ X ≅ X ⊗ X` on the factors `i, i + 1` (from `0`) of `X^{⊗n}`; the identity if
`i + 2 > n`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.3.4, unnumbered, p. 9.
Catalogue: qt-con-braid-statistics-rho-x-n-of-an-anyon-x. -/
def braidAt {X : C} (c : X ⊗ X ≅ X ⊗ X) : (n : ℕ) → ℕ → (tensorPow X n ≅ tensorPow X n)
  | n + 2, i => if i = n then α_ (tensorPow X n) X X ≪≫ whiskerLeftIso (tensorPow X n) c ≪≫
      (α_ (tensorPow X n) X X).symm else whiskerRightIso (braidAt c (n + 1) i) X
  | _, _ => Iso.refl _
variable [Preadditive C] [Linear ℂ C]

/-- The ground state manifold `V_{n,X;t} = Hom(t, X^{⊗n})` of `n` anyons of type `X` in a disk
with total charge `t`. The space is introduced in prose on p. 30; the formula Hom(t, x^{⊗n}) is
printed on p. 33, in §5.3.1 item (1). n = 0 gives Hom(t, 𝟙).
Wider than the source: X, t are any objects of any ℂ-linear monoidal category; the source has
x a non-abelian anyon type of a UMC; no simplicity, braiding or finiteness is asked.
See more: Rowell–Wang, Mathematics of topological quantum computing, §5, unnumbered, p. 30, prose.
See more: Rowell–Wang, Mathematics of topological quantum computing, §5.3.1, unnumbered, p. 33.
Catalogue: qt-con-ground-state-manifold-v-n-x-t-of-n-anyons-of-type-x-with-tot. -/
abbrev anyonSpace (X t : C) (n : ℕ) : Type v := t ⟶ tensorPow X n

/-- The free group on `σ_i` acting on `Hom(t, X^{⊗n})`, `σ_i` postcomposing with `c` at `i, i + 1`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.3.4, unnumbered, p. 9.
Catalogue: qt-con-braid-statistics-rho-x-n-of-an-anyon-x. -/
def braidRep {X : C} (c : X ⊗ X ≅ X ⊗ X) (t : C) (n : ℕ) :
    FreeGroup (Fin (n - 1)) →* (anyonSpace X t n ≃ₗ[ℂ] anyonSpace X t n) :=
  FreeGroup.lift fun i => Linear.homCongr ℂ (Iso.refl t) (braidAt c n i)
variable [BraidedCategory C]

/-- The braid statistics `ρ_{X,n}` on `V(D²; X, …, X, t)`: `σ_i ↦ c_{X,X}` on the factors
`i, i + 1`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.3.4, unnumbered, p. 9.
Catalogue: qt-con-braid-statistics-rho-x-n-of-an-anyon-x. -/
def braidStatistics (X t : C) (n : ℕ) :
    FreeGroup (Fin (n - 1)) →* (anyonSpace X t n ≃ₗ[ℂ] anyonSpace X t n) :=
  braidRep (β_ X X) t n

/-- `ρ_X(g)` on `⊕_a Hom(a, X^{⊗n})`, `a` running over the simple classes of `C`.
See more: Rowell–Wang, Mathematics of topological quantum computing, Definition 5.2.
Catalogue: qt-def-localization-of-an-anyon. -/
def braidStatisticsTotal (X : C) (n : ℕ) (g : FreeGroup (Fin (n - 1))) :
    Module.End ℂ (∀ a : SimpleClass C, anyonSpace X a.1.out n) :=
  (LinearEquiv.piCongrRight fun a => braidStatistics X a.1.out n g).toLinearMap

/-- `R ∈ End(W^{⊗2})`, `W = ℂ^d`, acting on the qudits `i, i + 1` of `W^{⊗n} = ℂ^{Fin n → Fin d}`.
See more: Rowell–Wang, Mathematics of topological quantum computing, Definition 5.2.
Catalogue: qt-def-localization-of-an-anyon. -/
def _root_.Matrix.twoSiteAt {d : ℕ} (R : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) (n : ℕ)
    (i : Fin (n - 1)) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  Matrix.of fun c c' => if ∀ j : Fin n, j.1 ≠ i.1 → j.1 ≠ i.1 + 1 → c j = c' j then
    R ![c ⟨i, by have := i.2; omega⟩, c ⟨i + 1, by have := i.2; omega⟩]
      ![c' ⟨i, by have := i.2; omega⟩, c' ⟨i + 1, by have := i.2; omega⟩] else 0

end MonoidalCategory
variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  [Linear ℂ C] [MonoidalLinear ℂ C]

open MonoidalCategory.MonoidalLeftAction in
/-- Defects between boundary segments labelled by indecomposable semisimple `C`-module categories
`M`, `N`: the `ℂ`-linear category `Fun_C(M, N)` of (exact) `C`-module functors.
See more: Rowell–Wang, Mathematics of topological quantum computing, §7.3.1, unnumbered, prose.
Catalogue: qt-def-boundary-defect-domain-wall-between-gapped-boundaries. -/
abbrev BoundaryDefect (M : Type u₂) [Category.{v₂} M] [Abelian M] [Linear ℂ M]
    [MonoidalLeftAction C M] (N : Type u₃) [Category.{v₃} N] [Abelian N] [Linear ℂ N]
    [MonoidalLeftAction C N] (_ : IsFiniteSemisimple ℂ C M ∧ IsIndecomposable C M)
    (_ : IsFiniteSemisimple ℂ C N ∧ IsIndecomposable C N) : Type _ :=
  LeftExactModuleFunctor ℂ C M N

namespace BoundaryDefect
open MonoidalCategory.MonoidalLeftAction
variable {C} {M : Type u₂} [Category.{v₂} M] [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M]
  {N : Type u₃} [Category.{v₃} N] [Abelian N] [Linear ℂ N] [MonoidalLeftAction C N]
  {hM : IsFiniteSemisimple ℂ C M ∧ IsIndecomposable C M}
  {hN : IsFiniteSemisimple ℂ C N ∧ IsIndecomposable C N}

/-- The `C`-module transformations `F ⟶ G`, a `ℂ`-submodule of `F ⟶ G` as plain functors (the
action on `N` is `ℂ`-linear in the module variable).
See more: Rowell–Wang, Mathematics of topological quantum computing, §7.3.1, unnumbered, prose.
Catalogue: qt-def-boundary-defect-domain-wall-between-gapped-boundaries. -/
def homSubmodule (F G : BoundaryDefect C M N hM hN) : Submodule ℂ (F.functor ⟶ G.functor) where
  carrier := {η | NatTrans.IsLeftLinear C η}
  zero_mem' c m := by
    obtain ⟨_, _⟩ := hN.1.linear_left c
    have h : c ⊴ₗ (0 : F.functor.obj m ⟶ G.functor.obj m) = 0 := (actionLeft N c).map_zero _ _
    rw [NatTrans.app_zero, NatTrans.app_zero, h, zero_comp, comp_zero]
  add_mem' {η θ} hη hθ c m := by
    obtain ⟨_, _⟩ := hN.1.linear_left c
    have h : c ⊴ₗ (η.app m + θ.app m) = c ⊴ₗ η.app m + c ⊴ₗ θ.app m :=
      (actionLeft N c).map_add
    rw [NatTrans.app_add, NatTrans.app_add, h, Preadditive.add_comp, Preadditive.comp_add,
      hη c m, hθ c m]
  smul_mem' r η hη c m := by
    obtain ⟨_, _⟩ := hN.1.linear_left c
    have h : c ⊴ₗ (r • η.app m) = r • c ⊴ₗ η.app m := (actionLeft N c).map_smul _ _
    rw [NatTrans.app_smul, NatTrans.app_smul, h, Linear.smul_comp, Linear.comp_smul, hη c m]

/-- Morphisms of boundary defects are the elements of `homSubmodule`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §7.3.1, unnumbered, prose.
Catalogue: qt-def-boundary-defect-domain-wall-between-gapped-boundaries. -/
def homEquiv (F G : BoundaryDefect C M N hM hN) : (F ⟶ G) ≃ homSubmodule F G where
  toFun η := ⟨η.natTrans, η.isLeftLinear⟩
  invFun η := ⟨η.1, η.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Hom(F, G)` is a `ℂ`-vector space, pointwise on the components.
See more: Rowell–Wang, Mathematics of topological quantum computing, §7.3.1, unnumbered, prose.
Catalogue: qt-def-boundary-defect-domain-wall-between-gapped-boundaries. -/
instance preadditive : Preadditive (BoundaryDefect C M N hM hN) where
  homGroup F G := (homEquiv F G).addCommGroup
  add_comp _ _ _ f f' g := LeftExactModuleFunctor.hom_ext
    (Preadditive.add_comp _ _ _ f.natTrans f'.natTrans g.natTrans)
  comp_add _ _ _ f g g' := LeftExactModuleFunctor.hom_ext
    (Preadditive.comp_add _ _ _ f.natTrans g.natTrans g'.natTrans)

/-- `Fun_C(M, N)` is `ℂ`-linear, pointwise on the components.
See more: Rowell–Wang, Mathematics of topological quantum computing, §7.3.1, unnumbered, prose.
Catalogue: qt-def-boundary-defect-domain-wall-between-gapped-boundaries. -/
instance linear : Linear ℂ (BoundaryDefect C M N hM hN) where
  homModule F G := (homEquiv F G).module ℂ
  smul_comp _ _ _ r f g :=
    LeftExactModuleFunctor.hom_ext (Linear.smul_comp _ _ _ r f.natTrans g.natTrans)
  comp_smul _ _ _ f r g :=
    LeftExactModuleFunctor.hom_ext (Linear.comp_smul _ _ _ f.natTrans r g.natTrans)

end BoundaryDefect
variable {C} {G : Type u₃} [Group G] [Finite G] [HasFiniteBiproducts C]

/-- `ρ_{X_g,n}` for a defect `X_g` fixed by the action, lifted along `u : T_g X ≅ X`: `σ_i ↦` the
crossing `(u ⊗ 1) c_{X,X}` at `i, i + 1` (changing `u` rescales it: a projective representation).
See more: Rowell–Wang, Mathematics of topological quantum computing, §7.2.1, unnumbered, prose.
Catalogue: qt-not-braid-group-representations-from-a-fixed-defect-and-its-equi. -/
def MonoidalCategory.GCrossedBraiding.fixedDefectStatistics (E : GCrossedBraiding ℂ G C) {g : G}
    {X : C} (hX : E.component g X) (_ : ∀ h : G, Nonempty ((E.action.obj ⟨h⟩).obj X ≅ X))
    (u : (E.action.obj ⟨g⟩).obj X ≅ X) (t : C) (n : ℕ) :
    FreeGroup (Fin (n - 1)) →* (anyonSpace X t n ≃ₗ[ℂ] anyonSpace X t n) :=
  braidRep (E.braiding hX X ≪≫ whiskerRightIso u X) t n
end CategoryTheory
namespace Homeomorph
variable (Y : Type u) [TopologicalSpace Y]

/-- The topology on `Homeo(Y)` induced by `f ↦ (f, f⁻¹)` into compact-open `C(Y, Y)²` (Arens).
See more: Rowell–Wang, Mathematics of topological quantum computing, §7.4.2, unnumbered, prose.
Catalogue: qt-def-motion-group-of-a-link. -/
@[instance_reducible] def arensTopology : TopologicalSpace (Y ≃ₜ Y) :=
  .induced (fun f => ((⟨f, f.continuous⟩ : C(Y, Y)), (⟨f.symm, f.symm.continuous⟩ : C(Y, Y))))
    inferInstance
variable {Y}

/-- The setwise stabiliser `Homeo(Y, L) = {f | f(L) = L}`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §7.4.2, unnumbered, prose.
Catalogue: qt-def-motion-group-of-a-link. -/
def setStabilizer (L : Set Y) : Subgroup (Y ≃ₜ Y) where
  carrier := {f | f '' L = L}
  one_mem' := Set.image_id L
  mul_mem' {f g} (hf : f '' L = L) (hg : g '' L = L) := by
    change (f ∘ g) '' L = L; rw [Set.image_comp, hg, hf]
  inv_mem' {f} (hf : f '' L = L) := by
    change f.symm '' L = L; conv_lhs => rw [← hf]
    exact f.toEquiv.symm_image_image L
end Homeomorph

/-- The motion group of `L ⊆ Y`: `π₁(Homeo(Y)/Homeo(Y, L), [id])`, motions of `L` up to homotopy.
See more: Rowell–Wang, Mathematics of topological quantum computing, §7.4.2, unnumbered, prose.
Catalogue: qt-def-motion-group-of-a-link. -/
abbrev MotionGroup (Y : Type u) [TopologicalSpace Y] (L : Set Y) : Type u :=
  @FundamentalGroup ((Y ≃ₜ Y) ⧸ Homeomorph.setStabilizer L)
    (@QuotientGroup.instTopologicalSpace _ (Homeomorph.arensTopology Y) _ _) (QuotientGroup.mk 1)

/-- Relators of `LB_n` on `σ_i` (`inl i`), `s_i` (`inr i`): `s_i² = 1`, far commutativity of all
generators, the braid relations of the `σ_i` and of the `s_i`, and the two mixed relations.
See more: Rowell–Wang, Mathematics of topological quantum computing, §7.4.2, unnumbered, prose.
Catalogue: qt-def-loop-braid-group. -/
def loopBraidRels (n : ℕ) : Set (FreeGroup (Fin (n - 1) ⊕ Fin (n - 1))) :=
  let σ := fun i : Fin (n - 1) => FreeGroup.of (Sum.inl (β := Fin (n - 1)) i)
  let s := fun i : Fin (n - 1) => FreeGroup.of (Sum.inr (α := Fin (n - 1)) i)
  {r | ∃ i, r = s i * s i} ∪ {r | ∃ i j : Fin (n - 1), i.1 + 2 ≤ j.1 ∧
    (r = σ i * σ j * (σ j * σ i)⁻¹ ∨ r = s i * s j * (s j * s i)⁻¹ ∨
      r = σ i * s j * (s j * σ i)⁻¹ ∨ r = s i * σ j * (σ j * s i)⁻¹)} ∪
  {r | ∃ i j : Fin (n - 1), j.1 = i.1 + 1 ∧ (r = σ i * σ j * σ i * (σ j * σ i * σ j)⁻¹ ∨
    r = s i * s j * s i * (s j * s i * s j)⁻¹ ∨ r = σ i * σ j * s i * (s j * σ i * σ j)⁻¹ ∨
    r = s i * s j * σ i * (σ j * s i * s j)⁻¹)}

/-- The loop braid group `LB_n = (B_n * S_n) / (mixed relations)`, the motion group of the
`n`-component unlink in `S³`; `LB_0`, `LB_1` are trivial.
See more: Rowell–Wang, Mathematics of topological quantum computing, §7.4.2, unnumbered, prose.
Catalogue: qt-def-loop-braid-group. -/
abbrev LoopBraidGroup (n : ℕ) : Type := PresentedGroup (loopBraidRels n)
