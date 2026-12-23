import Canon.AlgebraicGeometry.Group.Reductive
import Mathlib.Algebra.Polynomial.Laurent

universe u

open CategoryTheory LaurentPolynomial TensorProduct

noncomputable section

namespace AlgebraicGroup

variable {k : Type u} [Field k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  (μ : AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶ G)
  (R : CommAlgCat.{u} k)

/-- The adjoint orbit map of `µ` on `G(R)`: `g ↦ µ(t) g µ(t)⁻¹ ∈ G(R[t, t⁻¹])`, at the universal
point `t = 1 ⊗ T ∈ 𝔾_m(R[t, t⁻¹])`; by Yoneda this is the morphism `𝔾_{m,R} → G_R`,
`t ↦ ad(µ(t)) g`.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §2.1, unnumbered, p. 10.
Catalogue: nt-def-opposite-parabolic-subgroups. -/
def cocharacterConj : G.obj R →* G.obj (CommAlgCat.of k R[T;T⁻¹]) :=
  (MulAut.conj ((μ.app (CommAlgCat.of k R[T;T⁻¹])).hom
      (Units.map (Algebra.TensorProduct.includeRight (R := k) (A := k)
        (B := R[T;T⁻¹])).toMonoidHom (isUnit_T 1).unit))).toMonoidHom.comp
    (G.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R R[T;T⁻¹]))).hom

/-- The parabolic `P_µ = {g ∈ G | lim_{t → 0} ad(µ(t)) g exists}`: the `g ∈ G(R)` whose orbit map
`t ↦ µ(t) g µ(t)⁻¹` extends from `𝔾_{m,R}` to `𝔸¹_R`, i.e. comes from a point of `G(R[t])`.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §2.1, unnumbered, p. 10.
Catalogue: nt-def-opposite-parabolic-subgroups. -/
def cocharacterParabolic : Subgroup (G.obj R) :=
  (G.map (CommAlgCat.ofHom ((Polynomial.toLaurentAlg (R := R)).restrictScalars k))).hom.range.comap
    (cocharacterConj μ R)

/-- The opposite parabolic `P_µ^std = {g ∈ G | lim_{t → ∞} ad(µ(t)) g exists}`: the orbit map
extends over `t = ∞`, i.e. comes from a point of `G(R[t⁻¹])` (`R[s] → R[t, t⁻¹]`, `s ↦ t⁻¹`).
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §2.1, unnumbered, p. 10.
Catalogue: nt-def-opposite-parabolic-subgroups. -/
def cocharacterParabolicStd : Subgroup (G.obj R) :=
  (G.map (CommAlgCat.ofHom (((LaurentPolynomial.invert (R := R)).toAlgHom.comp
      (Polynomial.toLaurentAlg (R := R))).restrictScalars k))).hom.range.comap
    (cocharacterConj μ R)

/-- The Levi subgroup `M_µ = Cent_G(µ)`: the `g ∈ G(R)` whose image in `G(S)` commutes with `µ(t)`
for every `R`-algebra `S` and every `t ∈ 𝔾_m(S)`; it is the common Levi component of
`P_µ^std` and `P_µ`.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §2.1, unnumbered, p. 10.
Catalogue: nt-def-levi-subgroup-2. -/
def cocharacterLevi : Subgroup (G.obj R) where
  carrier := {g | ∀ (S : CommAlgCat.{u} k) (f : R ⟶ S) (t : (k ⊗[k] S)ˣ),
    Commute ((G.map f).hom g) ((μ.app S).hom t)}
  one_mem' S f t := by rw [map_one]; exact Commute.one_left _
  mul_mem' ha hb S f t := by rw [map_mul]; exact (ha S f t).mul_left (hb S f t)
  inv_mem' ha S f t := by rw [map_inv]; exact (ha S f t).inv_left

end AlgebraicGroup

namespace AlgebraicTorus.SplitTorusRep

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (ρ : SplitTorusRep k ℤ V)

/-- The ascending filtration `Fil_•(µ)` attached to a cocharacter: for the `𝔾_m`-module
`ρ = ρ_V ∘ µ`, `Fil_m(µ) = ⊕_{n ≥ -m} V_n` is the sum of the subspaces on which `µ` acts through
weights `≥ -m` (types `(p', q')` with `p' ≤ m`); it is stabilised by `P_µ`.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §3.4, unnumbered (statement continues onto the next page), p. 30.
Catalogue: nt-def-filtration-associated-to-a-cocharacter. -/
def ascendingFiltration (m : ℤ) : Submodule k V :=
  ⨆ (n : ℤ) (_ : -m ≤ n), ρ.weightSpace n

/-- The descending filtration `Fil^•(µ)` induced by the Hodge cocharacter: for the `𝔾_m`-module
`ρ = ρ_V ∘ µ`, `Fil^p(µ) = ⊕_{n ≤ -p} V_n`, the sum of the subspaces of type `(p', q')` with
`p' ≥ p` (`µ(z) = z^{-p'}` there); it is stabilised by `P_µ^std`. The opposite, ascending
filtration `Fil_p(µ)` (types `p' ≤ p`) is `ascendingFiltration ρ p`.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §2.1, unnumbered, p. 10.
Catalogue: nt-con-filtration-on-repc-g-induced-by-the-hodge-cocharacter. -/
def descendingFiltration (p : ℤ) : Submodule k V :=
  ⨆ (n : ℤ) (_ : n ≤ -p), ρ.weightSpace n

end AlgebraicTorus.SplitTorusRep
