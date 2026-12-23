import Canon.AlgebraicGeometry.AffineGrassmannian.Definition
import Canon.AlgebraicGeometry.AffineGrassmannian.Stratification
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.RingTheory.Polynomial.Chebyshev

noncomputable section

open CategoryTheory HopfAlgebra
open scoped MatrixGroups

namespace AlgebraicGeometry

section Cells

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]

/-- The Schubert cell `Y_w = N⁺ · w ⊆ X = G(K)/I` of `w ∈ G(K)` (a lift of an element of
`W_aff`): the orbit of `wI` under `N⁺ = I₀`, the pro-unipotent radical of the Iwahori `I`
(`U`, `B` the unipotent radical and Borel of `G(k)`, so `I = I_B`).
See more: beilinson-drinfeld-hitchin, §7.15.14.
Catalogue: rt-con-schubert-stratification-x-canonical-trivialization-d-cells. -/
def PartialAffineFlag.schubertCell (U B : Subgroup (Points k H k)) (w : LoopGroup k H k) :
    Set (PartialAffineFlag k H B) :=
  Set.range fun g : ArcGroup.proUnipotentIwahori k H U =>
    (QuotientGroup.mk (ArcGroup.toLoopGroup k H k g * w) : PartialAffineFlag k H B)

/-- The `N⁺`-orbit of `wI₀` in the `H`-torsor `X† = G(K)/I₀` over `X`. It lies over `Y_w` and
gives the section of `X†|_{Y_w}` that trivialises the tdo `D_χ` on `Y_w`.
See more: beilinson-drinfeld-hitchin, §7.15.14.
Catalogue: rt-con-schubert-stratification-x-canonical-trivialization-d-cells. -/
def ExtendedAffineFlag.schubertCellLift (U : Subgroup (Points k H k)) (w : LoopGroup k H k) :
    Set (ExtendedAffineFlag k H U) :=
  Set.range fun g : ArcGroup.proUnipotentIwahori k H U =>
    (QuotientGroup.mk (ArcGroup.toLoopGroup k H k g * w) : ExtendedAffineFlag k H U)

end Cells

namespace AffineGrassmannian

section PGLTwo

variable (k : Type*) [Field k]

/-- The affine Grassmannian of `PGL₂` on `k`-points: `PGL₂(k((t)))/PGL₂(k[[t]])`, left cosets
of the image of `PGL₂(k[[t]])`.
See more: frenkel-lectures-langlands-cft, §5.5, p. 62-63, prose, unnumbered.
Catalogue: rt-con-pgl-2-t-orbits-gr-n-affine-grassmannian-pgl-2. -/
abbrev PGLTwo :=
  PGL(2, LaurentSeries k) ⧸
    (Matrix.ProjGenLinGroup.map (n := Fin 2) (HahnSeries.ofPowerSeries ℤ k)).range

/-- `diag(t^m, 1) ∈ GL₂(k((t)))`; its image in `PGL₂` is the coweight `m` of `PGL₂` at `t`.
See more: frenkel-lectures-langlands-cft, §5.5, p. 62-63, prose, unnumbered.
Catalogue: rt-con-pgl-2-t-orbits-gr-n-affine-grassmannian-pgl-2. -/
def PGLTwo.diagTPow (m : ℤ) : GL (Fin 2) (LaurentSeries k) :=
  ⟨!![HahnSeries.single m 1, 0; 0, 1], !![HahnSeries.single (-m) 1, 0; 0, 1],
    by simp only [Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons,
      Matrix.head_cons, Matrix.smul_cons, smul_eq_mul, HahnSeries.single_mul_single,
      add_neg_cancel, mul_one, HahnSeries.single_zero_one, mul_zero, Matrix.smul_empty,
      Matrix.tail_cons, zero_smul, Matrix.empty_vecMul, add_zero, one_smul, zero_add,
      Matrix.empty_mul, Equiv.symm_apply_apply, Matrix.one_fin_two],
    by simp only [Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons,
      Matrix.head_cons, Matrix.smul_cons, smul_eq_mul, HahnSeries.single_mul_single,
      neg_add_cancel, mul_one, HahnSeries.single_zero_one, mul_zero, Matrix.smul_empty,
      Matrix.tail_cons, zero_smul, Matrix.empty_vecMul, add_zero, one_smul, zero_add,
      Matrix.empty_mul, Equiv.symm_apply_apply, Matrix.one_fin_two]⟩

/-- The `PGL₂[[t]]`-orbit `Gr_n = PGL₂[[t]] · diag(t^n, 1) · PGL₂[[t]]`, `n ∈ ℤ_+` a dominant
weight of the dual group `SL₂`.
See more: frenkel-lectures-langlands-cft, §5.5, p. 62-63, prose, unnumbered.
Catalogue: rt-con-pgl-2-t-orbits-gr-n-affine-grassmannian-pgl-2. -/
def PGLTwo.orbit (n : ℕ) : Set (PGLTwo k) :=
  Set.range fun g : PGL(2, PowerSeries k) =>
    (QuotientGroup.mk (Matrix.ProjGenLinGroup.map (HahnSeries.ofPowerSeries ℤ k) g *
      Matrix.ProjGenLinGroup.mk (PGLTwo.diagTPow k n)) : PGLTwo k)

/-- The Schubert variety `Ḡr_n = ⋃ Gr_m` over `m ∈ ℤ_+` with `n - m` a sum of positive coroots
of `PGL₂` (the positive coroot is `2` in the coweight lattice `ℤ`).
See more: frenkel-lectures-langlands-cft, §5.5, p. 63, prose, unnumbered.
Catalogue: rt-con-n-orbits-s-m-pgl-2-affine-grassmannian-stratification-r-n. -/
def PGLTwo.schubertVariety (n : ℕ) : Set (PGLTwo k) :=
  ⋃ (m : ℕ) (_ : (n : ℤ) - m ∈ AddSubmonoid.closure ({2} : Set ℤ)), PGLTwo.orbit k m

/-- The `N((t))`-orbit `S_m = N((t)) · diag(t^m, 1) · PGL₂[[t]]`, `N` the upper unipotent
matrices `[[1, a], [0, 1]]`, `a ∈ k((t))`. The strata of `Ḡr_n` are `Ḡr_n ∩ S_m`.
See more: frenkel-lectures-langlands-cft, §5.5, p. 63, prose, unnumbered.
Catalogue: rt-con-n-orbits-s-m-pgl-2-affine-grassmannian-stratification-r-n. -/
def PGLTwo.semiInfiniteOrbit (m : ℤ) : Set (PGLTwo k) :=
  Set.range fun a : LaurentSeries k =>
    (QuotientGroup.mk (Matrix.ProjGenLinGroup.mk
      (Matrix.GeneralLinearGroup.upperRightHom a * PGLTwo.diagTPow k m)) : PGLTwo k)

end PGLTwo

end AffineGrassmannian

end AlgebraicGeometry

/-- The morphism `p : b⁻ × N⁺ → 𝔤`, `p(x, g) = g x g⁻¹`, for `G` acting on `𝔤` by the adjoint
action, on points.
See more: frenkel-langlands-loop-groups, §7.1.1, p. 199, formula (7.1-4).
Catalogue: rt-con-morphism-p-b-n-g. -/
def MulAction.borelUnipotentMap {G 𝔤 : Type*} [Group G] [MulAction G 𝔤] (bm : Set 𝔤)
    (Np : Subgroup G) : bm × Np → 𝔤 :=
  fun p => (p.2 : G) • (p.1 : 𝔤)

/-- `N(K)^{G(O)_n}`: the preimage in `G` of the closure of the `N`-orbit of `1` in `G/G(O)_n`.
The topology on `G/G(O)_n` is a parameter.
See more: raskin-w-algebras-whittaker, §2.12, unnumbered.
Catalogue: rt-con-ind-proper-compactification-n-g-n-compactified-action-map. -/
def QuotientGroup.orbitClosurePreimage {G : Type*} [Group G] (N Kn : Subgroup G)
    [TopologicalSpace (G ⧸ Kn)] : Set G :=
  QuotientGroup.mk ⁻¹' closure (Set.range fun x : N => (QuotientGroup.mk (x : G) : G ⧸ Kn))

/-- The balanced product `S ×^{K_n} X`: pairs `(g, x)` with `g ∈ S ⊆ G`, `x ∈ X`, modulo
`(g, x) ~ (g h⁻¹, h x)` for `h ∈ K_n`.
See more: raskin-w-algebras-whittaker, §2.12, unnumbered.
Catalogue: rt-con-ind-proper-compactification-n-g-n-compactified-action-map. -/
def MulAction.BalancedProduct {G : Type*} [Group G] (S : Set G) (Kn : Subgroup G) (X : Type*)
    [MulAction G X] : Type _ :=
  Quot fun p q : S × X => ∃ h : Kn, (q.1 : G) = p.1 * (h : G)⁻¹ ∧ q.2 = (h : G) • p.2

/-- The compactified action map `act : N(K)^{G(O)_n} ×^{G(O)_n} X → X`, `[g, x] ↦ g x` (for
`S = N(K)^{G(O)_n}`).
See more: raskin-w-algebras-whittaker, §2.12, unnumbered.
Catalogue: rt-con-ind-proper-compactification-n-g-n-compactified-action-map. -/
def MulAction.BalancedProduct.act {G : Type*} [Group G] {S : Set G} {Kn : Subgroup G}
    {X : Type*} [MulAction G X] : MulAction.BalancedProduct S Kn X → X :=
  Quot.lift (fun p => (p.1 : G) • p.2) fun p q ⟨h, h1, h2⟩ => by
    rw [h1, h2, mul_smul, inv_smul_smul]

/-- The subring `O ⊆ k` of `ℤ`-linear combinations of `n`-th roots of `1` (`n ≥ 1`).
See more: lusztig-hecke-unequal-parameters, §16.1, unnumbered.
Catalogue: rt-def-ring-o-z-linear-combinations-n-th-roots-unity. -/
def Subring.rootsOfUnityClosure (k : Type*) [CommRing k] (n : ℕ) [NeZero n] : Subring k :=
  Subring.closure {x : k | x ^ n = 1}

/-- The basis element `b_j ∈ R = ℤ[X]` (`X = b_1`), the class of the `(j + 1)`-dimensional
irreducible representation of `SL₂(ℂ)`: the Chebyshev polynomial `S_j`.
See more: lusztig-hecke-unequal-parameters, §18.5, unnumbered.
Catalogue: rt-con-representation-ring-sl2. -/
def Polynomial.slTwoRepBasis (j : ℕ) : Polynomial ℤ :=
  Polynomial.Chebyshev.S ℤ j

/-- `R' ⊆ R`, the subgroup generated by the `b_j` with `j` even.
See more: lusztig-hecke-unequal-parameters, §18.6, unnumbered.
Catalogue: rt-con-representation-ring-pgl2. -/
def Polynomial.pglTwoRepRing : AddSubgroup (Polynomial ℤ) :=
  AddSubgroup.closure (Set.range fun j : ℕ => Polynomial.slTwoRepBasis (2 * j))
