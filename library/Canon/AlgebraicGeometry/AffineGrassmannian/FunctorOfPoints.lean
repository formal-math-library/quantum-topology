import Canon.AlgebraicGeometry.AffineGrassmannian.LoopRotation
import Canon.AlgebraicGeometry.Stack.BunG.VectorBundle
import Mathlib.Algebra.Module.Projective
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.RingTheory.FiniteType
import Mathlib.Topology.Algebra.RestrictedProduct.Basic

noncomputable section

universe u

open CategoryTheory Limits TensorProduct

/-- A representation of `G = Spec H` on `k^d`: matrix coefficients `c_{ij}` with
`Δ c_{ij} = ∑_l c_{il} ⊗ c_{lj}` and `ε c_{ij} = δ_{ij}`.
See more: zhu-intro-affine-grassmannians, Remark 2.1.7.
See more: mirkovic-vilonen-geometric-satake, §12, equations (12.11a)-(12.11c).
Catalogue: rt-def-scheme-theoretic-variant-gr. -/
structure Bialgebra.MatrixCoefficients (k H : Type*) [CommRing k] [CommRing H] [Bialgebra k H]
    (d : ℕ) where
  /-- The coefficients `c_{ij}`. -/
  coeff : Matrix (Fin d) (Fin d) H
  comul_coeff : ∀ i j, Coalgebra.comul (R := k) (coeff i j) = ∑ l, coeff i l ⊗ₜ[k] coeff l j
  counit_coeff : ∀ i j, Coalgebra.counit (R := k) (coeff i j) = if i = j then 1 else 0

namespace LaurentSeries

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The lattice `t^m Λ₀ = t^m R[[t]]^n ⊆ R((t))^n`: vectors with no coefficient below `t^m`.
See more: zhu-intro-affine-grassmannians, §1.1, proof of Theorem 1.1.3.
Catalogue: rt-con-bounded-sub-affine-grassmannian-gr. -/
def standardLattice (m : ℤ) : Submodule R (Fin n → LaurentSeries R) where
  carrier := {v | ∀ i, ∀ j < m, (v i).coeff j = 0}
  add_mem' ha hb i j hj := by simp only [Pi.add_apply, HahnSeries.coeff_add, ha i j hj, hb i j hj,
    add_zero]
  zero_mem' i j _ := by simp only [Pi.zero_apply, HahnSeries.coeff_zero]
  smul_mem' c v hv i j hj := by simp only [Pi.smul_apply, HahnSeries.coeff_smul, hv i j hj,
    smul_zero]

/-- The band `{Λ | t^N Λ₀ ⊆ Λ ⊆ t^{-N} Λ₀}` of submodules of `R((t))^n`.
See more: zhu-intro-affine-grassmannians, §1.1, proof of Theorem 1.1.3.
Catalogue: rt-con-bounded-sub-affine-grassmannian-gr. -/
def latticeBand (N : ℕ) : Set (Submodule R (Fin n → LaurentSeries R)) :=
  {Λ | standardLattice R n N ≤ Λ ∧ Λ ≤ standardLattice R n (-N)}

/-- Lusztig's `X_N = {L ∈ X | t^N L₀ ⊆ L ⊆ t^{-N} L₀}` for a set `X` of lattices in `R((t))^n`
(Lusztig: `X` the self-dual orders in `𝔤((t))`, `L₀ = 𝔤[[t]]` in a basis of `𝔤`).
See more: lusztig-asterisque-101-q-analog, §11, unnumbered (p. 227–228, prose).
Catalogue: rt-con-exhausting-filtration-x-n-x. -/
def latticeFiltration (X : Set (Submodule R (Fin n → LaurentSeries R))) (N : ℕ) :
    Set (Submodule R (Fin n → LaurentSeries R)) :=
  {L | L ∈ X ∧ standardLattice R n N ≤ L ∧ L ≤ standardLattice R n (-N)}

end LaurentSeries

namespace AlgebraicGeometry

open LaurentSeries HopfAlgebra

/-- `Gr_{GL_n}(R)`: lattices `Λ ⊆ R((t))^n`, i.e. `t`-stable `R`-submodules with
`t^N Λ₀ ⊆ Λ ⊆ t^{-N} Λ₀` and `t^{-N} Λ₀ / Λ` projective over `R`, for some `N`.
See more: zhu-intro-affine-grassmannians, §1.1, proof of Theorem 1.1.3.
Catalogue: rt-con-bounded-sub-affine-grassmannian-gr. -/
structure LatticeGrassmannian (R : Type*) [CommRing R] (n : ℕ) where
  /-- The lattice `Λ`. -/
  carrier : Submodule R (Fin n → LaurentSeries R)
  t_mem : ∀ v ∈ carrier, (fun i => (HahnSeries.single 1 1 : LaurentSeries R) * v i) ∈ carrier
  exists_band : ∃ N : ℕ, carrier ∈ latticeBand R n N ∧ Module.Projective R
    (standardLattice R n (-N) ⧸ carrier.comap (standardLattice R n (-N)).subtype)

/-- The bounded piece `Gr^{(N)}(R) = {Λ | t^N Λ₀ ⊆ Λ ⊆ t^{-N} Λ₀}` of `Gr_{GL_n}(R)`.
See more: zhu-intro-affine-grassmannians, §1.1, proof of Theorem 1.1.3.
Catalogue: rt-con-bounded-sub-affine-grassmannian-gr. -/
def LatticeGrassmannian.bounded (R : Type*) [CommRing R] (n N : ℕ) :
    Set (LatticeGrassmannian R n) :=
  {Λ | Λ.carrier ∈ latticeBand R n N}

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]

/-- The constant-support part of `Gr(G)_X(∞)(R)`: families `(x ↦ [g_x])` of points of the local
Grassmannians `G((R ⊗ κ_x)((t)))/G((R ⊗ κ_x)[[t]])` at the closed points `x ∈ P` of `X` (residue
fields `κ_x`, local parameters chosen), almost all at the base point, i.e. modifications at finitely
many fixed closed points. At `R = k` this is the whole set `G(A)/G(O)`; for general `R` it is not
`Gr(G)_X(∞)(R)` (points whose modification locus moves with `R` are missing).
See more: fgkv-geometric-whittaker, §7.2, unnumbered.
Catalogue: rt-def-set-gr-x-g-g-functor-points. -/
abbrev AdelicAffineGrassmannian {P : Type*} (κ : P → Type*) [∀ x, CommRing (κ x)]
    [∀ x, Algebra k (κ x)] (R : Type*) [CommRing R] [Algebra k R] :=
  RestrictedProduct (fun x => AffineGrassmannian k H (R ⊗[k] κ x))
    (fun x => {QuotientGroup.mk (1 : LoopGroup k H (R ⊗[k] κ x))}) Filter.cofinite

/-- `Gr'_{≤μ}(R) ⊆ Gr_G(R)`: cosets `g G(O)` with
`ρ_χ(g)⁻¹(V_χ ⊗ R[[t]]) ⊆ t^{-⟨χ,μ⟩} V_χ ⊗ R[[t]]`, i.e. `β⁻¹(V_χ ⊗ R[[t]]) ⊆ t^{-⟨χ,μ⟩} V_{χ,E}`,
for every representation `V_χ` of the family (highest weight `wt χ`): every coefficient
`g⁻¹(c_{ij})` has order `≥ -⟨wt χ, μ⟩`. This uses an orientation which, as we read it, differs from that of the source: Remark 2.1.7
as written, `β(V_{χ,E}) ⊆ t^{-⟨χ,μ⟩}(V_χ ⊗ R[[t]])` with `β = g` (Zhu's `A ↦ (E⁰, A)`, proof of
Prop. 1.3.6), cuts out `Gr'_{≤-w₀μ}` (for `𝔾_m` and `μ = 1` it excludes `t^μ`); the condition here
is Zhu's own orientation in the §5 formula for `S_{≤λ}`. It does not depend on the representative
`g`, as `ρ_χ(h⁻¹)` preserves `V_χ ⊗ R[[t]]` for `h ∈ G(O)`.
See more: zhu-intro-affine-grassmannians, Remark 2.1.7.
Catalogue: rt-def-scheme-theoretic-variant-gr. -/
def AffineGrassmannian.schemeTheoreticSchubert {W Λ : Type*} [AddCommGroup Λ] {d : W → ℕ}
    (V : ∀ χ, Bialgebra.MatrixCoefficients k H (d χ)) (wt : W → Λ) (μ : Λ →+ ℤ) (R : Type*)
    [CommRing R] [Algebra k R] : Set (AffineGrassmannian k H R) :=
  {x | ∃ g : LoopGroup k H R, QuotientGroup.mk g = x ∧ ∀ χ i j,
    ((g⁻¹ : LoopGroup k H R) : WithConv (H →ₐ[k] LaurentSeries R)).ofConv ((V χ).coeff i j) ∈
      orderGE R (-μ (wt χ))}

/-- A finite-type quotient `G~*κ = Spec H*` of `G~κ = Spec H` approximating it: a Hopf subalgebra
`H* ⊆ H` (12.11a) finitely generated, (12.11b) containing the coefficients of every irreducible
representation `V_w` of the family, (12.11c) with `H*/nil → H/nil` onto (`(G~*κ)_red = (G~κ)_red`).
See more: mirkovic-vilonen-geometric-satake, §12, equations (12.11a)-(12.11c).
Catalogue: rt-con-finite-type-quotients-g-approximating-g. -/
structure _root_.HopfAlgebra.FiniteTypeApproximation {W : Type*} {d : W → ℕ}
    (V : ∀ w, Bialgebra.MatrixCoefficients k H (d w)) where
  /-- The coordinate ring `H*` of the quotient. -/
  carrier : Subalgebra k H
  comul_mem : ∀ a ∈ carrier, Coalgebra.comul (R := k) a ∈
    Submodule.span k (Set.image2 (fun x y => x ⊗ₜ[k] y) (carrier : Set H) carrier)
  antipode_mem : ∀ a ∈ carrier, HopfAlgebra.antipode k a ∈ carrier
  fg : carrier.FG
  coeff_mem : ∀ w i j, (V w).coeff i j ∈ carrier
  exists_nilpotent_sub : ∀ h : H, ∃ a ∈ carrier, IsNilpotent (h - a)

variable {X S : Scheme.{u}} (p : X ⟶ S)

/-- `Gr^+_X(∞)(T)`: a rank-`n` bundle `L` on `X_T` with `t : O^n → L` injective on every fibre
`X_s`, `s ∈ T` (so `coker t` is `T`-flat: a point of `Quot^m_{O^n/X}`).
See more: fgkv-geometric-whittaker, §7.2, unnumbered.
Catalogue: rt-def-scheme-gr-x-based-maps-rank-n-bundles. -/
structure BasedEmbedding (n : ℕ) (T : Over S) where
  /-- The bundle `L`. -/
  L : ((Over.pullback p).obj T).left.Modules
  isLocallyFreeOfRank : L.IsLocallyFreeOfRank n
  /-- The embedding `t : O^n → L`. -/
  t : SheafOfModules.free (R := ((Over.pullback p).obj T).left.ringCatSheaf) (ULift.{u} (Fin n)) ⟶ L
  mono_fibre : ∀ s : T.left, Mono ((Scheme.Modules.pullback ((Over.pullback p).map (Over.homMk
    (U := Over.mk (T.left.fromSpecResidueField s ≫ T.hom)) (T.left.fromSpecResidueField s)
      rfl)).left).map t)

/-- The graph `T → X_T` of a section `x : T → X` over `S`.
See more: fgkv-geometric-whittaker, §7.2, unnumbered.
Catalogue: rt-def-scheme-gr-x-k-pointed-based-maps. -/
def BasedEmbedding.graph {T : Over S} (x : {x : T.left ⟶ X // x ≫ p = T.hom}) :
    T.left ⟶ ((Over.pullback p).obj T).left :=
  pullback.lift (𝟙 T.left) x.1 (by rw [Category.id_comp, x.2])

/-- `Gr^+_X(k)(T)`: `k` sections `x_i : T → X` with pairwise disjoint graphs (a split point of
`X^{(k),rss}`) and `(L, t) ∈ Gr^+_X(∞)(T)` with `t` an isomorphism off the graphs.
See more: fgkv-geometric-whittaker, §7.2, unnumbered.
Catalogue: rt-def-scheme-gr-x-k-pointed-based-maps. -/
structure PointedBasedEmbedding (n k : ℕ) (T : Over S) extends BasedEmbedding p n T where
  /-- The unordered points `{x_1, …, x_k}`. -/
  points : Finset {x : T.left ⟶ X // x ≫ p = T.hom}
  card_points : points.card = k
  disjoint : ∀ x ∈ points, ∀ y ∈ points, x ≠ y → ∀ s,
    BasedEmbedding.graph p x s ≠ BasedEmbedding.graph p y s
  isIso_off : ∀ U : ((Over.pullback p).obj T).left.Opens,
    (∀ x ∈ points, ∀ s, BasedEmbedding.graph p x s ∉ U) →
      IsIso ((Scheme.Modules.pullback U.ι).map t)

/-- The ideal `I_{Δ_T} · I_x^n` of the divisor `Δ + n x ⊆ X_T`, for `Δ ⊆ X` and `x : T → X`.
See more: beilinson-drinfeld-hitchin, §2.8.6, unnumbered.
Catalogue: rt-def-stacks-m-n-scheme-m. -/
def Bun.divisorIdeal (Δ : X.IdealSheafData) {T : Over S} (x : {x : T.left ⟶ X // x ≫ p = T.hom})
    (n : ℕ) : ((Over.pullback p).obj T).left.IdealSheafData :=
  @id ((Over.pullback p).obj T).left.IdealSheafData
    (pullback.snd Δ.subschemeι (pullback.snd T.hom p)).ker * (BasedEmbedding.graph p x).ker ^ n

variable (𝒢 : Over X) [GrpObj 𝒢] (Δ : X.IdealSheafData)

/-- `M_{Δ,n}(T)`: a point `x : T → X`, a `𝒢`-bundle `P` on `X_T`, a trivialisation of `P` on
`Δ + n x`.
See more: beilinson-drinfeld-hitchin, §2.8.6, unnumbered.
Catalogue: rt-def-stacks-m-n-scheme-m. -/
structure Bun.DivisorTrivialization (n : ℕ) where
  /-- The bundle `(T, P)`. -/
  toBun : Bun p 𝒢
  /-- The point `x`. -/
  x : {x : toBun.base.left ⟶ X // x ≫ p = toBun.base.hom}
  /-- The trivialisation: a section of `P` over `Δ + n x`. -/
  triv : (divisorIdeal p Δ x n).subscheme ⟶ toBun.torsor.tot.left
  triv_proj : triv ≫ toBun.torsor.proj.left = (divisorIdeal p Δ x n).subschemeι

/-- `M_Δ(T) = lim_n M_{Δ,n}(T)`: compatible trivialisations on all `Δ + n x`.
See more: beilinson-drinfeld-hitchin, §2.8.6, unnumbered.
Catalogue: rt-def-stacks-m-n-scheme-m. -/
structure Bun.FormalTrivialization where
  /-- The bundle `(T, P)`. -/
  toBun : Bun p 𝒢
  /-- The point `x`. -/
  x : {x : toBun.base.left ⟶ X // x ≫ p = toBun.base.hom}
  /-- The trivialisations: a section of `P` over each `Δ + n x`. -/
  triv : ∀ n, (divisorIdeal p Δ x n).subscheme ⟶ toBun.torsor.tot.left
  triv_proj : ∀ n, triv n ≫ toBun.torsor.proj.left = (divisorIdeal p Δ x n).subschemeι
  triv_compat : ∀ n, Scheme.IdealSheafData.inclusion (Scheme.IdealSheafData.le_def.2 fun U => by
    simp only [divisorIdeal, Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_pow,
      Pi.mul_apply, Pi.pow_apply]; exact Ideal.mul_mono_right (Ideal.pow_le_pow_right
        (by omega))) ≫ triv (n + 1) = triv n

end AlgebraicGeometry
