import Canon.AlgebraicGeometry.AffineGrassmannian.Definition
import Canon.AlgebraicGeometry.Stack.BunG.Uniformization
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Localization.FractionRing

noncomputable section

open HopfAlgebra IsLocalRing

/-- `k[s] → k[z, z⁻¹]`, `s ↦ z⁻¹`: functions regular on `ℙ¹ ∖ 0` (`s = z⁻¹` the coordinate at
`∞`) as loops.
See more: ginzburg-perverse-loop-group, §5.7, prose (p. 59).
Catalogue: rt-con-complementary-subgroup-l-g-orbit-decomposition-gr. -/
def Polynomial.toLaurentInvAlg (k : Type*) [CommRing k] :
    Polynomial k →ₐ[k] LaurentPolynomial k :=
  LaurentPolynomial.invert.toAlgHom.comp Polynomial.toLaurentAlg

/-- `k[z, z⁻¹] → k((u))`, `z ↦ u⁻¹`, with `u = z⁻¹` the coordinate at `x = ∞ ∈ ℙ¹`: loops on the
unit circle as elements of `K_∞`.
See more: ginzburg-perverse-loop-group, §6.4, unnumbered.
Catalogue: rt-con-dense-imbedding-affine-grassmannian-m-genus-0. -/
def LaurentPolynomial.toLaurentSeriesAtInfinity (k : Type*) [CommRing k] :
    LaurentPolynomial k →ₐ[k] LaurentSeries k :=
  (LaurentPolynomial.toLaurentSeriesAlgHom k).comp LaurentPolynomial.invert.toAlgHom

namespace AlgebraicGeometry

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]

section AtPoint

variable (A : Type*) [CommRing A] [IsLocalRing A] [Algebra k A]

/-- The arc group `G(O_x)`, `O_x` the completion of the local ring `A = 𝒪_{X,x}` at its maximal
ideal (`≃ k[[t]]` at a smooth point of a curve).
See more: gaitsgory-seminar-notes-2009, §2.8, unnumbered.
Catalogue: rt-not-arc-group-loop-group-algebraic-group. -/
abbrev ArcGroup.atPoint := Points k H (AdicCompletion (maximalIdeal A) A)

/-- The loop group `G(K_x)`, `K_x` the fraction field of `O_x` (its total ring of fractions when
`O_x` is not a domain; `≃ k((t))` at a smooth point of a curve).
See more: gaitsgory-seminar-notes-2009, §2.8, unnumbered.
Catalogue: rt-not-arc-group-loop-group-algebraic-group. -/
abbrev LoopGroup.atPoint := Points k H (FractionRing (AdicCompletion (maximalIdeal A) A))

/-- The inclusion `G(O_x) ⊆ G(K_x)`, induced by `O_x → K_x`.
See more: gaitsgory-seminar-notes-2009, §2.8, unnumbered.
Catalogue: rt-not-arc-group-loop-group-algebraic-group. -/
def ArcGroup.toLoopGroupAtPoint : ArcGroup.atPoint k H A →* LoopGroup.atPoint k H A :=
  pointsMap k H (IsScalarTower.toAlgHom k _ _)

end AtPoint

variable {K : Type*} [CommRing K] [Algebra k K]

/-- The local Hecke stack `Hecke(G)^loc_x = G(O_x)\G(K_x)/G(O_x)` (its set of `k`-points), for
the local ring `O_x` given as a `k`-subalgebra of the local field `K_x`.
See more: gaitsgory-outline-gl2, §4.6.5, eq. (4.5).
Catalogue: rt-def-local-hecke-stack-double-coset-space. -/
abbrev AffineGrassmannian.LocalHecke (O : Subalgebra k K) :=
  DoubleCoset.Quotient ((pointsMap k H O.val).range : Set (Points k H K))
    (pointsMap k H O.val).range

/-- `G_out = G(k[X ∖ x]) ⊆ G(F_x)`, the image of `G(k[X ∖ x])` under `ι : k[X ∖ x] → F_x`.
See more: frenkel-lectures-langlands-cft, §9.2, eq. (9.4), p. 104.
Catalogue: rt-con-coordinate-independent-double-quotient-realization-bun-g-poi. -/
def BunG.outerGroup {B : Type*} [CommRing B] [Algebra k B] (ι : B →ₐ[k] K) :
    Subgroup (Points k H K) :=
  (pointsMap k H ι).range

/-- The uniformization `Bun_G = G_out\G(F_x)/G(O_x)` (its set of `k`-points), written without a
coordinate at `x`: `F_x`, its subring `O_x` and `ι : k[X ∖ x] → F_x` are given abstractly.
See more: frenkel-lectures-langlands-cft, §9.2, eq. (9.4), p. 104.
Catalogue: rt-con-coordinate-independent-double-quotient-realization-bun-g-poi. -/
abbrev BunG.DoubleQuotient {B : Type*} [CommRing B] [Algebra k B] (ι : B →ₐ[k] K)
    (O : Subalgebra k K) :=
  DoubleCoset.Quotient (BunG.outerGroup k H ι : Set (Points k H K)) (pointsMap k H O.val).range

namespace AffineGrassmannian

/-- Ginzburg's polynomial affine Grassmannian `Gr = LG/L⁺G`, `LG = G(k[z, z⁻¹])` the polynomial
loops and `L⁺G = G(k[z])` the loops extending over `z = 0`.
See more: ginzburg-perverse-loop-group, §5.7, prose (p. 59).
See more: ginzburg-perverse-loop-group, §6.4, unnumbered.
Catalogue: rt-con-complementary-subgroup-l-g-orbit-decomposition-gr. -/
abbrev PolynomialLoopQuotient :=
  Points k H (LaurentPolynomial k) ⧸ (pointsMap k H (Polynomial.toLaurentAlg (R := k))).range

/-- `L⁻G ⊆ LG`: the loops regular at `z = ∞` with value `1` there, the image in `G(k[z, z⁻¹])`
of the kernel of evaluation `G(k[z⁻¹]) → G(k)` at `z⁻¹ = 0`.
See more: ginzburg-perverse-loop-group, §5.7, prose (p. 59).
Catalogue: rt-con-complementary-subgroup-l-g-orbit-decomposition-gr. -/
def negativeLoopGroup : Subgroup (Points k H (LaurentPolynomial k)) :=
  (pointsMap k H (Polynomial.aeval (0 : k))).ker.map (pointsMap k H (Polynomial.toLaurentInvAlg k))

/-- The decomposition of `Gr = LG/L⁺G` into `L⁻G`-orbits: its set of cells.
See more: ginzburg-perverse-loop-group, §5.7, prose (p. 59).
Catalogue: rt-con-complementary-subgroup-l-g-orbit-decomposition-gr. -/
abbrev NegativeOrbits := MulAction.orbitRel.Quotient (negativeLoopGroup k H)
  (PolynomialLoopQuotient k H)

/-- `M = G(K_∞)/G(O_out)` for `X = ℙ¹`, `x = ∞`: `K_∞ = k((u))`, `u = z⁻¹`, and
`O_out = k[ℙ¹ ∖ ∞] = k[z] = k[u⁻¹] ⊆ K_∞`.
See more: ginzburg-perverse-loop-group, §6.4, unnumbered.
Catalogue: rt-con-dense-imbedding-affine-grassmannian-m-genus-0. -/
abbrev GenusZeroM := LoopGroup k H k ⧸ ((pointsMap k H (Polynomial.toLaurentAlg (R := k))).range.map
  (pointsMap k H (LaurentPolynomial.toLaurentSeriesAtInfinity k)))

/-- The imbedding `Gr = LG/L⁺G → M = G(K_∞)/G(O_out)` induced by `LG → G(K_∞)`, `z ↦ u⁻¹`.
See more: ginzburg-perverse-loop-group, §6.4, unnumbered.
Catalogue: rt-con-dense-imbedding-affine-grassmannian-m-genus-0. -/
def genusZeroEmbedding : PolynomialLoopQuotient k H → GenusZeroM k H :=
  Quotient.map' (pointsMap k H (LaurentPolynomial.toLaurentSeriesAtInfinity k)) fun _ _ h =>
    QuotientGroup.leftRel_apply.mpr <| by
      rw [← map_inv, ← map_mul]
      exact Subgroup.mem_map_of_mem _ (QuotientGroup.leftRel_apply.mp h)

variable {k H} {Conn : Type*} [MulAction (LoopGroup k H k) Conn]

/-- Monodromy-free opers `Op^mon-free(D×) ⊆ Op(D×) × Gr` (`k`-points): pairs `(α, g G(O))` with
`α` an oper and `g⁻¹ • α` regular on `D`, for a gauge action of `G(K)` on connection forms `Conn`
(`G = Ǧ`), the opers `Op` and the regular forms `Reg` (`ǧ ⊗ ω_D`) given as subsets.
See more: glc-ii-kac-moody-fle, §3.2.7, eq. (3.5).
Catalogue: rt-con-explicit-presentation-monodromy-free-opers-via-affine-grassm. -/
def monodromyFreeOpers (Op Reg : Set Conn) : Set (Conn × AffineGrassmannian k H k) :=
  {p | p.1 ∈ Op ∧ ∃ g : LoopGroup k H k,
    (QuotientGroup.mk g : AffineGrassmannian k H k) = p.2 ∧ g⁻¹ • p.1 ∈ Reg}

end AffineGrassmannian

end AlgebraicGeometry

/-- The cone `C = G·(k e) ⊆ V` of vectors `G`-conjugate to a multiple of `e`: for `V = 𝔤 ⊗ t⁻¹`
with the adjoint action and `e` spanning `𝔤_{α_max}`, the cone of `Orb_χ`, `χ = α_max^∨`.
See more: beilinson-drinfeld-hitchin, §4.5.12, unnumbered.
Catalogue: rt-con-cone-model-minuscule-type-orbit-orb. -/
def Representation.lineOrbitCone {F G V : Type*} [CommSemiring F] [Monoid G] [AddCommMonoid V]
    [Module F V] (ρ : Representation F G V) (e : V) : Set V :=
  {v | ∃ (g : G) (c : F), v = ρ g (c • e)}

open scoped LinearAlgebra.Projectivization in
/-- The projective closure `C̄ ⊆ V̄ = ℙ(V ⊕ k)` of a closed cone `C ⊆ V` (`V` the chart
`v ↦ [v : 1]`): the lines through `(v, a)` with `v ∈ C`, the points `[v : 0]` at infinity included.
See more: beilinson-drinfeld-hitchin, §4.5.12, unnumbered.
Catalogue: rt-con-cone-model-minuscule-type-orbit-orb. -/
def Projectivization.coneClosure {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (C : Set V) : Set (ℙ F (V × F)) :=
  {p | ∃ v ∈ C, ∃ (a : F) (h : (v, a) ≠ 0), p = Projectivization.mk F (v, a) h}

open scoped LinearAlgebra.Projectivization in
/-- The action of `V^*` on `V̄ = ℙ(V ⊕ k)` fixing `0 = [0 : 1]`: `φ ∈ V^*` acts by the shear
`(v, a) ↦ (v, a + φ v)` of `V ⊕ k`, which preserves every line through `0`.
See more: beilinson-drinfeld-hitchin, §4.5.12, unnumbered.
Catalogue: rt-con-cone-model-minuscule-type-orbit-orb. -/
def Projectivization.dualShear {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (φ : Module.Dual F V) : ℙ F (V × F) → ℙ F (V × F) :=
  Projectivization.map ((LinearMap.fst F V F).prod (LinearMap.snd F V F + φ ∘ₗ LinearMap.fst F V F))
    fun x y h => by
      have h1 : x.1 = y.1 := (congrArg Prod.fst h :)
      have h2 := congrArg Prod.snd h
      change x.2 + φ x.1 = y.2 + φ y.1 at h2
      rw [h1] at h2
      exact Prod.ext h1 (add_right_cancel h2)
