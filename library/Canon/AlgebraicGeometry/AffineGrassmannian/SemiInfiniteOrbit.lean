import Canon.AlgebraicGeometry.AffineGrassmannian.Definition
import Canon.AlgebraicGeometry.AffineGrassmannian.Stratification
import Canon.AlgebraicGeometry.Group.Torsor.Connection

noncomputable section

universe u

open CategoryTheory HopfAlgebra

namespace AlgebraicGeometry.Prestack

/-- The kinds of covers `Spec R' → Spec R` for local triviality of torsors.
See more: zhu-intro-affine-grassmannians, §0.3.3, prose.
Catalogue: rt-def-locally-trivial-torsor. -/
inductive CoverKind
  /-- Faithfully flat and of finite presentation. -/
  | fppf
  /-- Faithfully flat and étale. -/
  | etale
  /-- A finite Zariski cover by principal opens. -/
  | zariski

/-- `φ : R → R'` is a cover of kind `τ`: fppf (faithfully flat, finitely presented), étale
(faithfully flat, étale), or Zariski (`R' ≅ ∏ᵢ R_{fᵢ}` over `R` for finitely many `fᵢ` generating
the unit ideal).
See more: zhu-intro-affine-grassmannians, §0.3.3, prose.
Catalogue: rt-def-locally-trivial-torsor. -/
def CoverKind.IsCover {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') :
    CoverKind → Prop
  | fppf => φ.FaithfullyFlat ∧ φ.FinitePresentation
  | etale => φ.FaithfullyFlat ∧ φ.Etale
  | zariski => ∃ (n : ℕ) (f : Fin n → R), Ideal.span (Set.range f) = ⊤ ∧
      ∃ e : R' ≃+* (∀ i, Localization.Away (f i)), ∀ r, e (φ r) = fun _ => algebraMap R _ r

variable {k : Type u} [CommRing k]

/-- A `G`-torsor `π : E → X` is `τ`-locally trivial: for every `x ∈ X(R)` the chart `R → R'`
trivialising `E` over `x` can be chosen to be a cover of kind `τ`.
See more: zhu-intro-affine-grassmannians, §0.3.3, prose.
Catalogue: rt-def-locally-trivial-torsor. -/
def IsLocallyTrivialTorsor (τ : CoverKind) (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    {E X : CommAlgCat.{u} k ⥤ Type u} [∀ R, MulAction (G.obj R) (E.obj R)] (π : E ⟶ X) : Prop :=
  IsTorsor G π ∧ ∀ (R : CommAlgCat.{u} k) (x : X.obj R), ∃ (R' : CommAlgCat.{u} k) (φ : R ⟶ R'),
    τ.IsCover φ.hom.toRingHom ∧ ∃ e₀ : E.obj R', π.app R' e₀ = X.map φ x ∧
      ∀ (S : CommAlgCat.{u} k) (ψ : R' ⟶ S) (e : E.obj S), π.app S e = X.map (φ ≫ ψ) x →
        ∃! g : G.obj S, g • E.map ψ e₀ = e

end AlgebraicGeometry.Prestack

namespace AlgebraicGeometry

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]

/-- The thick affine Grassmannian `LG/L⁻G`, `L⁻G(R) = G(R[t⁻¹])`: left cosets of the opposite
arc group in the loop group, at a `k`-algebra `R`.
See more: zhu-intro-affine-grassmannians, Remark 2.3.6(ii).
Catalogue: rt-def-thick-affine-grassmannian. -/
abbrev ThickAffineGrassmannian (R : Type*) [CommRing R] [Algebra k R] :=
  LoopGroup k H R ⧸ (OppositeArcGroup.toLoopGroup k H R).range

namespace AffineGrassmannian

variable {k H} {HN : Type*} [CommRing HN] [HopfAlgebra k HN]

/-- `Gr^pos_G`: the closure of the orbit of the unit point `1 · G(O)` under the loop group
`L(N_P)(k) = N_P(k((t)))` of a subgroup `N_P → G` (a bialgebra map `qN : H → H_N`, for the source
the unipotent radical of a parabolic), in a given topology on `Gr_G(k)`.
See more: glc-iii-parabolic-induction, §10.4.1.
Catalogue: rt-def-semi-infinite-orbit-closure-gr-pos-g. -/
def positiveSemiInfiniteClosure [TopologicalSpace (AffineGrassmannian k H k)]
    (qN : H →ₐc[k] HN) : Set (AffineGrassmannian k H k) :=
  closure (Set.range fun n : LoopGroup k HN k =>
    Points.comap k qN (LaurentSeries k) n • (QuotientGroup.mk 1 : AffineGrassmannian k H k))

/-- `(Gr_G × Gr_M)^neg`: the closure of the orbit of the unit point `(1, 1)` under `L(P⁻)(k)`,
acting on `Gr_G` through `P⁻ → G` (`qG`) and on `Gr_M` through the Levi quotient `P⁻ → M`
(`qM`), in the product of given topologies.
See more: glc-iii-parabolic-induction, §10.4.5.
Catalogue: rt-def-negative-semi-infinite-orbit-closure-neg. -/
def negativeSemiInfiniteClosure {HM HP : Type*} [CommRing HM] [HopfAlgebra k HM] [CommRing HP]
    [HopfAlgebra k HP] [TopologicalSpace (AffineGrassmannian k H k)]
    [TopologicalSpace (AffineGrassmannian k HM k)] (qG : H →ₐc[k] HP) (qM : HM →ₐc[k] HP) :
    Set (AffineGrassmannian k H k × AffineGrassmannian k HM k) :=
  closure (Set.range fun p : LoopGroup k HP k =>
    (Points.comap k qG (LaurentSeries k) p • (QuotientGroup.mk 1 : AffineGrassmannian k H k),
      Points.comap k qM (LaurentSeries k) p • (QuotientGroup.mk 1 : AffineGrassmannian k HM k)))

end AffineGrassmannian

end AlgebraicGeometry

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base)

/-- A minuscule coweight: `μ` dominant, `μ ≠ 0`, and `⟨α, μ⟩ ≤ 1` for every positive root `α`.
See more: zhu-intro-affine-grassmannians, §2.1, unnumbered.
Catalogue: rt-def-minuscule-coweight. -/
def IsMinuscule (μ : N) : Prop :=
  μ ∈ b.dominantCoweights ∧ μ ≠ 0 ∧ ∀ i, b.IsPos i → P.toLinearMap (P.root i) μ ≤ 1

end RootPairing.Base
