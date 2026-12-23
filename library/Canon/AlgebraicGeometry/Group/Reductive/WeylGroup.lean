import Canon.AlgebraicGeometry.Group.Reductive.Parabolic
import Canon.AlgebraicGeometry.FundamentalGroup.Etale
import Canon.AlgebraicGeometry.Group.Reductive.RootDatum
import Canon.AlgebraicGeometry.Group.Torsor.Galois
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.Topology.Algebra.ContinuousMonoidHom

universe u

open CategoryTheory Opposite

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme

variable {L : Type u} [Field L] {T G : CommAlgCat.{u} L ⥤ GrpCat.{u}}

/-- The roots `Φ(G, T) ⊆ X^*(T)` of the torus `ι : T ⟶ G`: the characters `α ≠ 1` with an
eigenvector `x ≠ 1` in `Lie(G)`, `Ad(ι t) x = α(t) x` in `G(R[ε])` for every `R` and `t ∈ T(R)`.
See more: clay-harmonic-analysis-trace-formula, §7.4, prose.
See more: clay-harmonic-analysis-trace-formula, §5, prose.
See more: getz-hahn, Definition 2.36.
See more: ngo-lemme-fondamental, §1.1, unnumbered.
Catalogue: nt-def-root-of-a-torus-in-a-reductive-group. -/
def rootsOf (ι : T ⟶ G) : Set (characterGroup T) :=
  {α | α ≠ 1 ∧ ∃ x : lieAlgebra G, x ≠ 1 ∧ ∀ (R : CommAlgCat.{u} L) (t : T.obj R),
    let e : DualNumber L →ₐ[L] DualNumber R := DualNumber.lift
      ⟨(Algebra.ofId L (DualNumber R), DualNumber.eps), DualNumber.eps_mul_eps,
        fun _ => Commute.all _ _⟩
    let g := (G.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom L R (DualNumber R)))).hom
      ((ι.app R).hom t)
    let y := (G.map (CommAlgCat.ofHom e)).hom x.1
    g * y * g⁻¹ = (G.map (CommAlgCat.ofHom ((TrivSqZeroExt.map
      (((α.1 R t : Rˣ) : R) • LinearMap.id)).restrictScalars L))).hom y}

/-- A character `α` as a function on `t = Lie(T)`: its differential, `α(x) = 1 + dα(x) ε` for
`x ∈ ker(T(L[ε]) → T(L))`. Over `L = K̄` these are the roots as `K̄`-valued functions on `t ⊗ K̄`.
See more: clay-harmonic-analysis-trace-formula, §7.4, prose.
See more: clay-harmonic-analysis-trace-formula, §5, prose.
See more: getz-hahn, Definition 2.36.
See more: ngo-lemme-fondamental, §1.1, unnumbered.
Catalogue: nt-def-root-of-a-torus-in-a-reductive-group. -/
def characterDifferential (α : characterGroup T) (x : lieAlgebra T) : L :=
  ((α.1 (.of L (DualNumber L)) x.1 : (DualNumber L)ˣ) : DualNumber L).snd

/-- The points `N_G(T)(R)` of the normaliser of `ι : T ⟶ G`: the `g ∈ G(R)` whose image in `G(S)`
normalises `ι(T(S))` for every `R`-algebra `S`.
See more: clay-harmonic-analysis-trace-formula, §7.1, unnumbered (equation 7.1.1).
See more: getz-hahn, Definition 2.33.
See more: clay-harmonic-analysis-trace-formula, §5, prose.
See more: clay-harmonic-analysis-trace-formula, §3.1, prose.
See more: ngo-lemme-fondamental, §1.1, unnumbered.
Catalogue: nt-def-weyl-group. -/
def normalizerPoints (ι : T ⟶ G) (R : CommAlgCat.{u} L) : Subgroup (G.obj R) :=
  ⨅ (S : CommAlgCat.{u} L) (f : R ⟶ S),
    (Subgroup.normalizer ((ι.app S).hom.range : Set (G.obj S))).comap (G.map f).hom

/-- The group `N_G(T)(R)/T(R)`: for `R = K` the Weyl group `W_T` of the Weyl integration formula,
for `R = K̄` (and `T`, `G` base-changed) the absolute Weyl group `W(K̄)`.
See more: clay-harmonic-analysis-trace-formula, §7.1, unnumbered (equation 7.1.1).
See more: getz-hahn, Definition 2.33.
See more: clay-harmonic-analysis-trace-formula, §5, prose.
See more: clay-harmonic-analysis-trace-formula, §3.1, prose.
See more: ngo-lemme-fondamental, §1.1, unnumbered.
Catalogue: nt-def-weyl-group. -/
abbrev weylGroupPoints (ι : T ⟶ G) (R : CommAlgCat.{u} L) : Type u :=
  normalizerPoints ι R ⧸ ((ι.app R).hom.range.subgroupOf (normalizerPoints ι R)).normalCore

/-- `q_R : N_G(T)(R) →* W(R)` exhibits the Weyl group scheme `W = N_G(T)/T`: natural in `R`, `W`
affine, `ker q_R = T(R)`, and `q` fppf-locally surjective.
See more: clay-harmonic-analysis-trace-formula, §7.1, unnumbered (equation 7.1.1).
See more: getz-hahn, Definition 2.33.
See more: clay-harmonic-analysis-trace-formula, §5, prose.
See more: clay-harmonic-analysis-trace-formula, §3.1, prose.
See more: ngo-lemme-fondamental, §1.1, unnumbered.
Catalogue: nt-def-weyl-group. -/
structure IsWeylGroupQuotient (ι : T ⟶ G) {W : CommAlgCat.{u} L ⥤ GrpCat.{u}}
    (q : ∀ R, normalizerPoints ι R →* W.obj R) : Prop where
  /-- `W` is an affine scheme: its functor of points is corepresentable. -/
  corepresentable : (W ⋙ forget GrpCat).IsCorepresentable
  /-- `q` is natural in the `L`-algebra `R`. -/
  natural : ∀ (R S : CommAlgCat.{u} L) (f : R ⟶ S) (n : normalizerPoints ι R)
    (n' : normalizerPoints ι S), (n' : G.obj S) = (G.map f).hom n → q S n' = (W.map f).hom (q R n)
  /-- The kernel of `q_R` is `T(R)`. -/
  ker_eq : ∀ R, (q R).ker = (ι.app R).hom.range.subgroupOf (normalizerPoints ι R)
  /-- `q` is fppf-locally surjective: every `w ∈ W(R)` lifts to `N(S)` for some faithfully flat,
  finitely presented `R → S`. -/
  locally_surjective : ∀ (R : CommAlgCat.{u} L) (w : W.obj R), ∃ (S : CommAlgCat.{u} L)
    (f : R ⟶ S), f.hom.toRingHom.FaithfullyFlat ∧ f.hom.toRingHom.FinitePresentation ∧
      ∃ n, q S n = (W.map f).hom w

/-- The finite group `D = G(F)/G'(F)Z(F)` for `i : G' ⟶ G` the derived group and `Z` the
(scheme-theoretic) centre.
See more: clay-harmonic-analysis-trace-formula, §17.8, unnumbered (around eq. 17.8.5).
Catalogue: nt-con-derived-group-center-and-the-finite-quotient-d-g-g-z. -/
abbrev derivedCenterQuotient {G' : CommAlgCat.{u} L ⥤ GrpCat.{u}} (i : G' ⟶ G) : Type u :=
  G.obj (.of L L) ⧸ ((i.app (.of L L)).hom.range ⊔ AlgebraicGroup.center G (.of L L)).normalCore

end AlgebraicGeometry.AffineGroupScheme

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N}

/-- The diagram automorphisms `Aut(P, Δ)` of a based root datum: the automorphisms permuting the
simple roots `Δ = b.support`; for the root datum of a pinned `G` this is `Out(G)`.
See more: ngo-lemme-fondamental, §1.3, unnumbered.
Catalogue: nt-con-group-of-pinned-automorphisms-diagram-automorphisms. -/
def Base.diagramAut (b : P.Base) : Subgroup (Aut P) where
  carrier := {g | ∀ i, Equiv.indexHom P g i ∈ b.support ↔ i ∈ b.support}
  one_mem' _ := by
    simp only [Equiv.indexHom_apply, Equiv.toHom_one, Hom.indexEquiv_one, _root_.Equiv.refl_apply]
  mul_mem' hg hh i := by
    simpa only [Equiv.mul_eq_comp, Equiv.indexHom_apply, Equiv.toHom_comp,
      Hom.comp_indexEquiv_apply] using (hg _).trans (hh i)
  inv_mem' {g} hg i := by
    simpa only [Equiv.indexHom_apply, Equiv.indexEquiv_inv, _root_.Equiv.Perm.coe_inv,
      _root_.Equiv.apply_symm_apply] using (hg ((Equiv.indexHom P g)⁻¹ i)).symm

/-- `W ⋊ Out(G)`: `O` acts on the root datum through `θ` by diagram automorphisms (which normalise
`W`), and on `W` by conjugation.
See more: ngo-lemme-fondamental, §1.3, unnumbered.
Catalogue: nt-con-group-of-pinned-automorphisms-diagram-automorphisms. -/
abbrev weylDiagramProd (b : P.Base) {O : Type*} [Group O]
    (θ : O →* ↥(b.diagramAut ⊓ Subgroup.normalizer (P.weylGroup : Set (Aut P)))) : Type _ :=
  SemidirectProduct P.weylGroup O
    (P.weylGroup.normalizerMonoidHom.comp ((Subgroup.inclusion inf_le_right).comp θ))

/-- The action of `W ⋊ Out(G)` on the root datum, `(w, o) ↦ w θ(o) ∈ Aut P`; composed with
`Equiv.indexHom P` it is the action on `Φ`, and through `Aut P` the action on `X^*(T) = M`.
See more: ngo-lemme-fondamental, §1.3, unnumbered.
Catalogue: nt-con-group-of-pinned-automorphisms-diagram-automorphisms. -/
def weylDiagramProd.toAut (b : P.Base) {O : Type*} [Group O]
    (θ : O →* ↥(b.diagramAut ⊓ Subgroup.normalizer (P.weylGroup : Set (Aut P)))) :
    weylDiagramProd b θ →* Aut P :=
  SemidirectProduct.lift P.weylGroup.subtype
    ((Subgroup.subtype _).comp ((Subgroup.inclusion inf_le_left).comp θ))
    (fun _ => MonoidHom.ext fun _ => rfl)

end RootPairing

namespace AlgebraicGeometry.Scheme

open scoped CategoryTheory.MonObj

variable {S : Scheme.{u}} (O ρ Gx : Over S) [GrpObj O] [RightActObj O ρ] [GrpObj Gx] [ModObj O Gx]

/-- The twist `ρ ∧^O G` of the group scheme `G = Gx` over `X = S` by the right `O`-torsor `ρ`
(`O = Out(G)_X`, acting on `G` on the left): the contracted product, with the group structure
`[t, g] [t, h] = [t, g h]`.
See more: ngo-lemme-fondamental, 1.3.2 (unnumbered paragraph).
Catalogue: nt-con-twist-of-a-reductive-group-by-a-torsor. -/
structure TorsorTwist [IsTorsor O ρ] extends ContractedProduct O ρ Gx where
  /-- The group-scheme structure on the contracted product `ρ ×^O G`. -/
  [grpObj : GrpObj obj]
  /-- The group law is `[t, g] [t, h] = [t, g h]` on sections with a common first entry. -/
  mk_mul : ∀ {U : Over S} (t : U ⟶ ρ) (g h : U ⟶ Gx),
    (show U ⟶ obj from (π.app (op U)).hom (Quot.mk _ (t, g))) *
      (show U ⟶ obj from (π.app (op U)).hom (Quot.mk _ (t, h))) =
        (π.app (op U)).hom (Quot.mk _ (t, g * h))

attribute [instance] TorsorTwist.grpObj

end AlgebraicGeometry.Scheme

namespace AlgebraicGroup

/-- A pointed quasi-split form: a continuous `ρ : π_1(X, x) → Out(G)`, `Out(G)` discrete, with
`π_1(X, x)` the étale fundamental group of the scheme `X` at the geometric point `x`. Defined for
every scheme (the source's `X` is connected and normal).
See more: ngo-lemme-fondamental, §1.3.5, unnumbered.
Catalogue: nt-def-pointed-quasi-split-form-of-a-reductive-group. -/
abbrev PointedQuasiSplitForm (X : AlgebraicGeometry.Scheme.{u}) (x : X.GeometricPoint)
    (Out : Type*) [Group Out] [TopologicalSpace Out] [DiscreteTopology Out] : Type _ :=
  ContinuousMonoidHom (X.EtaleFundamentalGroup x) Out

end AlgebraicGroup
