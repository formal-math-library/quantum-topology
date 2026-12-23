import Canon.AlgebraicGeometry.Group.Reductive.Parabolic

universe u

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme

variable {k : Type u} [CommRing k] in
/-- The group `G(k)` of `k`-rational points of the group scheme `G` over `k`: the boldface `𝐆`
is the functor `G`, the ordinary-type `G` its value at `k`.
See more: casselman-admissible-representations, §1.3, unnumbered (p. 10).
Catalogue: nt-not-boldface-convention-for-algebraic-groups-versus-their-k-rati. -/
abbrev rationalPoints (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) : Type u := G.obj (.of k k)

variable {K : Type u} [Field K] {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
  [(G ⋙ forget GrpCat).IsCorepresentable]

namespace ClosedSubgroup

/-- `α ∈ X(S)` is a root of `G` with respect to the split torus `S`: `α` is non-trivial and its
eigenspace `g_α = {x ∈ g | Ad(s) x = α(s) x}` is non-zero (`≠ 1` in multiplicative notation).
See more: casselman-admissible-representations, §1.3, unnumbered (p. 11).
Catalogue: nt-def-root-of-a-reductive-group. -/
def IsRoot (S : ClosedSubgroup G) (α : characterGroup S.group) : Prop :=
  α ≠ 1 ∧ ∃ x ∈ S.rootSpace α, x ≠ 1

/-- `Σ`: the reduced (non-divisible) roots of `G` relative to `S`, the roots `α ∈ Σ'` with
`α ≠ 2β` (`β ^ 2`) for every root `β`; `Σ'` is `{α | S.IsRoot α}`, in `Λ = X(S)`.
See more: bernstein-zelevinsky-induced, §6.1, unnumbered (p. 467).
See more: casselman-admissible-representations, §1.3, unnumbered (p. 11).
Catalogue: nt-def-root-system-of-a-reductive-group-relative-to-a-maximal-split. -/
def reducedRoots (S : ClosedSubgroup G) : Set (characterGroup S.group) :=
  {α | S.IsRoot α ∧ ∀ β, S.IsRoot β → β ^ 2 ≠ α}

/-- `N_G(A₀)(K)`: the `g ∈ G(K)` with `g A₀(R) g⁻¹ = A₀(R)` in `G(R)` for every `K`-algebra `R`,
the `K`-points of the scheme-theoretic normaliser of `A₀`.
See more: bernstein-zelevinsky-induced, §6.1, unnumbered (p. 467).
Catalogue: nt-def-root-system-of-a-reductive-group-relative-to-a-maximal-split. -/
def normalizerPoints (A₀ : ClosedSubgroup G) : Subgroup (G.obj (.of K K)) :=
  ⨅ R : CommAlgCat.{u} K, (Subgroup.normalizer ((A₀.ι.app R).hom.range : Set (G.obj R))).comap
    (G.map (CommAlgCat.ofHom (Algebra.ofId K R))).hom

/-- `Z_G(A₀)(K)`: the `g ∈ G(K)` commuting with `A₀(R)` in `G(R)` for every `K`-algebra `R`, the
`K`-points of the scheme-theoretic centraliser of `A₀` (as `M_Θ` in `StandardParabolic`).
See more: bernstein-zelevinsky-induced, §6.1, unnumbered (p. 467).
Catalogue: nt-def-root-system-of-a-reductive-group-relative-to-a-maximal-split. -/
def centralizerPoints (A₀ : ClosedSubgroup G) : Subgroup (G.obj (.of K K)) :=
  ⨅ R : CommAlgCat.{u} K, (Subgroup.centralizer ((A₀.ι.app R).hom.range : Set (G.obj R))).comap
    (G.map (CommAlgCat.ofHom (Algebra.ofId K R))).hom

/-- `Z_G(A₀)(K)` is normal in `N_G(A₀)(K)`, so that `W = N_G(A₀)(K) / Z_G(A₀)(K)` is a group.
See more: bernstein-zelevinsky-induced, §6.1, unnumbered (p. 467).
Catalogue: nt-def-root-system-of-a-reductive-group-relative-to-a-maximal-split. -/
instance normal_centralizerPoints_subgroupOf (A₀ : ClosedSubgroup G) :
    ((centralizerPoints A₀).subgroupOf (normalizerPoints A₀)).Normal where
  conj_mem z hz n := by
    rw [Subgroup.mem_subgroupOf, centralizerPoints, Subgroup.mem_iInf] at hz ⊢
    intro R
    have hn := Subgroup.mem_iInf.mp n.2 R
    have hzR := hz R
    rw [Subgroup.mem_comap, Subgroup.mem_normalizer_iff] at hn
    rw [Subgroup.mem_comap, Subgroup.mem_centralizer_iff] at hzR ⊢
    intro h hh
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
    set f := (G.map (CommAlgCat.ofHom (Algebra.ofId K R))).hom
    have hc := hzR _ ((hn _).mpr (by rwa [mul_assoc, mul_inv_cancel_right, mul_inv_cancel_left]))
    calc h * (f n * f z * (f n)⁻¹) = f n * ((f n)⁻¹ * h * f n * f z) * (f n)⁻¹ := by group
      _ = f n * (f z * ((f n)⁻¹ * h * f n)) * (f n)⁻¹ := by rw [hc]
      _ = f n * f z * (f n)⁻¹ * h := by group

/-- The relative Weyl group `W = N_G(A₀)/Z_G(A₀)`, on `K`-points: `N_G(A₀)(K) / Z_G(A₀)(K)`.
See more: bernstein-zelevinsky-induced, §6.1, unnumbered (p. 467).
Catalogue: nt-def-root-system-of-a-reductive-group-relative-to-a-maximal-split. -/
abbrev relativeWeylGroup (A₀ : ClosedSubgroup G) : Type u :=
  normalizerPoints A₀ ⧸ (centralizerPoints A₀).subgroupOf (normalizerPoints A₀)

end ClosedSubgroup

end AlgebraicGeometry.AffineGroupScheme
