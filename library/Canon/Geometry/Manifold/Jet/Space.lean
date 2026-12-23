/-
Jets of smooth maps between manifolds, as classes of maps defined near a point.
-/
import Canon.Geometry.Manifold.Jet.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Category.TopCat.Basic

/-!
# The jet space of two manifolds

For smooth manifolds `X`, `Y` and `r : ℕ`, an `r`-jet is a class of triples `(x, U, f)`, with `U`
an open set of `X`, `x` a point of `U` and `f : U → Y` smooth, two triples being identified when
they have the same point, the same value at it, and induce the same map of truncated germ algebras
`C^∞_y(Y) / 𝔪_y ^ (r + 1) → C^∞_x(X) / 𝔪_x ^ (r + 1)`.

## Main definitions

* `JetTriple I M I' N`: the triples `(x, U, f)`.
* `JetTriple.setoid I I' r`: the relation `∼_r` on triples, agreement at the point up to order `r`.
* `RJet I M I' N r`: the space `J^r(M, N)` of `r`-jets, with the finest topology in which the jets
  of every smooth family of maps on an open set depend continuously on the parameter and the
  point.
* `RJet.mk r p`: the `r`-jet of a triple.
-/

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E' H') (N : Type*) [TopologicalSpace N] [ChartedSpace H' N]

/-- The triples `(x, U, f)`: an open set `U` of `M`, a point `x` of `U`, and a smooth map
`f : U → N`. -/
def JetTriple : Type _ :=
  Σ U : Opens M, U × {f : U → N // ContMDiff I I' ∞ f}

namespace JetTriple

variable {I M I' N}

/-- The point `x` of a triple `(x, U, f)`. -/
def point (p : JetTriple I M I' N) : M := p.2.1

/-- The value `f x` of a triple `(x, U, f)`. -/
def value (p : JetTriple I M I' N) : N := p.2.2.1 p.2.1

open Classical in
/-- The map `f` of a triple `(x, U, f)`, continued to all of `M` by the constant `f x` off `U`.
Only its germ at `x` is used, and that is the germ of `f`. -/
def extend (p : JetTriple I M I' N) (z : M) : N :=
  if h : z ∈ p.1 then p.2.2.1 ⟨z, h⟩ else p.value

theorem extend_point (p : JetTriple I M I' N) : p.extend p.point = p.value :=
  dif_pos p.2.1.2

theorem eventually_contMDiffAt_extend (p : JetTriple I M I' N) :
    ∀ᶠ z in 𝓝 p.point, ContMDiffAt I I' ∞ p.extend z := by
  filter_upwards [p.1.isOpen.mem_nhds p.2.1.2] with z hz
  have h : (fun u : p.1 => p.extend u) = p.2.2.1 := funext fun u => dif_pos u.2
  have h' : ContMDiffAt I I' ∞ (fun u : p.1 => p.extend u) ⟨z, hz⟩ := h ▸ p.2.2.2.contMDiffAt
  exact contMDiffAt_subtype_iff.1 h'

variable (I I') in
/-- The point `x` of a triple `(x, U, f)`, its value `y = f x`, and the map
`f_x^* : C^∞_y(N) / 𝔪_y ^ (r + 1) → C^∞_x(M) / 𝔪_x ^ (r + 1)` which `f` induces on truncated germ
algebras. -/
def jetData (r : ℕ) (p : JetTriple I M I' N) :
    Σ x : M, Σ y : N, smoothGermAt I' y ⧸ smoothGermAt.maximalIdeal I' y ^ (r + 1) →+*
      smoothGermAt I x ⧸ smoothGermAt.maximalIdeal I x ^ (r + 1) :=
  ⟨p.point, p.value, smoothGermAt.truncatedPullback r p.eventually_contMDiffAt_extend
    p.extend_point⟩

/-- The triple `(u, U, F (s, ·))` at a parameter `s` and a point `u` of `U`, for a smooth family
`F : S × U → N` of maps on the open set `U`. -/
def ofFamily {n : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
    (U : Opens M) (F : C^∞⟮(𝓡 n).prod I, S × U; I', N⟯) (q : S × U) : JetTriple I M I' N :=
  ⟨U, q.2, fun v => F (q.1, v), F.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)⟩

variable (I I') in
/-- The relation `(x, U, f) ∼_r (x', U', f')` on triples: `x = x'`, `f x = f' x`, and `f`, `f'`
induce the same map of truncated germ algebras at that point. -/
def setoid (r : ℕ) : Setoid (JetTriple I M I' N) := Setoid.ker (jetData I I' r)

end JetTriple

/-- The **jet space** `J^r(M, N)` of two smooth manifolds `M`, `N`, for `r : ℕ`: the space of
`r`-**jets**, the classes of triples `(x, U, f)` — an open set `U` of `M`, a point `x` of `U` and
a smooth map `f : U → N` — under the relation `(x, U, f) ∼_r (x', U', f')` which holds when
`x = x'`, `f x = f' x`, and, writing `y` for this common value, `f` and `f'` induce the same ring
homomorphism `C^∞_y(N) / 𝔪_y ^ (r + 1) → C^∞_x(M) / 𝔪_x ^ (r + 1)` by pulling germs back. Here
`C^∞_x(M)` is the ring `smoothGermAt I x` of germs at `x` of smooth real functions and `𝔪_x` is
`smoothGermAt.maximalIdeal I x`, the germs vanishing at `x`; the induced map is
`smoothGermAt.truncatedPullback`. It carries the finest topology in which, for every manifold `S`
and every smooth family `F : S × U → N` of maps on an open set `U`, the jet of `F (s, ·)` at `u`
depends continuously on `(s, u)`.

See more: schommer-pries-thesis-2d-extended-tqft p.30
See more: schommer-pries-thesis-2d-extended-tqft p.31; schommer-pries-thesis-2d-extended-tqft p.31
Convention: a smooth manifold is a charted space with `IsManifold I ∞`, so boundary and corners are allowed and neither the Hausdorff property nor second countability is asked; the parameter manifolds `S` of the topology are those modelled on some `ℝⁿ`, without boundary. -/
def RJet [IsManifold I ∞ M] [IsManifold I' ∞ N] (r : ℕ) : TopCat :=
  @TopCat.of (Quotient (JetTriple.setoid I I' (M := M) (N := N) r))
    { IsOpen := fun O => ∀ (n : ℕ) (S : Type) [TopologicalSpace S]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) S] [IsManifold (𝓡 n) ∞ S] (U : Opens M)
        (F : C^∞⟮(𝓡 n).prod I, S × U; I', N⟯),
        IsOpen ((fun q => Quotient.mk _ (JetTriple.ofFamily U F q)) ⁻¹' O)
      isOpen_univ := fun _ _ _ _ _ _ _ => isOpen_univ
      isOpen_inter := fun _ _ h h' n S _ _ _ U F => (h n S U F).inter (h' n S U F)
      isOpen_sUnion := fun 𝒪 h n S _ _ _ U F => by
        rw [Set.preimage_sUnion]
        exact isOpen_biUnion fun O hO => h O hO n S U F }

namespace RJet

variable {I M I' N} [IsManifold I ∞ M] [IsManifold I' ∞ N]

/-- The `r`-jet of a triple `(x, U, f)`: its class in `J^r(M, N)`. -/
def mk (r : ℕ) (p : JetTriple I M I' N) : RJet I M I' N r := Quotient.mk _ p

end RJet
