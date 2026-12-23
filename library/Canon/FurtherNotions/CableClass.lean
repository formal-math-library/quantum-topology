/-
The class of a class of a cable in the colimit of the cables.
-/
import Canon.FurtherNotions.CableColimit

/-!
# Classes of cables in their colimit

The colimit of the cables of a framed link at a class `α` is a quotient of the sum of the `gl_N`
homologies of the cables `L(k⁺, k⁻)` with `k⁺ - k⁻ = α`.  So each class `v` of such a cable has a
class there, in the bidegree of `v` moved by `(1 - N)(|k⁺| + |k⁻|)` in quantum degree.

## Main definitions

* `FurtherNotions.cableColimit.mk K T k`: the map that takes `v` to its class.
-/

open scoped Manifold DirectSum
open Metric Lasagna

noncomputable section

namespace FurtherNotions

universe v w

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- The class in the colimit of a class of a cable, for any lasagna algebra. -/
def cableColimit.mk.inTheory {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)
    (T : Knot.Tube L) {J : Finset (Fin m)} {α : Fin m → ℤ} (k : cableColimit.Index J α)
    (d : ℤ × ℤ) :
    A.space (cable T k.1) d →ₗ[R] cableColimit.part A T J α
      (d + (0, (1 - (N : ℤ)) * ∑ i ∈ Jᶜ, ((k.1.1 i : ℤ) + k.1.2 i))) :=
  ((Submodule.mkQ (Submodule.span R (cableColimit.relators A T J α))).comp
    (DirectSum.lof R (cableColimit.Index J α × (ℤ × ℤ)) (fun q => A.space (cable T q.1.1) q.2)
      (k, d))).codRestrict _ fun v => Submodule.subset_span ⟨k, d, v, rfl, rfl⟩

variable {R : Type} [CommRing R] {N : ℕ}

/-- **The class in the colimit of the cables** at `α` of a class `v` in the `gl_N` homology of the
cable `L(k⁺, k⁻)`, where `k⁺ - k⁻ = α` on the components with a handle and the components in `J`,
which make the link `𝓛₁` in the boundary, have one parallel each.  If `v` has the bidegree `d`, its
class has the bidegree `d + (0, (1 - N)(|k⁺| + |k⁻|))`.  These classes are universal: a linear map
on the homologies of the cables that is invariant under braids of equally directed parallels and
annuli with `N - 1` dots, and kills annuli with fewer dots, comes from exactly one on the colimit
(`FurtherNotions.cableColimit.existsUnique_iff`).  Without a link in the boundary they are the classes
of cabled homology, where the braids act through their permutations:
`Lasagna.exists_cableColimit_equiv_mk`.

See more: hrw-kirby-color-khovanov p.71
Convention: for every `N`, where HRW take `N = 2`; `KhR_N` is any lasagna algebra with `FoamCat.IsFoamKhRAlgebra`; parallels of `𝓛₁` do not count in the shift. -/
def cableColimit.mk (K : {A : Theory.{0} R N // FoamCat.IsFoamKhRAlgebra A}) (T : Knot.Tube L)
    {J : Finset (Fin m)} {α : Fin m → ℤ} (k : (Fin m → ℕ) × (Fin m → ℕ))
    (hJ : ∀ i ∈ J, k.1 i = 1 ∧ k.2 i = 0) (hk : ∀ i ∉ J, (k.1 i : ℤ) - k.2 i = α i) (d : ℤ × ℤ) :
    K.1.space (cable T k) d →ₗ[R] ⨁ p, cableColimit K T J α p :=
  (DirectSum.lof R (ℤ × ℤ) (fun p => cableColimit K T J α p) _).comp
    (mk.inTheory K.1 T ⟨k, hJ, hk⟩ d)

end FurtherNotions

end
