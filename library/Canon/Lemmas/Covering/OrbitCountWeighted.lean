/-
The weighted class formula over a set of orbit representatives, with an invariant weight.
-/
import Canon.Lemmas.Covering.OrbitCount

/-!
# Weighted sums over orbit representatives

For a finite group `G` acting on a finite type `H`, a `G`-invariant function `F` on `H` and a
set `s` with exactly one point in every orbit, the sum over `r ∈ s` of `F r / #stabilizer r` is
the sum of `F` over `H` divided by `#G`.  For `G` acting by conjugation on the homomorphisms
from a monoid into `G` the stabiliser of a homomorphism is the centraliser of its range: this is
the integral of a class function over the homomorphisms up to conjugation, a class having the
mass `1 / #centralizer`.

## Main results

* `MulAction.finsum_mem_div_card_stabilizer`: the formula for a group action.
* `MonoidHom.finsum_mem_div_card_centralizer`: the formula for homomorphisms up to conjugation.
-/

open Function

namespace MulAction

variable (G : Type*) (H : Type*) [Group G] [MulAction G H]

/-- The weighted class formula for an invariant weight and a set `s` of orbit representatives:
if every point of the finite type `H` has exactly one point of `s` in its orbit under the
finite group `G`, the sum of `F r / #stabilizer r` over `r ∈ s` is the sum of the invariant
function `F` over `H` divided by `#G`. -/
theorem finsum_mem_div_card_stabilizer (K : Type*) [Field K] [CharZero K] [Finite G] [Finite H]
    (F : H → K) (hF : ∀ (g : G) (h : H), F (g • h) = F h)
    (s : Set H) (hs : ∀ h : H, ∃! r, r ∈ s ∧ r ∈ orbit G h) :
    ∑ᶠ r ∈ s, F r / (Nat.card (stabilizer G r) : K) = (∑ᶠ h, F h) / (Nat.card G : K) := by
  classical
  have hex : ∀ ω : orbitRel.Quotient G H,
      ∃ r, r ∈ s ∧ (Quotient.mk'' r : orbitRel.Quotient G H) = ω := by
    intro ω
    induction ω using Quotient.inductionOn' with
    | h x =>
      obtain ⟨r, ⟨hrs, hr⟩, -⟩ := hs x
      exact ⟨r, hrs, Quotient.sound' hr⟩
  choose φ hφs hφ using hex
  rw [← finsum_orbit_div_card_stabilizer G H K F hF φ hφ,
    ← finsum_mem_univ
      (fun ω : orbitRel.Quotient G H => F (φ ω) / (Nat.card (stabilizer G (φ ω)) : K))]
  symm
  refine finsum_mem_eq_of_bijOn φ ⟨fun ω _ => hφs ω, fun ω _ ω' _ h => by rw [← hφ ω, ← hφ ω', h],
    fun r hr => ?_⟩ fun ω _ => rfl
  refine ⟨Quotient.mk'' r, Set.mem_univ _, ?_⟩
  obtain ⟨r', -, huniq⟩ := hs r
  have h1 : φ (Quotient.mk'' r) = r' := huniq _ ⟨hφs _, Quotient.exact' (hφ (Quotient.mk'' r))⟩
  have h2 : r = r' := huniq _ ⟨hr, mem_orbit_self r⟩
  rw [h1, h2]

end MulAction

namespace MonoidHom

variable {P : Type*} {G : Type*} [Monoid P] [Group G]

/-- **The integral of a class function over the homomorphisms up to conjugation.**  For a
finite group `G`, a function `F` of the homomorphisms `P →* G`, finite in number, which is
invariant under conjugation, and a set `s` of homomorphisms containing exactly one conjugate of
every homomorphism, the sum over `r ∈ s` of `F r / #centralizer (range r)` is the sum of `F`
over all homomorphisms divided by `#G`. -/
theorem finsum_mem_div_card_centralizer (K : Type*) [Field K] [CharZero K] [Finite G]
    [Finite (P →* G)] (F : (P →* G) → K)
    (hF : ∀ (g : G) (β : P →* G), F ((MulAut.conj g).toMonoidHom.comp β) = F β)
    (s : Set (P →* G))
    (hs : ∀ β : P →* G, ∃! r, r ∈ s ∧ ∃ g : G, r = (MulAut.conj g).toMonoidHom.comp β) :
    ∑ᶠ r ∈ s, F r / (Nat.card (Subgroup.centralizer (Set.range r)) : K) =
      (∑ᶠ β, F β) / (Nat.card G : K) := by
  let _ := conjMulAction P G
  have := MulAction.finsum_mem_div_card_stabilizer G (P →* G) K F hF s (by
    intro β
    obtain ⟨r, hr, huniq⟩ := hs β
    obtain ⟨g, hg⟩ := hr.2
    exact ⟨r, ⟨hr.1, g, hg.symm⟩, fun r' hr' => huniq r' ⟨hr'.1, by
      obtain ⟨g', hg'⟩ := hr'.2
      exact ⟨g', hg'.symm⟩⟩⟩)
  rw [← this]
  refine finsum_mem_congr rfl fun r _ => ?_
  rw [stabilizer_conjMulAction]

end MonoidHom
