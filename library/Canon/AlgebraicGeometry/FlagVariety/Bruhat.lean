import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.GroupAction.Quotient

variable {G : Type*} [Group G]

/-- The flag variety `G/B` of a group `G` with Borel subgroup `B`, as the `G`-set of its points:
the left cosets `gB`. For `G = G(F_q)`, `B = B(F_q)` it is the set `G(F_q)/B(F_q)` of `F_q`-points;
`gB ↦ gBg⁻¹` identifies it with the variety of Borel subgroups.
See more: Bezrukavnikov–Finkelberg–Ostrik, *Character D-modules via Drinfeld center of Harish-Chandra
  bimodules*, §2.1, unnumbered, p. 5.
See more: Fock–Goncharov, *Moduli spaces of local systems and higher Teichmüller theory*, §2,
  unnumbered (first introduced §1, p. 3), p. 7.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
  algebraic maps*, §4.4, unnumbered, p. 68.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §1.2.2,
  unnumbered, p. 5.
See more: Frenkel, *Langlands Correspondence for Loop Groups*, §5.2.1, unnumbered, prose, p. 130.
See more: Ginzburg, *Perverse sheaves on a loop group and Langlands' duality*, §6.3 Step 2,
  unnumbered, p. 67.
Catalogue: rt-def-flag-variety-3. -/
abbrev FlagVariety (B : Subgroup G) : Type _ := G ⧸ B

namespace FlagVariety

variable {B : Subgroup G}

/-- The relative position of two points `gB, hB` of the flag variety: the double coset
`B g⁻¹h B ∈ B\G/B` (for a Tits system, an element of the Weyl group `W`). It is invariant under the
diagonal action of `G` and equals `B·1·B` exactly when the two points coincide.
See more: Bezrukavnikov–Finkelberg–Ostrik, *Character D-modules via Drinfeld center of Harish-Chandra
  bimodules*, §2.1, unnumbered, p. 5.
See more: Fock–Goncharov, *Moduli spaces of local systems and higher Teichmüller theory*, §2,
  unnumbered (first introduced §1, p. 3), p. 7.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
  algebraic maps*, §4.4, unnumbered, p. 68.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §1.2.2,
  unnumbered, p. 5.
See more: Frenkel, *Langlands Correspondence for Loop Groups*, §5.2.1, unnumbered, prose, p. 130.
See more: Ginzburg, *Perverse sheaves on a loop group and Langlands' duality*, §6.3 Step 2,
  unnumbered, p. 67.
Catalogue: rt-def-flag-variety-3. -/
noncomputable def relativePosition (x y : FlagVariety B) : DoubleCoset.Quotient (B : Set G) B :=
  DoubleCoset.mk B B ((Quotient.out x)⁻¹ * Quotient.out y)

/-- The Borel subgroup `gBg⁻¹` attached to the point `gB` of the flag variety: the elements `z` with
`g⁻¹zg ∈ B`. This is the map from `G/B` to the variety of Borel subgroups (the conjugacy class of
`B`); it is a bijection onto that class exactly when `B` is its own normaliser.
See more: Bezrukavnikov–Finkelberg–Ostrik, *Character D-modules via Drinfeld center of Harish-Chandra
  bimodules*, §2.1, unnumbered, p. 5.
See more: Fock–Goncharov, *Moduli spaces of local systems and higher Teichmüller theory*, §2,
  unnumbered (first introduced §1, p. 3), p. 7.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
  algebraic maps*, §4.4, unnumbered, p. 68.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §1.2.2,
  unnumbered, p. 5.
See more: Frenkel, *Langlands Correspondence for Loop Groups*, §5.2.1, unnumbered, prose, p. 130.
See more: Ginzburg, *Perverse sheaves on a loop group and Langlands' duality*, §6.3 Step 2,
  unnumbered, p. 67.
Catalogue: rt-def-flag-variety-3. -/
noncomputable def borelAt (x : FlagVariety B) : Subgroup G :=
  B.comap (MulAut.conj (Quotient.out x)).symm.toMonoidHom

variable {𝔤 : Type*} [MulAction G 𝔤]

/-- The subalgebra `b'₋ = Ad(g) 𝔟⁻` at the point `gB⁻` of `G/B⁻`: the `q ∈ 𝔤` with `g⁻¹ • q ∈ 𝔟⁻`
for some representative `g` (for every one when `B⁻` stabilises `𝔟⁻`, as it does for the adjoint
action on a Borel subalgebra).
See more: Frenkel–Gaitsgory, *Local geometric Langlands correspondence and affine Kac-Moody algebras*,
  §3.6, p. 34, unnumbered.
Catalogue: rt-con-bruhat-stratification-n-relative-position-formal-neighborhoo. -/
def subalgebraAt (bm : Set 𝔤) (x : FlagVariety B) : Set 𝔤 :=
  {q | ∃ g : G, (g : FlagVariety B) = x ∧ g⁻¹ • q ∈ bm}

/-- The variety `ẽn` of pairs `(q, b'₋)` with `q ∈ 𝔫`, `b'₋ ∈ G/B⁻` and `q ∈ b'₋`: the base change
of the Grothendieck alteration `{(q, b') : q ∈ b'}` along `𝔫 ⊆ 𝔤`, with Borels in the class of `𝔟⁻`.
See more: Frenkel–Gaitsgory, *Local geometric Langlands correspondence and affine Kac-Moody algebras*,
  §3.6, p. 34, unnumbered.
Catalogue: rt-con-bruhat-stratification-n-relative-position-formal-neighborhoo. -/
def nilpotentAlteration (n bm : Set 𝔤) : Set (𝔤 × FlagVariety B) :=
  {p | p.1 ∈ n ∧ p.1 ∈ subalgebraAt bm p.2}

/-- The Bruhat stratum `ẽn^w ⊆ ẽn` for `w` (given by a representative in `G`): the pairs `(q, b'₋)`
in `ẽn` with `b'₋` in position `w` relative to `𝔟`, i.e. `b'₋` in the `B`-orbit `B·w⁻¹·B⁻` of
`G/B⁻`. Here the implicit `B` is `B⁻` and `Bpos` is `B`; for `w` in the Weyl group the strata
cover `ẽn` (Bruhat decomposition).
See more: Frenkel–Gaitsgory, *Local geometric Langlands correspondence and affine Kac-Moody algebras*,
  §3.6, p. 34, unnumbered.
Catalogue: rt-con-bruhat-stratification-n-relative-position-formal-neighborhoo. -/
def bruhatStratum (Bpos : Subgroup G) (n bm : Set 𝔤) (w : G) : Set (𝔤 × FlagVariety B) :=
  {p | p ∈ nilpotentAlteration n bm ∧ p.2 ∈ MulAction.orbit Bpos ((w⁻¹ : G) : FlagVariety B)}

end FlagVariety
