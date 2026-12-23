/-
Walker's corrected count of the SU(2)-representations of a rational homology sphere.
-/
import Canon.Casson.Heegaard
import Canon.Casson.Walker.CorrectionTerm
import Canon.Casson.Walker.Isotopy
import Canon.Manifold.Intersection
import Canon.Manifold3.RationalHomologySphere

/-!
# Walker's corrected count of representations

Let `(W₁, W₂)` be a Heegaard splitting of genus `g` of an oriented rational homology 3-sphere `M`,
with Heegaard surface `S = W₁ ∩ W₂`.  For a space `X` write `R(X)` for the space of classes of
representations of its fundamental group in `SU(2)` and `R*(X)` for its irreducible part.
Restriction to the surface maps `R*(W₁)` and `R*(W₂)`, manifolds of dimension `3 g - 3`, into the
manifold `R*(S)` of dimension `6 g - 6`.  Walker's invariant of `M` counts the points in which the
two images meet.

If `M` is an integral homology sphere, the two images meet in a compact set and their intersection
number is Casson's.  In general `R(W₁)` and `R(W₂)` have abelian classes in common as well, one for
each pair `χ`, `χ⁻¹` of characters of `H₁(M; ℤ)`, and common irreducible classes can converge to an
abelian one.  So `R(W₁)` is moved inside `R(S)` by an isotopy that respects the strata
(`ComparisonTheorems.Walker.IsStratifiedIsotopy`), until `R*(W₁)` is transverse to `R*(W₂)` and the two
meet cleanly at the common abelian classes.  Then they have finitely many irreducible classes in
common.  Their number depends on the isotopy, because such classes can leave an abelian one or
vanish in it; a correction term for each abelian class makes up for this
(`ComparisonTheorems.Walker.IsCorrectionTerm`).  The corrected sum, divided by the number of elements of
`H₁(M; ℤ)`, is Walker's invariant.

## Main definitions

* `ComparisonTheorems.Walker.IsCorrectedIntersection c p j₁ j₂ x₁ x₂ Φ w`: the corrected intersection
  number of the representation spaces of two free groups in that of a surface group is `w`.
* `ComparisonTheorems.Walker.IsCorrectedCount o hs v`: Walker's invariant of the manifold with the
  orientation `o`, computed from the Heegaard splitting `hs`, is `v`.
-/

open Matrix
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

open Casson.IsCassonOrientation

section Groups

variable {g : ℕ} {F Γ G G₁ G₂ : Type*} [Group F] [Group Γ] [Group G] [Group G₁] [Group G₂]

/-- The representations of `F` in `SU(2)` that come from representations `σ` of `G`: the restriction
`σ ∘ j` of `σ` to `Γ` is moved by the map `φ` of `Hom(Γ, SU(2))` and pulled back along `p`. -/
def movedRestrictions (p : F →* Γ) (j : Γ →* G)
    (φ : (Γ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    Set (F →* specialUnitaryGroup (Fin 2) ℂ) :=
  Set.range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => (φ (σ.comp j)).comp p

/-- The map `r` of irreducible loci sends the class of a representation `σ` of `G` to the class of
its restriction `σ ∘ j` to `Γ`, moved by the map `φ` of `Hom(Γ, SU(2))`. -/
def IsMovedRestriction (j : Γ →* G)
    (φ : (Γ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (r : SU2Rep.irreducibleLocus G → SU2Rep.irreducibleLocus Γ) : Prop :=
  ∀ (σ : G →* specialUnitaryGroup (Fin 2) ℂ)
    (hσ : SU2Rep.RepSpace.mk σ ∈ SU2Rep.irreducibleLocus G),
    (r ⟨SU2Rep.RepSpace.mk σ, hσ⟩ : SU2Rep.RepSpace Γ) = SU2Rep.RepSpace.mk (φ (σ.comp j))

/-- The corrected intersection number of the representation spaces of two free groups `G₁`, `G₂` in
that of a surface group `Γ` is `w`.  The homomorphisms `j₁` and `j₂` map `Γ` to `G₁` and `G₂`, the
homomorphism `p` maps the free group `F` of the surface minus a disc to `Γ`, and `c`, `x₁`, `x₂` are
bases of the three free groups.  The isotopy `Φ` moves the representations of `Γ` that come from
`G₁`; those that come from `G₂` stay.
* The manifolds `R*(G₁)`, `R*(G₂)` and `R*(Γ)` have the orientations `o₁`, `o₂` and `oS` given by
  the bases, the last one that of the symplectic form.
* The maps `r₁` and `r₂` from `R*(G₁)` and `R*(G₂)` to `R*(Γ)` are the restriction followed by
  `Φ 1`, and the restriction.  They are transverse.
* For each character `χ` in the set `A` of those whose abelian representation comes from `G₁` and
  from `G₂`, the two sets of representations meet cleanly there, and the correction term is `I χ`.
* The number `w` is half the sum of the correction terms, as `χ` and `χ⁻¹` belong to one class of
  representations, minus the intersection number of `r₁` and `r₂`.

Since the sets meet cleanly, there are finitely many terms in the sum and in the intersection
number. -/
def IsCorrectedIntersection [SU2Rep.HasTraceCharts G₁ (3 * g - 3)]
    [SU2Rep.HasTraceCharts G₂ (3 * g - 3)] [SU2Rep.HasTraceCharts Γ (6 * g - 6)]
    (c : FreeGroupBasis (Fin (2 * g)) F) (p : F →* Γ) (j₁ : Γ →* G₁) (j₂ : Γ →* G₂)
    (x₁ : FreeGroupBasis (Fin g) G₁) (x₂ : FreeGroupBasis (Fin g) G₂)
    (Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)) (w : ℝ) : Prop :=
  let Q₁ : ℝ → Set (F →* specialUnitaryGroup (Fin 2) ℂ) := fun s => movedRestrictions p j₁ (Φ s)
  let Q₂ : Set (F →* specialUnitaryGroup (Fin 2) ℂ) := movedRestrictions p j₂ id
  let A : Set (F →* Circle) := {χ | abelianRep χ ∈ Q₁ 1 ∩ Q₂}
  ∃ (o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (SU2Rep.irreducibleLocus G₁))
    (o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (SU2Rep.irreducibleLocus G₂))
    (oS : Manifold.Orientation (𝓡 (6 * g - 6)) (SU2Rep.irreducibleLocus Γ))
    (r₁ : SU2Rep.irreducibleLocus G₁ → SU2Rep.irreducibleLocus Γ)
    (r₂ : SU2Rep.irreducibleLocus G₂ → SU2Rep.irreducibleLocus Γ) (I : (F →* Circle) → ℝ),
    IsPresentationOrientation x₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁ ∧
    IsPresentationOrientation x₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₂ ∧
    IsSymplecticOrientation (fun i => p (evenTerms c i)) (fun i => p (oddTerms c i)) oS ∧
    IsMovedRestriction j₁ (Φ 1) r₁ ∧ IsMovedRestriction j₂ id r₂ ∧
    Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) r₁ r₂ ∧
    (∀ χ ∈ A, MeetCleanly (Q₁ 1) Q₂ χ ∧ IsCorrectionTerm c Q₁ Q₂ χ (I χ)) ∧
    w = (∑ᶠ χ ∈ A, I χ) / 2 - Manifold.intersectionNumber o₁ o₂ oS r₁ r₂

end Groups

variable {M : Type*} [TopologicalSpace M]

/-- The homomorphism of fundamental groups induced by the inclusion of a subset `A` of `M` in a
subset `B`. -/
def inclusionHom {A B : Set M} (h : A ⊆ B) {x : M} (hx : x ∈ A) :
    FundamentalGroup ↥A ⟨x, hx⟩ →* FundamentalGroup ↥B ⟨x, h hx⟩ :=
  FundamentalGroup.map ⟨Set.inclusion h, continuous_inclusion h⟩ ⟨x, hx⟩

variable [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **Walker's invariant** of the rational homology 3-sphere `M` with the orientation `o`, computed
from the Heegaard splitting `hs` of `M` into `W₁` and `W₂`, is `v`.

See more: Walker, An extension of Casson's invariant to rational homology spheres (Bull. AMS 22, 1990),
definition of λ
Convention: the sum is divided by |H₁(M)|, as the surgery formula needs (3-surgery on the unknot: -1/6, λ = -1/18); the minus sign is that of S = ∂W₁; χ and χ⁻¹ count once; the isotopy moves W₁ alone and fixes the reducible representations, not those near them, since common irreducible ones can converge to them, as for L(3,1) # L(3,1).

The number `v` is given by `|H₁(M; ℤ)| v = ½ ∑ I(χ) - ⟨R*(W₁), R*(W₂)⟩`, after these choices:
* a base point `x₀` on the Heegaard surface `S = W₁ ∩ W₂`;
* a marking of the splitting (`Casson.IsCassonOrientation.IsMarking`): a disc in `S`, the basis `c`
  of the group of `S` minus the disc, and the bases `x₁`, `x₂` of the groups of `W₁` and `W₂`; they
  fix the orientations of `R*(S)`, `R*(W₁)` and `R*(W₂)`;
* an isotopy `Φ` of the representations of the group of `S` (`IsStratifiedIsotopy`), at the end of
  which `R*(W₁)` is transverse to `R*(W₂)`, with the intersection number `⟨R*(W₁), R*(W₂)⟩`.

The sum is over the characters `χ` of `H₁(M; ℤ)`, and `I(χ)` is Walker's correction term at the
abelian representation of `χ`; the details are in `IsCorrectedIntersection`.  If `H₁(M; ℤ)` is
infinite, there is no marking, hence no value `v`. -/
def IsCorrectedCount (o : Manifold.Orientation (𝓡 3) M) {g : ℕ} {W₁ W₂ : Set M}
    (hs : Manifold3.IsHeegaardSplitting g W₁ W₂) (v : ℝ) : Prop :=
  ∃ (x₀ : M) (hx₀ : x₀ ∈ W₁ ∩ W₂)
    (ψ : EuclideanSpace ℝ (Fin 3) → M) (hψ : x₀ ∈ puncturedSurface W₁ W₂ ψ)
    (ℓ : C(Circle, ↥(puncturedSurface W₁ W₂ ψ)))
    (c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface W₁ W₂ ψ) ⟨x₀, hψ⟩))
    (x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥W₁ ⟨x₀, hx₀.1⟩))
    (x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥W₂ ⟨x₀, hx₀.2⟩))
    (Φ : ℝ → Equiv.Perm
      (FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩ →* specialUnitaryGroup (Fin 2) ℂ)),
    haveI := hs.hasTraceCharts_fst hx₀.1
    haveI := hs.hasTraceCharts_snd hx₀.2
    haveI := hs.hasTraceCharts_inter hx₀
    IsMarking o W₁ W₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂ ∧ IsStratifiedIsotopy Φ ∧
      IsCorrectedIntersection c (inclusionHom Set.sdiff_subset hψ)
        (inclusionHom Set.inter_subset_left hx₀) (inclusionHom Set.inter_subset_right hx₀)
        x₁ x₂ Φ (Manifold3.firstHomologyOrder M * v)

end ComparisonTheorems.Walker

end
