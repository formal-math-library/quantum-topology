/-
Framed local systems for `PGL_m` on a surface with punctures.
-/
import Canon.FockGoncharov.HigherTeichmuller.Flag
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.CategoryTheory.SingleObj

/-!
# Framed local systems on punctured surfaces

A surface with punctures is given by a space `M` and a finite set `P` of its points, the surface
being the complement of `P`.  A local system is a functor from the fundamental groupoid to the
group, a framing gives at each puncture a flat field of flags on a punctured neighbourhood.

## Main definitions

* `FockGoncharov.FramedLocalSystem K m P`: a framed `PGL_m(K)`-local system on the complement.
* `FockGoncharov.FramedLocalSystem.IsIsomorphism`, `FockGoncharov.FramedLocalSystem.IsIsomorphic`:
  isomorphisms of framed local systems.
* `FockGoncharov.FramedLocalSystem.monodromy`: the monodromy at a base point.
* `FockGoncharov.FramedLocalSystem.pushforward`: transport by a homeomorphism of the surface.
* `FockGoncharov.FramedLocalSystem.IsLimit`: convergence of framed local systems.
-/

open scoped MatrixGroups
open CategoryTheory Filter Topology Matrix

namespace FockGoncharov

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}

/-- The parallel transport of a functor `ρ : Π₁(X) ⥤ G` along a path. -/
def transport {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]
    (ρ : FundamentalGroupoid X ⥤ SingleObj G) {x y : X} (γ : Path x y) : G :=
  ρ.map (FundamentalGroupoid.fromPath ⟦γ⟧)

/-- A **framed `PGL_m(K)`-local system** on the punctured surface `M ∖ P`: a local system, given by
its parallel transport along the paths of `M ∖ P`, and for each puncture `p` a flat section of
the associated bundle of complete flags over a punctured neighbourhood of `p`.

See more: fock-goncharov-moduli-local-systems p.8
Convention: this is the case G = PGL_m with punctures alone, no marked arcs on a boundary; a local system is a functor from the fundamental groupoid to the group, trivialised at each point; a section is given on all of M ∖ P and only its germ at the puncture is used, so isomorphism compares germs. -/
structure FramedLocalSystem (K : Type v) [Field K] (m : ℕ) {M : Type u} [TopologicalSpace M]
    (P : Finset M) where
  /-- The parallel transport. -/
  localSystem : FundamentalGroupoid ↥((P : Set M)ᶜ) ⥤ SingleObj PGL(m, K)
  /-- The flag at a point near a puncture. -/
  flag : P → ↥((P : Set M)ᶜ) → Flag K m
  /-- Near each puncture the flags are carried to one another by parallel transport. -/
  flag_flat : ∀ p : P, ∃ U ∈ 𝓝 (p : M), ∀ (x y : ↥((P : Set M)ᶜ)) (γ : Path x y),
    (∀ t, (γ t : M) ∈ U) → flag p y = transport localSystem γ • flag p x

namespace FramedLocalSystem

/-- An **isomorphism** of framed local systems: a change of trivialisation `η` that carries the
transport of the first to that of the second, and its flags near each puncture to those of the
second.

See more: fock-goncharov-moduli-local-systems p.8 -/
def IsIsomorphism (L L' : FramedLocalSystem K m P) (η : ↥((P : Set M)ᶜ) → PGL(m, K)) : Prop :=
  (∀ (x y : ↥((P : Set M)ᶜ)) (γ : Path x y),
    transport L'.localSystem γ = η y * transport L.localSystem γ * (η x)⁻¹) ∧
  ∀ p : P, ∀ᶠ z in comap Subtype.val (𝓝 (p : M)), L'.flag p z = η z • L.flag p z

/-- Two framed local systems are **isomorphic** when there is an isomorphism between them.

See more: fock-goncharov-moduli-local-systems p.8 -/
def IsIsomorphic (L L' : FramedLocalSystem K m P) : Prop :=
  ∃ η, IsIsomorphism L L' η

/-- The **monodromy** of a framed local system: the homomorphism from the fundamental group at
`x₀` given by parallel transport along loops.

See more: fock-goncharov-moduli-local-systems p.10
Convention: a loop acts by its transport, so the loop p followed by q goes to the transport of q times that of p, as the product in Mathlib's fundamental group. -/
def monodromy (L : FramedLocalSystem K m P) (x₀ : ↥((P : Set M)ᶜ)) :
    FundamentalGroup ↥((P : Set M)ᶜ) x₀ →* PGL(m, K) where
  toFun γ := L.localSystem.map γ
  map_one' := L.localSystem.map_id _
  map_mul' γ δ := L.localSystem.map_comp δ γ

/-- A homeomorphism of `M` that preserves `P`, as one of the punctured surface. -/
def restrictHomeomorph (h : M ≃ₜ M) (hP : ∀ x, h x ∈ P ↔ x ∈ P) :
    ↥((P : Set M)ᶜ) ≃ₜ ↥((P : Set M)ᶜ) :=
  h.subtype fun x => not_congr (hP x).symm

/-- The **transport** of a framed local system by a homeomorphism `h` of the surface preserving
the punctures: its transport along a path is that of the old one along the preimage, and its
flags near `p` are the old ones near `h⁻¹ p`.  It is the action of the mapping class group.

See more: fock-goncharov-moduli-local-systems p.14
Convention: homeomorphisms reversing orientation are allowed; isotopic ones give isomorphic results. -/
noncomputable def pushforward (L : FramedLocalSystem K m P) (h : M ≃ₜ M)
    (hP : ∀ x, h x ∈ P ↔ x ∈ P) : FramedLocalSystem K m P where
  localSystem := FundamentalGroupoid.map ((restrictHomeomorph h hP).symm : C(_, _)) ⋙ L.localSystem
  flag p x := L.flag ⟨h.symm p, (hP _).1 (by simp)⟩ ((restrictHomeomorph h hP).symm x)
  flag_flat p := by
    obtain ⟨U, hU, hflat⟩ := L.flag_flat ⟨h.symm p, (hP _).1 (by simp)⟩
    refine ⟨h.symm ⁻¹' U, h.symm.continuous.continuousAt.preimage_mem_nhds hU, fun x y γ hγ => ?_⟩
    exact hflat _ _ (γ.map (restrictHomeomorph h hP).symm.continuous) hγ

/-- The sequence `Lₖ` of complex framed local systems **converges** to `L` in the moduli space, whose
points are the framed local systems up to isomorphism: there are systems `L'ₖ` isomorphic to the
`Lₖ` such that

* the transport of `L'ₖ` along every path converges in `PGL_m(ℂ)` to that of `L`;
* each puncture has one neighbourhood on which the framings of all the `L'ₖ` are flat, and there
  their flags converge to those of `L`.

See more: fock-goncharov-moduli-local-systems p.8
See more: fock-goncharov-moduli-local-systems p.37
Convention: the classical topology of complex points is used, with limits of representatives, since a sequence in a quotient by a group converges exactly when suitable representatives do; limits need not be unique, as a unipotent monodromy degenerates to the trivial one; it serves to say that a locus is dense in the moduli space. -/
def IsLimit {P : Finset M} (Lseq : ℕ → FramedLocalSystem ℂ m P)
    (L : FramedLocalSystem ℂ m P) : Prop :=
  ∃ L' : ℕ → FramedLocalSystem ℂ m P, (∀ k, (Lseq k).IsIsomorphic (L' k)) ∧
    (∀ (x y : ↥((P : Set M)ᶜ)) (γ : Path x y), Tendsto
      (fun k => (transport (L' k).localSystem γ : GL (Fin m) ℂ ⧸ Subgroup.center (GL (Fin m) ℂ)))
      atTop (𝓝 (transport L.localSystem γ))) ∧
    ∀ p : P, ∃ U ∈ 𝓝 (p : M),
      (∀ (k : ℕ) (x y : ↥((P : Set M)ᶜ)) (γ : Path x y), (∀ t, (γ t : M) ∈ U) →
        (L' k).flag p y = transport (L' k).localSystem γ • (L' k).flag p x) ∧
      ∀ z : ↥((P : Set M)ᶜ), (z : M) ∈ U →
        Tendsto (fun k => (L' k).flag p z) atTop (𝓝 (L.flag p z))

end FramedLocalSystem

end FockGoncharov
