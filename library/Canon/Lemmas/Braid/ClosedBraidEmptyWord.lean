/-
The generators of the group of a closed braid on at least two strands: the empty word.
-/
import Canon.Lemmas.Braid.ClosedBraidTubeMeridian
import Canon.Lemmas.Braid.ClosedBraid.WordMoves
import Canon.Lemmas.Braid.StrandMoves
import Canon.Lemmas.Alexander.MultivariableInvariance
import Canon.Lemmas.Knot.Sphere

/-!
# The generators of the group of a closed braid: the empty word

The presentation of the group of the closed braid of a word `w` by the Artin relators of `w`, in
which the inverses of the generators are meridians
(`Braid.IsClosedBraidFrom.exists_mulEquiv_presentedGroup_isMeridian`), is read off the slices of
the closed braid and needs a non-empty word.  On at least two strands the closed braid of the
empty word is isotopic, with the same base slots, to the closed braid of the word `σ₀ σ₀⁻¹`
(`Braid.IsClosedBraidFrom.exists_isotopic_append_cancel`), which has the same Artin relators and
the same permutation of the strands.  Since orientation-preserving diffeomorphisms of the
3-sphere carry meridians to meridians, the presentation passes from one closed braid to the
other.

* `Knot.Link.IsMeridian.map_mapDiffeoComplementHomeomorph`: orientation-preserving
  diffeomorphisms carry meridians to meridians.
* `Knot.Link.IsotopicB.exists_mulEquiv_isMeridian`: presentations in which prescribed elements
  are meridians pass through isotopies.
* `Braid.artinRelator_cancel`: a letter followed by its inverse has the Artin relators of the
  empty word.
* `Braid.IsClosedBraidFrom.exists_mulEquiv_presentedGroup_isMeridian_of_two_le`,
  `Braid.IsClosedBraidFrom.exists_mulEquiv_presentedGroup_of_two_le`: the presentation of the
  group of a closed braid on at least two strands, for every word.
-/

open scoped Manifold ContDiff
open Metric FundamentalGroup

namespace Knot

namespace Link

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **Diffeomorphisms carry meridians to meridians.**  Let `Φ` be an orientation-preserving
diffeomorphism of the 3-sphere.  The homeomorphism `y ↦ Φ⁻¹ y` from the complement of the image
of a link `L` under `Φ` to the complement of `L` carries every meridian of a component of the
image to a meridian of the same component of `L`. -/
theorem IsMeridian.map_mapDiffeoComplementHomeomorph
    {Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ)
    {i : Fin n} {x : (L.mapDiffeo Φ).complement}
    {g : FundamentalGroup (L.mapDiffeo Φ).complement x} (h : (L.mapDiffeo Φ).IsMeridian i g) :
    L.IsMeridian i (FundamentalGroup.map
      (L.mapDiffeoComplementHomeomorph Φ : C((L.mapDiffeo Φ).complement, L.complement)) x g) := by
  obtain ⟨T', hT', γ', rfl⟩ := h
  have hΦ' : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ.symm :=
    Manifold.Orientation.Preserves.of_inverse hΦ Φ.apply_symm_apply
      (Φ.mdifferentiable (by simp)) (Φ.symm.mdifferentiable (by simp))
  let T : Tube L := (T'.mapDiffeo Φ.symm).copy L fun j t => by
    show L j t = Φ.symm (Φ (L j t))
    rw [Φ.symm_apply_apply]
  have hT : T.PreservesOrientation (Manifold.sphereOrientation 3) := hT'.mapDiffeo hΦ'
  refine ⟨T, hT, γ'.map (L.mapDiffeoComplementHomeomorph Φ).continuous, ?_⟩
  rw [map_fundamentalGroupMulEquivOfPath]
  rfl

/-- **Presentations in which prescribed elements are meridians pass through diffeomorphisms.**
Let `Φ` be an orientation-preserving diffeomorphism of the 3-sphere, `G` a group and `P i g` a
relation between the components of a link `L` and the elements of `G`.  If at every base point
the group of the image of `L` under `Φ` has an isomorphism from `G` that sends every `g` with
`P i g` to a meridian of the `i`-th component, then so has the group of `L`. -/
theorem exists_mulEquiv_isMeridian_of_mapDiffeo
    {Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ)
    {G : Type*} [Group G] (P : Fin n → G → Prop)
    (H : ∀ x' : (L.mapDiffeo Φ).complement,
      ∃ E' : G ≃* FundamentalGroup (L.mapDiffeo Φ).complement x',
        ∀ (i : Fin n) (g : G), P i g → (L.mapDiffeo Φ).IsMeridian i (E' g))
    (x : L.complement) :
    ∃ E : G ≃* FundamentalGroup L.complement x,
      ∀ (i : Fin n) (g : G), P i g → L.IsMeridian i (E g) := by
  obtain ⟨x', rfl⟩ := (L.mapDiffeoComplementHomeomorph Φ).surjective x
  obtain ⟨E', hE'⟩ := H x'
  let e : FundamentalGroup (L.mapDiffeo Φ).complement x' ≃*
      FundamentalGroup L.complement (L.mapDiffeoComplementHomeomorph Φ x') :=
    MulEquiv.ofBijective (FundamentalGroup.map
      (L.mapDiffeoComplementHomeomorph Φ : C((L.mapDiffeo Φ).complement, L.complement)) x')
      (map_homeomorph_bijective _ x')
  exact ⟨E'.trans e, fun i g hg =>
    IsMeridian.map_mapDiffeoComplementHomeomorph hΦ (hE' i g hg)⟩

/-- **Presentations in which prescribed elements are meridians pass through isotopies.**  Let
`L` and `L'` be isotopic links of the 3-sphere, `G` a group and `P i g` a relation between the
components and the elements of `G`.  If at every base point the group of `L'` has an isomorphism
from `G` that sends every `g` with `P i g` to a meridian of the `i`-th component, then so has
the group of `L`. -/
theorem IsotopicB.exists_mulEquiv_isMeridian
    {L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsotopicB L')
    {G : Type*} [Group G] (P : Fin n → G → Prop)
    (H : ∀ x' : L'.complement, ∃ E' : G ≃* FundamentalGroup L'.complement x',
      ∀ (i : Fin n) (g : G), P i g → L'.IsMeridian i (E' g))
    (x : L.complement) :
    ∃ E : G ≃* FundamentalGroup L.complement x,
      ∀ (i : Fin n) (g : G), P i g → L.IsMeridian i (E g) := by
  obtain ⟨φ, hφ, hφ0, hφ1⟩ := h.exists_diffeomorph_family_sphere
  obtain rfl : L.mapDiffeo (φ 1) = L' := Link.ext hφ1
  exact exists_mulEquiv_isMeridian_of_mapDiffeo
    ((Manifold.sphereOrientation 3).preserves_of_diffeomorph_family φ hφ hφ0 1) P H x

end Link

end Knot

namespace Braid

open ClosedBraid

variable {n m : ℕ}

/-- A letter followed by its inverse acts trivially on the free group. -/
theorem artinWordEquiv_cancel (i : Fin (n - 1)) (b : Bool) (g : FreeGroup (Fin n)) :
    artinWordEquiv [(i, b), (i, !b)] g = g := by
  cases b
  · exact MulEquiv.apply_symm_apply (artinLetterEquiv (i, true)) g
  · exact MulEquiv.symm_apply_apply (artinLetterEquiv (i, true)) g

/-- A letter followed by its inverse has the Artin relators of the empty word. -/
theorem artinRelator_cancel (i : Fin (n - 1)) (b : Bool) :
    artinRelator [(i, b), (i, !b)] = artinRelator ([] : List (Fin (n - 1) × Bool)) := by
  funext k
  rw [artinRelator, artinRelator, artinWordEquiv_cancel, artinWordEquiv_nil]

variable {w : List (Fin (n - 1) × Bool)}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m} {f : Fin m → Fin n}

/-- **The Artin generators of a closed braid on at least two strands are inverses of
meridians.**  Let `L` be the closed braid of a word `w` on `n ≥ 2` strands whose component `c`
starts in the slot `f c`, seen in the 3-sphere.  At every base point the group of `L` has a
presentation `E` by the Artin relators of `w` in which the inverse of the generator `x_k` is a
meridian of the component `c`, for every slot `k` of the cycle of `f c`.  For the empty word
the closed braid is isotopic to that of `σ₀ σ₀⁻¹`, which has the same relators. -/
theorem IsClosedBraidFrom.exists_mulEquiv_presentedGroup_isMeridian_of_two_le (hn : 2 ≤ n)
    (hL : IsClosedBraidFrom w f L) (x : L.toSphere.complement) :
    ∃ E : PresentedGroup (Set.range (artinRelator w)) ≃*
        FundamentalGroup L.toSphere.complement x,
      ∀ (c : Fin m) (k : Fin n), (strandPerm w).SameCycle (f c) k →
        L.toSphere.IsMeridian c (E (PresentedGroup.of k))⁻¹ := by
  rcases eq_or_ne w [] with rfl | hw
  · let i : Fin (n - 1) := ⟨0, by omega⟩
    obtain ⟨L', hL', hiso⟩ := hL.exists_isotopic_append_cancel i true
    have hne : ([] ++ [(i, true), (i, !true)] : List (Fin (n - 1) × Bool)) ≠ [] := by simp
    have key : ∀ x' : L'.toSphere.complement,
        ∃ E' : PresentedGroup (Set.range (artinRelator ([] : List (Fin (n - 1) × Bool)))) ≃*
            FundamentalGroup L'.toSphere.complement x',
          ∀ (c : Fin m) (g : PresentedGroup
              (Set.range (artinRelator ([] : List (Fin (n - 1) × Bool))))),
            (∃ k : Fin n, (strandPerm ([] : List (Fin (n - 1) × Bool))).SameCycle (f c) k ∧
              g = (PresentedGroup.of k)⁻¹) → L'.toSphere.IsMeridian c (E' g) := by
      intro x'
      have h := hL'.exists_mulEquiv_presentedGroup_isMeridian hne x'
      rw [List.nil_append, artinRelator_cancel, strandPerm_cancel] at h
      obtain ⟨E', hE'⟩ := h
      refine ⟨E', ?_⟩
      rintro c g ⟨k, hk, rfl⟩
      rw [map_inv]
      exact hE' c k hk
    obtain ⟨E, hE⟩ := hiso.toSphere.exists_mulEquiv_isMeridian _ key x
    refine ⟨E, fun c k hk => ?_⟩
    have h := hE c _ ⟨k, hk, rfl⟩
    rwa [map_inv] at h
  · exact hL.exists_mulEquiv_presentedGroup_isMeridian hw x

/-- **The Artin generators of a closed braid on at least two strands in homology.**  Let `L` be
the closed braid of a word `w` on `n ≥ 2` strands whose component `c` starts in the slot `f c`,
seen in the 3-sphere, and `ψ` a homomorphism from its group to the free abelian group on the
components that sends the meridians of the component `i` to the basis vector `e_i`.  Then the
group has a presentation `E` by the Artin relators of `w` such that `ψ` sends the generator
`x_k` to `-e_c`, for every slot `k` of the cycle of `f c`. -/
theorem IsClosedBraidFrom.exists_mulEquiv_presentedGroup_of_two_le (hn : 2 ≤ n)
    (hL : IsClosedBraidFrom w f L) (x : L.toSphere.complement)
    (ψ : FundamentalGroup L.toSphere.complement x →* Multiplicative (Fin m → ℤ))
    (hmer : ∀ i g, L.toSphere.IsMeridian i g → ψ g = Multiplicative.ofAdd (Pi.single i 1)) :
    ∃ E : PresentedGroup (Set.range (artinRelator w)) ≃*
        FundamentalGroup L.toSphere.complement x,
      ∀ (c : Fin m) (k : Fin n), (strandPerm w).SameCycle (f c) k →
        ψ (E (PresentedGroup.of k)) = Multiplicative.ofAdd (-Pi.single c 1) := by
  obtain ⟨E, hE⟩ := hL.exists_mulEquiv_presentedGroup_isMeridian_of_two_le hn x
  refine ⟨E, fun c k hk => ?_⟩
  have h := hmer c _ (hE c k hk)
  rw [map_inv, inv_eq_iff_eq_inv] at h
  rw [h]
  rfl

end Braid
