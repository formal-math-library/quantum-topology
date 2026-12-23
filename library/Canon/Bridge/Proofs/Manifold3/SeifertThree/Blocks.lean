/-
Seifert blocks on a Seifert fibred manifold over the sphere with at most three exceptional fibres.
-/
import Canon.Bridge.Proofs.Heegaard.SmallModel
import Canon.Bridge.Proofs.Manifold3.SeifertThree.BlocksFilling
import Canon.Bridge.Proofs.Manifold3.SeifertThree.Fibres
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold3.DehnFillingUnique
import Canon.Lemmas.Manifold3.SeifertBlocks.KeyChain
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Diffeomorph

/-!
# Seifert blocks of a fibration over the sphere

A closed oriented smooth 3-manifold with a Seifert fibration over the sphere with at most three
exceptional fibres has the Seifert invariants of a surgery on the key chain, so it is homeomorphic
and hence diffeomorphic to it, and the blocks of the surgery give blocks of the manifold; a
diffeomorphism that reverses orientation negates the slopes.  So the blocks have the slopes up to
sign.

## Main results

* `Manifold3.exists_seifertBlocks_of_isSeifertManifold`;
* `Manifold3.SeifertFibration.exists_seifertBlocks`.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

/-- A Seifert manifold over the sphere with three slopes and no boundary is a filling of pants
times the circle. -/
private theorem exists_filling {X : Type*} [TopologicalSpace X] {r₀ r₁ r₂ : ℚ}
    (h : IsSeifertManifold 0 0 [r₀, r₁, r₂] X) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (j : holedAnnulus 1 × Circle → Y),
      IsDehnFillingVia j (fun i : Fin 3 => boundaryTorus 1 i)
        (fun i => slopeCurve (boundaryCircle 1 i) ([r₀, r₁, r₂].getD i 0)) ∧
      Nonempty (Y ≃ₜ X) := by
  obtain ⟨Y, _, j, f, hfill, hf, hrel⟩ := h
  refine ⟨Y, inferInstance, j, hfill, ?_⟩
  have hinj : Injective f := fun y y' he => by
    rcases (hrel y y').1 he with hy | ⟨x₁, x₂, ⟨i, i', u, t, -, hglue⟩, -⟩
    · exact hy
    · rw [if_pos le_rfl] at hglue
      obtain ⟨⟨k, hk⟩, -⟩ := hglue
      have hi := i.isLt
      have hi' := i'.isLt
      simp only [List.length_cons, List.length_nil, genusHoles] at hk hi hi'
      rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at hi hi' <;> omega
  exact ⟨IsHomeomorph.homeomorph f
    (isHomeomorph_iff_isQuotientMap_injective.2 ⟨hf, hinj⟩)⟩

/-- Seifert manifolds over the sphere with three slopes and no boundary are determined by the
slopes. -/
theorem nonempty_homeomorph_of_isSeifertManifold_three {X X' : Type*} [TopologicalSpace X]
    [TopologicalSpace X'] {r₀ r₁ r₂ : ℚ} (h : IsSeifertManifold 0 0 [r₀, r₁, r₂] X)
    (h' : IsSeifertManifold 0 0 [r₀, r₁, r₂] X') : Nonempty (X ≃ₜ X') := by
  obtain ⟨Y, _, j, hj, ⟨e⟩⟩ := exists_filling h
  obtain ⟨Y', _, j', hj', ⟨e'⟩⟩ := exists_filling h'
  obtain ⟨g, -⟩ := hj.exists_homeomorph hj'
  exact ⟨(e.symm.trans g).trans e'⟩

/-- A diffeomorphism of a connected manifold preserves or reverses orientation. -/
theorem preserves_or_preserves_neg_of_diffeomorph {M M' : Type*} [TopologicalSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) 1 M']
    (o : Manifold.Orientation (𝓡 3) M) (o' : Manifold.Orientation (𝓡 3) M')
    (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M') : o.Preserves o' Φ ∨ o.Preserves (-o') Φ := by
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  have hb : ∀ y, Bijective (mfderiv (𝓡 3) (𝓡 3) Φ y) := fun y =>
    (Φ.isLocalDiffeomorph y).bijective_mfderiv (by simp)
  have hs : ∀ y, ContMDiffAt (𝓡 3) (𝓡 3) 1 Φ y := fun y =>
    (Φ.contMDiff.of_le (by simp)).contMDiffAt
  rcases Manifold.Orientation.preservesAt_or_neg o o' (hb x₀) with h | h
  · exact Or.inl fun x => Manifold.Orientation.PreservesAt.of_isPreconnected isPreconnected_univ
      (fun y _ => hs y) (fun y _ => hb y) (mem_univ x₀) h (mem_univ x)
  · exact Or.inr fun x => Manifold.Orientation.PreservesAt.of_isPreconnected isPreconnected_univ
      (fun y _ => hs y) (fun y _ => hb y) (mem_univ x₀) h (mem_univ x)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A closed oriented 3-manifold that is a Seifert manifold over the sphere with three slopes has
Seifert blocks with these slopes up to one sign: their multiplicities are the denominators. -/
theorem exists_seifertBlocks_of_isSeifertManifold (o : Manifold.Orientation (𝓡 3) M)
    (q : Fin 3 → ℚ) (hq : IsSeifertManifold 0 0 [q 0, q 1, q 2] M) :
    ∃ α a b : Fin 3 → ℤ, Nonempty (SeifertBlocks o α (fun i => ((q i).den : ℤ)) a b) ∧
      ∀ i, α i = (q i).num ∨ α i = -(q i).num := by
  have hcop : ∀ i, IsCoprime (q i).num ((q i).den : ℤ) := fun i =>
    Int.isCoprime_iff_nat_coprime.2 (by simpa using (q i).reduced)
  choose u v huv using hcop
  obtain ⟨M₀, _, _, _, _, _, o₀, ⟨B⟩⟩ := KeyChain.exists_seifertBlocks (fun i => (q i).num)
    (fun i => ((q i).den : ℤ)) (fun i => -v i) u fun i => by linarith [huv i]
  have h0 : IsSeifertManifold 0 0 [q 0, q 1, q 2] M₀ := by
    have h := B.isSeifertManifold fun i => by exact_mod_cast (q i).pos
    simpa [Rat.num_div_den] using h
  obtain ⟨e⟩ := nonempty_homeomorph_of_isSeifertManifold_three h0 hq
  obtain ⟨N, ⟨ψ⟩⟩ := Bridge.exists_closedOrientedManifold_diffeomorph o
  have : ConnectedSpace M₀ := e.symm.surjective.connectedSpace e.symm.continuous
  have : ConnectedSpace N.carrier :=
    ψ.toHomeomorph.symm.surjective.connectedSpace ψ.toHomeomorph.symm.continuous
  obtain ⟨Φ₀⟩ := Canon.nonempty_diffeomorph_of_homeomorph o₀.toOther N.orientation
    (e.trans ψ.toHomeomorph.symm)
  rcases preserves_or_preserves_neg_of_diffeomorph o₀ o (Φ₀.trans ψ) with hΦ | hΦ
  · exact ⟨_, _, _, ⟨B.map _ hΦ⟩, fun i => .inl rfl⟩
  · have B' := (B.map _ hΦ).reverse
    rw [Manifold.Orientation.neg_neg] at B'
    exact ⟨_, _, _, ⟨B'⟩, fun i => .inr rfl⟩

/-- **Seifert blocks of a fibration over the sphere.**  A closed oriented 3-manifold with a
Seifert fibration over the sphere with at most three exceptional fibres has Seifert blocks with
positive multiplicities, at least `2` if there are three exceptional fibres. -/
theorem SeifertFibration.exists_seifertBlocks (S : SeifertFibration M)
    (o : Manifold.Orientation (𝓡 3) M) (hB : Nonempty (Quotient S.fibres ≃ₜ OnePoint ℂ))
    (hle : S.regularPartᶜ.encard ≤ 3) :
    ∃ α β a b : Fin 3 → ℤ, Nonempty (SeifertBlocks o α β a b) ∧ (∀ i, 0 < β i) ∧
      (S.regularPartᶜ.encard = 3 → ∀ i, 2 ≤ β i) := by
  obtain ⟨r, hlen, hr, hden⟩ := S.exists_isSeifertManifold_of_sphere o hB hle
  obtain ⟨r₀, r₁, r₂, rfl⟩ := List.length_eq_three.1 hlen
  obtain ⟨α, a, b, hblocks, -⟩ := exists_seifertBlocks_of_isSeifertManifold o ![r₀, r₁, r₂] hr
  refine ⟨α, _, a, b, hblocks, fun i => by exact_mod_cast Rat.pos _, fun h i => ?_⟩
  exact_mod_cast hden h (![r₀, r₁, r₂] i) (by fin_cases i <;> simp)

end Manifold3
