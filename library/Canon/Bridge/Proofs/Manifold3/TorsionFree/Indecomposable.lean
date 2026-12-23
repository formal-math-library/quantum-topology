/-
Indecomposable subgroups of 3-manifold groups have no torsion.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.Orientation
import Canon.Bridge.Proofs.KneserMilnor.Core
import Canon.Bridge.Proofs.KneserMilnor.Nonseparating
import Canon.Bridge.Proofs.Manifold3.CoreExterior.Haken
import Canon.Bridge.Proofs.Manifold3.TorsionFree.Irreducible
import Canon.Bridge.Proofs.Manifold3.TorsionFree.Peripheral
import Canon.Bridge.Proofs.TorusTheorem.Homology.Groups
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.GroupTheory.TreeAction.HandleAddition
import Canon.Lemmas.GroupTheory.TreeSpelling.CoprodTree
import Canon.Lemmas.GroupTheory.TreeSpelling.FreeTreeGraph
import Canon.Lemmas.TwistedAlexander.CircleProduct

/-!
# Indecomposable subgroups of 3-manifold groups have no torsion

A compact orientable 3-manifold is a connected sum of irreducible manifolds and products of the
circle and the sphere, and its group is the free product of their groups.  An infinite group in it
that fixes a vertex in each tree with free edges, given some classes of loops in the boundary are
elliptic, is conjugate into one of the factors, these classes staying peripheral there, and
irreducible manifolds with infinite groups have no second homotopy, so no torsion.

## Main results

* `Manifold3.eq_one_of_isOfFinOrder_of_indecomposable`: indecomposable infinite subgroups.
-/

noncomputable section

open Set Function Topology Metric TopManifold TreeSpelling MulAction
open scoped Manifold ContDiff Topology.Homotopy

namespace Manifold3

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {Q : Type} [Group Q] [Infinite Q]

/-- An infinite group that injects into the group of a prime manifold has no torsion. -/
private theorem eq_one_of_isPrime (P : OrientedManifold.{0} 3) [CompactSpace P.carrier]
    [ConnectedSpace P.carrier] (hP : IsPrime P) (x : P.carrier)
    (ι : Q →* FundamentalGroup P.carrier x) (hι : Injective ι) {q : Q} (hq : IsOfFinOrder q) :
    q = 1 := by
  refine hι (((?_ : ι q = 1)).trans (map_one ι).symm)
  have hg := ι.isOfFinOrder hq
  have := Infinite.of_injective _ hι
  have hm := P.isTopologicalManifold
  have := hm.t2Space
  have := hm.secondCountableTopology
  by_cases hi : IsIrreducible P.carrier
  · obtain ⟨cs, hsm⟩ := exists_smoothStructure_halfSpace hm
    let := cs
    have : IsManifold (𝓡∂ 3) ∞ P.carrier := hsm
    have : IsManifold (𝓡∂ 3) 1 P.carrier := IsManifold.of_le (n := ∞) (by simp)
    exact eq_one_of_isOfFinOrder_of_irreducible (Bridge.isOrientableB_halfSpace_of_isOrientableManifold
      (Export.isOrientableManifold_of_orientation (n := 3) (by norm_num) hm P.orientation)) hi hg
  · obtain ⟨c, hc, hcb⟩ : ∃ c : sphere (0 : E3) 1 × ℝ → P.carrier,
        IsOpenEmbedding c ∧ ¬ BoundsBall (range fun y => c (y, 0)) := by
      by_contra hne
      exact hi fun c hc => by_contra fun hb => hne ⟨c, hc, hb⟩
    have hsep := fun (d : sphere (0 : E3) 1 × ℝ → P.carrier) (hd : IsOpenEmbedding d) =>
      KneserMilnor.boundsBall_of_isPrime hP hd
    obtain ⟨e⟩ := KneserMilnor.nonempty_homeomorph_circle_prod_sphere_of_nonseparating hsep hc
      (by_contra fun hs => hcb (hsep c hc hs)) hcb
    have : SimplyConnectedSpace (sphere (0 : E3) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    obtain ⟨f⟩ := AlgebraicTopology.nonempty_fundamentalGroup_circle_prod_mulEquiv
      (sphere (0 : E3) 1) (e x)
    let F := (FundamentalGroup.mulEquivOfHomotopyEquiv e.toHomotopyEquiv x).trans f
    refine F.injective ((?_ : F (ι q) = 1).trans (map_one F).symm)
    by_contra hne
    exact not_isOfFinOrder_of_isMulTorsionFree hne (F.toMonoidHom.isOfFinOrder hg)

/-- An indecomposable infinite group in the group of a connected sum of primes has no torsion. -/
private theorem eq_one_of_isIteratedConnectedSum (Per : Set Q)
    (hind : ∀ (Y : Type) [MulAction Q Y] (S : SimpleGraph Y), TreeAction.IsFreeOnEdges Q S →
      (∀ c ∈ Per, ∃ y : Y, c • y = y) → ∃ y : Y, ∀ q : Q, q • y = y) :
    ∀ (L : List (OrientedManifold.{0} 3)) (M : OrientedManifold.{0} 3),
      CompactSpace M.carrier → ConnectedSpace M.carrier → L ≠ [] → (∀ P ∈ L, IsPrime P) →
      IsIteratedConnectedSum L M → ∀ (z : M.carrier) (ι : Q →* FundamentalGroup M.carrier z),
      Injective ι → (∀ c ∈ Per, c ≠ 1 → IsPeripheralClass (ι c)) →
      ∀ q : Q, IsOfFinOrder q → q = 1
  | [], _, _, _, h, _, _, _, _, _, _, _, _ => absurd rfl h
  | [P], M, hc, hcc, _, hpr, ⟨e, _⟩, z, ι, hι, _, q, hq => by
    have := e.symm.compactSpace
    have := e.symm.surjective.connectedSpace e.symm.continuous
    let F := FundamentalGroup.mulEquivOfHomotopyEquiv e.symm.toHomotopyEquiv z
    exact eq_one_of_isPrime P (hpr P List.mem_cons_self) (e.symm z) (F.toMonoidHom.comp ι)
      (F.injective.comp hι) hq
  | P :: P' :: L, M, hc, hcc, _, hpr, ⟨K, hK, hsum⟩, z, ι, hι, hPer, q, hq => by
    obtain ⟨⟨hPc, hPcc⟩, hKc, hKcc⟩ := KneserMilnor.compactSpace_connectedSpace_summands hsum
    obtain ⟨A, _, y, e, ⟨x, f, hf⟩, he⟩ := exists_coprod_of_isConnectedSum hsum z
    let B := FundamentalGroup K.carrier y
    let j : Q →* Monoid.Coprod A B := e.symm.toMonoidHom.comp ι
    have hj : Injective j := e.symm.injective.comp hι
    have : Nonempty (CoprodTree.Vertex A B) := ⟨.inl ((1 : Monoid.Coprod A B) : _ ⧸ _)⟩
    have hT := (CoprodTree.tree A B).isFreeOnEdges_graph
    let : MulAction Q (CoprodTree.Vertex A B) := MulAction.compHom _ j
    -- a peripheral class is conjugate into a factor
    have hconj : ∀ c ∈ Per, c ≠ 1 → (∃ h a, j c = h * Monoid.Coprod.inl a * h⁻¹) ∨
        ∃ h b, IsPeripheralClass b ∧ j c = h * Monoid.Coprod.inr b * h⁻¹ := fun c hc hc1 => by
      rcases he _ (hPer c hc hc1) with ⟨h, a, hh⟩ | ⟨h, b, hb, hh⟩
      · exact Or.inl ⟨e.symm h, a, show e.symm (ι c) = _ by
          rw [hh, map_mul, map_mul, map_inv, e.symm_apply_apply]⟩
      · exact Or.inr ⟨e.symm h, b, hb, show e.symm (ι c) = _ by
          rw [hh, map_mul, map_mul, map_inv, e.symm_apply_apply]⟩
    have hfixl : ∀ (h : Monoid.Coprod A B) a, (h * Monoid.Coprod.inl a * h⁻¹) •
        (Sum.inl (QuotientGroup.mk h) : CoprodTree.Vertex A B) = Sum.inl (QuotientGroup.mk h) :=
      fun h a => congrArg Sum.inl (QuotientGroup.eq.2 ⟨a⁻¹, by simp [mul_assoc]⟩)
    have hfixr : ∀ (h : Monoid.Coprod A B) b, (h * Monoid.Coprod.inr b * h⁻¹) •
        (Sum.inr (QuotientGroup.mk h) : CoprodTree.Vertex A B) = Sum.inr (QuotientGroup.mk h) :=
      fun h b => congrArg Sum.inr (QuotientGroup.eq.2 ⟨b⁻¹, by simp [mul_assoc]⟩)
    have hell : ∀ c ∈ Per, ∃ v : CoprodTree.Vertex A B, j c • v = v := fun c hc => by
      by_cases hc1 : c = 1
      · exact ⟨Sum.inl (QuotientGroup.mk 1), by rw [hc1, map_one, one_smul]⟩
      rcases hconj c hc hc1 with ⟨h, a, hh⟩ | ⟨h, b, -, hh⟩
      · exact ⟨_, hh ▸ hfixl h a⟩
      · exact ⟨_, hh ▸ hfixr h b⟩
    obtain ⟨v, hv⟩ := hind _ (CoprodTree.tree A B).graph ⟨hT.isTree, fun g x y h => hT.adj (j g) h,
      fun g x y h hg => hj ((hT.eq_one h hg).trans (map_one j).symm)⟩ hell
    have key : ∀ {D : Type} [Group D] (f : D →* Monoid.Coprod A B), Injective f →
        ∀ g : Monoid.Coprod A B, (∀ r, g⁻¹ * j r * g ∈ f.range) →
        ∃ ι' : Q →* D, Injective ι' ∧ ∀ r, f (ι' r) = g⁻¹ * j r * g := fun {D} _ f hf g h => by
      let φ := (MulAut.conj g⁻¹).toMonoidHom.comp j
      have hφ : ∀ r, φ r ∈ f.range := fun r => by simpa [φ, mul_assoc] using h r
      refine ⟨(MonoidHom.ofInjective hf).symm.toMonoidHom.comp (φ.codRestrict _ hφ),
        fun r s hrs => hj ((MulAut.conj g⁻¹).injective ?_), fun r => ?_⟩
      · exact congrArg Subtype.val ((MonoidHom.ofInjective hf).symm.injective hrs)
      · simp [φ, mul_assoc]
    rcases v with v | v <;> obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective v
    · obtain ⟨ι', hι', -⟩ := key Monoid.Coprod.inl Monoid.Coprod.inl_injective g fun r => by
        have h := QuotientGroup.eq.1 (Sum.inl.inj (hv r)).symm
        simpa [mul_assoc] using h
      exact eq_one_of_isPrime P (hpr P List.mem_cons_self) x (f.comp ι') (hf.comp hι') hq
    · obtain ⟨ι', hι', hι''⟩ := key Monoid.Coprod.inr Monoid.Coprod.inr_injective g fun r => by
        have h := QuotientGroup.eq.1 (Sum.inr.inj (hv r)).symm
        simpa [mul_assoc] using h
      refine eq_one_of_isIteratedConnectedSum Per hind (P' :: L) K hKc hKcc (by simp)
        (fun R hR => hpr R (List.mem_cons_of_mem _ hR)) hK y ι' hι' (fun c hc hc1 => ?_) q hq
      have hne : j c ≠ 1 := fun h => hc1 (hj (h.trans (map_one j).symm))
      rcases hconj c hc hc1 with ⟨h, a, hh⟩ | ⟨h, b, hb, hh⟩
      · exact absurd (hT.eq_of_smul_eq hne (hh ▸ hfixl h a) (hv c)) Sum.inl_ne_inr
      · obtain ⟨u, hu⟩ := QuotientGroup.eq.1
          (Sum.inr.inj (hT.eq_of_smul_eq hne (hv c) (hh ▸ hfixr h b)))
        suffices ι' c = u * b * u⁻¹ from this ▸ hb.conj u
        refine Monoid.Coprod.inr_injective (M := A) ?_
        rw [hι'', hh, map_mul, map_mul, map_inv, hu]
        rw [mul_inv_rev, inv_inv]
        simp [mul_assoc]

/-- **Indecomposable subgroups have no torsion.** An infinite group in the group of a compact
connected oriented 3-manifold has no torsion if it fixes a vertex in each tree on whose edges it acts
freely and in which some classes of loops in the boundary are elliptic. -/
theorem eq_one_of_isOfFinOrder_of_indecomposable
    {N : Type} [TopologicalSpace N] [CompactSpace N] [ConnectedSpace N]
    (hO : Canon.IsOrientableManifold 3 N) {x₀ : N}
    (Per : Set Q) (hind : ∀ (Y : Type) [MulAction Q Y] (S : SimpleGraph Y),
      TreeAction.IsFreeOnEdges Q S → (∀ c ∈ Per, ∃ y : Y, c • y = y) → ∃ y : Y, ∀ q : Q, q • y = y)
    (ι : Q →* FundamentalGroup N x₀) (hι : Injective ι)
    (hPer : ∀ c ∈ Per, c ≠ 1 → IsPeripheralClass (ι c)) {q : Q} (hq : IsOfFinOrder q) : q = 1 := by
  obtain ⟨oT⟩ := Export.nonempty_orientation_of_isOrientableManifold hO
  let M : OrientedManifold.{0} 3 :=
    { carrier := N
      isTopologicalManifold := IsTopologicalManifold.ofOther hO.1
      orientation := oT }
  have : CompactSpace M.carrier := ‹CompactSpace N›
  have : ConnectedSpace M.carrier := ‹ConnectedSpace N›
  by_cases hS : Nonempty (M.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  · obtain ⟨e⟩ := hS
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    have : SimplyConnectedSpace N := e.toHomotopyEquiv.simplyConnectedSpace
    exact hι (Subsingleton.elim _ _)
  obtain ⟨L, hL, hmem, hsum⟩ := KneserMilnor.exists_prime_decomposition M hS
    (KneserMilnor.exists_bound_nonplanarParts M.carrier M.isTopologicalManifold)
  exact eq_one_of_isIteratedConnectedSum Per hind L M ‹_› ‹_› hL
    (fun P hP => (hmem P hP).2.2.2) hsum x₀ ι hι hPer q hq

end Manifold3

end
