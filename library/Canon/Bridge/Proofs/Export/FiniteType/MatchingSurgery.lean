import Canon.Bridge.Proofs.Export.FiniteType.MatchingValue
import Canon.Bridge.Proofs.Export.FiniteType.MatchingTransfer

/-!
# The LMO invariant at surgeries on matched configurations

Alternating sums of homology spheres presented by framed closures of pure braids of this library
that realise a matching, a Borromean braid inserted at every node.

## Main results

* `Export.component_map_surgerySum_matching`: the part of degree `n` is the graph of the matching.
-/

noncomputable section

open scoped Manifold commutatorElement

namespace Export

open Jacobi

variable {n N : ℕ} {τ : Equiv.Perm (Fin (2 * n) × Fin 3)}
  {Z : (Manifold3.HomologySphereClass →₀ ℚ) →ₗ[ℚ] Space.Completed ℚ}
  (hZ : ∀ (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) (z : Space.Completed ℂ),
      LMO.IsValue M z → Space.Completed.baseChange (algebraMap ℚ ℂ)
        (Z (Finsupp.single (Quot.mk _ ⟨M, hM⟩) 1)) = z)

include hZ

/-- **Surgeries on a matched configuration.** The alternating sum of homology spheres presented by
rings clasping leaves, the leaves clasped along a matching, with Borromean braids inserted on the
three rings of every node, has as part of degree `n` of the LMO invariant the graph of the
matching. -/
theorem component_map_surgerySum_matching (hτ : Function.Involutive τ) (hne : ∀ a, τ a ≠ a)
    {β : Braid.BraidGroup N} (hβ : β ∈ Braid.PureBraidGroup N)
    (leaf ring : Fin (2 * n) × Fin 3 → Fin N)
    (e : (Fin (2 * n) × Fin 3) ⊕ (Fin (2 * n) × Fin 3) ≃ Fin N)
    (hleaf : ∀ s, e (.inl s) = leaf s) (hring : ∀ s, e (.inr s) = ring s)
    (hll : ∀ s t, s ≠ t → crossingCount β id s(leaf s, leaf t) = if τ s = t then 2 else 0)
    (hrl : ∀ s t, crossingCount β id s(ring s, leaf t) = if s = t then -2 else 0)
    (hrr : ∀ s t, s ≠ t → crossingCount β id s(ring s, ring t) = 0)
    (h₀ : Fin (2 * n) → 0 < N - 1) (h₁ : Fin (2 * n) → 1 < N - 1)
    (g : Fin (2 * n) → Braid.BraidGroup N)
    (hg : ∀ i (k0 : 0 < N) (k1 : 1 < N) (k2 : 2 < N),
      Braid.BraidGroup.toPerm N (g i) ⟨1, k1⟩ = ring (i, 0) ∧
        Braid.BraidGroup.toPerm N (g i) ⟨2, k2⟩ = ring (i, 1) ∧
          Braid.BraidGroup.toPerm N (g i) ⟨0, k0⟩ = ring (i, 2))
    (W : Finset (Fin (2 * n)) → BordismB.ClosedOrientedManifold 3)
    (hW : ∀ S, Manifold3.IsIntegralHomologySphere (𝓡 3) (W S).carrier)
    (h : ∀ S, ∃ (m : ℕ) (lab : Fin N → Fin m)
      (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
      (IsBraidClosureThrough (β * keptProd (fun i => g i *
          ⁅Braid.BraidGroup.σ (⟨0, h₀ i⟩ : Fin (N - 1)) ^ 2, Braid.BraidGroup.σ ⟨1, h₁ i⟩ ^ 2⁆ *
          (g i)⁻¹) S) lab L.toLink ∧
        ∀ p, L.framing (lab p) = 0) ∧
        Kirby.IsSurgery L (W S).carrier (W S).orientation)
    (D : Jacobi.Diagram (Fin (2 * n)) Empty) (hD : ∀ a, D.pair (.inl a) = .inl (τ a)) :
    GradedCompletion.component (Space.degreePart ℚ) n
        (Z (∑ S, (-1 : ℚ) ^ S.card •
          Finsupp.single (Manifold3.HomologySphereClass.mk (W S) (hW S)) 1)) = D.cls ℚ := by
  classical
  set Φ := Bridge.Braid.groupEquiv N
  obtain ⟨c, hc, hsum⟩ := lmapDomain_surgerySum _ W hW h
  set b : Fin (2 * n) → Canon.BraidGroup N :=
    fun i => Φ (g i) * Canon.BraidGroup.borromeanBraid N * (Φ (g i))⁻¹ with hb
  have hkept : ∀ S, Φ (β * keptProd (fun i => g i *
      ⁅Braid.BraidGroup.σ (⟨0, h₀ i⟩ : Fin (N - 1)) ^ 2, Braid.BraidGroup.σ ⟨1, h₁ i⟩ ^ 2⁆ *
      (g i)⁻¹) S) = Φ β * keptProd b S := fun S => by
    rw [map_mul, groupEquiv_keptProd]
    refine congrArg _ (congrArg (keptProd · S) (funext fun i => ?_))
    simp only [hb, map_mul, map_inv, Φ, groupEquiv_borromean]
  have hclass := classMap_mul_prod_sub_one_of_isClosureClass (β := Φ β) (b := b)
    (φ := fun _ => 0) (c := c) fun S => hkept S ▸ hc S
  rw [pow_mul, neg_one_sq, one_pow, one_smul] at hclass
  have hx : (∑ S, (-1 : ℚ) ^ S.card •
      Finsupp.single (Manifold3.HomologySphereClass.mk (W S) (hW S)) 1) =
      Finsupp.mapDomain Manifold3.HomologySphereClass.otherEquiv.symm
        (Canon.BraidGroup.classMap N (fun _ => 0)
          (Canon.BraidGroup.insertionProduct (Φ β) fun i => Φ (g i))) := by
    rw [show Canon.BraidGroup.classMap N (fun _ => 0)
        (Canon.BraidGroup.insertionProduct (Φ β) fun i => Φ (g i)) = _ from hclass, ← hsum,
      Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp, Equiv.symm_comp_self,
      Finsupp.mapDomain_id]
  rw [hx]
  let pos : (Fin (2 * n) × Fin 3) × Bool → Fin N := fun x => if x.2 then leaf x.1 else ring x.1
  have hpos : Function.Bijective pos := by
    have : pos = e ∘ (fun x => if x.2 then Sum.inl x.1 else Sum.inr x.1) := funext fun x => by
      rcases x with ⟨s, _ | _⟩ <;> simp [pos, hleaf, hring]
    rw [this]
    refine e.bijective.comp ⟨?_, ?_⟩
    · rintro ⟨s, _ | _⟩ ⟨t, _ | _⟩ he <;> simp_all
    · rintro (s | s)
      exacts [⟨(s, true), rfl⟩, ⟨(s, false), rfl⟩]
  refine component_map_classMap_insertionProduct hZ hpos hτ hne ?_ ?_ _ ?_ D hD
  · rw [Braid.toPerm_groupEquiv]
    exact hβ
  · intro z
    induction z using Sym2.ind with | _ a b => ?_
    rw [crossingCount_groupEquiv]
    obtain ⟨⟨s, u⟩, rfl⟩ := hpos.2 a
    obtain ⟨⟨t, v⟩, rfl⟩ := hpos.2 b
    have hr : s(pos (s, u), pos (t, v)) ∈ Finset.univ.image (Canon.FiniteType.LMO.ringLink pos) ↔
        s = t ∧ u ≠ v := by
      simp only [Canon.FiniteType.LMO.ringLink, Finset.mem_image, Finset.mem_univ, true_and,
        Sym2.eq_iff,
        hpos.1.eq_iff, Prod.mk.injEq]
      cases u <;> cases v <;> simp [eq_comm (a := t) (b := s)]
    have hp : s(pos (s, u), pos (t, v)) ∈ Finset.univ.image (Canon.FiniteType.LMO.pairLink pos τ) ↔
        u = true ∧ v = true ∧ τ s = t := by
      simp only [Canon.FiniteType.LMO.pairLink, Finset.mem_image, Finset.mem_univ, true_and,
        Sym2.eq_iff,
        hpos.1.eq_iff, Prod.mk.injEq]
      cases u <;> cases v <;> simp
      constructor
      · rintro ⟨a, b, (⟨rfl, h⟩ | ⟨rfl, rfl⟩)⟩
        exacts [h, hτ (a, b)]
      · exact fun h => ⟨s.1, s.2, Or.inl ⟨rfl, h⟩⟩
    simp only [hr, hp]
    rcases eq_or_ne (pos (s, u)) (pos (t, v)) with hq | hq
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hpos.1 hq)
      rw [← crossingCount_groupEquiv, Canon.FiniteType.StrandBlocks.crossingCount_diag _
        Function.injective_id]
      simp [hne s]
    · have hst : u = v → s ≠ t := fun h e => hq (by rw [h, e])
      cases u <;> cases v <;> simp only [pos, Bool.false_eq_true, if_true, if_false]
      · rw [hrr s t (hst rfl)]; simp
      · rw [hrl]; simp
      · rw [Sym2.eq_swap, hrl]; simp [eq_comm (a := t)]
      · rw [hll s t (hst rfl)]; simp
  · intro i k0 k1 k2
    simp only [Φ, Braid.toPerm_groupEquiv, pos, Bool.false_eq_true, if_false]
    exact hg i k0 k1 k2

end Export
