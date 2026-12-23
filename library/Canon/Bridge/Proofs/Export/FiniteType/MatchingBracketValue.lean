import Canon.Bridge.Proofs.Export.FiniteType.MatchingBracketSpan
import Canon.Bridge.Proofs.Export.FiniteType.MatchingSurgery
import Canon.Export.FiniteType.MatchingClass

/-!
# The LMO invariant at brackets of matchings

Turning the three rings of every node changes a bracket of a matching by an element of the next
step of the filtration, so a linear map with the values of the LMO invariant, whose part of degree
`n` kills that step, sends every bracket to the graph of the matching.

## Main results

* `Export.exists_turned_surgerySum`
* `Export.component_map_isMatchingBracket`
-/

noncomputable section

open scoped Manifold commutatorElement

namespace Export

open Jacobi

/-- A bracket of a matching is congruent, modulo the next step, to an alternating sum of surgeries
on the same pure braid in which the second and third strand of each Borromean braid go to the
first and second ring of its node. -/
theorem exists_turned_surgerySum {v : ℕ} {τ : Equiv.Perm (Fin v × Fin 3)}
    (hτ : τ ∈ slotMatchings v) {x : Manifold3.HomologySphereClass →₀ ℚ}
    (hx : IsMatchingBracket τ x) :
    ∃ (N : ℕ) (e : (Fin v × Fin 3) ⊕ (Fin v × Fin 3) ≃ Fin N) (β : Braid.BraidGroup N)
      (g : Fin v → Braid.BraidGroup N) (h₀ : Fin v → 0 < N - 1) (h₁ : Fin v → 1 < N - 1)
      (W : Finset (Fin v) → BordismB.ClosedOrientedManifold 3)
      (hW : ∀ S, Manifold3.IsIntegralHomologySphere (𝓡 3) (W S).carrier),
      Braid.BraidGroup.toPerm N β = 1 ∧
      (∀ s t, crossingCount β id s(e (.inl s), e (.inl t)) = if τ s = t then 2 else 0) ∧
      (∀ s t, crossingCount β id s(e (.inr s), e (.inl t)) = if s = t then -2 else 0) ∧
      (∀ s t, crossingCount β id s(e (.inr s), e (.inr t)) = 0) ∧
      (∀ i (k0 : 0 < N) (k1 : 1 < N) (k2 : 2 < N),
        Braid.BraidGroup.toPerm N (g i) ⟨1, k1⟩ = e (.inr (i, 0)) ∧
          Braid.BraidGroup.toPerm N (g i) ⟨2, k2⟩ = e (.inr (i, 1)) ∧
            Braid.BraidGroup.toPerm N (g i) ⟨0, k0⟩ = e (.inr (i, 2))) ∧
      (∀ S, ∃ (m : ℕ) (lab : Fin N → Fin m)
        (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
        (IsBraidClosureThrough (β * keptProd (fun i => g i *
            ⁅Braid.BraidGroup.σ (⟨0, h₀ i⟩ : Fin (N - 1)) ^ 2, Braid.BraidGroup.σ ⟨1, h₁ i⟩ ^ 2⁆ *
            (g i)⁻¹) S) lab L.toLink ∧
        ∀ p, L.framing (lab p) = 0) ∧
          Kirby.IsSurgery L (W S).carrier (W S).orientation) ∧
      x - ∑ S, (-1 : ℚ) ^ S.card •
          Finsupp.single (Manifold3.HomologySphereClass.mk (W S) (hW S)) 1 ∈
        Manifold3.yFiltration ℚ (v + 1) := by
  classical
  have hmk := mk_lmapDomain_of_isMatchingBracket hτ hx
  obtain ⟨N, e, g₀, hr, hl, -, -⟩ := hx
  set β := IsMatchingBracket.chainBraid τ e
  have hβ : Braid.BraidGroup.toPerm N β = 1 := IsMatchingBracket.toPerm_chainBraid
  have hll := IsMatchingBracket.crossingCount_leaf_leaf hr hl
  have hrl := IsMatchingBracket.crossingCount_ring_leaf (τ := τ) hr
  have hrr := IsMatchingBracket.crossingCount_ring_ring (τ := τ) (e := e)
  have hN : ∀ i : Fin v, 3 ≤ N := IsMatchingBracket.three_le e
  have hperm : ∀ i : Fin v, ∃ g : Braid.BraidGroup N, ∀ k : Fin 3,
      Braid.BraidGroup.toPerm N g ⟨k, k.2.trans_le (hN i)⟩ = e (.inr (i, k + 2)) := fun i => by
    obtain ⟨u, hu⟩ := Canon.exists_toPerm_apply (hN i)
      (fun k : Fin 3 => e (.inr (i, k + 2))) fun a b h => by simpa using h
    obtain ⟨g, rfl⟩ := (Bridge.Braid.groupEquiv N).surjective u
    exact ⟨g, fun k => by rw [← hu k, Braid.toPerm_groupEquiv]; rfl⟩
  choose g hg using hperm
  have h₀ : ∀ _ : Fin v, 0 < N - 1 := fun i => by have := hN i; omega
  have h₁ : ∀ _ : Fin v, 1 < N - 1 := fun i => by have := hN i; omega
  set b : Fin v → Braid.BraidGroup N := fun i => g i *
    ⁅Braid.BraidGroup.σ (⟨0, h₀ i⟩ : Fin (N - 1)) ^ 2, Braid.BraidGroup.σ ⟨1, h₁ i⟩ ^ 2⁆ *
    (g i)⁻¹ with hb
  have hbox : ∀ i, Bridge.Braid.groupEquiv N (b i) *
      (Canon.BraidGroup.tripleBox (e (.inr (i, 0))) (e (.inr (i, 1))) (e (.inr (i, 2))))⁻¹ ∈
        Canon.BraidGroup.pureSeries N 2 := fun i => by
    rw [hb, map_mul, map_mul, map_inv, groupEquiv_borromean (h₀ i) (h₁ i)]
    refine conj_borromeanBraid_mul_inv_mem_turn (hN i) (t := fun k => e (.inr (i, k)))
      (fun a b h => by simpa using h) 2 fun k => ?_
    rw [Braid.toPerm_groupEquiv]
    exact hg i k
  have hbox₁ : ∀ i, Bridge.Braid.groupEquiv N (b i) ∈ Canon.BraidGroup.pureSeries N 1 := fun i => by
    have h := mul_mem (Canon.BraidGroup.pureSeries_antitone _ one_le_two (hbox i))
      (Canon.BraidGroup.tripleBox_mem (e (.inr (i, 0))) (e (.inr (i, 1))) (e (.inr (i, 2))))
    rwa [inv_mul_cancel_right] at h
  obtain ⟨f, hf⟩ := isSlotRealisation_groupEquiv (τ := τ) (β := β) hβ
    (fun s => e (.inl s)) (fun s => e (.inr s)) e (fun _ => rfl) (fun _ => rfl)
    (fun s t _ => hll s t) hrl fun s t _ => hrr s t
  obtain ⟨⟨c, hc⟩, hval⟩ := presentedSum_matching_mk insertion_respectsWeight hτ.1 hf hbox₁ hbox
    (fun p => (slotExtension_matchingForm_self hτ.2 (f p)).symm)
  obtain ⟨W, hW, hS, hsum⟩ := exists_surgeryFamily (φ := fun _ => 0)
    (γ := fun S => β * keptProd b S) (c := c) fun S => by
      rw [map_mul, groupEquiv_keptProd]; exact hc S
  refine ⟨N, e, β, g, h₀, h₁, W, hW, hβ, hll, hrl, hrr, fun i k0 k1 k2 => ?_, hS, ?_⟩
  · exact ⟨hg i 1, hg i 2, hg i 0⟩
  · rw [← Submodule.comap_map_eq_of_injective
      (f := Finsupp.lmapDomain ℚ ℚ Manifold3.HomologySphereClass.otherEquiv)
      (Finsupp.mapDomain_injective Manifold3.HomologySphereClass.otherEquiv.injective)
      (Manifold3.yFiltration ℚ (v + 1)), Submodule.mem_comap, Clasper.map_yFiltration_eq,
      map_sub, hsum, ← Submodule.Quotient.eq, hmk, hval c hc]

/-- **The part of degree `n` at a bracket of a matching is the graph of the matching.** -/
theorem component_map_isMatchingBracket {n : ℕ}
    {Z : (Manifold3.HomologySphereClass →₀ ℚ) →ₗ[ℚ] Space.Completed ℚ}
    (hZ : ∀ (M : BordismB.ClosedOrientedManifold 3)
      (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) (z : Space.Completed ℂ),
        LMO.IsValue M z → Space.Completed.baseChange (algebraMap ℚ ℂ)
          (Z (Finsupp.single (Quot.mk _ ⟨M, hM⟩) 1)) = z)
    (hvan : Manifold3.yFiltration ℚ (2 * n + 1) ≤
      LinearMap.ker (GradedCompletion.component (Space.degreePart ℚ) n ∘ₗ Z))
    {τ : Equiv.Perm (Fin (2 * n) × Fin 3)} (hτ : Function.Involutive τ) (hne : ∀ a, τ a ≠ a)
    {x : Manifold3.HomologySphereClass →₀ ℚ} (hx : IsMatchingBracket τ x) :
    GradedCompletion.component (Space.degreePart ℚ) n (Z x) = matchingClass ℚ τ hτ hne := by
  obtain ⟨N, e, β, g, h₀, h₁, W, hW, hβ, hll, hrl, hrr, hg, hS, hmem⟩ :=
    exists_turned_surgerySum ⟨hτ, hne⟩ hx
  set D : Jacobi.Diagram (Fin (2 * n)) Empty :=
    Diagram.ofPerm (Equiv.sumEmpty (Fin (2 * n) × Fin 3) Empty).symm τ hτ hne with hD
  have hval := component_map_surgerySum_matching hZ hτ hne (β := β) hβ
    (fun s => e (.inl s)) (fun s => e (.inr s)) e (fun _ => rfl) (fun _ => rfl)
    (fun s t _ => hll s t) hrl (fun s t _ => hrr s t) h₀ h₁ g hg W hW hS D
    (fun a => by simp [hD, Diagram.ofPerm])
  have h := hvan hmem
  rw [LinearMap.mem_ker, LinearMap.comp_apply, map_sub, map_sub, sub_eq_zero, hval] at h
  rw [h, matchingClass, Jacobi.Diagram.cls_fin]

end Export
