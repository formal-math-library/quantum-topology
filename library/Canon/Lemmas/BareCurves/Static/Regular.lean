/-
Regular solutions of perturbations without parameters.
-/
import Canon.Lemmas.BareCurves.Chain.Basic
import Canon.Lemmas.BareCurves.IsomorphicMaps
import Canon.Lemmas.BareCurves.PathLevel.Copies
import Canon.Lemmas.BareCurves.Value.SplitValue
import Canon.Lemmas.BareCurves.Value.Weight

/-!
# Regular solutions stay regular

A solution that is regular on an open set of maps stays so if the perturbation does not change
there.  Isomorphic solutions are regular, too.

## Main results

* `BareCurves.isRegularNear_of_branch_eq`: a condition for regular solutions.
* `BareCurves.IsRegularNear.of_branch_eq`: changes elsewhere.
* `BareCurves.IsRegularNear.of_isIsomorphic`: isomorphic solutions.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

/-- A solution is **regular** if the branches that it solves are almost complex structures `J'` on
an open set of maps round it. -/
theorem isRegularNear_of_branch_eq {Λ : StaticFamily σ J (range i)} {u : BareMap (range i)}
    {G : Set (Unit × BareMap (range i))}
    (hG : IsOpen[mapTopology (fun _ => σ) (fun _ => J) (range i)] G) (hu : ((), u) ∈ G)
    {J' : Fin Λ.number → EndoField E X} {s : Fin Λ.number → ℤˣ} {K : Set X} (hK : IsClosed K)
    (hKi : Disjoint K (range i)) (hJ' : ∀ k, u.IsHolomorphic (Λ.branch () u k) →
      (∀ x ∉ K, J' k x = J x) ∧ σ.IsTamed (J' k) ∧ HasSignFor (J' k) i closes u.toFun (s k))
    (h : ∀ q ∈ G, ∃ π : Equiv.Perm (Fin Λ.number), ∀ k, u.IsHolomorphic (Λ.branch () u k) →
      ∀ p, Λ.branch () q.2 (π k) p = J' k) : IsRegularNear closes Λ u := by
  classical
  have h1 (k) (hk : u.IsHolomorphic (Λ.branch () u k)) :
      (if u.IsHolomorphic (Λ.branch () u k) then J' k else J) = J' k := if_pos hk
  refine ⟨fun k _ => if u.IsHolomorphic (Λ.branch () u k) then J' k else J, s,
    ⟨fun k hk => .of_forall fun _ => ?_, G, hu, hG,
      fun q hq => (h q hq).imp fun π hπ k hk p x _ => ?_⟩,
    ⟨K, hK, hKi, fun k x hx => ?_⟩, fun k hk => ?_⟩
  · dsimp only
    rw [h1 k hk]
    exact (hJ' k hk).2.1.toIsAlmostComplexStructure
  · dsimp only
    rw [hπ k hk p, h1 k hk]
  · dsimp only
    split_ifs with hk
    exacts [(hJ' k hk).1 x hx, rfl]
  · dsimp only
    rw [h1 k hk]
    exact (hJ' k hk).2

/-- **Regular solutions stay regular** if the branches do not change on an open set of maps round
them, up to repetitions. -/
theorem IsRegularNear.of_branch_eq {Λ Λ' : StaticFamily σ J (range i)} {u : BareMap (range i)}
    (h : IsRegularNear closes Λ u) {m : ℕ} (e : Fin Λ'.number ≃ Fin Λ.number × Fin m)
    {G : Set (Unit × BareMap (range i))}
    (hG : IsOpen[mapTopology (fun _ => σ) (fun _ => J) (range i)] G) (hu : ((), u) ∈ G)
    (hΛ : ∀ q ∈ G, ∀ k, Λ'.branch () q.2 k = Λ.branch () q.2 (e k).1) :
    IsRegularNear closes Λ' u := by
  obtain ⟨J', s, ⟨hJ', O, hu', hO, hOJ⟩, ⟨K, hK, hKi, hKJ⟩, hs⟩ := h
  refine ⟨fun k => J' (e k).1, fun k => s (e k).1, ⟨fun k hk => hJ' _ (by rwa [← hΛ _ hu]), O ∩ G,
    ⟨hu', hu⟩, fun q hq P => (hO q hq.1 P).and (hG q hq.2 P), fun q hq => ?_⟩,
    ⟨K, hK, hKi, fun k => hKJ _⟩, fun k hk => ?_⟩
  · obtain ⟨π, hπ⟩ := hOJ q hq.1
    refine ⟨copiesPerm e π, fun k hk p => ?_⟩
    rw [hΛ _ hu] at hk
    rw [hΛ q hq.2, apply_copiesPerm]
    exact hπ _ hk p
  · rw [hΛ _ hu] at hk
    exact hs _ hk

/-- **Isomorphic solutions** are regular, too. -/
theorem IsRegularNear.of_isIsomorphic {Λ : StaticFamily σ J (range i)} {u v : BareMap (range i)}
    (h : IsRegularNear closes Λ u) (hσ : σ.IsTamed J) (hv : IsNearlyHolomorphic σ J v)
    (huv : v.IsIsomorphic u) : IsRegularNear closes Λ v := by
  obtain ⟨J', s, ⟨hJ', O, hu, hO, hOJ⟩, hK, hs⟩ := h
  have hvO : ((), v) ∈ O :=
    mem_of_isIsomorphic (σ := fun _ => σ) (J := fun _ => J) hO hu huv.symm hv
  obtain ⟨e, he, hve⟩ := huv
  obtain ⟨π₀, hπ₀⟩ := exists_perm_of_isBiholomorphism Λ hσ hv he hve
  obtain ⟨π, hπ⟩ := hOJ _ hvO
  have hsv (k) (hk : u.IsHolomorphic (Λ.branch () u k)) :
      HasSignFor (J' k ()) i closes v.toFun (s k) := by
    rw [← hve]
    exact (hs k hk).2.comp he
  -- the branches that `v` solves
  have h1 : π '' {k | u.IsHolomorphic (Λ.branch () u k)} =
      {k | v.IsHolomorphic (Λ.branch () v k)} := by
    refine eq_of_subset_of_ncard_le ?_ ?_ (toFinite _)
    · rintro _ ⟨k, hk, rfl⟩
      exact (isHolomorphic_congr fun p => hπ k hk p _ mem_connectedComponent).2
        (hsv k hk).isHolomorphic
    · have h2 : {k | v.IsHolomorphic (Λ.branch () v k)} =
          π₀ '' {k | u.IsHolomorphic (Λ.branch () u k)} := ext fun k =>
        ⟨fun hk => ⟨π₀.symm k, (hπ₀ _).1 (by simpa using hk), by simp⟩, by
          rintro ⟨k, hk, rfl⟩
          exact (hπ₀ k).2 hk⟩
      rw [h2, ncard_image_of_injective _ π₀.injective, ncard_image_of_injective _ π.injective]
  have h2 (k) (hk : v.IsHolomorphic (Λ.branch () v k)) :
      u.IsHolomorphic (Λ.branch () u (π.symm k)) := by
    obtain ⟨k, hk', rfl⟩ := h1.ge hk
    simpa using hk'
  refine ⟨fun k => J' (π.symm k), fun k => s (π.symm k), ⟨fun k hk => hJ' _ (h2 k hk), O, hvO, hO,
    fun q hq => ?_⟩, hK.imp fun K hK => ⟨hK.1, hK.2.1, fun k => hK.2.2 _⟩,
    fun k hk => ⟨(hs _ (h2 k hk)).1, hsv _ (h2 k hk)⟩⟩
  obtain ⟨π', hπ'⟩ := hOJ q hq
  exact ⟨π.symm.trans π', fun k hk => hπ' _ (h2 k hk)⟩

end BareCurves
