import Canon.LMO.Universal.Proofs
import Canon.Bridge.Proofs.Export.FiniteType.LeadingValue
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.LeadingMatching

/-!
# The LMO invariant at matched insertions

Values of the LMO invariant, read as a linear map on the free module on homology sphere classes of
this library, at the alternating sums over Borromean insertions of the older part of the library.

## Main results

* `Export.forall_isLMOInvariant_component`: such a map gives LMO invariants of the older part of the library.
* `Export.trivalentEquiv_cls_eq_matchingDiagram`: the graph of a matching in the two parts of the library.
* `Export.component_map_classMap_insertionProduct`: on rings clasping meridians that clasp along a
  matching, the part of degree `n` is the graph of the matching.
-/

noncomputable section

open scoped Manifold

namespace Export

open Canon Canon.BraidGroup Canon.FiniteType Jacobi

/-- A trivalent graph on numbered vertices goes to the diagram of its matching of slots. -/
theorem trivalentEquiv_cls_eq_matchingDiagram {v : ℕ} (D : Jacobi.Diagram (Fin v) Empty)
    (τ : Equiv.Perm (Fin v × Fin 3)) (hD : ∀ a, D.pair (.inl a) = .inl (τ a))
    (hτ : Function.Involutive τ) (hne : ∀ a, τ a ≠ a) :
    Space.trivalentEquiv ℚ (D.cls ℚ) =
      JacobiModule.mk (matchingDiagram τ hτ hne) trivial := by
  have hb : Function.Bijective (matchingDiagram τ hτ hne).colour :=
    ⟨fun i => i.elim0, fun x => x.elim⟩
  have hG : D.toLegged = LeggedGraph.ofDiagram (matchingDiagram τ hτ hne) hb := by
    refine LeggedGraph.eq_of_mate fun q => ?_
    obtain ⟨⟨a⟩ | a | a, rfl⟩ := (LeggedGraph.portEquiv (matchingDiagram τ hτ hne) hb).surjective q
    · erw [LeggedGraph.ofDiagram_mate (matchingDiagram τ hτ hne) hb (.inl a)]
      exact hD a
    · exact isEmptyElim a
    · exact a.elim0
  rw [Space.trivalentEquiv_cls, hG]
  erw [LeggedGraph.cls_ofDiagram]
  rw [TrivalentSpace.ofLegged, weaken_mk]

variable {Z : (Manifold3.HomologySphereClass →₀ ℚ) →ₗ[ℚ] Space.Completed ℚ}
  (hZ : ∀ (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) (z : Space.Completed ℂ),
      LMO.IsValue M z → Space.Completed.baseChange (algebraMap ℚ ℂ)
        (Z (Finsupp.single (Quot.mk _ ⟨M, hM⟩) 1)) = z)

include hZ

/-- The terms of a linear map with the values of the invariant are LMO invariants. -/
theorem forall_isLMOInvariant_component (N : Canon.OrientedHomologySphere) :
    N.IsLMOInvariant fun d => Space.trivalentEquiv ℚ
      (GradedCompletion.component (Space.degreePart ℚ) d
        (Z (Finsupp.single (Manifold3.HomologySphereClass.otherEquiv.symm (Quot.mk _ N)) 1))) :=
  LMO.forall_isLMOInvariant (@LMO.isIotaValue_iotaClass_modifiedIntegral)
    Manifold3.HomologySphereClass.otherEquiv Manifold3.HomologySphereClass.toOther_mk
    (fun M hM k L hL hS => hZ M hM _ ⟨k, L, hL, hS, rfl⟩) N

/-- **The value at matched insertions.** Borromean braids inserted on rings that each clasp a
meridian, the meridians clasped along a matching, have as part of degree `n` of the LMO invariant
the graph of the matching. -/
theorem component_map_classMap_insertionProduct {n m : ℕ}
    {pos : (Fin (2 * n) × Fin 3) × Bool → Fin m} (hpos : Function.Bijective pos)
    {τ : Equiv.Perm (Fin (2 * n) × Fin 3)} (hτ : Function.Involutive τ) (hne : ∀ a, τ a ≠ a)
    {β : Canon.BraidGroup m} (hβ : toPerm β = 1)
    (hcount : ∀ z, crossingCount β id z =
      if z ∈ Finset.univ.image (FiniteType.LMO.ringLink pos) then 2 * (-1)
      else if z ∈ Finset.univ.image (FiniteType.LMO.pairLink pos τ) then 2 * 1 else 0)
    (g : Fin (2 * n) → Canon.BraidGroup m)
    (hg : ∀ i (h0 : 0 < m) (h1 : 1 < m) (h2 : 2 < m),
      toPerm (g i) ⟨1, h1⟩ = pos ((i, 0), false) ∧ toPerm (g i) ⟨2, h2⟩ = pos ((i, 1), false) ∧
        toPerm (g i) ⟨0, h0⟩ = pos ((i, 2), false))
    (D : Jacobi.Diagram (Fin (2 * n)) Empty) (hD : ∀ a, D.pair (.inl a) = .inl (τ a)) :
    GradedCompletion.component (Space.degreePart ℚ) n
        (Z (Finsupp.mapDomain Manifold3.HomologySphereClass.otherEquiv.symm
          (classMap m (fun _ => 0) (insertionProduct β g)))) = D.cls ℚ := by
  set W : HomologySphereClass → ℕ → TrivalentSpace ℚ := fun c d => Space.trivalentEquiv ℚ
    (GradedCompletion.component (Space.degreePart ℚ) d
      (Z (Finsupp.single (Manifold3.HomologySphereClass.otherEquiv.symm c) 1))) with hW
  have hlin : ∀ x : HomologySphereClass →₀ ℚ, Finsupp.linearCombination ℚ (fun c => W c n) x =
      Space.trivalentEquiv ℚ (GradedCompletion.component (Space.degreePart ℚ) n
        (Z (Finsupp.mapDomain Manifold3.HomologySphereClass.otherEquiv.symm x))) := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, ha, hb, Finsupp.mapDomain_add]; simp only [map_add]
    | single c r =>
      rw [Finsupp.linearCombination_single, Finsupp.mapDomain_single,
        ← Finsupp.smul_single_one _ r]
      simp only [hW, map_smul]
  apply (Space.trivalentEquiv ℚ).injective
  rw [← hlin, trivalentEquiv_cls_eq_matchingDiagram D τ hD hτ hne]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hm : m = 0 := by
      have := Fintype.card_of_bijective hpos
      simpa using this.symm
    subst hm
    have hlab : IsComponentLabelling β (id : Fin 0 → Fin 0) :=
      { apply_toPerm := fun i => i.elim0
        mem_iff := fun _ _ i => i.elim0 }
    obtain ⟨c, hc⟩ := (exists_isClosureClass_iff (φ := fun _ => 0) hlab Function.surjective_id
      (A := (1 : Matrix (Fin 0) (Fin 0) ℤ)) (fun i => i.elim0) fun i => i.elim0).2 (by simp)
    obtain ⟨M, rfl⟩ : ∃ M : OrientedHomologySphere, M.toClass = c := Quot.exists_rep c
    rw [insertionProduct, List.ofFn_zero, List.prod_nil, mul_one, classMap_of, hc.closureClass_eq,
      Finsupp.linearCombination_single, one_smul]
    exact ((forall_isLMOInvariant_component hZ M).1).trans (mk_matchingDiagram_zero τ hτ hne).symm
  · rw [FiniteType.LMO.linearCombination_lmo_insertionProduct_slots
      (fun N _ => (FiniteType.LMO.omega_topological_invariant N).2)
      (forall_isLMOInvariant_component hZ) hn hpos hτ hne isUnit_one.neg hβ hcount g hg,
      leadingValue_neg_one_one, one_smul]

end Export
