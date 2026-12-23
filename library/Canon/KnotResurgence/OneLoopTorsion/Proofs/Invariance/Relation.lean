import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Comparison

/-!
# Coefficient relations

Let two local systems, possibly over different rings, be related over a set by subgroups of pairs
of coefficients that all transports in the set preserve.  Then boundaries, subdivision,
straightening and so the comparisons of triangulations preserve related chains.  Graphs of maps
give naturality in the coefficients, and relations of vectors with their coordinates give
triangular forms.

## Main definitions

* `SpineCalculus.Singular.LocalSystem.IsRelatedOn`
* `SpineCalculus.Singular.relatedChains`, `SpineCalculus.Singular.relatedSimplices`

## Main results

* `SpineCalculus.Singular.LocalSystem.IsRelatedOn.simplexBdry_mem`
* `SpineCalculus.Singular.LocalSystem.IsRelatedOn.comparison_mem`
-/

noncomputable section

namespace SpineCalculus.Singular

open Finsupp SingularSubdivision TupleComplex

variable {X : Type*} [TopologicalSpace X] {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V]
  [Module R V] {R' : Type*} [CommRing R'] {V' : Type*} [AddCommGroup V'] [Module R' V'] {k m : ℕ}

/-- Pairs of chains whose coefficients on each simplex are related at its first vertex and vanish
off the simplices in `A`. -/
def relatedChains (r : X → AddSubgroup (V × V')) (A : Set X) (k : ℕ) :
    AddSubgroup (Chains X V k × Chains X V' k) where
  carrier := {z | ∀ σ, (z.1 σ, z.2 σ) ∈ r (σ (vertices k 0)) ∧
    (¬Set.range σ ⊆ A → z.1 σ = 0 ∧ z.2 σ = 0)}
  zero_mem' := fun σ => ⟨(r _).zero_mem, fun _ => ⟨rfl, rfl⟩⟩
  add_mem' {z w} hz hw σ := ⟨(r _).add_mem (hz σ).1 (hw σ).1, fun h => by
    simp [((hz σ).2 h).1, ((hz σ).2 h).2, ((hw σ).2 h).1, ((hw σ).2 h).2]⟩
  neg_mem' {z} hz σ := ⟨(r _).neg_mem (hz σ).1, fun h => by
    simp [((hz σ).2 h).1, ((hz σ).2 h).2]⟩

/-- Pairs of chains of simplices whose coefficients are related at the least vertices and vanish
off the simplices in `A`. -/
def relatedSimplices (T : TriangulationB X) (r : X → AddSubgroup (V × V')) (A : Set X) (k : ℕ) :
    AddSubgroup ((T.Simplex k →₀ V) × (T.Simplex k →₀ V')) where
  carrier := {z | ∀ s, (z.1 s, z.2 s) ∈ r (s.toSingular (vertices k 0)) ∧
    (¬T.carrier s.1 ⊆ A → z.1 s = 0 ∧ z.2 s = 0)}
  zero_mem' := fun s => ⟨(r _).zero_mem, fun _ => ⟨rfl, rfl⟩⟩
  add_mem' {z w} hz hw s := ⟨(r _).add_mem (hz s).1 (hw s).1, fun h => by
    simp [((hz s).2 h).1, ((hz s).2 h).2, ((hw s).2 h).1, ((hw s).2 h).2]⟩
  neg_mem' {z} hz s := ⟨(r _).neg_mem (hz s).1, fun h => by
    simp [((hz s).2 h).1, ((hz s).2 h).2]⟩

variable {r : X → AddSubgroup (V × V')} {A : Set X}

/-- Two simplices with related coefficients. -/
theorem single_mem_relatedChains {σ : C(Splx k, X)} (hσ : Set.range σ ⊆ A) {p : V × V'}
    (hp : p ∈ r (σ (vertices k 0))) :
    (single σ p.1, single σ p.2) ∈ relatedChains r A k := fun τ => by
  classical
  by_cases h : σ = τ
  · subst h
    simp [hp, hσ]
  · simp [Finsupp.single_eq_of_ne (Ne.symm h)]
    exact (r _).zero_mem

/-- Two simplices of a triangulation with related coefficients. -/
theorem single_mem_relatedSimplices {T : TriangulationB X} {s : T.Simplex k}
    (hs : T.carrier s.1 ⊆ A) {p : V × V'} (hp : p ∈ r (s.toSingular (vertices k 0))) :
    (single s p.1, single s p.2) ∈ relatedSimplices T r A k := fun t => by
  classical
  by_cases h : s = t
  · subst h
    simp [hp, hs]
  · simp [Finsupp.single_eq_of_ne (Ne.symm h)]
    exact (r _).zero_mem

/-- Maps that take related simplices to related chains take related chains there. -/
theorem map_relatedChains {M M' : Type*} [AddCommGroup M] [AddCommGroup M']
    (f : Chains X V k →+ M) (f' : Chains X V' k →+ M') (S : AddSubgroup (M × M'))
    {z : Chains X V k × Chains X V' k} (hz : z ∈ relatedChains r A k)
    (h : ∀ σ, σ ∈ z.1.support ∨ σ ∈ z.2.support → Set.range σ ⊆ A →
      ∀ p ∈ r (σ (vertices k 0)), (f (single σ p.1), f' (single σ p.2)) ∈ S) :
    (f z.1, f' z.2) ∈ S := by
  classical
  have h1 : z.1 = ∑ σ ∈ z.1.support ∪ z.2.support, single σ (z.1 σ) :=
    (sum_single z.1).symm.trans (Finsupp.sum_of_support_subset _ Finset.subset_union_left _
      fun σ _ => single_zero σ)
  have h2 : z.2 = ∑ σ ∈ z.1.support ∪ z.2.support, single σ (z.2 σ) :=
    (sum_single z.2).symm.trans (Finsupp.sum_of_support_subset _ Finset.subset_union_right _
      fun σ _ => single_zero σ)
  rw [congrArg f h1, congrArg f' h2, map_sum, map_sum, prod_mk_sum]
  refine S.sum_mem fun σ hσ => ?_
  by_cases hA : Set.range σ ⊆ A
  · exact h σ (Finset.mem_union.1 hσ) hA (z.1 σ, z.2 σ) (hz σ).1
  · rw [((hz σ).2 hA).1, ((hz σ).2 hA).2, single_zero, single_zero, map_zero, map_zero]
    exact S.zero_mem

/-- Maps that take related simplices of a triangulation to related chains take related chains of
simplices there. -/
theorem map_relatedSimplices {T : TriangulationB X} {M M' : Type*} [AddCommGroup M]
    [AddCommGroup M'] (f : (T.Simplex k →₀ V) →+ M) (f' : (T.Simplex k →₀ V') →+ M')
    (S : AddSubgroup (M × M')) {z : (T.Simplex k →₀ V) × (T.Simplex k →₀ V')}
    (hz : z ∈ relatedSimplices T r A k)
    (h : ∀ s : T.Simplex k, T.carrier s.1 ⊆ A →
      ∀ p ∈ r (s.toSingular (vertices k 0)), (f (single s p.1), f' (single s p.2)) ∈ S) :
    (f z.1, f' z.2) ∈ S := by
  classical
  rw [← Finsupp.univ_sum_single z.1, ← Finsupp.univ_sum_single z.2, map_sum, map_sum,
    prod_mk_sum]
  refine S.sum_mem fun s _ => ?_
  by_cases hA : T.carrier s.1 ⊆ A
  · exact h s hA (z.1 s, z.2 s) (hz s).1
  · rw [((hz s).2 hA).1, ((hz s).2 hA).2, single_zero, single_zero, map_zero, map_zero]
    exact S.zero_mem

namespace LocalSystem

/-- The transports of the singular edges in `A` preserve the relations. -/
def IsRelatedOn (ℒ : LocalSystem R V X) (ℒ' : LocalSystem R' V' X)
    (r : X → AddSubgroup (V × V')) (A : Set X) : Prop :=
  ∀ σ : C(Splx 1, X), Set.range σ ⊆ A → ∀ p ∈ r (σ (vertices 1 0)),
    (ℒ.val σ p.1, ℒ'.val σ p.2) ∈ r (σ (vertices 1 1))

variable {ℒ : LocalSystem R V X} {ℒ' : LocalSystem R' V' X}

namespace IsRelatedOn

variable (H : ℒ.IsRelatedOn ℒ' r A)
include H

/-- Transports along segments preserve the relations. -/
theorem segment_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    (hs : Convex ℝ s) {σ : C(s, X)} (hσ : ∀ y, σ y ∈ A) (a b : s) {p : V × V'}
    (hp : p ∈ r (σ a)) : (ℒ.segment hs σ a b p.1, ℒ'.segment hs σ a b p.2) ∈ r (σ b) := by
  have h : ∀ i, σ.comp (affineIn hs ![a, b]) (vertices 1 i) = σ (![a, b] i) := fun i =>
    congrArg σ (affineIn_vertex hs ![a, b] i)
  have h2 := H (σ.comp (affineIn hs ![a, b]))
    (by rintro _ ⟨t, rfl⟩; exact hσ _) p (by rw [h]; exact hp)
  rw [h] at h2
  exact h2

/-- Realisations of formal chains preserve the relations. -/
theorem realize_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    (hs : Convex ℝ s) {σ : C(s, X)} (hσ : ∀ y, σ y ∈ A) (b : s) (c : Chain s (k + 1))
    {p : V × V'} (hp : p ∈ r (σ b)) :
    (ℒ.realize hs σ b k c p.1, ℒ'.realize hs σ b k c p.2) ∈ relatedChains r A k := by
  induction c using Finsupp.induction_linear with
  | zero =>
    simp only [map_zero, LinearMap.zero_apply, Prod.mk_zero_zero]
    exact (relatedChains r A k).zero_mem
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply]
    rw [← Prod.mk_add_mk]
    exact (relatedChains r A k).add_mem hx hy
  | single w a =>
    rw [← smul_single_one w a]
    simp only [map_zsmul, LinearMap.smul_apply, realize_single]
    rw [← Prod.smul_mk]
    refine (relatedChains r A k).zsmul_mem ?_ a
    refine single_mem_relatedChains (by rintro _ ⟨t, rfl⟩; exact hσ _)
      (p := (ℒ.segment hs σ b (w 0) p.1, ℒ'.segment hs σ b (w 0) p.2)) ?_
    rw [show σ.comp (affineIn hs w) (vertices k 0) = σ (w 0) from
      congrArg σ (affineIn_vertex hs w 0)]
    exact H.segment_mem hs hσ b (w 0) hp

/-- Subdivision preserves related chains. -/
theorem subdiv_mem {z : Chains X V k × Chains X V' k} (hz : z ∈ relatedChains r A k) :
    (ℒ.subdiv k z.1, ℒ'.subdiv k z.2) ∈ relatedChains r A k :=
  map_relatedChains (ℒ.subdiv k).toAddMonoidHom (ℒ'.subdiv k).toAddMonoidHom _ hz
    fun σ _ hσ p hp => by
      show (ℒ.subdiv k (single σ p.1), ℒ'.subdiv k (single σ p.2)) ∈ _
      rw [subdiv, subdiv, extend_single, extend_single]
      exact H.realize_mem (convex_splx k) (fun y => hσ ⟨y, rfl⟩) (vertices k 0) _ hp

/-- Iterated subdivision preserves related chains. -/
theorem iterate_subdiv_mem (N : ℕ) {z : Chains X V k × Chains X V' k}
    (hz : z ∈ relatedChains r A k) :
    ((ℒ.subdiv k ^ N) z.1, (ℒ'.subdiv k ^ N) z.2) ∈ relatedChains r A k := by
  induction N with
  | zero => simpa using hz
  | succ N ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    exact H.subdiv_mem ih

/-- The boundary of simplices preserves related chains. -/
theorem simplexBdry_mem {T : TriangulationB X}
    {z : (T.Simplex (k + 1) →₀ V) × (T.Simplex (k + 1) →₀ V')}
    (hz : z ∈ relatedSimplices T r A (k + 1)) :
    (ℒ.simplexBdry T k z.1, ℒ'.simplexBdry T k z.2) ∈ relatedSimplices T r A k :=
  map_relatedSimplices (ℒ.simplexBdry T k).toAddMonoidHom
    (ℒ'.simplexBdry T k).toAddMonoidHom _ hz fun s hs p hp => by
      show (ℒ.simplexBdry T k (single s p.1), ℒ'.simplexBdry T k (single s p.2)) ∈ _
      rw [simplexBdry_single, simplexBdry_single, prod_mk_sum]
      refine AddSubgroup.sum_mem _ fun i _ => ?_
      rw [← Prod.smul_mk]
      refine AddSubgroup.zsmul_mem _ ?_ ((-1 : ℤ) ^ (i : ℕ))
      have hA : ∀ y, s.toSingular y ∈ A := fun y => hs (toSingular_mem_carrier T s y)
      refine single_mem_relatedSimplices (fun x hx => hs ?_)
        (p := (ℒ.segment _ _ _ _ p.1, ℒ'.segment _ _ _ _ p.2)) ?_
      · exact (mem_carrier_iff T).2 (AbstractSimplicialComplex.closedFace_mono
          (Finset.erase_subset _ _) ((mem_carrier_iff T).1 hx))
      · rw [show (s.face i).toSingular (vertices k 0) =
          s.toSingular (vertices (k + 1) (i.succAbove 0)) from by
            rw [← TriangulationB.Simplex.toSingular_stdFace]
            exact congrArg s.toSingular (stdSimplex.map_vertex _ _)]
        exact H.segment_mem (convex_splx (k + 1)) hA _ _ hp

/-- Straightening preserves related small chains in a subcomplex. -/
theorem retract_mem {T : TriangulationB X}
    (hA : ∀ x ∈ A, ∃ t ∈ T.faces, T.carrier t ⊆ A ∧ x ∈ T.carrier t)
    {z : Chains X V k × Chains X V' k} (hz : z ∈ relatedChains r A k)
    (h1 : z.1 ∈ chainsIn R V (nearSets T) k) (h2 : z.2 ∈ chainsIn R' V' (nearSets T) k) :
    (ℒ.retract T k z.1, ℒ'.retract T k z.2) ∈ relatedSimplices T r A k :=
  map_relatedChains (ℒ.retract T k).toAddMonoidHom (ℒ'.retract T k).toAddMonoidHom _ hz
    fun σ hmem hσA p hp => by
      have hσ : IsSmall (nearSets T) σ := hmem.elim (fun h => h1 h) fun h => h2 h
      show (ℒ.retract T k (single σ p.1), ℒ'.retract T k (single σ p.2)) ∈ _
      rw [retract, retract, Finsupp.lsum_single, Finsupp.lsum_single]
      by_cases hw : Function.Injective (nearTuple T σ)
      · rw [dif_pos ⟨hσ, hw⟩, dif_pos ⟨hσ, hw⟩, LinearMap.smul_apply, LinearMap.smul_apply]
        rw [← Prod.smul_mk]
        refine AddSubgroup.zsmul_mem _ ?_
          ((Equiv.Perm.sign (Tuple.sort (nearTuple T σ)) : ℤˣ) : ℤ)
        obtain ⟨hH, hS⟩ := straighten_mem T hA hσ hσA
        set w := nearTuple T σ
        set S := nearFace T hσ
        have htrack : (ℒ.track T σ p.1, ℒ'.track T σ p.2) ∈ r (faceMap T S (corner T S (w 0))) := by
          have h := H.segment_mem (convex_prismSet k) hH (level k 0 (vertices k 0))
            (level k 1 (vertices k 0)) (p := p)
            (by
              rw [show straighten T k σ (level k 0 (vertices k 0)) = σ (vertices k 0) from
                ContinuousMap.congr_fun (straighten_comp_level_zero T σ) (vertices k 0)]
              exact hp)
          rwa [show straighten T k σ (level k 1 (vertices k 0)) = faceMap T S (corner T S (w 0))
            from (ContinuousMap.congr_fun (straighten_comp_level_one T hσ) (vertices k 0)).trans
              (congrArg (faceMap T S) (affineIn_vertex _ _ _))] at h
        have hsort : ∀ i, w (Tuple.sort w i) ∈ S.1 := fun i => nearTuple_mem_nearFace T hσ _
        refine single_mem_relatedSimplices (fun x hx => ?_) ?_
          (p := (ℒ.cornerTransport T S (w 0) (w (Tuple.sort w 0)) (ℒ.track T σ p.1),
            ℒ'.cornerTransport T S (w 0) (w (Tuple.sort w 0)) (ℒ'.track T σ p.2)))
        · have hx' := (mem_carrier_iff T).1 hx
          rw [← T.toHomeomorph.apply_symm_apply x]
          exact hS ⟨_, hx'⟩
        · rw [show (TriangulationB.Simplex.toSingular (T := T) (⟨S.1, S.2,
              (Finset.card_image_of_injective _ hw).trans (Finset.card_fin _)⟩ : T.Simplex k)
              (vertices k 0)) =
            faceMap T S (corner T S (w (Tuple.sort w 0))) from ?_]
          · exact H.segment_mem _ hS _ _ htrack
          · refine (ContinuousMap.congr_fun (cornerSimplex_vertex (w := w ∘ Tuple.sort w) T hsort
              fun i => ?_) (vertices k 0)).symm.trans
              (congrArg (faceMap T S) (affineIn_vertex _ _ _))
            exact congrFun (Finset.orderEmbOfFin_unique _ hsort
              ((Tuple.monotone_sort w).strictMono_of_injective
                (hw.comp (Equiv.injective _)))).symm i
      · rw [dif_neg fun h => hw h.2, dif_neg fun h => hw h.2]
        exact (relatedSimplices T r A k).zero_mem

/-- **Comparisons preserve related chains of simplices.** -/
theorem comparison_mem {T T' : TriangulationB X}
    (hA' : ∀ x ∈ A, ∃ t ∈ T'.faces, T'.carrier t ⊆ A ∧ x ∈ T'.carrier t) {N : ℕ}
    (h : ℒ.IsFineFor T T' N) (h' : ℒ'.IsFineFor T T' N)
    {z : (T.Simplex k →₀ V) × (T.Simplex k →₀ V')} (hz : z ∈ relatedSimplices T r A k) :
    (ℒ.comparison T T' N k z.1, ℒ'.comparison T T' N k z.2) ∈ relatedSimplices T' r A k := by
  have hι : (ofSimplices T R V k z.1, ofSimplices T R' V' k z.2) ∈ relatedChains r A k :=
    map_relatedSimplices (ofSimplices T R V k).toAddMonoidHom
      (ofSimplices T R' V' k).toAddMonoidHom _ hz fun s hs p hp => by
        show (ofSimplices T R V k (single s p.1), ofSimplices T R' V' k (single s p.2)) ∈ _
        rw [ofSimplices_single, ofSimplices_single]
        exact single_mem_relatedChains
          (by rintro _ ⟨y, rfl⟩; exact hs (toSingular_mem_carrier T s y)) hp
  exact H.retract_mem hA' (H.iterate_subdiv_mem N hι) (h.mem ℒ z.1) (h'.mem ℒ' z.2)

end IsRelatedOn

end LocalSystem

end SpineCalculus.Singular
