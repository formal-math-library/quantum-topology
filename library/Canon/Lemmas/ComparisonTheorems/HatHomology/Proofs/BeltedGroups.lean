/-
The groups of a diagram with belts over a grid.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Partners
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.BeltedSigns
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.TorusDegrees

/-!
# Copies of the tilde groups

The generators of a diagram with `l` belts over a grid are the grid states with a set of belts, and
a belt of the set lowers both gradings by one.  If the homology of all disks that avoid the `O`s has
the greatest possible rank, then the signs of the rectangles are those of a sign assignment.  So the
homology in one Alexander grading is the product of the tilde groups of the grid over the sets of
belts.

## Main results

* `ComparisonTheorems.HatHomology.nonempty_partHomology_equiv_supportedHomology`: parts of a map.
* `ComparisonTheorems.HatHomology.IsBeltedCount.nonempty_partHomology_addEquiv`: groups from signs.
* `ComparisonTheorems.HatHomology.groups_of_isBeltedCount`: the groups and the greatest degree.
-/

open Equiv Finsupp Grid Grid.Diagram
open Module (finrank)
open FarFloer.Sutured (restrictMap restrictMap_single)

noncomputable section

namespace ComparisonTheorems.HatHomology

open FurtherNotions.SignedKnotFloer

/-- The tilde groups do not depend on the gauge of the signs. -/
theorem nonempty_tildeGroup_regauge {n : ℕ} (G : Diagram n) (S : SignAssignment n)
    (f : Perm (Fin n) → ℤˣ) (b : ℤ × ℤ) :
    Nonempty (tildeGroup G (regauge S f) b ≃+ tildeGroup G S b) := by
  classical
  obtain ⟨e⟩ := nonempty_supportedHomology_image_linearEquiv (Equiv.refl _) f
    (avoidingBoundary ℤ S.sign G.markCells) (avoidingBoundary ℤ (regauge S f).sign G.markCells)
    (fun x y => by
      rw [avoidingBoundary_single_apply, Equiv.refl_apply, Equiv.refl_apply,
        avoidingBoundary_single_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      obtain ⟨-, rfl, rfl, -⟩ := Finset.mem_filter.1 hr
      simp [regauge]) {x | (G.maslov x, G.totalAlexander x) = b}
    {x | (G.maslov x, G.totalAlexander x) = b + (1, 0)}
  rw [Equiv.coe_refl, Set.image_id, Set.image_id] at e
  exact ⟨e.symm.toAddEquiv⟩

/-- The part of an endomorphism on a set has the homology of any endomorphism that keeps the set and
has the same entries there. -/
theorem nonempty_partHomology_equiv_supportedHomology {α : Type*} {D D' : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ)}
    {T : Set α} (hT : ∀ x ∈ T, D' (single x 1) ∈ supported ℤ ℤ T)
    (h : ∀ x ∈ T, ∀ y ∈ T, D (single x 1) y = D' (single x 1) y) (M : α → ℤ) (m : ℤ) :
    Nonempty (partHomology D T M m ≃ₗ[ℤ]
      supportedHomology D' {x | x ∈ T ∧ M x = m} {x | x ∈ T ∧ M x = m + 1}) := by
  have hset : ∀ k, (supported ℤ ℤ {x : ↥T | M x = k}).map (lmapDomain ℤ ℤ Subtype.val) =
      supported ℤ ℤ {x | x ∈ T ∧ M x = k} := fun k => by
    rw [lmapDomain_supported]
    congr 1
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ ⟨y.2, hy⟩, fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩
  have e := nonempty_cyclesModBoundaries_map_equiv (restrictMap T T D) D'
    (lmapDomain ℤ ℤ Subtype.val) (mapDomain_injective Subtype.val_injective) (fun v => ?_)
    (supported ℤ ℤ {x : ↥T | M x = m}) (supported ℤ ℤ {x : ↥T | M x = m + 1})
  · rwa [hset, hset] at e
  · induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single x c =>
      rw [← smul_single_one x c]
      simp only [map_smul]
      refine congrArg (c • ·) (Finsupp.ext fun y => ?_)
      rw [lmapDomain_apply, lmapDomain_apply, mapDomain_single]
      by_cases hy : y ∈ T
      · exact (h x x.2 y hy).symm.trans ((restrictMap_single D x 1 ⟨y, hy⟩).symm.trans
          (mapDomain_apply Subtype.val_injective _ (⟨y, hy⟩ : ↥T)).symm)
      · rw [mapDomain_of_notMem_range _ _ (by simpa using hy)]
        exact notMem_support_iff.1 fun hy' => hy (hT x x.2 hy')

namespace IsBeltedCount

variable {n : ℕ} {G : Diagram n} {E α : Type} {gen : Perm (Fin n) × E ≃ α} {h : E → ℕ}
  {κ : E → ℤ × ℤ} {σ : E → EmptyRectB n → ℤˣ} {D : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ)} {M A : α → ℤ}

/-- **The groups of the copies.**  If the signs of every copy are those of a sign assignment, the
homology in one Alexander grading is the product of the tilde groups over the copies. -/
theorem nonempty_partHomology_addEquiv [Fintype E] (hD : IsBeltedCount G gen h κ σ D)
    (hM : ∀ x ε, M (gen (x, ε)) = G.maslov x + (κ ε).1)
    (hA : ∀ x ε, A (gen (x, ε)) = G.totalAlexander x + (κ ε).2) (S : SignAssignment n)
    (hS : ∀ ε, ∃ f, ∀ r : EmptyRectB n, r.rect.Avoids (oCells G) → σ ε r = (regauge S f).sign r)
    {T : Set α} {a : ℤ} (hT : ∀ p, p ∈ T ↔ A p = a) (m : ℤ) :
    Nonempty (partHomology D T M m ≃+ ∀ ε, tildeGroup G S ((m, a) - κ ε)) := by
  obtain rfl : T = {p | A p = a} := Set.ext hT
  choose f hf using hS
  let d : E → (Perm (Fin n) →₀ ℤ) →ₗ[ℤ] (Perm (Fin n) →₀ ℤ) :=
    fun ε => avoidingBoundary ℤ (regauge S (f ε)).sign G.markCells
  have hd : ∀ ε, d ε = avoidingBoundary ℤ (σ ε) G.markCells := fun ε =>
    (avoidingBoundary_congr fun r hr => hf ε r fun p hp => hr p (Or.inr hp)).symm
  have hd' : ∀ p ∈ {p | A p = a}, blockMap gen d (single p 1) ∈ supported ℤ ℤ {p | A p = a} := by
    intro p hp q hq
    obtain ⟨⟨x, ε⟩, rfl⟩ := gen.surjective p
    obtain ⟨⟨y, ε'⟩, rfl⟩ := gen.surjective q
    obtain rfl : ε' = ε := by simpa using blockMap_single_mem gen d _ hq
    rw [Finset.mem_coe, mem_support_iff, blockMap_single_apply] at hq
    have h1 : G.totalAlexander y = G.totalAlexander x :=
      avoidingBoundary_markCells_mem G _ x (mem_support_iff.2 hq)
    exact (hA y ε').trans ((congrArg (· + (κ ε').2) h1).trans ((hA x ε').symm.trans hp))
  have hentry : ∀ p ∈ {p | A p = a}, ∀ q ∈ {p | A p = a},
      D (single p 1) q = blockMap gen d (single p 1) q := by
    intro p hp q hq
    obtain ⟨⟨x, ε⟩, rfl⟩ := gen.surjective p
    obtain ⟨⟨y, ε'⟩, rfl⟩ := gen.surjective q
    have h1 : G.totalAlexander y + (κ ε').2 = G.totalAlexander x + (κ ε).2 := by
      rw [← hA, ← hA]
      exact hq.trans hp.symm
    rcases eq_or_ne ε' ε with rfl | hne
    · rw [hD.apply_same, blockMap_single_apply, hd, ← sub_eq_zero, ← Finsupp.sub_apply,
        ← LinearMap.sub_apply]
      refine notMem_support_iff.1 fun hy => ?_
      have h2 : G.totalAlexander y < G.totalAlexander x := avoidingBoundary_sub_mem G _ x hy
      omega
    · have h2 : blockMap gen d (single (gen (x, ε)) 1) (gen (y, ε')) = 0 :=
        notMem_support_iff.1 fun hy => hne (by simpa using blockMap_single_mem gen d _ hy)
      rw [h2]
      by_contra h3
      have := (hD.lt_of_ne x y ε ε' hne h3).2.2
      omega
  have hset : ∀ k x ε, gen (x, ε) ∈ {p | p ∈ {p | A p = a} ∧ M p = k} ↔
      (G.maslov x, G.totalAlexander x) = (k, a) - κ ε := fun k x ε => by
    change A (gen (x, ε)) = a ∧ M (gen (x, ε)) = k ↔ _
    rw [hA, hM, Prod.ext_iff, and_comm]
    exact and_congr eq_sub_iff_add_eq.symm eq_sub_iff_add_eq.symm
  obtain ⟨e₁⟩ := nonempty_partHomology_equiv_supportedHomology hd' hentry M m
  obtain ⟨e₂⟩ := nonempty_pi_addEquiv_blockMap gen d
    (P := fun ε => {x | (G.maslov x, G.totalAlexander x) = (m, a) - κ ε})
    (Q := fun ε => {x | (G.maslov x, G.totalAlexander x) = (m, a) - κ ε + (1, 0)})
    (hset m) fun x ε => (hset (m + 1) x ε).trans (by
      rw [Set.mem_ofPred_eq, ← add_sub_right_comm]
      simp)
  exact ⟨(e₁.toAddEquiv.trans e₂.symm).trans (AddEquiv.piCongrRight fun ε =>
    (nonempty_tildeGroup_regauge G S (f ε) ((m, a) - κ ε)).some)⟩

end IsBeltedCount

section Part

open HeegaardFloer FloerAnalysis FarFloer.Based
open scoped Manifold ContDiff

variable {n l : ℕ} {G : Diagram n} {R : BasedDiagram} {z : Finset R.Surface} {A : AnalyticData R}
  {o : Systems A} {J : EndomorphismPath 𝓘(ℝ, Fin R.d → ℂ) (SymmetricProductSpace R.Surface R.d)}
  {gen : Perm (Fin n) × Finset (Fin l) ≃ ↥(Set.univ : Set R.Generator)} {h : Finset (Fin l) → ℕ}
  {c : ℤ × ℤ} {σ : Finset (Fin l) → EmptyRectB n → ℤˣ}

/-- **The groups of a diagram with belts over a grid.**  If the ranks in all degrees add up to
`2 ^ (l + (n - 1))`, the groups of one level are products of the tilde groups over the sets of
belts, and `c.1` is the greatest degree in which the rank for all levels is not zero. -/
theorem groups_of_isBeltedCount (hn : 2 ≤ n) (S : SignAssignment n) (N : GradedPart R z)
    (hD : IsBeltedCount G gen h (fun ε => (c.1 - ε.card, c.2 - ε.card)) σ (hatSigned o J))
    (hN : N.gens = Set.univ)
    (hM : ∀ x ε, N.maslov (gen (x, ε)) = G.maslov x + (c.1 - ε.card))
    (hA : ∀ x ε, N.alexander (gen (x, ε)) = G.totalAlexander x + (c.2 - ε.card))
    (hr : ∑ᶠ d, finrank ℤ (N.group o J Set.univ d) = 2 ^ (l + (n - 1))) :
    (∀ b : ℤ × ℤ, Nonempty (N.group o J {b.2 + c.2} (b.1 + c.1) ≃+
      ∀ s : Finset (Fin l), tildeGroup G S (b + ((s.card : ℤ), (s.card : ℤ))))) ∧
    finrank ℤ (N.group o J Set.univ c.1) ≠ 0 ∧
    ∀ d, c.1 < d → finrank ℤ (N.group o J Set.univ d) = 0 := by
  have := R.finite_generator
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hlev : ∀ U p, p ∈ N.levels U ↔ N.alexander p.1 ∈ U := fun U p =>
    and_iff_right (hN.symm ▸ Set.mem_univ p.1)
  have hset : ∀ d, {p | p ∈ N.levels Set.univ ∧ N.maslov p.1 = d} = {p | N.maslov p.1 = d} :=
    fun d => Set.ext fun p => and_iff_right ((hlev _ p).2 trivial)
  have e : ∀ d, finrank ℤ (N.group o J Set.univ d) = finrank ℤ (supportedHomology (hatSigned o J)
      {p | N.maslov p.1 = d} {p | N.maslov p.1 = d + 1}) := fun d => by
    obtain ⟨f⟩ := nonempty_partHomology_equiv_supportedHomology (D := hatSigned o J)
      (T := N.levels Set.univ) (fun p _ q _ => (hlev _ q).2 trivial) (fun _ _ _ _ => rfl)
      (fun p => N.maslov p.1) d
    rw [f.finrank_eq, hset, hset]
  simp only [e] at hr ⊢
  have hr' : Fintype.card (Finset (Fin l)) * 2 ^ (k + 1) ≤ ∑ᶠ d, finrank ℤ (supportedHomology
      (hatSigned o J) {p | N.maslov p.1 = d} {p | N.maslov p.1 = d + 1}) := by
    rw [hr, Fintype.card_finset, Fintype.card_fin, ← pow_add]
    rfl
  refine ⟨fun b => ?_, ?_, fun d hd => ?_⟩
  · obtain ⟨f⟩ := hD.nonempty_partHomology_addEquiv (M := fun p => N.maslov p.1)
      (A := fun p => N.alexander p.1) hM hA S (hD.exists_regauge hM hr' S) (hlev {b.2 + c.2})
      (b.1 + c.1)
    exact ⟨f.trans (AddEquiv.piCongrRight fun s => AddEquiv.cast (M := tildeGroup G S) (by
      ext <;> simp <;> ring))⟩
  · rw [hD.finrank_eq hM hr']
    refine (Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨∅, Finset.mem_univ _, ?_⟩).ne'
    simpa using freeRank_zero_pos k
  · rw [hD.finrank_eq hM hr']
    exact Finset.sum_eq_zero fun ε _ => freeRank_eq_zero (by dsimp only; omega)

end Part

end ComparisonTheorems.HatHomology

end
