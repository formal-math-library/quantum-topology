/-
The weighted complex with all marks of weight zero is the tilde complex.
-/
import Canon.Lemmas.Dowlin.DeltaGrading
import Canon.Lemmas.Dowlin.WeightedComplex
import Canon.Lemmas.Grid.EulerCharacteristicKnot
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The tilde complex as a weighted grid complex

When the squares with marks have weight `0` and all others weight `1`, the weighted grid complex
over `ℚ` of a grid diagram is the grid complex with all variables set to zero.  For a diagram of
a knot its homology in a `δ`-grading `2 M - 2 A`, cycles of that grading modulo boundaries of
grading two higher, has the dimension of the sum of the tilde homology groups of that grading.

## Main results

* `Grid.cellWeight_eq_ite`: the weight of a rectangle.
* `KnotFloer.finrank_map_supported_biUnion`: ranks add over separated blocks.
* `KnotFloer.finrank_weightedBoundary_homology`: the comparison.
-/

open scoped Manifold DirectSum

namespace Grid

open Finset

variable {n : ℕ} {A : Type*} [CommRing A]

/-- With weight zero on the marks and one elsewhere, a rectangle has weight one when it contains
no mark and zero otherwise. -/
theorem cellWeight_eq_ite (G : Diagram n) {w : Fin n × Fin n → A}
    (hO : ∀ i, w (i, G.O i) = 0) (hX : ∀ i, w (i, G.X i) = 0)
    (h1 : ∀ p : Fin n × Fin n, p.2 ≠ G.O p.1 → p.2 ≠ G.X p.1 → w p = 1) (r : RectB n) :
    cellWeight w r.chain =
      if (∀ i, r.chain (i, G.X i) = 0) ∧ ∀ i, r.chain (i, G.O i) = 0 then 1 else 0 := by
  have hzero : ∀ p, w p = 0 → r.chain p ≠ 0 → cellWeight w r.chain = 0 := fun p hp hr =>
    prod_eq_zero (mem_univ p) (by
      rw [hp, zero_pow]
      have := r.chain_nonneg p
      omega)
  split_ifs with h
  · refine prod_eq_one fun p _ => ?_
    obtain ⟨i, j⟩ := p
    by_cases hj : j = G.O i
    · subst hj; rw [h.2 i, Int.toNat_zero, pow_zero]
    · by_cases hj' : j = G.X i
      · subst hj'; rw [h.1 i, Int.toNat_zero, pow_zero]
      · rw [h1 (i, j) hj hj', one_pow]
  · rw [not_and_or, not_forall, not_forall] at h
    rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact hzero _ (hX i) hi
    · exact hzero _ (hO i) hi

end Grid

namespace KnotFloer

open Finset

/-- A map that carries each block into a target block carries their union into the union. -/
theorem map_supported_biUnion_le {ι κ ν k : Type*} [Field k]
    (T : (ι →₀ k) →ₗ[k] (κ →₀ k)) (t : Finset ν) (X : ν → Set ι) (Y : ν → Set κ)
    (h : ∀ j ∈ t, (Finsupp.supported k k (X j)).map T ≤ Finsupp.supported k k (Y j)) :
    (Finsupp.supported k k (⋃ j ∈ t, X j)).map T ≤ Finsupp.supported k k (⋃ j ∈ t, Y j) := by
  rw [Submodule.map_le_iff_le_comap, Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 hx
  exact Finsupp.supported_mono (Set.subset_iUnion₂ (s := fun j _ => Y j) j hj)
    (h j hj ⟨_, Finsupp.single_mem_supported k 1 hxj, rfl⟩)

/-- The rank of a map on a union of blocks with separated targets is the sum of the ranks. -/
theorem finrank_map_supported_biUnion {ι κ ν k : Type*} [Field k] [Finite ι] [Finite κ]
    (T : (ι →₀ k) →ₗ[k] (κ →₀ k)) (t : Finset ν) (X : ν → Set ι) (Y : ν → Set κ)
    (h : ∀ j ∈ t, (Finsupp.supported k k (X j)).map T ≤ Finsupp.supported k k (Y j))
    (hY : ∀ j ∈ t, ∀ j' ∈ t, j ≠ j' → Disjoint (Y j) (Y j')) :
    Module.finrank k ((Finsupp.supported k k (⋃ j ∈ t, X j)).map T) =
      ∑ j ∈ t, Module.finrank k ((Finsupp.supported k k (X j)).map T) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [show (⋃ j ∈ (∅ : Finset ν), X j) = (∅ : Set ι) by simp, Finsupp.supported_empty,
      Submodule.map_bot, finrank_bot, sum_empty]
  | insert j t hj ih =>
    have ih' := ih (fun a ha => h a (mem_insert_of_mem ha))
      fun a ha b hb => hY a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
    rw [set_biUnion_insert, Finsupp.supported_union, Submodule.map_sup, sum_insert hj, ← ih']
    have hdis : (Finsupp.supported k k (X j)).map T ⊓
        (Finsupp.supported k k (⋃ a ∈ t, X a)).map T = ⊥ := by
      refine (Disjoint.mono (h j (mem_insert_self j t))
        (map_supported_biUnion_le T t X Y fun a ha => h a (mem_insert_of_mem ha)) ?_).eq_bot
      exact Finsupp.disjoint_supported_supported (Set.disjoint_iUnion₂_right.2 fun a ha =>
        hY j (mem_insert_self j t) a (mem_insert_of_mem ha) fun e => hj (e ▸ ha))
    have key := Submodule.finrank_sup_add_finrank_inf_eq ((Finsupp.supported k k (X j)).map T)
      ((Finsupp.supported k k (⋃ a ∈ t, X a)).map T)
    rw [hdis, finrank_bot, add_zero] at key
    exact key

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {n : ℕ}
  {G : Grid.Diagram n}

/-- **The tilde complex as a weighted complex.** For a diagram of a knot, the homology of the
weighted complex with weight zero on the marks and one elsewhere, cycles of `δ`-grading `δ` modulo
boundaries of grading `δ + 2`, has the dimension of the tilde homology of `δ`-grading `δ`. -/
theorem finrank_weightedBoundary_homology (hG : G.Presents K) (S : Grid.SignAssignment n)
    {w : Fin n × Fin n → ℚ} (hO : ∀ i, w (i, G.O i) = 0) (hX : ∀ i, w (i, G.X i) = 0)
    (h1 : ∀ p : Fin n × Fin n, p.2 ≠ G.O p.1 → p.2 ≠ G.X p.1 → w p = 1) (δ : ℤ) :
    Module.finrank ℚ (Grid.cyclesModBoundaries (Grid.weightedBoundary S w)
        (Finsupp.supported ℚ ℚ {x | 2 * G.maslov x - 2 * G.totalAlexander x = δ})
        (Finsupp.supported ℚ ℚ {x | 2 * G.maslov x - 2 * G.totalAlexander x = δ + 2})) =
      Module.finrank ℚ (⨁ MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ},
        G.gridHomology ℚ S.sign univ MA.1.1 fun _ => (MA.1.2 : ℚ)) := by
  classical
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  let bl := G.blockedBoundary ℚ S.sign univ
  let W := Grid.weightedBoundary S w
  let j : Equiv.Perm (Fin (m + 2)) → Equiv.Perm (Fin (m + 2)) × (Fin (m + 2) → ℕ) := fun x => (x, 0)
  let ι := Finsupp.lmapDomain ℚ ℚ j
  have hjinj : Function.Injective j := fun x y h => congrArg Prod.fst h
  have hιinj : Function.Injective ι := Finsupp.mapDomain_injective hjinj
  have hinter : bl ∘ₗ ι = ι ∘ₗ W := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    change bl (Finsupp.mapDomain j (Finsupp.single x 1)) =
      Finsupp.mapDomain j (Grid.rectCount S _ (Finsupp.single x 1))
    rw [Finsupp.mapDomain_single, G.blockedBoundary_single, Grid.rectCount_single]
    change _ = Finsupp.mapDomain.addMonoidHom j _
    rw [map_sum]
    simp only [Grid.cellWeight_eq_ite G hO hX h1, apply_ite (Finsupp.single _),
      Finsupp.single_zero, smul_ite, smul_zero, apply_ite (Finsupp.mapDomain.addMonoidHom j),
      map_zero, Finsupp.smul_single, Finsupp.mapDomain.addMonoidHom_apply,
      Finsupp.mapDomain_single, zsmul_eq_mul, mul_one, one_mul]
    rw [sum_ite, sum_const_zero, add_zero, filter_filter]
    refine sum_congr (filter_congr fun r _ => ?_) fun r hr => ?_
    · simp [j]
    · obtain ⟨-, -, hO'⟩ := (mem_filter.1 hr).2
      refine congrArg (fun g => Finsupp.single g _) (Prod.ext rfl (funext fun i => ?_))
      simp [j, G.rectExponent_eq_zero (hO' i)]
  have hgen : ∀ (x : Equiv.Perm (Fin (m + 2))) (M A : ℤ),
      G.generatorDegree (x, 0) = (M, fun _ => (A : ℚ)) ↔
        G.maslov x = M ∧ G.totalAlexander x = A := fun x M A => by
    rw [G.generatorDegree_zero, Prod.mk.injEq]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => funext fun c => ?_⟩
    · have := congrFun h (G.comp 0)
      rw [G.alexander_eq_totalAlexander hG.comp_eq] at this
      exact_mod_cast this
    · rw [G.alexander_eq_totalAlexander hG.comp_eq, h]
  let X : ℤ × ℤ → Set (Equiv.Perm (Fin (m + 2))) :=
    fun b => {x | G.maslov x = b.1 ∧ G.totalAlexander x = b.2}
  have hpiece : ∀ b : ℤ × ℤ, G.gradedPiece ℚ univ b.1 (fun _ => (b.2 : ℚ)) =
      (Finsupp.supported ℚ ℚ (X b)).map ι := fun b => by
    rw [Finsupp.lmapDomain_supported]
    refine congrArg (Finsupp.supported ℚ ℚ) (Set.ext fun g => ⟨fun hg => ?_, ?_⟩)
    · have h0 : g = (g.1, 0) := Prod.ext rfl (funext fun i => hg.1 i (mem_univ i))
      exact ⟨g.1, (hgen g.1 _ _).1 (h0 ▸ hg.2), h0.symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨fun i _ => rfl, (hgen x _ _).2 hx⟩
  have hpieceRank : ∀ b : ℤ × ℤ,
      Module.finrank ℚ (G.gradedPiece ℚ univ b.1 fun _ => (b.2 : ℚ)) =
        Module.finrank ℚ (Finsupp.supported ℚ ℚ (X b)) := fun b => by
    rw [hpiece, (Submodule.equivMapOfInjective ι hιinj _).symm.finrank_eq]
  have hmapRank : ∀ b : ℤ × ℤ,
      Module.finrank ℚ ((G.gradedPiece ℚ univ b.1 fun _ => (b.2 : ℚ)).map bl) =
        Module.finrank ℚ ((Finsupp.supported ℚ ℚ (X b)).map W) := fun b => by
    rw [hpiece, ← Submodule.map_comp, hinter, Submodule.map_comp,
      (Submodule.equivMapOfInjective ι hιinj _).symm.finrank_eq]
  have hW : ∀ b : ℤ × ℤ, (Finsupp.supported ℚ ℚ (X b)).map W ≤
      Finsupp.supported ℚ ℚ (X (b.1 - 1, b.2)) := fun b => by
    have h : ((Finsupp.supported ℚ ℚ (X b)).map W).map ι ≤
        (Finsupp.supported ℚ ℚ (X (b.1 - 1, b.2))).map ι := by
      rw [← Submodule.map_comp, ← hinter, Submodule.map_comp, ← hpiece, ← hpiece]
      refine Submodule.map_le_iff_le_comap.2 fun v hv => ?_
      refine G.blockedBoundary_mem_gradedPiece ℚ S.sign univ ?_
      rwa [sub_add_cancel]
    exact (Submodule.map_le_map_iff_of_injective hιinj _ _).1 h
  have hsq : W ∘ₗ W = 0 := by
    refine LinearMap.ext fun v => hιinj ?_
    rw [LinearMap.comp_apply, LinearMap.zero_apply, map_zero, ← LinearMap.comp_apply ι,
      ← hinter, LinearMap.comp_apply, ← LinearMap.comp_apply ι, ← hinter, LinearMap.comp_apply]
    exact LinearMap.congr_fun (G.blockedBoundary_comp_blockedBoundary_of_isSignFunction ℚ
      (S.isSignFunction ℚ) univ) _
  -- the finitely many bidegrees of the grading `δ`
  let all : Finset (ℤ × ℤ) := univ.image fun x => (G.maslov x, G.totalAlexander x)
  let t : Finset (ℤ × ℤ) := (all ∪ all.image fun b => (b.1 - 1, b.2)).filter
    fun b => 2 * b.1 - 2 * b.2 = δ
  let up : ℤ × ℤ → ℤ × ℤ := fun b => (b.1 + 1, b.2)
  have hcover : {x | 2 * G.maslov x - 2 * G.totalAlexander x = δ} = ⋃ b ∈ t, X b := by
    ext x
    simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq, X]
    refine ⟨fun hx => ⟨(G.maslov x, G.totalAlexander x), mem_filter.2 ⟨mem_union_left _
      (mem_image_of_mem _ (mem_univ x)), hx⟩, rfl, rfl⟩, ?_⟩
    rintro ⟨b, hb, h1, h2⟩
    rw [h1, h2]
    exact (mem_filter.1 hb).2
  have hcover' : {x | 2 * G.maslov x - 2 * G.totalAlexander x = δ + 2} = ⋃ b ∈ t, X (up b) := by
    ext x
    simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq, X, up]
    refine ⟨fun hx => ⟨(G.maslov x - 1, G.totalAlexander x), mem_filter.2 ⟨mem_union_right _
      (mem_image_of_mem _ (mem_image_of_mem _ (mem_univ x))), by dsimp only; omega⟩,
      by ring, rfl⟩, ?_⟩
    rintro ⟨b, hb, h1, h2⟩
    rw [h1, h2]
    have := (mem_filter.1 hb).2
    omega
  have hdisj : ∀ (f : ℤ × ℤ → ℤ × ℤ), Function.Injective f → ∀ a ∈ t, ∀ b ∈ t, a ≠ b →
      Disjoint (X (f a)) (X (f b)) := fun f hf a _ b _ hab => Set.disjoint_left.2 fun x ha hb =>
    hab (hf (Prod.ext (ha.1.symm.trans hb.1) (ha.2.symm.trans hb.2)))
  have hA := finrank_map_supported_biUnion W t X (fun b => X (b.1 - 1, b.2)) (fun b _ => hW b)
    (hdisj _ fun a b h => by simpa [Prod.ext_iff] using h)
  have hB := finrank_map_supported_biUnion W t (fun b => X (up b)) X
    (fun b _ => (hW (up b)).trans_eq (by simp [up])) (hdisj id Function.injective_id)
  have hC := finrank_map_supported_biUnion (LinearMap.id (R := ℚ)) t X X
    (fun b _ => (Submodule.map_id _).le) (hdisj id Function.injective_id)
  rw [Submodule.map_id, sum_congr rfl fun b _ => congrArg (fun P : Submodule ℚ _ =>
    Module.finrank ℚ P) (Submodule.map_id (Finsupp.supported ℚ ℚ (X b)))] at hC
  rw [← hcover] at hA hC
  rw [← hcover'] at hB
  have hle : (Finsupp.supported ℚ ℚ {x | 2 * G.maslov x - 2 * G.totalAlexander x = δ + 2}).map W ≤
      LinearMap.ker W ⊓
        Finsupp.supported ℚ ℚ {x | 2 * G.maslov x - 2 * G.totalAlexander x = δ} := by
    refine le_inf ?_ ?_
    · rintro _ ⟨v, -, rfl⟩
      exact LinearMap.congr_fun hsq v
    · rw [hcover', hcover]
      exact map_supported_biUnion_le W t _ X fun b _ => (hW (up b)).trans_eq (by simp [up])
  have key := GridConcordance.finrank_cyclesModBoundaries_add W _ _ hle
  have hsum : ∑ b ∈ t, Module.finrank ℚ (G.gridHomology ℚ S.sign univ b.1 fun _ => (b.2 : ℚ)) +
      ∑ b ∈ t, Module.finrank ℚ ((Finsupp.supported ℚ ℚ (X b)).map W) +
      ∑ b ∈ t, Module.finrank ℚ ((Finsupp.supported ℚ ℚ (X (up b))).map W) =
        ∑ b ∈ t, Module.finrank ℚ (Finsupp.supported ℚ ℚ (X b)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [← hmapRank, ← hmapRank, ← hpieceRank]
    exact GridConcordance.finrank_gridHomology_add_rank_add_rank G ℚ (S.isSignFunction ℚ) univ
      b.1 _
  have := finite_deltaGraded_gridHomology_univ hG S δ
  rw [finrank_directSum_eq_finsum,
    finsum_subtype_eq_finsum_cond (f := fun b : ℤ × ℤ =>
      Module.finrank ℚ (G.gridHomology ℚ S.sign univ b.1 fun _ => (b.2 : ℚ)))
      (fun b : ℤ × ℤ => 2 * b.1 - 2 * b.2 = δ),
    finsum_cond_eq_sum_of_cond_iff (t := t) _ fun {b} hb => ?_]
  · change Module.finrank ℚ (Grid.cyclesModBoundaries W _ _) = _
    omega
  · refine ⟨fun h => mem_filter.2 ⟨mem_union_left _ ?_, h⟩, fun h => (mem_filter.1 h).2⟩
    have h0 : Module.finrank ℚ (G.gradedPiece ℚ univ b.1 fun _ => (b.2 : ℚ)) ≠ 0 := by
      have := GridConcordance.finrank_gridHomology_add_rank_add_rank G ℚ (S.isSignFunction ℚ) univ
        b.1 fun _ => (b.2 : ℚ)
      omega
    rw [hpieceRank] at h0
    obtain ⟨x, hx⟩ : (X b).Nonempty := Set.nonempty_iff_ne_empty.2 fun he => h0 (by
      rw [he, Finsupp.supported_empty, finrank_bot])
    exact mem_image.2 ⟨x, mem_univ x, Prod.ext hx.1 hx.2⟩

end KnotFloer
