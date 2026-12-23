/-
Complete fans give spheres for bistellar moves.
-/
import Canon.DefectTQFT.Proofs.PL.HalfSpace
import Canon.Lemmas.SimplicialComplex.Pachner.Sphere
import Canon.Other.Proofs.Manifold.Triangulation.CombinatorialManifold

/-!
# Spheres from complete fans

A complex with vectors at its vertices that map its cone bijectively onto a space of dimension `d`
has a common subdivision with the boundary of the simplex on `d + 1` vertices, so bistellar moves
join it to that boundary.

* `DefectTQFT.bijOn_coneOn_simplexBoundary`: the fan of the boundary of a simplex.
* `DefectTQFT.isSphere_of_fan`: a complete fan gives a sphere.
-/

open Finset Pachner
open Canon.Stellar (baseFaces)
open Canon.SimplicialComplex (simplexBoundary)

namespace DefectTQFT

variable {α V E : Type*} [Fintype α] [DecidableEq α] [DecidableEq V] [AddCommGroup E] [Module ℝ E]
  [FiniteDimensional ℝ E]

omit [Fintype α] [DecidableEq α] [FiniteDimensional ℝ E] in
/-- The `n + 2` vectors given by a basis and minus its sum span a complete fan on the boundary of
a simplex. -/
theorem bijOn_coneOn_simplexBoundary {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℝ E) :
    Set.BijOn (Fintype.linearCombination ℝ (Fin.cons (-∑ i, b i) b : Fin (n + 2) → E))
      (Canon.Stellar.coneOn (baseFaces (simplexBoundary n))) Set.univ := by
  set u : Fin (n + 2) → E := Fin.cons (-∑ i, b i) b
  have hu : ∀ y : Fin (n + 2) → ℝ,
      Fintype.linearCombination ℝ u y = ∑ i : Fin (n + 1), (y i.succ - y 0) • b i := fun y => by
    rw [Fintype.linearCombination_apply, Fin.sum_univ_succ]
    simp [u, sub_smul, sum_sub_distrib, smul_sum, smul_neg, neg_add_eq_sub]
  have hcone : ∀ y, y ∈ Canon.Stellar.coneOn (baseFaces (simplexBoundary n)) ↔
      (∀ i, 0 ≤ y i) ∧ ∃ i, y i = 0 := by
    intro y
    refine and_congr_right fun hy => ⟨?_, fun ⟨i, hi⟩ => ?_⟩
    · rintro ⟨s, hs, hys⟩
      obtain ⟨i, hi⟩ : ∃ i, i ∉ s := by
        rcases hs with rfl | hs
        · exact ⟨0, notMem_empty _⟩
        · by_contra! h
          exact hs.2 (eq_univ_of_forall h)
      exact ⟨i, by_contra fun h => hi (hys i h)⟩
    · refine ⟨univ.erase i, Or.inr ⟨?_, fun h => ?_⟩, fun j hj => ?_⟩
      · rw [← card_pos, card_erase_of_mem (mem_univ i)]
        simp
      · exact notMem_erase i univ (h.symm ▸ mem_univ i)
      · exact mem_erase.2 ⟨fun e => hj (e ▸ hi), mem_univ j⟩
  refine ⟨fun _ _ => Set.mem_univ _, fun y hy y' hy' h => ?_, fun w _ => ?_⟩
  · obtain ⟨hy0, i, hi⟩ := (hcone y).1 hy
    obtain ⟨hy0', i', hi'⟩ := (hcone y').1 hy'
    rw [hu, hu] at h
    have h' : ∀ j, y j - y' j = y 0 - y' 0 := Fin.cases rfl fun j => by
      have hj := congrArg (fun w => b.repr w j) h
      simp only [b.repr_sum_self] at hj
      linarith
    funext j
    linarith [h' i, h' i', h' j, hy0 i', hy0' i]
  · let y : Fin (n + 2) → ℝ := Fin.cons 0 fun i => b.repr w i
    obtain ⟨i, -, hi⟩ := exists_min_image univ y univ_nonempty
    refine ⟨fun j => y j - y i, (hcone _).2
      ⟨fun j => sub_nonneg.2 (hi j (mem_univ j)), i, sub_self _⟩, ?_⟩
    rw [hu]
    simp only [y, Fin.cons_succ, Fin.cons_zero, sub_sub_sub_cancel_right, sub_zero, b.sum_repr]

/-- A complex with a complete fan of dimension `d` is a sphere for bistellar moves on `d + 1`
vertices. -/
theorem isSphere_of_fan [Infinite V] {L : AbstractSimplicialComplex α} (φ : α ↪ V) (a : α → E)
    (hfan : Set.BijOn (Fintype.linearCombination ℝ a) (Canon.Stellar.coneOn (baseFaces L))
      Set.univ) :
    IsSphere (Module.finrank ℝ E) (rename φ (baseFaces L)) := by
  classical
  rcases hd : Module.finrank ℝ E with _ | n
  · have : Subsingleton E := Module.finrank_zero_iff.1 hd
    have : IsEmpty α := ⟨fun i => by
      have hi : (Pi.single i 1 : α → ℝ) ∈ Canon.Stellar.coneOn (baseFaces L) :=
        ⟨fun j => by simp only [Pi.single_apply]; split_ifs <;> norm_num, {i},
          Or.inr (L.singleton_mem i), fun j hj => by
            by_contra h
            exact hj (Pi.single_eq_of_ne (mem_singleton.not.1 h) _)⟩
      have h0 : (0 : α → ℝ) ∈ Canon.Stellar.coneOn (baseFaces L) :=
        ⟨fun _ => le_rfl, ∅, Or.inl rfl, fun _ h => absurd rfl h⟩
      simpa using congrFun (hfan.injOn hi h0 (Subsingleton.elim _ _)) i⟩
    obtain ⟨x⟩ : Nonempty V := inferInstance
    refine ⟨{x}, rfl, ?_⟩
    have e : rename φ (baseFaces L) = boundary {x} := by
      ext t
      rw [mem_boundary]
      constructor
      · rintro ⟨s, -, rfl⟩
        simp [eq_empty_of_isEmpty s]
      · rintro ⟨hsub, hn⟩
        refine ⟨∅, Or.inl rfl, ?_⟩
        rcases subset_singleton_iff.1 hsub with rfl | rfl
        · exact image_empty _
        · exact absurd subset_rfl hn
    exact e ▸ .refl
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin (n + 1)) ℝ E) :=
    ⟨(Module.finBasis ℝ E).reindex (finCongr hd)⟩
  have hbd := bijOn_coneOn_simplexBoundary b
  have : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨z, -, hz⟩ := hfan.surjOn (Set.mem_univ (b 0))
    rw [Fintype.linearCombination_apply, univ_eq_empty, sum_empty] at hz
    exact b.ne_zero 0 hz.symm
  obtain ⟨ψ⟩ : Nonempty (Fin (n + 2) ↪ V) := ⟨Fin.valEmbedding.trans (Infinite.natEmbedding V)⟩
  obtain ⟨A, f, hL, hf, hK, -⟩ := exists_common_subdivision_of_fans hfan hbd
  have h : HaveCommonSubdivision (∅ : Finset V) (rename φ (baseFaces L))
      (rename ψ (baseFaces (simplexBoundary n))) :=
    haveCommonSubdivision_of_linked φ ψ hL hf hK fun x _ hor => by
      rcases hor with h | h <;>
        simp [subset_empty, image_eq_empty, (Canon.Stellar.carrier_nonempty _).ne_empty] at h
  have hfinL := (isFiniteComplex_of_isComplex
    (PreAbstractSimplicialComplex.isComplex_baseFaces L)).rename φ
  have hfinK := (isFiniteComplex_of_isComplex
    (PreAbstractSimplicialComplex.isComplex_baseFaces (simplexBoundary n))).rename ψ
  have hrel := h.relChain hfinL hfinK (by
      ext t
      simp only [mem_boundaryPart, subset_empty]
      exact and_congr_left fun ht => ht ▸ iff_of_true hfinL.empty_mem hfinK.empty_mem)
    (fun u hu => absurd hu (notMem_empty u)) fun u hu => absurd hu (notMem_empty u)
  have e : rename ψ (baseFaces (simplexBoundary n)) = boundary (univ.map ψ) := by
    ext t
    rw [mem_boundary, map_eq_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨image_subset_image (subset_univ s), fun h => ?_⟩
      rw [image_subset_image_iff ψ.injective, univ_subset_iff] at h
      rcases hs with rfl | hs
      · exact univ_nonempty.ne_empty h.symm
      · exact hs.2 h
    · rintro ⟨hsub, hn⟩
      obtain ⟨s, -, rfl⟩ := subset_image_iff.1 hsub
      exact ⟨s, s.eq_empty_or_nonempty.imp id fun hs => ⟨hs, fun h => hn (h ▸ subset_rfl)⟩, rfl⟩
  have hcard : ((univ : Finset (Fin (n + 2))).map ψ).card = n + 1 + 1 := by simp
  rw [e] at hrel
  refine ⟨_, hcard, Chain.chain_of_hasSphereLinks ?_ n.succ_pos
    (isSphere_boundary hcard).hasSphereLinks⟩
  refine hrel.symm.lift id fun X Y hXY => ⟨hXY.1, hXY.2.imp ?_ ?_⟩
  · rintro ⟨A', Q', hAQ, -, -, rfl⟩
    exact ⟨A', Q', hAQ, fun d hd' => absurd hd' (by simp), rfl⟩
  · rintro ⟨π, -, rfl⟩
    exact ⟨π, rfl⟩

end DefectTQFT
