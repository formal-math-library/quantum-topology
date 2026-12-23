/-
Sets of faces of a combinatorial map that lie in a disc.
-/
import Canon.Lemmas.CombinatorialMap.Realization.Acyclic
import Canon.Lemmas.CombinatorialMap.Realization.Arc
import Canon.Lemmas.CombinatorialMap.Realization.Carrier
import Canon.Lemmas.CombinatorialMap.Realization.Covering
import Canon.Lemmas.CombinatorialMap.Realization.MissingFace
import Canon.Lemmas.CombinatorialMap.Realization.Sides
import Canon.Lemmas.CombinatorialMap.Realization.Star

/-!
# Sets of faces that lie in a disc

A set of faces of a combinatorial map lies in a disc exactly when an embedded closed disc of the
surface of the map contains the closed faces.

For the direct implication the faces are put into an acyclic region. A region without faces is a
tree, which is built up edge by edge in a plane. A face that is taken away from a region opens a
way from the outside through an edge to the centre of the face; a homeomorphism pulls this way back
to the outside, so a compact set that misses the outside of the region lies in a plane.

## Main results

* `CombinatorialMapB.IsAcyclicRegion.exists_isOpenEmbedding`: acyclic regions lie in planes.
* `CombinatorialMapB.liesInDisc_iff_exists_isEmbedding`: **the embedded disc.**
-/

open Set Metric Topology

namespace CombinatorialMapB

open FlagSpace LatticeConjectures.Surface

/-- A set that a homeomorphism moves into an embedded plane lies in an embedded plane. -/
private theorem exists_isOpenEmbedding_of_image {X : Type*} [TopologicalSpace X] (ψ : X ≃ₜ X)
    {Q : Set X} {f : ℂ → X} (hf : IsOpenEmbedding f) (h : ψ '' Q ⊆ range f) :
    ∃ f : ℂ → X, IsOpenEmbedding f ∧ Q ⊆ range f :=
  ⟨ψ.symm ∘ f, ψ.symm.isOpenEmbedding.comp hf, fun p hp => by
    obtain ⟨z, hz⟩ := h ⟨p, hp, rfl⟩
    exact ⟨z, by simp [hz]⟩⟩

/-- A corner is the only point at which a coordinate is one. -/
private theorem eq_of_eq_one {t : stdSimplex ℝ (Fin 3)} {i j : Fin 3} (hi : t.1 i = 1)
    (hj : t.1 j ≠ 0) : j = i := by
  by_contra hij
  have h : t.1 i + t.1 j ≤ 1 := by
    rw [← Finset.sum_pair (Ne.symm hij), ← t.2.2]
    exact Finset.sum_le_univ_sum_of_nonneg t.2.1
  exact hj (le_antisymm (by linarith) (t.2.1 j))

/-- The other coordinates of a corner vanish. -/
private theorem eq_one_of_forall {t : stdSimplex ℝ (Fin 3)} {i : Fin 3}
    (h : ∀ j, j ≠ i → t.1 j = 0) : t.1 i = 1 :=
  (Finset.sum_eq_single i (fun j _ => h j) fun h => (h (Finset.mem_univ i)).elim).symm.trans t.2.2

section Finite

variable {D V E F : Type*} [Finite D] {M : CombinatorialMapB D V E F} {d₀ : D} {K : Set D}
  {H : Set F}

/-- The vertices joined to the dart `d₀` in `K`, the edges of `K` and the faces in `H`, as corners
of the triangles. -/
def regionCells (M : CombinatorialMapB D V E F) (d₀ : D) (K : Set D) (H : Set F) (x : D × Bool) :
    Fin 3 → Prop
  | 0 => Joined M K (M.vert d₀) (M.vert x.1)
  | 1 => x.1 ∈ K
  | 2 => M.flagFace x ∈ H

theorem regionCells_flagChange (hK : ∀ d ∈ K, M.flip d ∈ K) (i j : Fin 3) (hj : j ≠ i)
    (x : D × Bool) :
    M.regionCells d₀ K H (M.flagChange i x) j ↔ M.regionCells d₀ K H x j := by
  fin_cases j
  · show Joined M K _ _ ↔ Joined M K _ _
    rw [vert_flagChange hj.symm]
  · show (M.flagChange i x).1 ∈ K ↔ x.1 ∈ K
    fin_cases i
    · exact ⟨fun h => M.flip_flip x.1 ▸ hK _ h, hK _⟩
    · exact absurd rfl hj
    · exact Iff.rfl
  · show M.flagFace _ ∈ H ↔ M.flagFace _ ∈ H
    rw [flagFace_flagChange hj.symm]

/-- The points of the triangles at an edge on the edge or its dual edge. -/
private theorem exists_mk_eq_of_edge {i k : Fin 3} (hi : i ≠ 1) (hk : k ≠ 1) (hik : i ≠ k)
    {x y : D × Bool} (h : y.1 ∈ ({x.1, M.flip x.1} : Set D)) {t : stdSimplex ℝ (Fin 3)}
    (ht : t.1 k = 0) :
    FlagSpace.mk M.flagChange x t = FlagSpace.mk M.flagChange y t ∨
      FlagSpace.mk M.flagChange (M.flagChange i x) t = FlagSpace.mk M.flagChange y t := by
  have hy : y = x ∨ y = M.flagChange i x ∨ M.flagChange k y = x ∨
      M.flagChange k y = M.flagChange i x := by
    obtain ⟨d, b⟩ := x
    obtain ⟨e, c⟩ := y
    have : (i = 0 ∧ k = 2) ∨ i = 2 ∧ k = 0 := by
      fin_cases i <;> fin_cases k <;> simp_all
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h with rfl | rfl <;>
      simp only [flagChange_zero, flagChange_two, M.flip_flip] <;> cases b <;> cases c <;> simp
  rcases hy with rfl | rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl (mk_apply y ht)
  · exact Or.inr (h ▸ mk_apply y ht)

end Finite

variable {D V E F : Type*} [Fintype D] [DecidableEq V] {M : CombinatorialMapB D V E F} {d₀ : D}
  {K : Set D} {H : Set F}

/-- A region without faces lies in an embedded plane. -/
theorem IsAcyclicRegion.exists_isOpenEmbedding_carrier (h : M.IsAcyclicRegion d₀ K ∅) :
    ∃ f : ℂ → M.Realization, IsOpenEmbedding f ∧
      carrier M.flagChange (M.regionCells d₀ K ∅) ⊆ range f := by
  -- a largest part of the tree that lies in a plane
  obtain ⟨A, ⟨hAK, hAflip, hAj, f, hf, hAf⟩, hmax⟩ := (toFinite {A : Set D | A ⊆ K ∧
      (∀ d ∈ A, M.flip d ∈ A) ∧ (∀ d ∈ A, Joined M A (M.vert d₀) (M.vert d)) ∧
      ∃ f : ℂ → M.Realization, IsOpenEmbedding f ∧
        carrier M.flagChange (M.regionCells d₀ A ∅) ⊆ range f}).exists_maximal ⟨∅, empty_subset _,
    fun _ h => h.elim, fun _ h => h.elim, by
      obtain ⟨f, hf, h0, -⟩ := exists_isOpenEmbedding_star M.flagChange_flagChange
        (sgn := Prod.snd) M.snd_flagChange 0 (d₀, true)
      refine ⟨f, hf, ?_⟩
      rintro _ ⟨x, t, hx, rfl⟩
      have h1 : t.1 1 = 0 := by_contra fun h => hx 1 h
      have h2 : t.1 2 = 0 := by_contra fun h => hx 2 h
      have ht : t.1 0 = 1 := eq_one_of_forall fun j hj => by fin_cases j <;> tauto
      have h3 : M.vert d₀ = M.vert x.1 := by
        rcases Relation.ReflTransGen.cases_tail (hx 0 (by simp [ht])) with h | ⟨_, _, _, h, _⟩
        · exact h.symm
        · exact h.elim
      have h4 : t = stdSimplex.vertex 0 := Subtype.ext (funext fun j => by
        fin_cases j <;> simp [ht, h1, h2])
      exact ⟨0, h0.trans (h4 ▸ mk_eq_mk_of_vert_eq h3 h1 h2)⟩⟩
  obtain rfl | hne := eq_or_ne A K
  · exact ⟨f, hf, hAf⟩
  exfalso
  -- an edge of the tree that starts in this part and ends outside
  obtain ⟨d, hdK, hdA, hd⟩ : ∃ d ∈ K, d ∉ A ∧ Joined M A (M.vert d₀) (M.vert d) := by
    by_contra! hA
    refine hne (hAK.antisymm fun d hd => by_contra fun hdA => hA d hd hdA ?_)
    have key : ∀ v, Joined M K (M.vert d₀) v → Joined M A (M.vert d₀) v := fun v hv => by
      induction hv with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hx ih =>
        obtain ⟨x, hx, rfl, rfl⟩ := hx
        exact ih.tail ⟨x, by_contra fun h => hA x hx h ih, rfl, rfl⟩
    exact key _ (h.joined d hd)
  have hdflip : M.flip d ∉ A := fun h' => hdA (M.flip_flip d ▸ hAflip _ h')
  have hend : ¬Joined M A (M.vert d₀) (M.vert (M.flip d)) := fun h' =>
    h.not_joined hAflip hAK hdK hdA ((hd.symm hAflip).trans h')
  have hcells := M.regionCells_flagChange (d₀ := d₀) (H := ∅) hAflip
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_image_union_subset M.exists_chart (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide) (x := (d, true)) (isClosed_carrier _) hf.isOpen_range hAf
    (fun t ht => (mk_mem_carrier hcells).2 fun i hi => by
      obtain rfl := eq_of_eq_one ht hi
      exact hd)
    (fun t _ h1 h' => hdA ((mk_mem_carrier hcells).1 h' 1 h1))
    (fun t h2 h' => by
      obtain ⟨i, hi⟩ := exists_ne_zero t
      have h3 := (mk_mem_carrier hcells).1 h' i hi
      fin_cases i
      · exact hend h3
      · exact hdflip h3
      · exact hi h2)
  obtain ⟨f', hf', h'⟩ := exists_isOpenEmbedding_of_image ψ hf hψ
  have hA' : ∀ v, Joined M (A ∪ {d, M.flip d}) (M.vert d₀) v →
      Joined M A (M.vert d₀) v ∨ v = M.vert (M.flip d) := fun v hv => by
    induction hv with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | tail _ hx ih =>
      obtain ⟨x, hx | rfl | rfl, rfl, rfl⟩ := hx
      · exact Or.inl ((hAj x hx).tail ⟨x, hx, rfl, rfl⟩)
      · exact Or.inr rfl
      · rw [M.flip_flip]
        exact Or.inl hd
  have hd' : Joined M (A ∪ {d, M.flip d}) (M.vert d₀) (M.vert d) := hd.mono subset_union_left
  have hsub : A ∪ {d, M.flip d} ⊆ A := hmax ⟨union_subset hAK ?_, ?_, ?_, f', hf',
    fun p hp => h' ?_⟩ subset_union_left
  · exact hdA (hsub (Or.inr (Or.inl rfl)))
  · rintro _ (rfl | rfl)
    · exact hdK
    · exact h.flip_mem _ hdK
  · rintro x (hx | rfl | rfl)
    · exact Or.inl (hAflip x hx)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (M.flip_flip d))
  · rintro x (hx | rfl | rfl)
    · exact (hAj x hx).mono subset_union_left
    · exact hd'
    · exact hd'.tail ⟨d, Or.inr (Or.inl rfl), rfl, rfl⟩
  · obtain ⟨x, t, hx, rfl⟩ := hp
    have h2 : t.1 2 = 0 := by_contra fun h => hx 2 h
    by_cases h1 : t.1 1 = 0
    · have ht : t.1 0 = 1 := eq_one_of_forall fun j hj => by fin_cases j <;> tauto
      rcases hA' _ (hx 0 (by simp [ht])) with h3 | h3
      · refine Or.inl ((mk_mem_carrier hcells).2 fun i hi => ?_)
        obtain rfl := eq_of_eq_one ht hi
        exact h3
      · exact Or.inr ⟨t, h2, Or.inr (mk_eq_mk_of_vert_eq h3.symm h1 h2)⟩
    · have h3 : x.1 ∈ A ∪ {d, M.flip d} := hx 1 h1
      rcases h3 with h3 | h3
      · refine Or.inl ((mk_mem_carrier hcells).2 fun i hi => ?_)
        fin_cases i
        · exact hAj _ h3
        · exact h3
        · exact absurd h2 hi
      · exact Or.inr ⟨t, h2, exists_mk_eq_of_edge (by decide) (by decide) (by decide) h3 h2⟩

theorem IsAcyclicRegion.mem_of_flagFace (h : M.IsAcyclicRegion d₀ K H) {x : D × Bool}
    (hx : M.flagFace x ∈ H) : x.1 ∈ K := by
  obtain ⟨d, _ | _⟩ := x
  · exact M.flip_flip d ▸ h.flip_mem _ (h.mem_of_face _ hx)
  · exact h.mem_of_face _ hx

/-- **Acyclic regions lie in planes**, and so do the compact sets that miss the cells outside. -/
theorem IsAcyclicRegion.exists_isOpenEmbedding (h : M.IsAcyclicRegion d₀ K H)
    {Q : Set M.Realization} (hQ : IsCompact Q)
    (hQH : Disjoint Q (carrier M.flagChange fun x i => ¬M.regionCells d₀ K H x i)) :
    ∃ f : ℂ → M.Realization, IsOpenEmbedding f ∧ Q ⊆ range f := by
  have hF : Finite F := Finite.of_surjective M.face M.face_surjective
  induction hn : H.ncard generalizing K H Q with
  | zero =>
    obtain rfl := (ncard_eq_zero (toFinite H)).1 hn
    obtain ⟨f, hf, hKf⟩ := h.exists_isOpenEmbedding_carrier
    obtain ⟨ψ, hψ⟩ := exists_homeomorph_image_subset (M.regionCells_flagChange h.flip_mem) hQ hQH
      hf.isOpen_range hKf
    exact exists_isOpenEmbedding_of_image ψ hf hψ
  | succ n ih =>
    obtain ⟨d, hdK, hdH, hd, h', hjoin⟩ := h.exists_erase (nonempty_of_ncard_ne_zero (by omega))
    have hcells := fun i j hj x =>
      (M.regionCells_flagChange (d₀ := d₀) (H := H) h.flip_mem i j hj x).not
    obtain ⟨ψ, hψ⟩ := exists_homeomorph_image_union_subset M.exists_chart (i := 2) (j := 1) (k := 0)
      (by decide) (by decide) (by decide) (x := (d, false)) (isClosed_carrier _)
      hQ.isClosed.isOpen_compl hQH.symm.subset_compl_right
      (fun t ht => (mk_mem_carrier hcells).2 fun i hi => by
        obtain rfl := eq_of_eq_one ht hi
        exact hd)
      (fun t _ h1 h' => (mk_mem_carrier hcells).1 h' 1 h1 hdK)
      (fun t h0 h' => by
        obtain ⟨i, hi⟩ := exists_ne_zero t
        have h3 := (mk_mem_carrier hcells).1 h' i hi
        fin_cases i
        · exact hi h0
        · exact h3 hdK
        · exact h3 hdH)
    -- a cell outside the smaller region is outside the bigger one or on the dual edge
    have key : ∀ p ∈ carrier M.flagChange (fun x i =>
        ¬M.regionCells d₀ (K \ {d, M.flip d}) (H \ {M.face d}) x i), ψ p ∉ Q := by
      rintro _ ⟨y, t, hy, rfl⟩
      refine hψ ⟨_, ?_, rfl⟩
      by_cases hyK : ∀ i, t.1 i ≠ 0 → ¬M.regionCells d₀ K H y i
      · exact Or.inl ⟨_, t, hyK, rfl⟩
      push Not at hyK
      obtain ⟨i, hi, hiK⟩ := hyK
      have h0 : y.1 ∈ K → t.1 0 = 0 := fun hyK =>
        by_contra fun h0 => hy 0 h0 (hjoin _ (h.joined y.1 hyK))
      have hyd : y.1 ∈ K → t.1 1 ≠ 0 → y.1 ∈ ({d, M.flip d} : Set D) := fun hyK h1 =>
        by_contra fun h2 => hy 1 h1 ⟨hyK, h2⟩
      refine Or.inr ⟨t, ?_⟩
      fin_cases i
      · exact absurd (hjoin _ hiK) (hy 0 hi)
      · exact ⟨h0 hiK, exists_mk_eq_of_edge (by decide) (by decide) (by decide) (hyd hiK hi)
          (h0 hiK)⟩
      · have hyK := h.mem_of_flagFace hiK
        refine ⟨h0 hyK, ?_⟩
        by_cases h1 : t.1 1 = 0
        · have ht : t.1 2 = 1 := eq_one_of_forall fun j hj => by fin_cases j <;> tauto
          exact Or.inr (mk_eq_of_face (by_contra fun h2 => hy 2 hi ⟨hiK, Ne.symm h2⟩) ht ht)
        · exact exists_mk_eq_of_edge (by decide) (by decide) (by decide) (hyd hyK h1) (h0 hyK)
    obtain ⟨f, hf, hQf⟩ := ih h' (Q := ψ ⁻¹' Q) (ψ.isClosedEmbedding.isCompact_preimage hQ)
      (disjoint_left.2 fun p hp hp' => key p hp' hp)
      (by rw [ncard_sdiff_singleton_of_mem hdH, hn, Nat.add_sub_cancel])
    exact exists_isOpenEmbedding_of_image ψ.symm hf (by rwa [ψ.symm.image_eq_preimage_symm])

/-- **The embedded disc**: a set of faces of a combinatorial map lies in a disc exactly when an
embedded closed disc of the surface of the map contains the closed faces. -/
theorem liesInDisc_iff_exists_isEmbedding {D V E F : Type*} [Finite D]
    {M : CombinatorialMapB D V E F} {S : Set F} :
    M.LiesInDisc S ↔ ∃ h : closedBall (0 : ℂ) 1 → M.Realization, IsEmbedding h ∧
      ∀ f ∈ S, M.closedFace f ⊆ range h := by
  classical
  have := Fintype.ofFinite D
  refine ⟨fun hS => ?_, fun ⟨h, hh, hS⟩ => ⟨exists_face_notMem M.isPlanarAt hh hS, ?_⟩⟩
  · obtain ⟨d₀, K, H, h, hSH⟩ := hS.exists_isAcyclicRegion
    have hc := (isClosed_carrier (σ := M.flagChange) (M.regionCells d₀ K H)).isCompact
    obtain ⟨f, hf, hKf⟩ := h.exists_isOpenEmbedding hc (disjoint_left.2 fun p hp hp' => by
      obtain ⟨x, t, ht, rfl⟩ := hp
      obtain ⟨i, hi⟩ := exists_ne_zero t
      exact (mk_mem_carrier fun i j hj x => (M.regionCells_flagChange h.flip_mem i j hj x).not).1
        hp' i hi (ht i hi))
    obtain ⟨R, hR, hKR⟩ := ((hf.isInducing.isCompact_preimage_iff hKf).2
      hc).isBounded.subset_closedBall_lt 0 0
    have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    refine ⟨fun z => f (R * z), hf.isEmbedding.comp
      ((Homeomorph.mulLeft₀ (R : ℂ) hR').isEmbedding.comp .subtypeVal), ?_⟩
    rintro _ hg _ ⟨x, t, rfl, rfl⟩
    have hxK := h.mem_of_flagFace (hSH hg)
    have hx : FlagSpace.mk M.flagChange x t ∈ carrier M.flagChange (M.regionCells d₀ K H) :=
      ⟨x, t, fun i _ => by
        fin_cases i
        exacts [h.joined _ hxK, hxK, hSH hg], rfl⟩
    obtain ⟨z, hz⟩ := hKf hx
    have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 (hKR (hz ▸ hx : f z ∈ _))
    refine ⟨⟨z / R, mem_closedBall_zero_iff.2 ?_⟩, ?_⟩
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
      exact (div_le_one hR).2 hzR
    · rw [← hz]
      exact congrArg f (mul_div_cancel₀ _ hR')
  · have := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    have := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
    exact fun γ v h1 h2 => isNullHomotopic_of_isEmbedding hh hS h1 h2

end CombinatorialMapB
