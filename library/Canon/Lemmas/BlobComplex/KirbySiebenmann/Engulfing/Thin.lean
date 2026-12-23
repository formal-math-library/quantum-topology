/-
Sets of small dimension in a vector space, and directions in which few of their points lie behind
each other.
-/
import Canon.Lemmas.StatementNotions.PLTopology.Affine
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Thin sets

A set is thin if it lies in finitely many affine subspaces of small dimension.  For a generic
direction only finitely many pairs of points of two thin sets lie behind each other.

## Main definitions

* `KirbySiebenmann.IsThin d S`: the set `S` lies in finitely many affine subspaces of dimension `d`.
* `KirbySiebenmann.pairsAlong S T w`: the pairs of points that lie behind each other in the
  direction of `w`.

## Main results

* `KirbySiebenmann.IsThin.image`: images under piecewise-linear maps.
* `KirbySiebenmann.IsThin.exists_isOpen_dense`: generic directions.
-/

open Module Set PLTopology

namespace KirbySiebenmann

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {d d' : ℕ} {S T : Set E}

/-- The set lies in finitely many affine subspaces of dimension at most `d`. -/
def IsThin (d : ℕ) (S : Set E) : Prop :=
  ∃ A : Finset (AffineSubspace ℝ E), (∀ a ∈ A, finrank ℝ a.direction ≤ d) ∧
    S ⊆ ⋃ a ∈ A, (a : Set E)

namespace IsThin

theorem mono (h : IsThin d T) (hST : S ⊆ T) : IsThin d S :=
  let ⟨A, hA, hT⟩ := h
  ⟨A, hA, hST.trans hT⟩

theorem mono_dim (h : IsThin d S) (hd : d ≤ d') : IsThin d' S :=
  let ⟨A, hA, hS⟩ := h
  ⟨A, fun a ha => (hA a ha).trans hd, hS⟩

theorem union (hS : IsThin d S) (hT : IsThin d T) : IsThin d (S ∪ T) := by
  classical
  obtain ⟨A, hA, hA'⟩ := hS
  obtain ⟨B, hB, hB'⟩ := hT
  refine ⟨A ∪ B, fun a ha => (Finset.mem_union.1 ha).elim (hA a) (hB a), ?_⟩
  rw [Finset.set_biUnion_union]
  exact union_subset_union hA' hB'

/-- The image of a thin set under a piecewise-linear map is thin. -/
theorem image [FiniteDimensional ℝ E] (hS : IsThin d S) {f : E → F} (hf : IsPLOn f S) :
    IsThin d (f '' S) := by
  classical
  obtain ⟨A, hA, hA'⟩ := hS
  obtain ⟨_, B, hB⟩ := hf
  refine ⟨(A ×ˢ B).image fun p => p.1.map p.2, ?_, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_product]
    rintro _ ⟨p, hp, rfl⟩
    rw [AffineSubspace.map_direction]
    exact (Submodule.finrank_map_le _ _).trans (hA _ hp.1)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hA' hx)
    obtain ⟨b, hb, hxb⟩ := hB x hx
    exact mem_iUnion₂.2 ⟨a.map b, Finset.mem_image_of_mem (fun p => p.1.map p.2)
      (Finset.mk_mem_product ha hb), x, hxa, hxb.symm⟩

end IsThin

/-- The pairs of different points that lie behind each other in the direction of `w`. -/
def pairsAlong (S T : Set E) (w : E) : Set (E × E) :=
  {z | z.1 ∈ S ∧ z.2 ∈ T ∧ z.1 ≠ z.2 ∧ ∃ r : ℝ, z.2 - z.1 = r • w}

variable [FiniteDimensional ℝ E]

/-- Outside a proper subspace of directions there is at most one pair of points of two affine
subspaces that lie behind each other, and none if the dimensions are still smaller. -/
theorem exists_submodule_subsingleton {P Q : AffineSubspace ℝ E}
    (h : finrank ℝ P.direction + finrank ℝ Q.direction < finrank ℝ E) :
    ∃ s : Submodule ℝ E, s ≠ ⊤ ∧ ∀ w ∉ s, (pairsAlong (P : Set E) Q w).Subsingleton ∧
      (finrank ℝ P.direction + finrank ℝ Q.direction + 1 < finrank ℝ E →
        pairsAlong (P : Set E) Q w = ∅) := by
  by_cases hPQ : (P : Set E).Nonempty ∧ (Q : Set E).Nonempty
  · obtain ⟨⟨x₀, hx₀⟩, y₀, hy₀⟩ := hPQ
    let L : P.direction × Q.direction →ₗ[ℝ] E := Q.direction.subtype ∘ₗ .snd ℝ _ _ -
      P.direction.subtype ∘ₗ .fst ℝ _ _
    have hL {z : E × E} (h1 : z.1 ∈ P) (h2 : z.2 ∈ Q) : z.2 - z.1 = y₀ - x₀ +
        L (⟨z.1 - x₀, P.vsub_mem_direction h1 hx₀⟩, ⟨z.2 - y₀, Q.vsub_mem_direction h2 hy₀⟩) := by
      show _ = y₀ - x₀ + (z.2 - y₀ - (z.1 - x₀))
      abel
    have hdim : finrank ℝ (LinearMap.range L) + finrank ℝ (LinearMap.ker L) =
        finrank ℝ P.direction + finrank ℝ Q.direction := by
      rw [L.finrank_range_add_finrank_ker, finrank_prod]
    by_cases hs : finrank ℝ (LinearMap.range L) + 1 < finrank ℝ E
    · -- all differences lie in a proper subspace
      refine ⟨Submodule.span ℝ {y₀ - x₀} ⊔ LinearMap.range L, fun h' => ?_, fun w hw => ?_⟩
      · have h1 := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span ℝ {y₀ - x₀})
          (LinearMap.range L)
        have h2 := finrank_span_le_card (R := ℝ) ({y₀ - x₀} : Set E)
        rw [toFinset_singleton, Finset.card_singleton] at h2
        rw [h', finrank_top] at h1
        omega
      · have h1 : pairsAlong (P : Set E) Q w = ∅ := by
          refine eq_empty_of_forall_notMem fun z ⟨h1, h2, h3, r, hr⟩ => ?_
          have hr0 : r ≠ 0 := by
            rintro rfl
            exact h3 (sub_eq_zero.1 (hr.trans (zero_smul ℝ w))).symm
          refine hw ((Submodule.smul_mem_iff _ hr0).1 ?_)
          rw [← hr, hL h1 h2]
          exact add_mem (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
            (Submodule.mem_sup_right (LinearMap.mem_range_self L _))
        exact ⟨h1 ▸ subsingleton_empty, fun _ => h1⟩
    · have hinj : Function.Injective L := by
        rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero (R := ℝ)]
        omega
      refine ⟨LinearMap.range L, fun h' => ?_, fun w hw => ⟨fun z hz z' hz' => ?_, fun h' => ?_⟩⟩
      · rw [h', finrank_top] at hdim
        omega
      · obtain ⟨h1, h2, _, r, hr⟩ := hz
        obtain ⟨h1', h2', _, r', hr'⟩ := hz'
        rw [hL h1 h2] at hr
        rw [hL h1' h2'] at hr'
        have h3 := congrArg₂ (· - ·) hr hr'
        simp only [add_sub_add_left_eq_sub, ← map_sub, ← sub_smul] at h3
        have h4 : r - r' = 0 := by
          by_contra h4
          exact hw ((Submodule.smul_mem_iff _ h4).1 (h3 ▸ LinearMap.mem_range_self L _))
        rw [h4, zero_smul] at h3
        have h5 := sub_eq_zero.1 ((map_eq_zero_iff L hinj).1 h3)
        simp only [Prod.mk.injEq, Subtype.mk.injEq, sub_left_inj] at h5
        exact Prod.ext h5.1 h5.2
      · omega
  · have h1 (w : E) : pairsAlong (P : Set E) Q w = ∅ :=
      eq_empty_of_forall_notMem fun z hz => hPQ ⟨⟨_, hz.1⟩, _, hz.2.1⟩
    refine ⟨⊥, fun h' => ?_, fun w _ => ⟨h1 w ▸ subsingleton_empty, fun _ => h1 w⟩⟩
    rw [← finrank_top ℝ E, ← h', finrank_bot] at h
    omega

/-- **Generic directions.**  There is a dense open set of directions in which only finitely many
pairs of points of two thin sets lie behind each other, and none if the dimensions are still
smaller. -/
theorem IsThin.exists_isOpen_dense (hS : IsThin d S) (hT : IsThin d' T)
    (h : d + d' < finrank ℝ E) :
    ∃ G : Set E, IsOpen G ∧ Dense G ∧ ∀ w ∈ G, (pairsAlong S T w).Finite ∧
      (d + d' + 1 < finrank ℝ E → pairsAlong S T w = ∅) := by
  obtain ⟨A, hA, hA'⟩ := hS
  obtain ⟨B, hB, hB'⟩ := hT
  have key (i : AffineSubspace ℝ E × AffineSubspace ℝ E) (hi : i ∈ A ×ˢ B) :=
    exists_submodule_subsingleton (P := i.1) (Q := i.2) (by
      have := hA _ (Finset.mem_product.1 hi).1
      have := hB _ (Finset.mem_product.1 hi).2
      omega)
  choose! s hs hw using key
  have hso (i) (_ : i ∈ A ×ˢ B) : IsOpen (s i : Set E)ᶜ :=
    (s i).closed_of_finiteDimensional.isOpen_compl
  refine ⟨⋂ i ∈ A ×ˢ B, (s i : Set E)ᶜ, isOpen_biInter_finset hso, ?_, fun w h' => ?_⟩
  · have := FiniteDimensional.complete ℝ E
    exact dense_biInter_of_isOpen hso (Finset.countable_toSet _) fun i hi =>
      interior_eq_empty_iff_dense_compl.1 (not_nonempty_iff_eq_empty.1 fun h =>
        hs i hi ((s i).eq_top_of_nonempty_interior' h))
  have h' (i) (hi : i ∈ A ×ˢ B) := hw i hi w (mem_iInter₂.1 h' i hi)
  have hsub : pairsAlong S T w ⊆ ⋃ i ∈ A ×ˢ B, pairsAlong (i.1 : Set E) i.2 w :=
    fun z ⟨h1, h2, h3⟩ => by
      obtain ⟨P, hP, hP'⟩ := mem_iUnion₂.1 (hA' h1)
      obtain ⟨Q, hQ, hQ'⟩ := mem_iUnion₂.1 (hB' h2)
      exact mem_iUnion₂.2 ⟨(P, Q), Finset.mk_mem_product hP hQ, hP', hQ', h3⟩
  refine ⟨((Finset.finite_toSet _).biUnion fun i hi => (h' i hi).1.finite).subset hsub,
    fun hd => ?_⟩
  refine subset_empty_iff.1 (hsub.trans (iUnion₂_subset fun i hi => ((h' i hi).2 ?_).subset))
  have := hA _ (Finset.mem_product.1 hi).1
  have := hB _ (Finset.mem_product.1 hi).2
  omega

end KirbySiebenmann
