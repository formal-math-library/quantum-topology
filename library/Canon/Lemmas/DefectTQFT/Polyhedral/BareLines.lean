/-
The bare lines of a filtered space of dimension three.
-/
import Canon.Lemmas.DefectTQFT.Polyhedral.BookGerm
import Canon.Lemmas.OrientedStratified.ProductFiltration

/-!
# Bare lines

In a space of dimension three that is a book near each point, a line of the first step either bounds
surfaces of the second step or is bare.  The bare lines are closed, isolated in the second step, and
have tubes that contain nothing else of it.

## Main definitions

* `CutOpen.bareLines F`: the bare lines.

## Main results

* `CutOpen.exists_tube`: the tubes of the bare lines, and their half tubes at the ends.
* `CutOpen.isClosed_bareLines`, `CutOpen.disjoint_closure_diff_bareLines`
-/

open Set Filter Topology OrientedStratified OrientedStratified.Stratification

noncomputable section

namespace CutOpen

variable {X : Type*} [TopologicalSpace X] {E : Set X} {F : ℕ → Set X}

/-- In a plane that is a book with a point at its centre, the point bounds the first step, or there
is no more than the point. -/
theorem IsBook.eq_or_subset_closure {G : ℕ → Set (Euc 2)} (hG : IsBook G) (h0 : 0 ∈ G 0) :
    (∀ i y, y ∈ G i ↔ (i ≤ 1 → y = 0)) ∨ G 0 ⊆ closure (stratumOf G 1) := by
  cases hG with
  | line h => exact absurd h0 id
  | @pages P hP =>
    rcases P.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · refine Or.inl fun i y => ?_
      match i with
      | 0 => exact ⟨fun h _ => h, fun h => h zero_le_one⟩
      | 1 => exact ⟨fun h _ => by_contra fun h' => h h' rfl, fun h h' => absurd (h le_rfl) h'⟩
      | i + 2 => exact iff_of_true (fun _ h => absurd h (Nat.succ_ne_zero _)) fun h => by omega
    · have h1 : Tendsto (fun s => Real.exp s • (p : Euc 2)) atBot (𝓝 0) := by
        simpa using Real.tendsto_exp_atBot.smul_const (p : Euc 2)
      refine Or.inr (singleton_subset_iff.2 (mem_closure_of_tendsto h1 (.of_forall fun s => ?_)))
      refine mem_stratumOf_coneSkeleton.2
        ⟨exp_smul_ne_zero s p, ?_, fun i hi => absurd hi i.not_lt_zero⟩
      rw [direction_exp_smul]
      exact fun _ => hp

/-- **Lines.** A point of the first step of a space of dimension three has a neighbourhood in which
the first step bounds the second one, or in which it is a bare line. -/
theorem IsBookAt.exists_line_or {x : X} (h : IsBookAt E F 3 x) (hx : x ∈ F 1) :
    (∃ U ∈ 𝓝 x, U ∩ F 1 ⊆ closure (stratumOf F 2)) ∨
    (∃ f : ℂ × ℝ → X, IsOpenEmbedding f ∧ f (0, 0) = x ∧
      ∀ p, f p ∉ E ∧ ∀ i, f p ∈ F i ↔ 1 ≤ i ∧ (i ≤ 2 → p.1 = 0)) ∨
    ∃ f : ℂ × (Ici 0 : Set ℝ) → X, IsOpenEmbedding f ∧ f (0, ⟨0, self_mem_Ici⟩) = x ∧
      ∀ p, (f p ∈ E ↔ p.2.1 = 0) ∧ ∀ i, f p ∈ F i ↔ 1 ≤ i ∧ (i ≤ 2 → p.1 = 0) := by
  have key {K : Set ℝ} {G : ℕ → Set (Euc 2)} (hG : IsBook G) {f : Euc 2 × K → X}
      (hf : IsOpenEmbedding f) (hF : ∀ i p, f p ∈ F i ↔ p ∈ prodSkeleton G K i) {t : K}
      (h1 : f (0, t) ∈ F 1) : (∃ U ∈ 𝓝 (f (0, t)), U ∩ F 1 ⊆ closure (stratumOf F 2)) ∨
      ∀ p i, f p ∈ F i ↔ 1 ≤ i ∧ (i ≤ 2 → p.1 = 0) := by
    rcases hG.eq_or_subset_closure ((hF 1 _).1 h1) with h | h
    · refine Or.inr fun p i => (hF i p).trans ?_
      cases i with
      | zero => exact iff_of_false id fun h => absurd h.1 (by simp)
      | succ i => exact (h i p.1).trans (by simp)
    · refine Or.inl ⟨_, hf.isOpen_range.mem_nhds ⟨_, rfl⟩, ?_⟩
      rintro _ ⟨⟨p, rfl⟩, hp⟩
      refine map_mem_closure (f := fun y => f (y, p.2)) (hf.continuous.comp (by fun_prop))
        (h ((hF 1 p).1 hp)) fun y hy => ?_
      exact (mem_stratumOf_congr (fun j => hF j _) 2).2 (mem_stratumOf_prodSkeleton.2 hy)
  let e : ℂ ≃ₜ Euc 2 := Complex.orthonormalBasisOneI.repr.toHomeomorph
  have he0 (z : ℂ) : e z = 0 ↔ z = 0 := Complex.orthonormalBasisOneI.repr.map_eq_zero_iff
  cases h with
  | @inner _ G hG f hf hE hF =>
    cases hG with
    | @line _ G hG =>
      let k := (eucProdHomeomorph 2).symm
      have hk : k (0, ⟨0, trivial⟩) = 0 := (eucProdHomeomorph 2).symm_apply_eq.2 rfl
      have hFk (i : ℕ) (p : Euc 2 × (univ : Set ℝ)) :
          f (k p) ∈ F i ↔ p ∈ prodSkeleton G univ i := by
        rw [hF]
        show eucProdHomeomorph 2 (k p) ∈ prodSkeleton G univ i ↔ _
        rw [show eucProdHomeomorph 2 (k p) = p from (eucProdHomeomorph 2).apply_symm_apply p]
      have h := key hG (hf.comp k.isOpenEmbedding) hFk (t := ⟨0, trivial⟩)
        (by rwa [Function.comp_apply, hk])
      rw [Function.comp_apply, hk] at h
      refine h.imp_right fun h => Or.inl ⟨f ∘ k ∘ Prod.map e (Homeomorph.Set.univ ℝ).symm,
        hf.comp (k.isOpenEmbedding.comp (e.isOpenEmbedding.prodMap (Homeomorph.isOpenEmbedding _))),
        congrArg f ?_, fun p => ⟨hE _, fun i => (h _ i).trans ?_⟩⟩
      · exact (congrArg (fun y => k (y, ⟨0, trivial⟩)) ((he0 0).2 rfl)).trans hk
      · exact and_congr_right fun _ => imp_congr_right fun _ => he0 p.1
  | @outer _ G hG f hf hE hF =>
    refine (key hG hf hF hx).imp_right fun h => Or.inr ⟨f ∘ Prod.map e id,
      hf.comp (e.isOpenEmbedding.prodMap .id), congrArg (fun y => f (y, ⟨0, self_mem_Ici⟩))
        ((he0 0).2 rfl), fun p => ⟨hE _, fun i => (h _ i).trans ?_⟩⟩
    exact and_congr_right fun _ => imp_congr_right fun _ => he0 p.1

/-- The bare lines of a space of dimension three: the part of the first step that does not bound the
second one. -/
def bareLines (F : ℕ → Set X) : Set X := F 1 \ closure (stratumOf F 2)

/-- In a tube of a bare line there is no other. -/
theorem mem_bareLines_iff {T : Type*} [TopologicalSpace T] {f : ℂ × T → X} (hf : IsOpenEmbedding f)
    (hF : ∀ p i, f p ∈ F i ↔ 1 ≤ i ∧ (i ≤ 2 → p.1 = 0)) (p : ℂ × T) :
    f p ∈ bareLines F ↔ p.1 = 0 := by
  have h1 (p : ℂ × T) : f p ∈ F 1 ↔ p.1 = 0 := by simp [hF]
  refine ⟨fun h => (h1 p).1 h.1, fun h => ⟨(h1 p).2 h, fun hp => ?_⟩⟩
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ := mem_closure_iff.1 hp _ hf.isOpen_range ⟨p, rfl⟩
  exact hq.2 1 one_lt_two ((h1 q).2 (((hF q 2).1 hq.1).2 le_rfl))

/-- The tubes of the bare lines. -/
theorem exists_tube (h : ∀ x, IsBookAt E F 3 x) {x : X} (hx : x ∈ bareLines F) :
    (∃ f : ℂ × ℝ → X, IsOpenEmbedding f ∧ f (0, 0) = x ∧
      ∀ p, f p ∉ E ∧ ∀ i, f p ∈ F i ↔ 1 ≤ i ∧ (i ≤ 2 → p.1 = 0)) ∨
    ∃ f : ℂ × (Ici 0 : Set ℝ) → X, IsOpenEmbedding f ∧ f (0, ⟨0, self_mem_Ici⟩) = x ∧
      ∀ p, (f p ∈ E ↔ p.2.1 = 0) ∧ ∀ i, f p ∈ F i ↔ 1 ≤ i ∧ (i ≤ 2 → p.1 = 0) :=
  ((h x).exists_line_or hx.1).resolve_left fun ⟨_, hU, hUF⟩ =>
    hx.2 (hUF ⟨mem_of_mem_nhds hU, hx.1⟩)

/-- The bare lines are closed. -/
theorem isClosed_bareLines (h : ∀ x, IsBookAt E F 3 x) (hF : IsClosed (F 1)) :
    IsClosed (bareLines F) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  by_cases hx1 : x ∈ F 1
  · rcases (h x).exists_line_or hx1 with ⟨U, hU, hUF⟩ | ⟨f, hf, rfl, hfF⟩ | ⟨f, hf, rfl, hfF⟩
    · exact mem_of_superset hU fun y hy hyF => hyF.2 (hUF ⟨hy, hyF.1⟩)
    · exact absurd ((mem_bareLines_iff hf (fun p => (hfF p).2) _).2 rfl) hx
    · exact absurd ((mem_bareLines_iff hf (fun p => (hfF p).2) _).2 rfl) hx
  · exact mem_of_superset (hF.isOpen_compl.mem_nhds hx1) fun y hy hyF => hy hyF.1

/-- The bare lines are isolated in the second step. -/
theorem disjoint_closure_diff_bareLines (h : ∀ x, IsBookAt E F 3 x) :
    Disjoint (bareLines F) (closure (F 2 \ bareLines F)) := by
  refine disjoint_left.2 fun x hx hx' => ?_
  have key {T : Type _} [TopologicalSpace T] {f : ℂ × T → X} (hf : IsOpenEmbedding f)
      (hF : ∀ p i, f p ∈ F i ↔ 1 ≤ i ∧ (i ≤ 2 → p.1 = 0)) (hfx : x ∈ range f) : False := by
    obtain ⟨_, ⟨q, rfl⟩, hq⟩ := mem_closure_iff.1 hx' _ hf.isOpen_range hfx
    exact hq.2 ((mem_bareLines_iff hf hF q).2 (((hF q 2).1 hq.1).2 le_rfl))
  rcases exists_tube h hx with ⟨f, hf, hfx, hfF⟩ | ⟨f, hf, hfx, hfF⟩
  · exact key hf (fun p => (hfF p).2) ⟨_, hfx⟩
  · exact key hf (fun p => (hfF p).2) ⟨_, hfx⟩

end CutOpen
