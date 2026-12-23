/-
Orientations through a refinement of a surface at points of some edges.
-/
import Canon.Lemmas.Combinatorics.FinePattern.SplitOrientation

/-!
# Orientations through a refinement

When points on edges of an oriented complex are made vertices each new positive triangle lies in
an old one, and if its first edge is on a distinguished edge it runs in the same direction along
it.  So whatever an orientation says about the sides of those edges is said by the new one about
their parts.

## Main definitions and results

* `FinePattern.FollowsOn`: an edge lies along an edge of a set, in its direction.
* `FinePattern.IsRefinedOrientation`: an orientation follows another one.
* `FinePattern.exists_oriented_refinement`: the refinement of an oriented complex is oriented.
-/

open AbstractSimplicialComplex (closedFace spread mem_spread_of_some_mem)

namespace FinePattern

variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
  [DecidableEq μ]

/-- If `uv` is an edge of `S'` then `ij` is one of `S`, and `h` takes `uv` into it in its
direction. -/
def FollowsOn {L : AbstractSimplicialComplex κ} {K : AbstractSimplicialComplex ι}
    (h : L.stdRealization → K.stdRealization) (S' : Set (Finset κ)) (S : Set (Finset ι))
    (u v : κ) (i j : ι) : Prop :=
  ({u, v} : Finset κ) ∈ S' → ({i, j} : Finset ι) ∈ S ∧
    ∀ f : L.stdRealization, (f : κ → ℝ) ∈ closedFace {u, v} →
      (h f : ι → ℝ) ∈ closedFace {i, j} ∧
        ∀ f' : L.stdRealization, (f' : κ → ℝ) ∈ closedFace {u, v} →
          (f : κ → ℝ) v < (f' : κ → ℝ) v → (h f : ι → ℝ) j < (h f' : ι → ℝ) j

/-- Each positive triangle of `Q` lies in one of `P` and follows it on two sets of edges; if its
first edge is in one of them no more of it is on the first edge of that. -/
def IsRefinedOrientation {L : AbstractSimplicialComplex κ} {K : AbstractSimplicialComplex ι}
    (h : L.stdRealization → K.stdRealization) (R' T' : Set (Finset κ)) (R T : Set (Finset ι))
    (Q : κ → κ → κ → Prop) (P : ι → ι → ι → Prop) : Prop :=
  ∀ u v w, Q u v w → ∃ i j k, P i j k ∧
    (∀ f : L.stdRealization, (f : κ → ℝ) ∈ closedFace {u, v, w} →
      (h f : ι → ℝ) ∈ closedFace {i, j, k} ∧
        (({u, v} : Finset κ) ∈ R' ∪ T' → (h f : ι → ℝ) k = 0 → (f : κ → ℝ) w = 0)) ∧
    FollowsOn h R' R u v i j ∧ FollowsOn h T' T u v i j

section Trans

variable {L : AbstractSimplicialComplex κ} {K : AbstractSimplicialComplex ι}
  {N : AbstractSimplicialComplex μ} {h : L.stdRealization → K.stdRealization}
  {g : N.stdRealization → L.stdRealization}

theorem FollowsOn.comp {S : Set (Finset ι)} {S' : Set (Finset κ)} {S'' : Set (Finset μ)}
    {i j : ι} {u v : κ} {x y : μ} (hg : FollowsOn g S'' S' x y u v)
    (hh : FollowsOn h S' S u v i j) : FollowsOn (h ∘ g) S'' S x y i j := fun hxy => by
  obtain ⟨huv, hg'⟩ := hg hxy
  obtain ⟨hij, hh'⟩ := hh huv
  exact ⟨hij, fun f hf => ⟨(hh' _ (hg' f hf).1).1, fun f' hf' hlt =>
    (hh' _ (hg' f hf).1).2 _ (hg' f' hf').1 ((hg' f hf).2 f' hf' hlt)⟩⟩

theorem IsRefinedOrientation.comp {R T : Set (Finset ι)} {R' T' : Set (Finset κ)}
    {R'' T'' : Set (Finset μ)} {P : ι → ι → ι → Prop} {Q : κ → κ → κ → Prop}
    {O : μ → μ → μ → Prop} (hg : IsRefinedOrientation g R'' T'' R' T' O Q)
    (hh : IsRefinedOrientation h R' T' R T Q P) :
    IsRefinedOrientation (h ∘ g) R'' T'' R T O P := fun x y z hxyz => by
  obtain ⟨u, v, w, hQ, hin, hR', hT'⟩ := hg x y z hxyz
  obtain ⟨i, j, k, hP, hin', hR, hT⟩ := hh u v w hQ
  exact ⟨i, j, k, hP, fun f hf => ⟨(hin' _ (hin f hf).1).1,
    fun hxy h0 => (hin f hf).2 hxy
      ((hin' _ (hin f hf).1).2 (hxy.imp (fun h => (hR' h).1) fun h => (hT' h).1) h0)⟩, hR'.comp hR, hT'.comp hT⟩

end Trans

/-- An orientation follows itself. -/
theorem isRefinedOrientation_id (K : AbstractSimplicialComplex ι) (R T : Set (Finset ι))
    (P : ι → ι → ι → Prop) : IsRefinedOrientation (K := K) (L := K) id R T R T P P :=
  fun u v w h => ⟨u, v, w, h, fun _ hf => ⟨hf, fun _ => id⟩,
    fun h => ⟨h, fun _ hf => ⟨hf, fun _ _ hlt => hlt⟩⟩,
    fun h => ⟨h, fun _ hf => ⟨hf, fun _ _ hlt => hlt⟩⟩⟩

section Split

variable {K : AbstractSimplicialComplex ι} {a b : ι} {hab : a ≠ b}
  {he : ({a, b} : Finset ι) ∈ K.faces} {x : K.stdRealization}
  (hx : (x : ι → ℝ) ∈ closedFace ({a, b} : Finset ι)) (ha : (x : ι → ℝ) a ≠ 0)
  (hb : (x : ι → ℝ) b ≠ 0)
  {g : (K.splitEdge hab he).stdRealization ≃ₜ K.stdRealization}
  (hg : ∀ (f : (K.splitEdge hab he).stdRealization) (i : ι), (g f : ι → ℝ) i =
    (f : Option ι → ℝ) (some i) + (f : Option ι → ℝ) none * (x : ι → ℝ) i)

include hx hg in
/-- A new face goes into the old one around it. -/
theorem mem_closedFace_spread {s : Finset (Option ι)} {f : (K.splitEdge hab he).stdRealization}
    (hf : (f : Option ι → ℝ) ∈ closedFace s) : (g f : ι → ℝ) ∈ closedFace (spread a b s) := by
  refine ⟨K.realization_subset_stdSimplex (g f).2, fun i hi => ?_⟩
  rw [hg, hf.2 _ fun h => hi (mem_spread_of_some_mem h), zero_add]
  by_cases hn : none ∈ s
  · rw [hx.2 i fun h => hi (by rw [spread, if_pos hn]; exact Finset.mem_union_right _ h), mul_zero]
  · rw [hf.2 _ hn, zero_mul]

include hx ha hb hg in
/-- The orientation of a split complex follows the old one. -/
theorem exists_refinedOrientation_splitEdge (hdim : ∀ s ∈ K.faces, s.card ≤ 3)
    {P : ι → ι → ι → Prop} (hP : IsOrientation (smallFaces K) P)
    (hco : ∀ a b c d, P a b c → P a b d → c = d) {R T : Set (Finset ι)}
    (hRT : ∀ u ∈ R ∪ T, u.card = 2) :
    ∃ Q : Option ι → Option ι → Option ι → Prop,
      IsOrientation (smallFaces (K.splitEdge hab he)) Q ∧
      (∀ u v w w', Q u v w → Q u v w' → w = w') ∧
      IsRefinedOrientation g (K.splitEdges hab he R) (K.splitEdges hab he T) R T Q P := by
  obtain ⟨Q, hQ, hQco, hQP⟩ := exists_orientation_splitEdge (hab := hab) (he := he) hdim hP hco
  refine ⟨Q, hQ, hQco, fun u v w h => ?_⟩
  obtain ⟨huv, huw, hvw, -⟩ := hQ.mem h
  obtain ⟨hs, hp⟩ := hQP u v w h
  set t : Finset (Option ι) := {u, v, w} with ht
  obtain ⟨himg, -, hinj⟩ :=
    image_oldEnd hdim hs (Finset.card_eq_three.2 ⟨u, v, w, huv, huw, hvw, rfl⟩)
  have hne : oldEnd a b t u ≠ oldEnd a b t v := hinj.ne (by simp [ht]) (by simp [ht]) huv
  refine ⟨_, _, _, hp, fun f hf => ⟨?_, fun _ h0 => ?_⟩, ?_⟩
  · have h' := mem_closedFace_spread hx hg hf
    rw [← himg] at h'
    simpa [ht] using h'
  · rw [hg] at h0
    have hpos : ∀ o, 0 ≤ (f : Option ι → ℝ) o := hf.1.1
    have h01 := (add_eq_zero_iff_of_nonneg (hpos _) (mul_nonneg (hpos _) (hx.1.1 _))).1 h0
    rcases w with _ | k
    · refine (mul_eq_zero.1 h01.2).resolve_right ?_
      by_cases hat : some a ∈ t <;> simp [oldEnd, hat, ha, hb]
    · exact h01.1
  suffices ∀ S : Set (Finset ι), (∀ U ∈ S, U.card = 2) →
      FollowsOn g (K.splitEdges hab he S) S u v (oldEnd a b t u) (oldEnd a b t v) from
    ⟨this R fun U hU => hRT U (.inl hU), this T fun U hU => hRT U (.inr hU)⟩
  rintro S hS ⟨-, -, U, hU, hsU⟩
  have hend : ∀ o ∈ ({u, v} : Finset (Option ι)), oldEnd a b t o ∈ spread a b {u, v} := by
    rintro (_ | i) ho
    · rw [spread, if_pos ho]
      by_cases hat : some a ∈ t <;> simp [oldEnd, hat]
    · exact mem_spread_of_some_mem ho
  have hUeq : ({oldEnd a b t u, oldEnd a b t v} : Finset ι) = U :=
    Finset.eq_of_subset_of_card_le (Finset.insert_subset (hsU (hend u (by simp)))
      (Finset.singleton_subset_iff.2 (hsU (hend v (by simp)))))
      ((hS U hU).trans_le (Finset.card_pair hne).ge)
  refine ⟨hUeq ▸ hU, fun f hf => ⟨hUeq ▸ AbstractSimplicialComplex.closedFace_mono hsU
    (mem_closedFace_spread hx hg hf), fun f' hf' hlt => ?_⟩⟩
  have hsum : ∀ {f : Option ι → ℝ}, f ∈ closedFace ({u, v} : Finset (Option ι)) →
      f u + f v = 1 := fun {f} hf => by
    rw [← Finset.sum_pair huv, ← hf.1.2]
    exact Finset.sum_subset (Finset.subset_univ _) fun o _ ho => hf.2 o ho
  have hx0 : ∀ i, 0 ≤ (x : ι → ℝ) i := hx.1.1
  have hxab : (x : ι → ℝ) a + (x : ι → ℝ) b = 1 := by
    rw [← Finset.sum_pair hab, ← hx.1.2]
    exact Finset.sum_subset (Finset.subset_univ _) fun o _ ho => hx.2 o ho
  have hxa := (hx0 a).lt_of_ne' ha
  have hxb := (hx0 b).lt_of_ne' hb
  rw [hg, hg]
  rcases v with _ | j
  · rcases u with _ | i
    · exact absurd rfl huv
    have hz : ∀ {f : Option ι → ℝ}, f ∈ closedFace ({some i, none} : Finset (Option ι)) →
        f (some (oldEnd a b t none)) = 0 := fun hf =>
      hf.2 _ (by simpa [oldEnd] using hne.symm)
    have hpos : 0 < (x : ι → ℝ) (oldEnd a b t none) := by
      by_cases hat : some a ∈ t <;> simp [oldEnd, hat, hxa, hxb]
    rw [hz hf, hz hf', zero_add, zero_add]
    exact mul_lt_mul_of_pos_right hlt hpos
  · have hlt1 : (x : ι → ℝ) j < 1 := by
      by_cases h₁ : j = a
      · rw [h₁]; linarith
      by_cases h₂ : j = b
      · rw [h₂]; linarith
      rw [hx.2 j (by simp [h₁, h₂])]
      exact one_pos
    show (f : Option ι → ℝ) (some j) + _ * (x : ι → ℝ) j <
      (f' : Option ι → ℝ) (some j) + _ * (x : ι → ℝ) j
    rcases u with _ | i
    · nlinarith [hsum hf, hsum hf']
    · rw [hf.2 none (by simp), hf'.2 none (by simp)]
      linarith

end Split

/-- **Finitely many points on edges of an oriented complex can be made vertices of one whose
orientation follows it.** -/
theorem exists_oriented_refinement (K : AbstractSimplicialComplex ι)
    (hdim : ∀ s ∈ K.faces, s.card ≤ 3) {P : ι → ι → ι → Prop}
    (hP : IsOrientation (smallFaces K) P) (hco : ∀ a b c d, P a b c → P a b d → c = d)
    {R T : Set (Finset ι)} (hRT : ∀ u ∈ R ∪ T, u ∈ K.faces ∧ u.card = 2) (hd : Disjoint R T)
    {A : Set K.stdRealization} (hA : A.Finite)
    (hAR : A ⊆ {y : K.stdRealization | ∃ u ∈ R, (y : ι → ℝ) ∈ closedFace u}) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (L : AbstractSimplicialComplex κ)
      (h : L.stdRealization ≃ₜ K.stdRealization) (R' T' : Set (Finset κ))
      (Q : κ → κ → κ → Prop),
      (IsOrientation (smallFaces L) Q ∧ (∀ a b c d, Q a b c → Q a b d → c = d) ∧
        IsRefinedOrientation h R' T' R T Q P) ∧
      (∀ u ∈ R' ∪ T', u ∈ L.faces ∧ u.card = 2) ∧ Disjoint R' T' ∧
      h '' {y : L.stdRealization | ∃ u ∈ R', (y : κ → ℝ) ∈ closedFace u} =
        {y : K.stdRealization | ∃ u ∈ R, (y : ι → ℝ) ∈ closedFace u} ∧
      h '' {y : L.stdRealization | ∃ u ∈ T', (y : κ → ℝ) ∈ closedFace u} =
        {y : K.stdRealization | ∃ u ∈ T, (y : ι → ℝ) ∈ closedFace u} ∧
      Set.range K.vertex ∪ A ⊆ Set.range fun k => h (L.vertex k) := by
  obtain ⟨κ, i₁, i₂, L, h, R', T', ⟨-, -, Q, hQ⟩, hrest⟩ :=
    K.exists_edges_refinement hRT hd hA hAR
      (fun κ _ _ L h R' T' => (∀ s ∈ L.faces, s.card ≤ 3) ∧
        (∀ u ∈ R' ∪ T', u.card = 2) ∧ ∃ Q, IsOrientation (smallFaces L) Q ∧
          (∀ a b c d, Q a b c → Q a b d → c = d) ∧ IsRefinedOrientation h R' T' R T Q P)
      ⟨hdim, fun u hu => (hRT u hu).2, P, hP, hco, isRefinedOrientation_id K R T P⟩
      (fun κ _ _ L h R' T' ⟨hdim, hcard, Q, hQ, hQco, hQP⟩ a b hab he x hx ha hb g hg => by
        obtain ⟨O, hO, hOco, hOQ⟩ :=
          exists_refinedOrientation_splitEdge hx ha hb hg hdim hQ hQco hcard
        exact ⟨card_le_three_splitEdge L hab he hdim,
          fun u hu => hu.elim (fun h => h.2.1) fun h => h.2.1,
          O, hO, hOco, hOQ.comp hQP⟩)
  exact ⟨κ, i₁, i₂, L, h, R', T', Q, hQ, hrest⟩

end FinePattern
