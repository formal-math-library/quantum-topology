/-
Gluing bordisms with coloured boundary.
-/
import Canon.Lemmas.Bordism.Higher.ColouredBoundary.Locality
import Canon.Lemmas.AdditionalLemmas.PBordSegal.Glue

/-!
# Gluing bordisms with coloured boundary

Two tuples of bordisms with coloured boundary which have the same intervals in all directions but
one, and agree over the last interval of the first and the first interval of the second in that
direction, are the two parts of exactly one tuple.

## Main result

* `HigherBord.StableBdryTuple.existsUnique_reindex`: the tuple glued from two parts.
-/

open Bundle Set AdditionalLemmas.PBordSegal

namespace HigherBord

variable {n d l m : ℕ} {i : Fin d} {k₀ k₁ k₂ k : Fin d → ℕ}
  {c₁ : ∀ j, Fin (k₀ j + 1) →o Fin (k₁ j + 1)} {c₂ : ∀ j, Fin (k₀ j + 1) →o Fin (k₂ j + 1)}
  {g₁ : ∀ j, Fin (k₁ j + 1) →o Fin (k j + 1)} {g₂ : ∀ j, Fin (k₂ j + 1) →o Fin (k j + 1)}
  {X : Type} [TopologicalSpace X] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- Over a row of successive intervals the cuts are those of the row. -/
theorem mem_cuts_reindex {k k' a : ℕ} (J : IntSimplex k l) {g : Fin (k' + 1) →o Fin (k + 1)}
    (hg : ∀ x, (g x : ℕ) = x + a) {s : ExtSimplex l} {t : ℝ} (h₁ : J.a (g 0) s < t)
    (h₂ : t < J.b (g (Fin.last k')) s) (ht : t ∈ cuts J s) : t ∈ cuts (J.reindex g) s := by
  obtain ⟨c, hc⟩ := mem_iUnion.1 ht
  refine mem_iUnion.2 ?_
  rcases lt_or_ge (c : ℕ) a with hca | hca
  · refine ⟨0, h₁.le, hc.2.trans (J.b_mono _ _ (Fin.le_def.2 ?_) s)⟩
    rw [hg]
    exact hca.le.trans (Nat.le_add_left _ _)
  rcases le_or_gt (c : ℕ) (k' + a) with hck | hck
  · have h3 : g ⟨c - a, by omega⟩ = c := Fin.ext ((hg _).trans (Nat.sub_add_cancel hca))
    exact ⟨⟨c - a, by omega⟩, show J.a (g _) s ≤ t ∧ t ≤ J.b (g _) s by rw [h3]; exact hc⟩
  · refine ⟨Fin.last k', (J.a_mono _ _ (Fin.le_def.2 ?_) s).trans hc.1, h₂.le⟩
    rw [hg]
    exact hck.le

/-- **Gluing in the direction `i`.** Two tuples of bordisms with coloured boundary with the same
intervals in the other directions, which agree over the last interval of the first and the first
interval of the second in the direction `i`, are the two parts of exactly one tuple. -/
theorem StableBdryTuple.existsUnique_reindex (hi : IsConcat (c₁ i) (c₂ i) (g₁ i) (g₂ i))
    (hj : ∀ j, j ≠ i → IsRepeat (c₁ j) (c₂ j) (g₁ j) (g₂ j)) (p₁ : StableBdryTuple F E n d m k₁ l)
    (p₂ : StableBdryTuple F E n d m k₂ l) (h : p₁.reindex c₁ = p₂.reindex c₂) :
    ∃! p : StableBdryTuple F E n d m k l, p.reindex g₁ = p₁ ∧ p.reindex g₂ = p₂ := by
  have hI : ∀ j, ∃! I : IntSimplex (k j) l, I.reindex (g₁ j) = p₁.1.1 j ∧
      I.reindex (g₂ j) = p₂.1.1 j := fun j => by
    have e := congrFun (congrArg (fun p => p.1.1) h) j
    by_cases hji : j = i
    · subst hji
      exact hi.existsUnique _ _ e
    · exact (hj j hji).existsUnique _ _ e
  choose I hI huniq using hI
  have h₁ : (fun j => (I j).reindex (g₁ j)) = p₁.1.1 := funext fun j => (hI j).1
  have h₂ : (fun j => (I j).reindex (g₂ j)) = p₂.1.1 := funext fun j => (hI j).2
  obtain ⟨hcover, hmeet⟩ := boxFamily_parts hi hj I
  have hb₁ := boxFamily_reindex_subset I g₁
  have hb₂ := boxFamily_reindex_subset I g₂
  simp only [(hI _).1, (hI _).2] at hcover hmeet hb₁ hb₂
  -- the two graphs agree over the common box
  have hG (β) : p₁.1.2 β ∩ {z | z.1.1.2 ∈ boxFamily p₂.1.1} =
      p₂.1.2 β ∩ {z | z.1.1.2 ∈ boxFamily p₁.1.1} := by
    have e : p₁.1.2 β ∩ {z | z.1.1.2 ∈ boxFamily fun j => (p₁.1.1 j).reindex (c₁ j)} =
        p₂.1.2 β ∩ {z | z.1.1.2 ∈ boxFamily fun j => (p₂.1.1 j).reindex (c₂ j)} :=
      congrFun (congrArg (fun p => p.1.2) h) β
    have e' : (fun j => (p₁.1.1 j).reindex (c₁ j)) = fun j => (p₂.1.1 j).reindex (c₂ j) :=
      congrArg (fun p => p.1.1) h
    rw [← e', hmeet] at e
    ext z
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · have hz₁ := p₁.subset_box β hz.1
      exact ⟨(e.subset ⟨hz.1, hz₁, hz.2⟩).1, hz₁⟩
    · have hz₂ := p₂.subset_box β hz.1
      exact ⟨(e.superset ⟨hz.1, hz.2, hz₂⟩).1, hz₂⟩
  have hG₁ (β) : (p₁.1.2 β ∪ p₂.1.2 β) ∩ {z | z.1.1.2 ∈ boxFamily p₁.1.1} = p₁.1.2 β := by
    rw [union_inter_distrib_right, ← hG, union_eq_self_of_subset_right]
    · exact inter_eq_left.2 (p₁.subset_box β)
    · exact fun z hz => ⟨hz.1, p₁.subset_box β hz.1⟩
  have hG₂ (β) : (p₁.1.2 β ∪ p₂.1.2 β) ∩ {z | z.1.1.2 ∈ boxFamily p₂.1.1} = p₂.1.2 β := by
    rw [union_inter_distrib_right, hG, union_eq_self_of_subset_left]
    · exact inter_eq_left.2 (p₂.subset_box β)
    · exact fun z hz => ⟨hz.1, p₂.subset_box β hz.1⟩
  have hcut₁ (q) (hq : q ∈ boxFamily p₁.1.1) (j) (h : q.1 j ∈ cuts (I j) q.2) :
      q.1 j ∈ cuts (p₁.1.1 j) q.2 := by
    have h1 := hq j
    rw [← (hI j).1] at h1 ⊢
    refine mem_cuts_reindex (a := 0) (I j) ?_ h1.1 h1.2 h
    by_cases hji : j = i
    · subst hji
      exact hi.2.2.2.2.1
    · exact (hj j hji).2.2.2.2.2.1
  have hcut₂ (q) (hq : q ∈ boxFamily p₂.1.1) (j) (h : q.1 j ∈ cuts (I j) q.2) :
      q.1 j ∈ cuts (p₂.1.1 j) q.2 := by
    have h1 := hq j
    rw [← (hI j).2] at h1 ⊢
    by_cases hji : j = i
    · subst hji
      exact mem_cuts_reindex (I j) hi.2.2.2.2.2 h1.1 h1.2 h
    · exact mem_cuts_reindex (a := 0) (I j) (hj j hji).2.2.2.2.2.2 h1.1 h1.2 h
  obtain ⟨⟨_, hp⟩, rfl⟩ := exists_stableBdryTuple_of_cover (ι := Bool) i.pos (I := I)
    (G := fun β => p₁.1.2 β ∪ p₂.1.2 β) (κ := fun b => b.rec k₂ k₁) (fun b => b.rec p₂ p₁)
    (subset_antisymm (hcover.trans (union_subset (subset_iUnion_of_subset true subset_rfl)
      (subset_iUnion_of_subset false subset_rfl)))
      (iUnion_subset (by rintro (_ | _); exacts [hb₂, hb₁])))
    (by rintro (_ | _); exacts [hcut₂, hcut₁])
    (fun β z hz => hz.elim (fun hz => hb₁ (p₁.subset_box β hz)) fun hz => hb₂ (p₂.subset_box β hz))
    (by rintro (_ | _); exacts [hG₂, hG₁])
  refine ⟨⟨(I, fun β => p₁.1.2 β ∪ p₂.1.2 β), hp⟩, ⟨Subtype.ext (Prod.ext h₁ (funext fun β => ?_)),
    Subtype.ext (Prod.ext h₂ (funext fun β => ?_))⟩, fun t ht => ?_⟩
  · exact (congrArg (fun J => (p₁.1.2 β ∪ p₂.1.2 β) ∩ {z | z.1.1.2 ∈ boxFamily J}) h₁).trans (hG₁ β)
  · exact (congrArg (fun J => (p₁.1.2 β ∪ p₂.1.2 β) ∩ {z | z.1.1.2 ∈ boxFamily J}) h₂).trans (hG₂ β)
  · have htI : t.1.1 = I := funext fun j => huniq j _
      ⟨congrFun (congrArg (fun p => p.1.1) ht.1) j, congrFun (congrArg (fun p => p.1.1) ht.2) j⟩
    refine Subtype.ext (Prod.ext htI (funext fun β => ?_))
    have h3 : t.1.2 β ∩ {z | z.1.1.2 ∈ boxFamily fun j => (t.1.1 j).reindex (g₁ j)} = p₁.1.2 β :=
      congrFun (congrArg (fun p => p.1.2) ht.1) β
    have h4 : t.1.2 β ∩ {z | z.1.1.2 ∈ boxFamily fun j => (t.1.1 j).reindex (g₂ j)} = p₂.1.2 β :=
      congrFun (congrArg (fun p => p.1.2) ht.2) β
    rw [htI, h₁] at h3
    rw [htI, h₂] at h4
    change t.1.2 β = p₁.1.2 β ∪ p₂.1.2 β
    rw [← h3, ← h4, ← inter_union_distrib_left, eq_comm, inter_eq_left]
    exact fun z hz => hcover (htI ▸ t.subset_box β hz)

end HigherBord
