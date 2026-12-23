/-
A band of lines with one crossing.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Runs.LineBranches
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Values.Picture

/-!
# A band of lines with one crossing

Where all ribbons of a band of heights are lines in an order across but for two neighbours, which
change their order and keep theirs in depth where they meet, the band is a crossing step and its
double points are in a window strictly inside.

## Main results

* `FurtherProofs.Orbifold.exists_crossingBandStep`: the step and the window.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Diagram
open FieldTheoryResults.Orbifold

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B} {p q : ℝ} {c c' : C × Bool} {γ γ' : ℝ → ℝ × ℝ × ℝ}

/-- Lines in order inside the cube give branches in order. -/
theorem IsLineBranch.leftOn_of_subset {β β' : Branch D} (hβ : IsLineBranch β c γ p q)
    (hβ' : IsLineBranch β' c' γ' p q) {S : Set ℝ} (hS : S ⊆ Ioo 0 1)
    (h : ∀ z ∈ S, (γ z).2.1 < (γ' z).2.1) : β.LeftOn S β' := fun t ht t' ht' hz e => by
  rw [hβ.strand_eq t ht (hS hz), hβ'.strand_eq t' ht' (e ▸ hS hz), e]
  exact h _ hz

/-- The branch of a line crosses each height of its span inside the cube. -/
theorem IsLineBranch.crosses {β : Branch D} (hβ : IsLineBranch β c γ p q) {z : ℝ}
    (hz : z ∈ Icc p q) : β.Crosses z := by
  obtain ⟨g, -, hg⟩ := β.exists_inverse (z := p) (z' := q) (by rw [hβ.bottom, hβ.top])
  exact ⟨⟨g z, hg z hz⟩, fun s hs _ => β.outward_mul_deriv_pos hs (hβ.steep s hs)⟩

/-- A relation of all pairs of two lists that differ in one place, and of the two. -/
theorem pairwise_insert_pair {α : Type*} {R : α → α → Prop} {l r : List α} {a b : α}
    (ha : (l ++ a :: r).Pairwise R) (hb : (l ++ b :: r).Pairwise R) (hab : R a b) :
    (l ++ ([a, b] ++ r)).Pairwise R := by
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons, List.cons_append,
    List.nil_append, forall_eq_or_imp] at *
  grind

/-- The indices of a list give it back. -/
theorem map_finRange_getElem {α β : Type*} (l : List α) (φ : α → β) :
    (List.finRange l.length).map (fun n => φ l[n]) = l.map φ :=
  List.ext_getElem (by simp) fun _ _ _ => by simp

/-- **A band of lines with one crossing.** -/
theorem exists_crossingBandStep (hp : 0 < p) (hpq : p < q) (hq : q < 1)
    {l r : List ((C × Bool) × (ℝ → ℝ × ℝ × ℝ))} {a b : (C × Bool) × (ℝ → ℝ × ℝ × ℝ)}
    (ha : IsRowLines D.figure (Icc p q) (l ++ a :: r))
    (hb : IsRowLines D.figure (Icc p q) (l ++ b :: r))
    (hap : (a.2 p).2.1 < (b.2 p).2.1) (hbq : (b.2 q).2.1 < (a.2 q).2.1) {f : Bool}
    (hfront : ∀ z ∈ Icc p q, (a.2 z).2.1 = (b.2 z).2.1 →
      if f then (b.2 z).1 < (a.2 z).1 else (a.2 z).1 < (b.2 z).1)
    (hedge : IsSteepLevel D p ∧ IsSteepLevel D q)
    (hann : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand i s).2.2 ∈ Icc p q → D.graph.annular i = false)
    (hopen : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand i s).2.2 ∈ Ioo p q →
      ∃ c ∈ l ++ ([a, b] ++ r), D.strand i s = c.2 (D.strand i s).2.2)
    (hcoupon : ∀ k, ∀ x ∈ unitSquare, (D.plaque k x).2.2 ∉ Icc p q) :
    IsCrossingStep D p q f (l.map Prod.fst) a.1 b.1 (r.map Prod.fst) ∧
      ∃ w : ℝ × ℝ, p < w.1 ∧ w.1 < w.2 ∧ w.2 < q ∧ ∀ i i', ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ s' ∈ Icc (0 : ℝ) 1, (D.strand i s).2 = (D.strand i' s').2 → (i, s) ≠ (i', s') →
          (D.strand i s).2.2 ∈ Icc p q → (D.strand i s).2.2 ∈ Ioo w.1 w.2 := by
  set line : Fin l.length ⊕ Bool ⊕ Fin r.length → (C × Bool) × (ℝ → ℝ × ℝ × ℝ) :=
    Sum.elim (fun n => l[n]) (Sum.elim (fun t => bif t then b else a) fun n => r[n]) with hline
  set l' : List (Fin l.length ⊕ Bool ⊕ Fin r.length) := (List.finRange l.length).map Sum.inl
  set r' : List (Fin l.length ⊕ Bool ⊕ Fin r.length) :=
    (List.finRange r.length).map fun n => Sum.inr (Sum.inr n)
  have hl' : l'.map line = l := by
    simp [l', Function.comp_def, hline]
  have hr' : r'.map line = r := by
    simp [r', Function.comp_def, hline]
  have h01 : Icc p q ⊆ Ioo (0 : ℝ) 1 := fun z hz => ⟨hp.trans_le hz.1, hz.2.trans_lt hq⟩
  have hI : Icc p q ∩ Ioo (0 : ℝ) 1 = Icc p q := inter_eq_left.2 h01
  have hshow : ∀ k, ShowsThread D.figure (line k).1 (line k).2 (Icc p q ∩ Ioo 0 1) := by
    rw [hI]
    rintro (n | t | n)
    · exact ha.1 _ (List.mem_append_left _ (List.getElem_mem n.2))
    · cases t
      exacts [ha.1 a (by simp), hb.1 b (by simp)]
    · exact ha.1 _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.getElem_mem n.2)))
  choose β hβ using fun k => exists_lineBranch hpq hp.le hq.le (hshow k) hann
  have hcov : D.IsCoveredBy p q β := by
    refine isCoveredBy_of_open β hpq hp.le hq.le
      (fun z hz _ => hz.elim (fun e => e ▸ hedge.1) fun e => e ▸ hedge.2) hann fun i s hs hz => ?_
    obtain ⟨c, hc, e⟩ := hopen i s hs hz
    obtain ⟨k, rfl⟩ : ∃ k, line k = c := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with hc | (rfl | rfl) | hc
      · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hc
        exact ⟨Sum.inl ⟨n, hn⟩, rfl⟩
      · exact ⟨Sum.inr (Sum.inl false), rfl⟩
      · exact ⟨Sum.inr (Sum.inl true), rfl⟩
      · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hc
        exact ⟨Sum.inr (Sum.inr ⟨n, hn⟩), rfl⟩
    obtain ⟨s', hs', e'⟩ := (hβ k).exists_time _ (hI.symm ▸ Ioo_subset_Icc_self hz)
    exact ⟨k, s', hs', e'.trans e.symm⟩
  let G : Germ D p q (Fin l.length ⊕ Bool ⊕ Fin r.length) :=
    { branch := β
      left := []
      right := []
      covered := fun i s hs hz => by
        obtain ⟨k, hk, hk'⟩ := hcov i s hs hz
        exact ⟨β k, Or.inr ⟨k, rfl⟩, hk, hk'⟩
      through := by simp
      ordered := by simp
      left_lt := by simp
      lt_right := by simp }
  have hord : ∀ {S : Set ℝ} (es : List (Fin l.length ⊕ Bool ⊕ Fin r.length)), S ⊆ Icc p q →
      (∀ z ∈ S, (es.map line).Pairwise fun c c' => (c.2 z).2.1 < (c'.2 z).2.1) →
      es.Pairwise fun k k' => (G.branch k).LeftOn S (G.branch k') := fun {S} es hS h => by
    refine List.pairwise_iff_getElem.2 fun m n hm hn hmn => ?_
    refine (hβ _).leftOn_of_subset (hβ _) (fun z hz => h01 (hS hz)) fun z hz => ?_
    have h' := List.pairwise_iff_getElem.1 (h z hz) m n (by simpa using hm) (by simpa using hn) hmn
    simpa using h'
  have hall : ∀ (t : Bool) k,
      k ∈ l' ++ ([Sum.inr (Sum.inl t), Sum.inr (Sum.inl !t)] ++ r') := fun t k => by
    rcases k with n | u | n <;> cases t <;> simp [l', r']
  have hpl : p ∈ Icc p q := left_mem_Icc.2 hpq.le
  have hqr : q ∈ Icc p q := right_mem_Icc.2 hpq.le
  have hrowp : G.IsRow p (l' ++ ([Sum.inr (Sum.inl false), Sum.inr (Sum.inl true)] ++ r')) := by
    refine ⟨hpl, fun k _ => (hβ k).crosses hpl, fun k hk => absurd (hall false k) hk,
      hord _ (singleton_subset_iff.2 hpl) fun z hz => ?_⟩
    rw [mem_singleton_iff.1 hz]
    simp only [List.map_append, List.map_cons, List.map_nil, hl', hr']
    exact pairwise_insert_pair (ha.2 p hpl) (hb.2 p hpl) hap
  have hrowq : G.IsRow q (l' ++ ([Sum.inr (Sum.inl true), Sum.inr (Sum.inl false)] ++ r')) := by
    refine ⟨hqr, fun k _ => (hβ k).crosses hqr, fun k hk => absurd (hall true k) hk,
      hord _ (singleton_subset_iff.2 hqr) fun z hz => ?_⟩
    rw [mem_singleton_iff.1 hz]
    simp only [List.map_append, List.map_cons, List.map_nil, hl', hr']
    exact pairwise_insert_pair (hb.2 q hqr) (ha.2 q hqr) hbq
  have hletter : ∀ k, G.letter k = (line k).1 := fun k => (hβ k).letter
  refine ⟨⟨_, G, l', r', Sum.inr (Sum.inl false), Sum.inr (Sum.inl true), hrowp, hrowq,
    ⟨hcoupon, fun k s hs _ => (hβ k).steep s ?_, ?_, ?_, ?_⟩, fun k => ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rcases hs with rfl | rfl
    exacts [left_mem_Icc.2 (β k).start_lt_stop.le, right_mem_Icc.2 (β k).start_lt_stop.le]
  · refine hord _ subset_rfl fun z hz => ?_
    simp only [List.map_append, List.map_cons, hl', hr']
    exact ha.2 z hz
  · refine hord _ subset_rfl fun z hz => ?_
    simp only [List.map_append, List.map_cons, hl', hr']
    exact hb.2 z hz
  · intro s hs s' hs' hz e
    have he : (β (Sum.inr (Sum.inl true))).height s' = (β (Sum.inr (Sum.inl false))).height s :=
      (congrArg Prod.snd e).symm
    have h₁ := (hβ (Sum.inr (Sum.inl false))).strand_eq s hs (h01 hz)
    have h₂ := (hβ (Sum.inr (Sum.inl true))).strand_eq s' hs' (he ▸ h01 hz)
    rw [he] at h₂
    change D.strand _ s = a.2 _ at h₁
    change D.strand _ s' = b.2 _ at h₂
    rw [h₁, h₂] at e ⊢
    exact hfront _ hz (congrArg Prod.fst e)
  · show (β k).bottom < q ∧ p < (β k).top
    rw [(hβ k).bottom, (hβ k).top]
    exact ⟨hpq, hpq⟩
  · simp [Germ.leftWord, G, ← hl', Function.comp_def, hletter]
  · simp [Germ.rightWord, G, ← hr', Function.comp_def, hletter]
  · exact hletter _
  · exact hletter _
  · obtain ⟨w, h₁, h₂, h₃, h₄⟩ := G.exists_meetWindow hrowp hrowq hpq
    exact ⟨w, h₁, h₂, h₃, h₄⟩

end FurtherProofs.Orbifold

end
