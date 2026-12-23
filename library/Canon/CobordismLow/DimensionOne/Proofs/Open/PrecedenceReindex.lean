import Canon.CobordismLow.DimensionOne.Proofs.Open.MemberCurve

/-!
# The precedence of a reindexed family

A path of the framing of a reindexed family is one of the family which stays in the smaller box.
So the precedence of the new crossings is the lexicographic one over the old crossings, cut where
it meets an outer slab, and the lists of a reindexed family are the image of the lists.

## Main results

* `CobordismLow.DimensionOne.before_reindex_iff`: the precedence of a reindexed family.
* `CobordismLow.DimensionOne.family_reindex`: its lists are the image of the lists.
-/

open Set Filter Topology Canon.Bordism CategoryTheory

namespace CobordismLow.DimensionOne

variable {m m' : ℕ} {k k' : Fin 1 → ℕ} {a b : SimplexCategory} {σ : BordismFamily 1 m k b.len}
  {ψ : Framing σ.total} {φ : Fin m → Option (Fin m')}
  {g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)} {f : a ⟶ b} {s : Canon.TopologicalSimplex a.len}

/-- A path of the framing of a reindexed family is one of the family. -/
theorem IsFramingPath.of_reindex {γ : ℝ → Canon.Bordism.Ambient 1} {X : Set ℝ}
    (h : IsFramingPath (ψ.pull (σ.isOpenPullback_reindex φ g f)) s γ X) :
    IsFramingPath ψ (Canon.TopologicalSimplex.map f s) γ X := fun x hx => by
  have h' := (σ.isOpenPullback_reindex φ g f (γ x, s) (h.mem hx)).1
  refine ⟨h', fun L => ?_⟩
  rw [framingVec_of_mem ψ h']
  have := (h x hx).2 L
  rwa [framingVec_of_mem _ (h.mem hx)] at this

/-- A path of the framing of a family which stays in a reindexed family is one of it. -/
theorem IsFramingPath.reindex {γ : ℝ → Canon.Bordism.Ambient 1} {X : Set ℝ}
    (h : IsFramingPath ψ (Canon.TopologicalSimplex.map f s) γ X)
    (hmem : ∀ x ∈ X, (γ x, s) ∈ (σ.reindex φ g f).total) :
    IsFramingPath (ψ.pull (σ.isOpenPullback_reindex φ g f)) s γ X := fun x hx => by
  refine ⟨hmem x hx, fun L => ?_⟩
  rw [framingVec_of_mem _ (hmem x hx)]
  have := (h x hx).2 L
  rwa [framingVec_of_mem ψ (h.mem hx)] at this

/-- Flowing in a reindexed family is flowing in the family. -/
theorem Flows.of_reindex {e e' : Canon.Bordism.Ambient 1}
    (h : Flows (ψ.pull (σ.isOpenPullback_reindex φ g f)) s e e') :
    Flows ψ (Canon.TopologicalSimplex.map f s) e e' :=
  let ⟨γ, c, d, hcd, hγ, hc, hd⟩ := h
  ⟨γ, c, d, hcd, hγ.of_reindex, hc, hd⟩

variable {C : ℝ → Canon.Bordism.Ambient 1}

/-- A path of the framing from one point of a member curve to another runs over exactly the points
of the curve between them. -/
theorem IsMemberCurve.image_Icc_eq {a : SimplexCategory} {σ : BordismFamily 1 m k a.len}
    {ψ : Framing σ.total} {s : Canon.TopologicalSimplex a.len} (hC : IsMemberCurve σ ψ s C)
    {x y c d : ℝ} (hxy : x < y) {δ : ℝ → Canon.Bordism.Ambient 1} (hcd : c < d)
    (hδ : IsFramingPath ψ s δ (Icc c d)) (hc : δ c = C x) (hd : δ d = C y) :
    δ '' Icc c d = C '' Icc x y := by
  apply Subset.antisymm
  · rintro _ ⟨w, hw, rfl⟩
    rcases hw.1.eq_or_lt with rfl | hcw
    · exact ⟨x, left_mem_Icc.2 hxy.le, hc.symm⟩
    rcases hw.2.eq_or_lt with rfl | hwd
    · exact ⟨y, right_mem_Icc.2 hxy.le, hd.symm⟩
    obtain ⟨v, hv, hvw⟩ := hC.exists_of_flows_left
      ⟨δ, c, w, hcw, hδ.mono (Icc_subset_Icc_right hw.2), hc, rfl⟩
    obtain ⟨v', hv', hvw'⟩ := hC.exists_of_flows_right
      ⟨δ, w, d, hwd, hδ.mono (Icc_subset_Icc_left hw.1), rfl, hd⟩
    obtain rfl := hC.injective (hvw.trans hvw'.symm)
    exact ⟨v, ⟨hv.le, hv'.le⟩, hvw⟩
  · rintro _ ⟨z, hz, rfl⟩
    rcases hz.1.eq_or_lt with rfl | hxz
    · exact ⟨c, left_mem_Icc.2 hcd.le, hc⟩
    obtain ⟨δ', c', d', hcd', hδ', hc', hd'⟩ := hC.flows hxz
    -- translate the second path to start with the first
    have hshift : IsFramingPath ψ s (fun w => δ' (w + (c' - c))) (Icc c (c + (d' - c'))) :=
      (hδ'.comp_add (c' - c)).mono fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
    rcases le_or_gt (c + (d' - c')) d with hle | hlt
    · have := (hδ.mono (Icc_subset_Icc_right hle)).eqOn hshift isPreconnected_Icc
        (left_mem_Icc.2 (by linarith)) (by simp [hc, hc'])
        (right_mem_Icc.2 (show c ≤ c + (d' - c') by linarith))
      exact ⟨c + (d' - c'), ⟨by linarith, hle⟩, this.trans (by
        change δ' (c + (d' - c') + (c' - c)) = C z
        rw [show c + (d' - c') + (c' - c) = d' by ring, hd'])⟩
    · exfalso
      have := hδ.eqOn (hshift.mono (Icc_subset_Icc_right hlt.le)) isPreconnected_Icc
        (left_mem_Icc.2 hcd.le) (by simp [hc, hc']) (right_mem_Icc.2 hcd.le)
      obtain ⟨v, hv, hvz⟩ := hC.exists_of_flows_left
        ⟨δ', d + (c' - c), d', by linarith, hδ'.mono (Icc_subset_Icc_left (by linarith)),
          this.symm.trans hd, hd'⟩
      exact (hC.injective hvz ▸ hv).not_ge hz.2

variable (hC : IsMemberCurve σ ψ (Canon.TopologicalSimplex.map f s) C)
  {p q : Lists.Pt (k' 0)} {x y : ℝ}
  (hpc : IsCrossing (σ.reindex φ g f) (ψ.pull (σ.isOpenPullback_reindex φ g f)) s p)
  (hp : C x = (crossingPos (σ.reindex φ g f) s p).1)

include hC hpc hp

/-- The lexicographic relation of new crossings on a curve is the order of their parameters, then
of their levels. -/
theorem lexBefore_iff
    (hqc : IsCrossing (σ.reindex φ g f) (ψ.pull (σ.isOpenPullback_reindex φ g f)) s q)
    (hq : C y = (crossingPos (σ.reindex φ g f) s q).1) :
    Lists.LexBefore (g 0) (Before σ ψ (Canon.TopologicalSimplex.map f s)) p q ↔
      x < y ∨ (x = y ∧ TieLess p q) := by
  have hpo := ((isCrossing_reindex_iff σ ψ φ g f s p).1 hpc).1
  have hqo := ((isCrossing_reindex_iff σ ψ φ g f s q).1 hqc).1
  rw [Lists.LexBefore, hC.before_iff hpo hqo hp hq]
  constructor
  · rintro ((h | ⟨h, ht⟩) | ⟨h, ht⟩)
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      unfold TieLess at ht ⊢
      change (if p.1.2 then g 0 p.1.1 < g 0 q.1.1 else g 0 q.1.1 < g 0 p.1.1) at ht
      split_ifs at ht ⊢ <;> exact (g 0).monotone.reflect_lt ht
    · refine Or.inr ⟨hC.injective (hp.trans ?_), ht⟩
      rw [hq]
      exact congrArg (fun o => (crossingPos σ (Canon.TopologicalSimplex.map f s) o).1) h
  · rintro (h | ⟨rfl, ht⟩)
    · exact Or.inl (Or.inl h)
    · by_cases hl : g 0 p.1.1 = g 0 q.1.1
      · exact Or.inr ⟨IsMemberCurve.eq_of_level hpo hqo hp hq hl, ht⟩
      · refine Or.inl (Or.inr ⟨rfl, ?_⟩)
        unfold TieLess at ht ⊢
        change if p.1.2 then g 0 p.1.1 < g 0 q.1.1 else g 0 q.1.1 < g 0 p.1.1
        split_ifs at ht ⊢
        · exact lt_of_le_of_ne ((g 0).monotone ht.le) hl
        · exact lt_of_le_of_ne ((g 0).monotone ht.le) (Ne.symm hl)

omit hC hp in
/-- The label of a crossing of a reindexed family is kept. -/
theorem isSome_label_of_isCrossing :
    ∃ β, (φ β).isSome ∧
      ((crossingPos (σ.reindex φ g f) s p).1, Canon.TopologicalSimplex.map f s) ∈ σ.part β := by
  obtain ⟨hpo, h⟩ := (isCrossing_reindex_iff σ ψ φ g f s p).1 hpc
  rw [hpo.crossingLab_eq] at h
  exact ⟨_, h, mem_part_crossingLabel σ ⟨_, hpo.mem⟩⟩

/-- From a crossing of a reindexed family the framing flows in it to a later point of the curve
exactly when the time stays in the smaller box. -/
theorem flows_reindex_iff (hxy : x < y) :
    Flows (ψ.pull (σ.isOpenPullback_reindex φ g f)) s (C x) (C y) ↔
      ∀ z ∈ Icc x y, (C z).2 0 ∈
        Ioo ((σ.intervals 0).lo (g 0 0) (Canon.TopologicalSimplex.map f s))
          ((σ.intervals 0).hi (g 0 (Fin.last _)) (Canon.TopologicalSimplex.map f s)) := by
  constructor
  · rintro ⟨δ, c, d, hcd, hδ, hc, hd⟩ z hz
    obtain ⟨w, hw, hwz⟩ :=
      (hC.image_Icc_eq hxy hcd hδ.of_reindex hc hd).symm.subset (mem_image_of_mem C hz)
    rw [← hwz]
    exact (σ.reindex φ g f).isBordismFamily_total.mem_box _ (hδ.mem hw) 0
  · intro hbox
    obtain ⟨β, hβ, hpβ⟩ := isSome_label_of_isCrossing hpc
    obtain ⟨β', hβ'⟩ := Option.isSome_iff_exists.1 hβ
    obtain ⟨δ, c, d, hcd, hδ, hc, hd⟩ := hC.flows hxy
    refine ⟨δ, c, d, hcd, hδ.reindex fun w hw => ?_, hc, hd⟩
    obtain ⟨z, hz, hzw⟩ := (hC.image_Icc_eq hxy hcd hδ hc hd).subset (mem_image_of_mem δ hw)
    refine mem_iUnion.2 ⟨β', fun i => ?_, β, hβ', ?_⟩
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      change (δ w).2 0 ∈ _
      rw [← hzw]
      exact hbox z hz
    · change (δ w, Canon.TopologicalSimplex.map f s) ∈ σ.part β
      rcases hw.1.eq_or_lt with rfl | hcw
      · rw [hc, hp]
        exact hpβ
      · exact Flows.mem_part ⟨δ, c, w, hcw, hδ.mono (Icc_subset_Icc_right hw.2), rfl, rfl⟩
          (hc.symm ▸ hp.symm ▸ hpβ)

/-- Between two crossings of a reindexed family on a curve there is no crossing to an outer slab
exactly when the framing flows from the one to the other in the reindexed family. -/
theorem flows_reindex_iff_forall
    (hqc : IsCrossing (σ.reindex φ g f) (ψ.pull (σ.isOpenPullback_reindex φ g f)) s q)
    (hq : C y = (crossingPos (σ.reindex φ g f) s q).1) (hxy : x < y) :
    Flows (ψ.pull (σ.isOpenPullback_reindex φ g f)) s (C x) (C y) ↔
      ∀ r, IsCrossing (σ.reindex φ g f) (ψ.pull (σ.isOpenPullback_reindex φ g f)) s r →
        r = p ∨ Lists.LexBefore (g 0) (Before σ ψ (Canon.TopologicalSimplex.map f s)) p r →
        Lists.LexBefore (g 0) (Before σ ψ (Canon.TopologicalSimplex.map f s)) r q →
        ¬ Lists.IsEnd (k' 0) r.1.out := by
  have hmid := fun j => (σ.intervals 0).midTime_mem_Ioo j (Canon.TopologicalSimplex.map f s)
  have hmono := (σ.intervals 0).monotone_midTime (Canon.TopologicalSimplex.map f s)
  have hin : ∀ {z : ℝ} {r : Lists.Pt (k' 0)},
      C z = (crossingPos (σ.reindex φ g f) s r).1 →
      (C z).2 0 ∈ Icc ((σ.intervals 0).midTime (g 0 0) (Canon.TopologicalSimplex.map f s))
        ((σ.intervals 0).midTime (g 0 (Fin.last _)) (Canon.TopologicalSimplex.map f s)) := by
    intro z r hr
    rw [show (C z).2 0 = _ from congrArg (fun e => e.2 0) hr]
    exact ⟨hmono ((g 0).monotone (Fin.zero_le _)), hmono ((g 0).monotone (Fin.le_last _))⟩
  rw [flows_reindex_iff hC hpc hp hxy,
    hC.isTimeCurve.segment_subset_box_iff (hmid _) (hmid _) (hin hp) (hin hq)]
  constructor
  · intro hno r hrc hpr hrq hend
    have hro := ((isCrossing_reindex_iff σ ψ φ g f s r).1 hrc).1
    obtain ⟨z, hz, hxz⟩ : ∃ z, C z = (crossingPos (σ.reindex φ g f) s r).1 ∧ x ≤ z := by
      rcases hpr with rfl | hpr
      · exact ⟨x, hp, le_rfl⟩
      · obtain ⟨z, hz⟩ : ∃ z, C z = (crossingPos (σ.reindex φ g f) s r).1 := by
          rcases hpr with h | ⟨h, -⟩
          · exact hC.exists_of_before hp (Or.inl h)
          · exact ⟨x, hp.trans
              (congrArg (fun o => (crossingPos σ (Canon.TopologicalSimplex.map f s) o).1) h)⟩
        refine ⟨z, hz, ?_⟩
        rcases (lexBefore_iff hC hpc hp hrc hz).1 hpr with h | ⟨h, -⟩
        exacts [h.le, h.le]
    obtain ⟨hri, hrd⟩ := hC.sign_iff hro hz
    rcases (lexBefore_iff hC hrc hz hqc hq).1 hrq with hzy | ⟨rfl, ht⟩
    · have ht : (C z).2 0 =
          (σ.intervals 0).midTime (g 0 r.1.1) (Canon.TopologicalSimplex.map f s) :=
        congrArg (fun e => e.2 0) hz
      rcases hend with he | he <;> cases hb : r.1.2 <;> simp [Lists.Mark.out, hb] at he
      · exact (hno z ⟨hxz, hzy⟩).1 ⟨by rw [ht, show r.1.1 = 0 from he], hrd.1 hb⟩
      · omega
      · exact (hno z ⟨hxz, hzy⟩).2
          ⟨by rw [ht, show r.1.1 = Fin.last _ from Fin.ext he], hri.1 hb⟩
    · unfold TieLess at ht
      rcases hend with he | he <;> cases hb : r.1.2 <;> simp [Lists.Mark.out, hb] at he <;>
        rw [hb] at ht <;> simp only [Bool.false_eq_true, if_false, if_true, Fin.lt_def] at ht <;>
        first
          | omega
          | (rw [he] at ht; simp at ht)
  · intro hno z hz
    obtain ⟨β, hβ, hpβ⟩ := isSome_label_of_isCrossing hpc
    have hzβ : (C z, Canon.TopologicalSimplex.map f s) ∈ σ.part β := by
      rcases hz.1.eq_or_lt with rfl | hxz
      · rw [hp]; exact hpβ
      · exact (hC.flows hxz).mem_part (hp.symm ▸ hpβ)
    -- a meeting with an end level in the direction out of the box is a crossing to an outer slab
    have key : ∀ (j : Fin (k' 0 + 1)) (v : Bool),
        (C z).2 0 = (σ.intervals 0).midTime (g 0 j) (Canon.TopologicalSimplex.map f s) →
        (v = true → IncreasesAt (fun u => (C u).2 0) z) →
        (v = false → DecreasesAt (fun u => (C u).2 0) z) →
        Lists.IsEnd (k' 0) (Lists.Mark.out (j, v)) → (if v then ∀ i, i ≤ j else ∀ i, j ≤ i) →
          False := by
      intro j v hzt hi hd hend hext
      obtain ⟨o, hoc, hol, hoz⟩ := hC.exists_crossing z (g 0 j) hzt
      have hv : o.1.2 = v := by
        obtain ⟨h₁, h₂⟩ := hC.sign_iff hoc hoz
        cases v
        · exact h₂.2 (hd rfl)
        · exact h₁.2 (hi rfl)
      have hold : Lists.oldCrossing (g 0) ((j, v), o.2) = o :=
        Prod.ext (Prod.ext hol.symm hv.symm) rfl
      have hrc : IsCrossing (σ.reindex φ g f) (ψ.pull (σ.isOpenPullback_reindex φ g f)) s
          ((j, v), o.2) := by
        refine (isCrossing_reindex_iff σ ψ φ g f s _).2 ⟨hold.symm ▸ hoc, ?_⟩
        rw [hold, hoc.crossingLab_eq, crossingLabel_eq σ (β := β), Option.bind_some]
        · exact hβ
        · change crossingPos σ _ o ∈ σ.part β
          exact (Prod.ext hoz.symm rfl : crossingPos σ _ o = (C z, _)) ▸ hzβ
      have hrz : C z = (crossingPos (σ.reindex φ g f) s ((j, v), o.2)).1 :=
        hoz.trans (congrArg (fun u => (crossingPos σ (Canon.TopologicalSimplex.map f s) u).1)
          hold.symm)
      refine hno _ hrc ?_ ((lexBefore_iff hC hrc hrz hqc hq).2 (Or.inl hz.2)) hend
      rcases hz.1.eq_or_lt with rfl | hxz
      · by_cases hj : j = p.1.1
        · exact Or.inl (hrc.eq_of_site hpc
            (Prod.ext hj (congrArg Prod.fst (hrz.symm.trans hp))))
        · refine Or.inr ((lexBefore_iff hC hpc hp hrc hrz).2 (Or.inr ⟨rfl, ?_⟩))
          have hpv : p.1.2 = v :=
            (hC.sign_eq ((isCrossing_reindex_iff σ ψ φ g f s p).1 hpc).1 hoc hp hoz).trans hv
          unfold TieLess
          rw [hpv]
          cases v <;> simp only [Bool.false_eq_true, if_false, if_true] at hext ⊢
          · exact lt_of_le_of_ne (hext _) hj
          · exact lt_of_le_of_ne (hext _) (Ne.symm hj)
      · exact Or.inr ((lexBefore_iff hC hpc hp hrc hrz).2 (Or.inl hxz))
    exact ⟨fun ⟨h₁, h₂⟩ => key 0 false h₁ (fun h => Bool.noConfusion h) (fun _ => h₂) (Or.inl rfl)
        fun i => Fin.zero_le i,
      fun ⟨h₁, h₂⟩ => key (Fin.last _) true h₁ (fun _ => h₂) (fun h => Bool.noConfusion h)
        (Or.inr rfl) fun i => Fin.le_last i⟩

omit hC hpc hp

variable (hσ : HasNoCompactPiece σ)

include hσ

/-- The precedence of a reindexed family is the lexicographic one over the precedence of the
family, cut at the outer slabs. -/
theorem before_reindex_iff {p q : Lists.Pt (k' 0)}
    (hpc : IsCrossing (σ.reindex φ g f) (ψ.pull (σ.isOpenPullback_reindex φ g f)) s p)
    (hqc : IsCrossing (σ.reindex φ g f) (ψ.pull (σ.isOpenPullback_reindex φ g f)) s q) :
    Before (σ.reindex φ g f) (ψ.pull (σ.isOpenPullback_reindex φ g f)) s p q ↔
      Lists.LexBefore (g 0) (Before σ ψ (Canon.TopologicalSimplex.map f s)) p q ∧
        ∀ r, IsCrossing (σ.reindex φ g f) (ψ.pull (σ.isOpenPullback_reindex φ g f)) s r →
          r = p ∨ Lists.LexBefore (g 0) (Before σ ψ (Canon.TopologicalSimplex.map f s)) p r →
          Lists.LexBefore (g 0) (Before σ ψ (Canon.TopologicalSimplex.map f s)) r q →
          ¬ Lists.IsEnd (k' 0) r.1.out := by
  have hpo := ((isCrossing_reindex_iff σ ψ φ g f s p).1 hpc).1
  obtain ⟨C, x, hC, hp⟩ := exists_isMemberCurve (φ := ψ) hσ hpo.1
  constructor
  · rintro ⟨-, -, h | ⟨h, ht⟩⟩
    · obtain ⟨y, hxy, hy⟩ : ∃ y, x < y ∧ C y = (crossingPos (σ.reindex φ g f) s q).1 :=
        hC.exists_of_flows_left (hp.symm ▸ h.of_reindex)
      exact ⟨(lexBefore_iff hC hpc hp hqc hy).2 (Or.inl hxy),
        (flows_reindex_iff_forall hC hpc hp hqc hy hxy).1 (hp.symm ▸ hy.symm ▸ h)⟩
    · have hy : C x = (crossingPos (σ.reindex φ g f) s q).1 := hp.trans (congrArg Prod.fst h)
      refine ⟨(lexBefore_iff hC hpc hp hqc hy).2 (Or.inr ⟨rfl, ht⟩), fun r hrc hpr hrq hend => ?_⟩
      obtain ⟨z, hz, hxz⟩ : ∃ z, C z = (crossingPos (σ.reindex φ g f) s r).1 ∧ x ≤ z := by
        rcases hpr with rfl | hpr
        · exact ⟨x, hp, le_rfl⟩
        · obtain ⟨z, hz⟩ : ∃ z, C z = (crossingPos (σ.reindex φ g f) s r).1 := by
            rcases hpr with h' | ⟨h', -⟩
            · exact hC.exists_of_before hp (Or.inl h')
            · exact ⟨x, hp.trans
                (congrArg (fun o => (crossingPos σ (Canon.TopologicalSimplex.map f s) o).1) h')⟩
          refine ⟨z, hz, ?_⟩
          rcases (lexBefore_iff hC hpc hp hrc hz).1 hpr with h' | ⟨h', -⟩
          exacts [h'.le, h'.le]
      rcases (lexBefore_iff hC hrc hz hqc hy).1 hrq with hzx | ⟨rfl, ht'⟩
      · exact hzx.not_ge hxz
      unfold TieLess at ht'
      rcases hend with he | he <;> cases hb : r.1.2 <;> simp [Lists.Mark.out, hb] at he <;>
        rw [hb] at ht' <;> simp only [Bool.false_eq_true, if_false, if_true, Fin.lt_def] at ht' <;>
        first
          | omega
          | (rw [he] at ht'; simp at ht')
  · rintro ⟨hlex, hno⟩
    refine ⟨hpc, hqc, ?_⟩
    obtain ⟨y, hy⟩ : ∃ y, C y = (crossingPos (σ.reindex φ g f) s q).1 := by
      rcases hlex with h | ⟨h, -⟩
      · exact hC.exists_of_before hp (Or.inl h)
      · exact ⟨x, hp.trans
          (congrArg (fun o => (crossingPos σ (Canon.TopologicalSimplex.map f s) o).1) h)⟩
    rcases (lexBefore_iff hC hpc hp hqc hy).1 hlex with hxy | ⟨rfl, ht⟩
    · exact Or.inl (Eq.mp (congrArg₂ (Flows _ s) hp hy)
        ((flows_reindex_iff_forall hC hpc hp hqc hy hxy).2 hno))
    · exact Or.inr ⟨Prod.ext (hp.symm.trans hy) rfl, ht⟩

/-- The lists of a reindexed family are the image of the lists of the family. -/
theorem family_reindex :
    (HasNoCompactPiece.isPrecedence (φ := ψ.pull (σ.isOpenPullback_reindex φ g f)) (s := s)
      (hσ.reindex φ g f)).family =
      (HasNoCompactPiece.isPrecedence (φ := ψ) (s := Canon.TopologicalSimplex.map f s)
          hσ).family.pull
        φ (g 0) := by
  refine Lists.IsPrecedence.family_eq_pull _ _ (fun p => ?_) (fun p hp => ?_) fun p hp q hq => ?_
  · rw [mem_crossingPts, mem_crossingPts]
    exact isCrossing_reindex_iff σ ψ φ g f s p
  · exact crossingLab_reindex σ ψ φ g f ((mem_crossingPts _ _ _).1 hp)
  · rw [before_reindex_iff hσ ((mem_crossingPts _ _ _).1 hp) ((mem_crossingPts _ _ _).1 hq)]
    simp only [mem_crossingPts]

end CobordismLow.DimensionOne
