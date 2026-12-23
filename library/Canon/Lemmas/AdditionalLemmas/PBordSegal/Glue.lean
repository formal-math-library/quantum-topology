import Canon.Bordism.Higher.PBord
import Canon.Lemmas.Bordism.Higher.Cup

/-!
# Gluing families of embedded bordisms in any direction

Two families of bordisms embedded in `ℝ^r × ℝ^d` which have the same intervals in all directions
but one, and agree over the last interval of the first and the first interval of the second in
that direction, are two parts of exactly one family, with the concatenated intervals there.

## Main definitions

* `AdditionalLemmas.PBordSegal.IsConcat`, `AdditionalLemmas.PBordSegal.IsRepeat`: the maps of intervals in
  the direction of the gluing and in the other ones.

## Main results

* `AdditionalLemmas.PBordSegal.existsUnique_reindex`: the family glued from two parts.
-/

namespace AdditionalLemmas.PBordSegal

open HigherBord

variable {r n d l : ℕ}

section Maps

variable {m p q N : ℕ} (c₁ : Fin (m + 1) →o Fin (p + 1)) (c₂ : Fin (m + 1) →o Fin (q + 1))
  (g₁ : Fin (p + 1) →o Fin (N + 1)) (g₂ : Fin (q + 1) →o Fin (N + 1))

/-- The maps `g₁`, `g₂` include a first and a last part of a row, which share one entry, the last
one of the first part by `c₁` and the first one of the last part by `c₂`. -/
def IsConcat : Prop :=
  m = 0 ∧ N = p + q ∧ (∀ x, (c₁ x : ℕ) = p) ∧ (∀ x, (c₂ x : ℕ) = 0) ∧ (∀ x, (g₁ x : ℕ) = x) ∧
    ∀ x, (g₂ x : ℕ) = x + p

/-- All four maps are identities. -/
def IsRepeat : Prop :=
  m = N ∧ p = N ∧ q = N ∧ (∀ x, (c₁ x : ℕ) = x) ∧ (∀ x, (c₂ x : ℕ) = x) ∧ (∀ x, (g₁ x : ℕ) = x) ∧
    ∀ x, (g₂ x : ℕ) = x

variable {c₁ c₂ g₁ g₂}

/-- Two families of ordered intervals, the last interval of the first being the first interval of
the second, are the two parts of exactly one family. -/
theorem IsConcat.existsUnique (h : IsConcat c₁ c₂ g₁ g₂) (I₁ : IntSimplex p l)
    (I₂ : IntSimplex q l) (hI : I₁.reindex c₁ = I₂.reindex c₂) :
    ∃! I : IntSimplex N l, I.reindex g₁ = I₁ ∧ I.reindex g₂ = I₂ := by
  obtain ⟨rfl, rfl, hc₁, hc₂, hg₁, hg₂⟩ := h
  have e₁ : c₁ 0 = Fin.last p := Fin.ext (hc₁ 0)
  have e₂ : c₂ 0 = 0 := Fin.ext (hc₂ 0)
  have ha : I₁.a (Fin.last p) = I₂.a 0 := by
    rw [← e₁, ← e₂]
    exact congrArg (fun J : IntSimplex 0 l => J.a 0) hI
  have hb : I₁.b (Fin.last p) = I₂.b 0 := by
    rw [← e₁, ← e₂]
    exact congrArg (fun J : IntSimplex 0 l => J.b 0) hI
  exact ⟨I₁.concat I₂ ha hb, ⟨I₁.reindex_concat_front I₂ ha hb g₁ hg₁,
    I₁.reindex_concat_back I₂ ha hb g₂ hg₂⟩,
    fun I hI => I₁.eq_concat_of_reindex I₂ ha hb I g₁ g₂ hg₁ hg₂ hI.1 hI.2⟩

/-- A monotone map that keeps all values is the identity. -/
theorem eq_id_of_val (g : Fin (m + 1) →o Fin (m + 1)) (hg : ∀ x, (g x : ℕ) = x) :
    g = OrderHom.id :=
  OrderHom.ext _ _ (funext fun x => Fin.ext (hg x))

/-- Two equal families of intervals are the two parts of exactly one family if both parts are the
whole. -/
theorem IsRepeat.existsUnique (h : IsRepeat c₁ c₂ g₁ g₂) (I₁ : IntSimplex p l)
    (I₂ : IntSimplex q l) (hI : I₁.reindex c₁ = I₂.reindex c₂) :
    ∃! I : IntSimplex N l, I.reindex g₁ = I₁ ∧ I.reindex g₂ = I₂ := by
  obtain ⟨hm, hp, hq, hc₁, hc₂, hg₁, hg₂⟩ := h
  subst hm hp hq
  obtain rfl := eq_id_of_val c₁ hc₁
  obtain rfl := eq_id_of_val c₂ hc₂
  obtain rfl := eq_id_of_val g₁ hg₁
  obtain rfl := eq_id_of_val g₂ hg₂
  exact ⟨I₁, ⟨rfl, hI⟩, fun I hI => hI.1⟩

end Maps

variable {i : Fin d} {k₀ k₁ k₂ k : Fin d → ℕ} {c₁ : ∀ j, Fin (k₀ j + 1) →o Fin (k₁ j + 1)}
  {c₂ : ∀ j, Fin (k₀ j + 1) →o Fin (k₂ j + 1)} {g₁ : ∀ j, Fin (k₁ j + 1) →o Fin (k j + 1)}
  {g₂ : ∀ j, Fin (k₂ j + 1) →o Fin (k j + 1)}

/-- A box with concatenated intervals in the direction `i` is covered by the boxes of its two
parts, which meet in the box of the shared interval. -/
theorem boxFamily_parts (hi : IsConcat (c₁ i) (c₂ i) (g₁ i) (g₂ i))
    (hj : ∀ j, j ≠ i → IsRepeat (c₁ j) (c₂ j) (g₁ j) (g₂ j)) (I : ∀ j, IntSimplex (k j) l) :
    boxFamily I ⊆ (boxFamily fun j => (I j).reindex (g₁ j)) ∪
        (boxFamily fun j => (I j).reindex (g₂ j)) ∧
      (boxFamily fun j => ((I j).reindex (g₁ j)).reindex (c₁ j)) =
        (boxFamily fun j => (I j).reindex (g₁ j)) ∩ boxFamily fun j => (I j).reindex (g₂ j) := by
  have e₁0 : ∀ j, g₁ j 0 = 0 := fun j => Fin.ext <| by
    by_cases hji : j = i
    · subst hji
      exact hi.2.2.2.2.1 0
    · exact (hj j hji).2.2.2.2.2.1 0
  have e₂l : ∀ j, g₂ j (Fin.last _) = Fin.last _ := fun j => Fin.ext <| by
    by_cases hji : j = i
    · subst hji
      rw [hi.2.2.2.2.2, Fin.val_last, Fin.val_last, hi.2.1, add_comm]
    · rw [(hj j hji).2.2.2.2.2.2, Fin.val_last, Fin.val_last, (hj j hji).2.2.1]
  have e₁l : ∀ j, j ≠ i → g₁ j (Fin.last _) = Fin.last _ := fun j hji => Fin.ext <| by
    rw [(hj j hji).2.2.2.2.2.1, Fin.val_last, Fin.val_last, (hj j hji).2.1]
  have e₂0 : ∀ j, j ≠ i → g₂ j 0 = 0 := fun j hji => Fin.ext ((hj j hji).2.2.2.2.2.2 0)
  have eP : g₂ i 0 = g₁ i (Fin.last _) := Fin.ext <| by
    rw [hi.2.2.2.2.2, hi.2.2.2.2.1, Fin.val_last, Fin.val_zero, zero_add]
  have m₁ : ∀ q : (Fin d → ℝ) × ExtSimplex l, q ∈ boxFamily (fun j => (I j).reindex (g₁ j)) ↔
      ∀ j, (I j).a 0 q.2 < q.1 j ∧ q.1 j < (I j).b (g₁ j (Fin.last _)) q.2 := fun q =>
    forall_congr' fun j => by
      rw [← e₁0 j]
      rfl
  have m₂ : ∀ q : (Fin d → ℝ) × ExtSimplex l, q ∈ boxFamily (fun j => (I j).reindex (g₂ j)) ↔
      ∀ j, (I j).a (g₂ j 0) q.2 < q.1 j ∧ q.1 j < (I j).b (Fin.last _) q.2 := fun q =>
    forall_congr' fun j => by
      rw [← e₂l j]
      rfl
  refine ⟨fun q hq => ?_, Set.ext fun q => ?_⟩
  · by_cases hlt : q.1 i < (I i).b (g₁ i (Fin.last _)) q.2
    · refine Or.inl ((m₁ q).2 fun j => ⟨(hq j).1, ?_⟩)
      by_cases hji : j = i
      · exact hji ▸ hlt
      · exact (e₁l j hji).symm ▸ (hq j).2
    · refine Or.inr ((m₂ q).2 fun j => ⟨?_, (hq j).2⟩)
      by_cases hji : j = i
      · subst hji
        rw [eP]
        exact ((I j).lt _ _).trans_le (not_lt.1 hlt)
      · exact (e₂0 j hji).symm ▸ (hq j).1
  · rw [Set.mem_inter_iff, m₁, m₂, ← forall_and]
    refine forall_congr' fun j => ?_
    change (I j).a (g₁ j (c₁ j 0)) q.2 < q.1 j ∧ q.1 j < (I j).b (g₁ j (c₁ j (Fin.last _))) q.2 ↔ _
    by_cases hji : j = i
    · subst hji
      have hc : ∀ x, c₁ j x = Fin.last _ := fun x => Fin.ext (hi.2.2.1 x)
      rw [hc, hc, ← eP]
      refine ⟨fun hq => ⟨⟨((I j).a_mono _ _ (Fin.zero_le _) _).trans_lt hq.1, hq.2⟩, hq.1,
        hq.2.trans_le ((I j).b_mono _ _ (Fin.le_last _) _)⟩, fun hq => ⟨hq.2.1, hq.1.2⟩⟩
    · have h0 : c₁ j 0 = 0 := Fin.ext ((hj j hji).2.2.2.1 0)
      have hl : c₁ j (Fin.last _) = Fin.last _ := Fin.ext <| by
        rw [(hj j hji).2.2.2.1, Fin.val_last, Fin.val_last, (hj j hji).1, (hj j hji).2.1]
      rw [h0, hl, e₁0, e₁l j hji, e₂0 j hji, and_self_iff]

/-- **Gluing in the direction `i`.**  Two families of embedded bordisms with the same intervals in
the other directions, which agree over the last interval of the first and the first interval of the
second in the direction `i`, are the two parts of exactly one family. -/
theorem existsUnique_reindex (hi : IsConcat (c₁ i) (c₂ i) (g₁ i) (g₂ i))
    (hj : ∀ j, j ≠ i → IsRepeat (c₁ j) (c₂ j) (g₁ j) (g₂ j)) (σ₁ : PBordSimplex r n d k₁ l)
    (σ₂ : PBordSimplex r n d k₂ l) (h : σ₁.reindex c₁ = σ₂.reindex c₂) :
    ∃! σ : PBordSimplex r n d k l, σ.reindex g₁ = σ₁ ∧ σ.reindex g₂ = σ₂ := by
  have hI : ∀ j, ∃! I : IntSimplex (k j) l, I.reindex (g₁ j) = σ₁.I j ∧ I.reindex (g₂ j) = σ₂.I j :=
    fun j => by
      have e := congrFun (congrArg PBordSimplex.I h) j
      by_cases hji : j = i
      · subst hji
        exact hi.existsUnique _ _ e
      · exact (hj j hji).existsUnique _ _ e
  choose I hI huniq using hI
  have h₁ : (fun j => (I j).reindex (g₁ j)) = σ₁.I := funext fun j => (hI j).1
  have h₂ : (fun j => (I j).reindex (g₂ j)) = σ₂.I := funext fun j => (hI j).2
  obtain ⟨hcover, m₀⟩ := boxFamily_parts hi hj I
  simp only [(hI _).1, (hI _).2] at hcover m₀
  have hM₀ : σ₁.M ∩ Prod.snd ⁻¹' boxFamily (fun j => (σ₁.I j).reindex (c₁ j)) =
      σ₂.M ∩ Prod.snd ⁻¹' boxFamily (fun j => (σ₁.I j).reindex (c₁ j)) :=
    (congrArg PBordSimplex.M h).trans <| congrArg (fun J => σ₂.M ∩ Prod.snd ⁻¹' boxFamily J)
      (congrArg PBordSimplex.I h).symm
  have hM : σ₁.M ∩ Prod.snd ⁻¹' boxFamily σ₂.I = σ₂.M ∩ Prod.snd ⁻¹' boxFamily σ₁.I := by
    rw [m₀] at hM₀
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · exact ⟨(hM₀.subset ⟨hx.1, σ₁.subset_box x hx.1, hx.2⟩).1, σ₁.subset_box x hx.1⟩
    · exact ⟨(hM₀.superset ⟨hx.1, hx.2, σ₂.subset_box x hx.1⟩).1, σ₂.subset_box x hx.1⟩
  obtain ⟨σ, hσI, hσM⟩ := PBordSimplex.exists_glue I σ₁ σ₂
    (h₁ ▸ boxFamily_reindex_subset I g₁) (h₂ ▸ boxFamily_reindex_subset I g₂) hcover hM
    fun j m x hx ha hb => by
      by_cases hji : j = i
      · subst hji
        rcases hx with hx | hx
        · refine Or.inl ⟨hx, ?_⟩
          by_cases hm : (m : ℕ) ≤ k₁ j
          · refine ⟨⟨m, Nat.lt_succ_of_le hm⟩, ?_⟩
            have e : g₁ j ⟨m, Nat.lt_succ_of_le hm⟩ = m := Fin.ext (hi.2.2.2.2.1 _)
            rw [← (hI j).1]
            change (I j).a (g₁ j _) _ ≤ _ ∧ _ ≤ (I j).b (g₁ j _) _
            rw [e]
            exact ⟨ha, hb⟩
          · refine ⟨Fin.last _, ?_, (σ₁.subset_box x hx j).2.le⟩
            rw [← (hI j).1]
            refine ((I j).a_mono _ _ (Fin.le_def.2 ?_) _).trans ha
            rw [hi.2.2.2.2.1, Fin.val_last]
            exact (not_le.1 hm).le
        · refine Or.inr ⟨hx, ?_⟩
          by_cases hm : k₁ j ≤ (m : ℕ)
          · have hlt : (m : ℕ) - k₁ j < k₂ j + 1 := by
              have := m.2
              have := hi.2.1
              omega
            refine ⟨⟨m - k₁ j, hlt⟩, ?_⟩
            have e : g₂ j ⟨m - k₁ j, hlt⟩ = m := Fin.ext <| by
              rw [hi.2.2.2.2.2]
              exact Nat.sub_add_cancel hm
            rw [← (hI j).2]
            change (I j).a (g₂ j _) _ ≤ _ ∧ _ ≤ (I j).b (g₂ j _) _
            rw [e]
            exact ⟨ha, hb⟩
          · refine ⟨0, (σ₂.subset_box x hx j).1.le, ?_⟩
            rw [← (hI j).2]
            refine hb.trans ((I j).b_mono _ _ (Fin.le_def.2 ?_) _)
            rw [hi.2.2.2.2.2, Fin.val_zero, zero_add]
            exact (not_le.1 hm).le
      · have hk := hj j hji
        rcases hx with hx | hx
        · have hlt : (m : ℕ) < k₁ j + 1 := hk.2.1.symm ▸ m.2
          refine Or.inl ⟨hx, ⟨m, hlt⟩, ?_⟩
          have e : g₁ j ⟨m, hlt⟩ = m := Fin.ext (hk.2.2.2.2.2.1 _)
          rw [← (hI j).1]
          change (I j).a (g₁ j _) _ ≤ _ ∧ _ ≤ (I j).b (g₁ j _) _
          rw [e]
          exact ⟨ha, hb⟩
        · have hlt : (m : ℕ) < k₂ j + 1 := hk.2.2.1.symm ▸ m.2
          refine Or.inr ⟨hx, ⟨m, hlt⟩, ?_⟩
          have e : g₂ j ⟨m, hlt⟩ = m := Fin.ext (hk.2.2.2.2.2.2 _)
          rw [← (hI j).2]
          change (I j).a (g₂ j _) _ ≤ _ ∧ _ ≤ (I j).b (g₂ j _) _
          rw [e]
          exact ⟨ha, hb⟩
  -- the parts of the glued family
  have p₁ : (σ₁.M ∪ σ₂.M) ∩ Prod.snd ⁻¹' boxFamily σ₁.I = σ₁.M := by
    rw [Set.union_inter_distrib_right, ← hM]
    refine (Set.union_subset Set.inter_subset_left Set.inter_subset_left).antisymm fun x hx => ?_
    exact Or.inl ⟨hx, σ₁.subset_box x hx⟩
  have p₂ : (σ₁.M ∪ σ₂.M) ∩ Prod.snd ⁻¹' boxFamily σ₂.I = σ₂.M := by
    rw [Set.union_inter_distrib_right, hM]
    refine (Set.union_subset Set.inter_subset_left Set.inter_subset_left).antisymm fun x hx => ?_
    exact Or.inr ⟨hx, σ₂.subset_box x hx⟩
  refine ⟨σ, ⟨PBordSimplex.ext ?_ ?_, PBordSimplex.ext ?_ ?_⟩, fun τ hτ => ?_⟩
  · change (fun j => (σ.I j).reindex (g₁ j)) = _
    rw [hσI, h₁]
  · change σ.M ∩ Prod.snd ⁻¹' boxFamily (fun j => (σ.I j).reindex (g₁ j)) = _
    rw [hσI, h₁, hσM, p₁]
  · change (fun j => (σ.I j).reindex (g₂ j)) = _
    rw [hσI, h₂]
  · change σ.M ∩ Prod.snd ⁻¹' boxFamily (fun j => (σ.I j).reindex (g₂ j)) = _
    rw [hσI, h₂, hσM, p₂]
  · have hτI : τ.I = I := funext fun j => huniq j _
      ⟨congrFun (congrArg PBordSimplex.I hτ.1) j, congrFun (congrArg PBordSimplex.I hτ.2) j⟩
    have q₁ : τ.M ∩ Prod.snd ⁻¹' boxFamily (fun j => (τ.I j).reindex (g₁ j)) = σ₁.M :=
      congrArg PBordSimplex.M hτ.1
    have q₂ : τ.M ∩ Prod.snd ⁻¹' boxFamily (fun j => (τ.I j).reindex (g₂ j)) = σ₂.M :=
      congrArg PBordSimplex.M hτ.2
    rw [hτI, h₁] at q₁
    rw [hτI, h₂] at q₂
    have hb : ∀ x ∈ τ.M, x.2 ∈ boxFamily σ₁.I ∪ boxFamily σ₂.I := fun x hx =>
      hcover (hτI ▸ τ.subset_box x hx)
    refine PBordSimplex.ext (hτI.trans hσI.symm) ?_
    rw [hσM, ← q₁, ← q₂, ← Set.inter_union_distrib_left]
    exact (Set.inter_eq_left.2 hb).symm

end AdditionalLemmas.PBordSegal
