import Canon.CobordismLow.Structured.Proofs.Tower.RobustAll
import Canon.CobordismProgram.Strata.Proofs.Excision.Margin
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Thin members trimmed enough are in the tower with admissible cuts

At a single parameter let the times, on each line, of the points that are critical or fail the
condition over cuts have empty interior.  Then meshes of cuts avoiding these times are regular and
admissible, and a member whose pieces over small boxes lie in the first member of the tower with
admissible cuts is, trimmed enough, in the last one.

## Main definitions

* `CobordismProgram.Excision.IsThinFor S σ s lo hi`: thinness for a side condition.

## Main results

* `CobordismProgram.Excision.isTrimmable_sideTower`.
* `CobordismProgram.Excision.IsThinFor.of_finite`: thinness from finitely many failing points.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord)

noncomputable section

namespace CobordismProgram.Excision

open CobordismLow
open CobordismLow.Cuts (CutChain slotKey slotLo slotHi)

variable {n m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory} {D : FieldType n} (S : Side D)

/-- On each line in a box the times of the points which are critical or fail the condition over
cuts have empty interior. -/
def IsThinFor (σ : StructuredFamily (fieldStructure D) m k a) (s : TopologicalSimplex a.len)
    (lo hi : Fin n → ℝ) : Prop :=
  ∀ (i : Fin n) (v : Fin n → ℝ), interior ((fun e : Ambient n ↦ e.2 i) ''
    {e | e ∈ Generic.memberOver σ.family s lo hi ∧ (∀ j, i < j → e.2 j = v j) ∧
      ∃ he : (e, s) ∈ σ.family.total,
        ¬(SurjectsOntoTimesFrom (verticalTangent σ.family.total (e, s)) i ∧
          S.overCut i σ ⟨(e, s), he⟩)}) = ∅

variable {S} in
/-- A thin member with finitely many points failing the condition over cuts is thin for it. -/
theorem IsThinFor.of_finite {σ : StructuredFamily (fieldStructure D) m k a}
    {s : TopologicalSimplex a.len} {lo hi : Fin n → ℝ}
    (hthin : Generic.IsThinOver σ.family s lo hi)
    (hfin : ∀ i, {e | e ∈ Generic.memberOver σ.family s lo hi ∧
      ∃ he : (e, s) ∈ σ.family.total, ¬S.overCut i σ ⟨(e, s), he⟩}.Finite) :
    IsThinFor S σ s lo hi := by
  intro i v
  refine subset_empty_iff.1 ((interior_mono (t := (fun e : Ambient n ↦ e.2 i) ''
      {e | e ∈ Generic.memberOver σ.family s lo hi ∧
        ∃ he : (e, s) ∈ σ.family.total, ¬S.overCut i σ ⟨(e, s), he⟩} ∪
      (fun e : Ambient n ↦ e.2 i) '' {e | e ∈ Generic.memberOver σ.family s lo hi ∧
        (∀ j, i < j → e.2 j = v j) ∧
          ¬SurjectsOntoTimesFrom (verticalTangent σ.family.total (e, s)) i}) ?_).trans ?_)
  · rintro _ ⟨e, ⟨hm, hv, he, hne⟩, rfl⟩
    by_cases hs : SurjectsOntoTimesFrom (verticalTangent σ.family.total (e, s)) i
    · exact Or.inl ⟨e, ⟨hm, he, fun h ↦ hne ⟨hs, h⟩⟩, rfl⟩
    · exact Or.inr ⟨e, ⟨hm, hv, hs⟩, rfl⟩
  · rw [interior_union_isClosed_of_interior_empty ((hfin i).image _).isClosed
      (hthin.interior_critical i v)]
    exact (interior_eq_empty_iff_dense_compl.2 (((hfin i).image _).countable.dense_compl ℝ)).subset

variable {S}

/-- Regular admissible cuts at most `w` apart carry pieces in small boxes over to the pieces of
the stage. -/
theorem containsPieces_sideStage [Subsingleton (TopologicalSimplex a.len)]
    {Y : Local.Sub (Opens.fieldBord D)} {i : Fin n}
    {σ : StructuredFamily (fieldStructure D) m k a} {L H : Fin n → ℝ} {C : CutChain}
    (hp : Cuts.IsPlacedChain (σ.family.intervals i) C)
    (hreg : ∀ c ∈ C.cuts, ∀ p : σ.family.total, p.1.1.2 i ∈ Icc (c.1 : ℝ) c.2 →
      (∀ j, i < j → p.1.1.2 j ∈ Icc (L j) (H j)) →
        SurjectsOntoTimesFrom (verticalTangent σ.family.total p.1) i ∧ S.overCut i σ p)
    {w : ℝ} (hspan : ∀ u v : Cuts.Slot (σ.family.intervals i) C, slotKey u ≤ slotKey v →
      (∀ c : ↥(Cuts.insideCuts (σ.family.intervals i) C),
        ¬(slotKey u < slotKey (.inr c : Cuts.Slot (σ.family.intervals i) C) ∧
          slotKey (.inr c : Cuts.Slot (σ.family.intervals i) C) < slotKey v)) →
      ∀ s, slotHi v s - slotLo u s ≤ w)
    (hY : ∀ L' H' : Fin n → ℝ, (∀ j, i < j → L' j = L j ∧ H' j = H j) → H' i - L' i ≤ w →
      Tower.ContainsPieces Y i σ L' H') :
    Tower.ContainsPieces (sideStage S Y i) ((i : ℕ) + 1) σ L H := by
  intro d' L' τ c hτ hbox
  let P : Cuts.SpanCondition a.len := fun lo hi ↦
    ∀ {d'' : Local.Index n} {L'' : SimplexCategoryᵒᵖ} (ρ : ((Opens.fieldBord D).obj d'').obj L'')
      (c' : C(TopologicalSimplex L''.unop.len, TopologicalSimplex a.len)),
      Stage.IsPiece i σ (ρ : StructuredFamily (fieldStructure D) _ _ _) c' →
        (∀ s, lo (c' s) ≤ ((StructuredFamily.family
              (ρ : StructuredFamily (fieldStructure D) _ _ _)).intervals i).lo 0 s ∧
          ((StructuredFamily.family (ρ : StructuredFamily (fieldStructure D) _ _ _)).intervals
              i).hi (Fin.last _) s ≤ hi (c' s)) →
        Tower.InBox ((i : ℕ) + 1) (ρ : StructuredFamily (fieldStructure D) _ _ _) L H → Y.Mem ρ
  have hfine : Cuts.IsFine P (σ.family.intervals i) C := by
    intro u v huv hb d'' L'' ρ c' hρ hs hρbox
    let s₀ : TopologicalSimplex a.len := stdSimplex.vertex 0
    refine hY (Function.update L i (slotLo u s₀)) (Function.update H i (slotHi v s₀))
      (fun j hj ↦ by simp [Function.update_of_ne hj.ne'])
      (by simpa using hspan u v huv hb s₀) ρ c' hρ fun j hj s ↦ ?_
    rcases eq_or_ne j i with rfl | hne
    · simpa [Subsingleton.elim (c' s) s₀] using hs s
    · have hlt : (i : ℕ) < j := lt_of_le_of_ne hj fun e ↦ hne (Fin.ext e.symm)
      simpa [Function.update_of_ne hne] using hρbox j hlt s
  obtain ⟨θ, hθ⟩ := hτ.pullback i (Nat.lt_succ_self _)
  let τ' : StructuredFamily (fieldStructure D) _ _ _ := τ
  have hgood : ∀ q ∈ C.cuts, ∀ p : τ'.family.total, p.1.1.2 i ∈ Icc (q.1 : ℝ) q.2 →
      SurjectsOntoTimesFrom (verticalTangent τ'.family.total p.1) i ∧ S.overCut i τ' p := by
    intro q hq p hpq
    have ht := τ'.family.isBordismFamily_total.mem_box p.1 p.2
    obtain ⟨h₁, h₂⟩ := hreg q hq ⟨_, hτ.mem_total p.1 p.2⟩ hpq fun j hj ↦
      ⟨(hbox j hj p.1.2).1.trans (ht j).1.le, (ht j).2.le.trans (hbox j hj p.1.2).2⟩
    rw [hτ.verticalTangent_eq p.2]
    exact ⟨h₁, ((S.isPointProperty_overCut i).congr (Tower.isAlikeAt_of_isPiece hτ p)).2 h₂⟩
  refine Local.le_locallyMarked (sidedMarking S Y i) (Stage.fieldPullbacks D) sidedMarking_pull
    (S := C) ⟨⟨fun q hq ↦ hθ.isPlaced (hp q hq), fun q hq p hpτ hpq ↦
      (hgood q hq ⟨p, hpτ⟩ hpq).1, hθ.isFine (fun lo hi hP d'' L'' ρ c' hρ hs ↦ ?_) hp hfine⟩,
      fun q hq p hpq ↦ (hgood q hq p hpq).2⟩
  exact hP ρ (c.comp c') ((hτ.mono (Nat.le_succ _)).trans hρ) hs fun j hj s ↦
    ⟨(hbox j hj (c' s)).1.trans (hρ.span j s).1, (hρ.span j s).2.trans (hbox j hj (c' s)).2⟩

/-- Meshes of regular admissible cuts carry pieces in small boxes up the tower. -/
theorem containsPieces_sideTower [Subsingleton (TopologicalSimplex a.len)]
    {Y : Local.Sub (Opens.fieldBord D)} {σ : StructuredFamily (fieldStructure D) m k a} {X : Type*}
    {t : X → Fin n → ℝ} {C : Fin n → Set X} {δ : Fin (n + 1) → ℝ} (hδ : ∀ j, 0 < δ j)
    (hanti : Antitone δ)
    (hreg : ∀ (i : Fin n) (p : σ.family.total),
      ¬(SurjectsOntoTimesFrom (verticalTangent σ.family.total p.1) i ∧ S.overCut i σ p) →
        ∃ x ∈ C i, t x = p.1.1.2)
    (hgaps : ∀ (i : Fin n) (L H : Fin n → ℝ), (∀ j, i < j → H j - L j ≤ δ i.succ) →
      Tower.HasRegularGaps t (C i) i L H (δ i.castSucc / (4 * ((k i : ℝ) + 2))))
    (hwidth : ∀ i j s, (σ.family.intervals i).hi j s - (σ.family.intervals i).lo j s ≤
      δ i.castSucc / (4 * ((k i : ℝ) + 2)))
    (h₀ : ∀ L H : Fin n → ℝ, (∀ i, H i - L i ≤ δ 0) → Tower.ContainsPieces Y 0 σ L H)
    (j : ℕ) (hj : j ≤ n) (L H : Fin n → ℝ)
    (hLH : ∀ i : Fin n, j ≤ (i : ℕ) → H i - L i ≤ δ ⟨j, Nat.lt_succ_of_le hj⟩) :
    Tower.ContainsPieces (sideTower S Y j) j σ L H := by
  induction j generalizing L H with
  | zero => exact h₀ L H fun i ↦ hLH i (Nat.zero_le _)
  | succ j ih =>
    let i : Fin n := ⟨j, hj⟩
    rw [sideTower_succ hj]
    obtain ⟨C', hC, hCreg, hCspan⟩ := Tower.exists_chain (hgaps i L H fun i' hi' ↦ hLH i' hi')
      (div_pos (hδ _) (by positivity)) (σ.family.intervals i) (hwidth i)
    intro d' L'' τ c hτ hbox
    refine containsPieces_sideStage (L := L) (H := H) (i := i) hC
      (fun q hq p hpi hpbox ↦ ?_) hCspan
      (fun L' H' hL hw {d'} {L''} ↦ ih (Nat.le_of_succ_le hj) L' H' fun i' hi' ↦ ?_) τ c hτ hbox
    · by_contra hns
      obtain ⟨x, hx, hxt⟩ := hreg i p hns
      exact hCreg q hq x hx (by rwa [hxt]) (by rwa [hxt])
    · rcases eq_or_ne i' i with rfl | hne
      · refine hw.trans (le_of_eq ?_)
        field_simp
        rfl
      · have hlt : i < i' := lt_of_le_of_ne hi' hne.symm
        rw [(hL i' hlt).1, (hL i' hlt).2]
        exact (hLH i' hlt).trans (hanti (Nat.le_succ j :
          (⟨j, _⟩ : Fin (n + 1)) ≤ ⟨j + 1, Nat.lt_succ_of_le hj⟩))

/-- A member at a single parameter with the side condition, thin for it over its box trimmed by
one half and with its pieces over small boxes there in the first member, trimmed enough is in the
last member of the tower with admissible cuts and has the side condition. -/
theorem isTrimmable_sideTower {Y : Local.Sub (Opens.fieldBord D)} {d : Local.Index n}
    (y : ((Opens.fieldBord D).obj d) _⦋0⦌) (hy : (sideSub S).Mem y) {lo hi : Fin n → ℝ}
    (hlo : lo = fun j ↦ (Tower.trimGrid (Tower.halfScale 0) (StructuredFamily.family
      (y : StructuredFamily (fieldStructure D) _ _ _)).intervals j).lo 0 (stdSimplex.vertex 0))
    (hhi : hi = fun j ↦ (Tower.trimGrid (Tower.halfScale 0) (StructuredFamily.family
      (y : StructuredFamily (fieldStructure D) _ _ _)).intervals j).hi (Fin.last _)
        (stdSimplex.vertex 0))
    (hthin : IsThinFor S (y : StructuredFamily (fieldStructure D) _ _ _)
      (stdSimplex.vertex 0) lo hi)
    (hsmall : ∃ δ > 0, ∀ L H : Fin n → ℝ, (∀ i, H i - L i ≤ δ) → lo ≤ L → H ≤ hi →
      Tower.ContainsPieces Y 0 (y : StructuredFamily (fieldStructure D) _ _ _) L H) :
    Tower.IsTrimmable (Local.Sub.inter (sideTower S Y n) (sideSub S)) y := by
  have hsub : Subsingleton (TopologicalSimplex (⦋0⦌ : SimplexCategory).len) :=
    inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
  let y' : StructuredFamily (fieldStructure D) _ _ ⦋0⦌ := y
  let s₀ : TopologicalSimplex (⦋0⦌ : SimplexCategory).len := stdSimplex.vertex 0
  subst hlo hhi
  let Lo : Fin n → ℝ := fun j ↦ (Tower.trimGrid (Tower.halfScale 0) y'.family.intervals j).lo 0 s₀
  let Hi : Fin n → ℝ := fun j ↦
    (Tower.trimGrid (Tower.halfScale 0) y'.family.intervals j).hi (Fin.last _) s₀
  let T := Generic.memberOver y'.family s₀ Lo Hi
  have : CompactSpace ↥T := isCompact_iff_compactSpace.1 <|
    Tower.isCompact_memberOver y'.family s₀ (Tower.halfScale 0)
      fun _ ↦ show (1 / 2 : ℝ) < 1 by norm_num
  let t : ↥T → Fin n → ℝ := fun e ↦ e.1.2
  let pt : ↥T → y'.family.total := fun e ↦ ⟨(e.1, s₀), e.2.1⟩
  have hpt : Continuous pt := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  let C : Fin n → Set ↥T := fun j ↦
    {e | ¬(SurjectsOntoTimesFrom (verticalTangent y'.family.total (e.1, s₀)) j ∧
      S.overCut j y' (pt e))}
  have hC : ∀ j, IsClosed (C j) := fun j ↦ isOpen_compl_iff.1 <| isOpen_iff_mem_nhds.2 fun e he ↦ by
    obtain ⟨h₁, h₂⟩ := not_not.1 he
    have hev := (continuous_subtype_val.prodMk continuous_const).continuousAt.eventually
      (Tower.eventually_surjectsOntoTimesFrom y'.family.isBordismFamily_total e.2.1 h₁)
    filter_upwards [hev, (((S.isPointProperty_overCut j).isOpen y').preimage hpt).mem_nhds h₂]
      with e' he' he''
    exact not_not.2 ⟨he' e'.2.1, he''⟩
  have hCi : ∀ (j : Fin n) (v : Fin n → ℝ),
      interior ((fun e ↦ t e j) '' (C j ∩ {e | ∀ i, j < i → t e i = v i})) = ∅ := fun j v ↦ by
    refine subset_empty_iff.1 ?_
    rw [← hthin j v]
    refine interior_mono ?_
    rintro _ ⟨e, ⟨hec, he⟩, rfl⟩
    exact ⟨e.1, ⟨e.2, he, e.2.1, hec⟩, rfl⟩
  obtain ⟨δ₀, hδ₀, hY⟩ := hsmall
  obtain ⟨δ, hδ, hanti, hzero, hgaps⟩ := Tower.exists_mesh (t := t) continuous_subtype_val.snd hC
    hCi (K := fun j ↦ 4 * (((d.2.unop j).len : ℝ) + 2)) (fun j ↦ by positivity) hδ₀
  obtain ⟨c, hc, hhalf, hwidth⟩ := Tower.exists_scale_le (a := ⦋0⦌) y'.family.intervals
    (d := fun j ↦ δ j.castSucc / (4 * (((d.2.unop j).len : ℝ) + 2)))
    fun j ↦ div_pos (hδ _) (by positivity)
  refine ⟨c, hc, ?_, isTrimClosed_sideSub S (L := op ⦋0⦌) (Tower.Scale.const 0 c hc) hy⟩
  let σ : StructuredFamily (fieldStructure D) _ _ ⦋0⦌ := Tower.trim (Tower.Scale.const 0 c hc) y'
  have hpiece : Stage.IsPiece 0 y' σ (ContinuousMap.id _) := Tower.isPiece_trim _ _
  have hbox : ∀ j s, Lo j ≤ (σ.family.intervals j).lo 0 s ∧
      (σ.family.intervals j).hi (Fin.last _) s ≤ Hi j := fun j s ↦ by
    obtain rfl := Subsingleton.elim s s₀
    constructor
    · change (1 + (1 / 2 : ℝ)) / 2 * (y'.family.intervals j).lo 0 s₀ +
          (1 - (1 / 2 : ℝ)) / 2 * (y'.family.intervals j).hi 0 s₀ ≤
        (1 + c) / 2 * (y'.family.intervals j).lo 0 s₀ +
          (1 - c) / 2 * (y'.family.intervals j).hi 0 s₀
      nlinarith [(y'.family.intervals j).lo_lt_hi 0 s₀]
    · change (1 - c) / 2 * (y'.family.intervals j).lo (Fin.last _) s₀ +
          (1 + c) / 2 * (y'.family.intervals j).hi (Fin.last _) s₀ ≤
        (1 - (1 / 2 : ℝ)) / 2 * (y'.family.intervals j).lo (Fin.last _) s₀ +
          (1 + (1 / 2 : ℝ)) / 2 * (y'.family.intervals j).hi (Fin.last _) s₀
      nlinarith [(y'.family.intervals j).lo_lt_hi (Fin.last _) s₀]
  have hmemT : ∀ p ∈ σ.family.total, p.1 ∈ T := fun p hp ↦ by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
    have hb := (Tower.mem_trim_part_iff.1 hβ).1
    obtain ⟨e, s⟩ := p
    obtain rfl := Subsingleton.elim s s₀
    exact ⟨hpiece.mem_total _ hp, fun j ↦ (hbox j s₀).1.trans (hb j).1.le,
      fun j ↦ (hb j).2.le.trans (hbox j s₀).2⟩
  refine containsPieces_sideTower (a := ⦋0⦌) (σ := σ) (t := t) (C := C) hδ hanti
    (fun i p hns ↦ ⟨⟨p.1.1, hmemT p.1 p.2⟩, fun hgood ↦ hns ?_, rfl⟩) hgaps hwidth
    (fun L H hLH {d'} {L'} τ c' hτ hτbox ↦ hY (L ⊔ Lo) (H ⊓ Hi) (fun i ↦ ?_)
      le_sup_right inf_le_right τ _
      (hpiece.trans hτ) fun j hj s ↦ ?_)
    n le_rfl (fun _ ↦ 0) (fun _ ↦ 0) (fun i hi ↦ absurd i.2 (not_lt.2 hi)) (d' := d)
    (L' := op ⦋0⦌) σ (ContinuousMap.id _) (Stage.IsPiece.refl _ _)
    fun i hi ↦ absurd i.2 (not_lt.2 hi)
  · obtain ⟨h₁, h₂⟩ := hgood
    rw [hpiece.verticalTangent_eq p.2]
    refine ⟨by simpa [Subsingleton.elim p.1.2 s₀] using h₁,
      ((S.isPointProperty_overCut i).congr (Tower.isAlikeAt_of_isPiece hpiece p)).2 ?_⟩
    have e : pt ⟨p.1.1, hmemT p.1 p.2⟩ = ⟨(p.1.1, ContinuousMap.id _ p.1.2),
        hpiece.mem_total p.1 p.2⟩ :=
      Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
    rwa [e] at h₂
  · have h₁ := hLH i
    rw [hzero] at h₁
    have h₂ : L i ≤ (L ⊔ Lo) i := le_sup_left
    have h₃ : (H ⊓ Hi) i ≤ H i := inf_le_left
    linarith
  · exact ⟨sup_le (hτbox j hj s).1 ((hbox j (c' s)).1.trans (hτ.span j s).1),
      le_inf (hτbox j hj s).2 ((hτ.span j s).2.trans (hbox j (c' s)).2)⟩

end CobordismProgram.Excision
