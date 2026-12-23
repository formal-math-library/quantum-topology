import Canon.CobordismLow.Structured.Proofs.Assembly.Compact
import Canon.CobordismLow.Structured.Proofs.Generic.Thin
import Canon.CobordismLow.Structured.Proofs.Opens.LocallySmall
import Canon.CobordismLow.Structured.Proofs.Stage.Tower
import Canon.CobordismLow.Structured.Proofs.Tower.Mesh
import Canon.CobordismLow.Structured.Proofs.Tower.Open
import Canon.CobordismLow.Structured.Proofs.Tower.Robust

/-!
# A thin member trimmed enough is in the last stage

At a single parameter let a member be thin over the closed box of its grid trimmed by one half,
and let its pieces over small boxes there be in a subdiagram, as those of the locally small
families are for two open properties which cover the values.  Meshes of cuts for that box do not
depend on a smaller scale of trimming.  So trimmed until all intervals are shorter than the spacing
of the cuts, the member gets in each direction cuts off its intervals and at most a mesh apart, and
over the boxes so cut it is in the subdiagram: it is in the last stage over it.

## Main definitions

* `CobordismLow.Tower.ContainsPieces Y i σ L H`: all pieces inside a box are in a subdiagram.

## Main results

* `CobordismLow.Tower.exists_trim_mem_stageTower_of_small`: over any subdiagram.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Stage (IsPiece nextStage stageTower)
open CobordismLow.Cuts (CutChain slotKey slotLo slotHi)

noncomputable section

namespace CobordismLow.Tower

variable {n m m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory} {D : FieldType n}

/-- The whole spans in the directions from `i` on lie in a box. -/
def InBox (i : ℕ) (τ : StructuredFamily (fieldStructure D) m k a) (L H : Fin n → ℝ) : Prop :=
  ∀ j : Fin n, i ≤ (j : ℕ) → ∀ s, L j ≤ (τ.family.intervals j).lo 0 s ∧
    (τ.family.intervals j).hi (Fin.last _) s ≤ H j

/-- All pieces from `i` on whose spans lie in the box are in the subdiagram. -/
def ContainsPieces (Y : Local.Sub (fieldBord D)) (i : ℕ)
    (σ : StructuredFamily (fieldStructure D) m k a) (L H : Fin n → ℝ) : Prop :=
  ∀ {d' : Local.Index n} {L' : SimplexCategoryᵒᵖ} (τ : ((fieldBord D).obj d').obj L')
    (c : C(Canon.TopologicalSimplex L'.unop.len, Canon.TopologicalSimplex a.len)),
    IsPiece i σ (τ : StructuredFamily (fieldStructure D) _ _ _) c →
      InBox i (τ : StructuredFamily (fieldStructure D) _ _ _) L H → Y.Mem τ

/-- Cuts which are regular in a box and at most `w` apart carry pieces in small boxes over to the
pieces of the next stage. -/
theorem containsPieces_nextStage [Subsingleton (Canon.TopologicalSimplex a.len)]
    {Y : Local.Sub (fieldBord D)} {i : Fin n} {σ : StructuredFamily (fieldStructure D) m k a}
    {L H : Fin n → ℝ} {S : CutChain} (hp : Cuts.IsPlacedChain (σ.family.intervals i) S)
    (hreg : ∀ c ∈ S.cuts, ∀ p ∈ σ.family.total, p.1.2 i ∈ Icc (c.1 : ℝ) c.2 →
      (∀ j, i < j → p.1.2 j ∈ Icc (L j) (H j)) →
        SurjectsOntoTimesFrom (verticalTangent σ.family.total p) i)
    {w : ℝ} (hspan : ∀ u v : Cuts.Slot (σ.family.intervals i) S, slotKey u ≤ slotKey v →
      (∀ c : ↥(Cuts.insideCuts (σ.family.intervals i) S),
        ¬(slotKey u < slotKey (.inr c : Cuts.Slot (σ.family.intervals i) S) ∧
          slotKey (.inr c : Cuts.Slot (σ.family.intervals i) S) < slotKey v)) →
      ∀ s, slotHi v s - slotLo u s ≤ w)
    (hY : ∀ L' H' : Fin n → ℝ, (∀ j, i < j → L' j = L j ∧ H' j = H j) → H' i - L' i ≤ w →
      ContainsPieces Y i σ L' H') :
    ContainsPieces (nextStage Y i) ((i : ℕ) + 1) σ L H := by
  intro d' L' τ c hτ hbox
  let P : Cuts.SpanCondition a.len := fun lo hi ↦
    ∀ {d'' : Local.Index n} {L'' : SimplexCategoryᵒᵖ} (ρ : ((fieldBord D).obj d'').obj L'')
      (c' : C(Canon.TopologicalSimplex L''.unop.len, Canon.TopologicalSimplex a.len)),
      IsPiece i σ (ρ : StructuredFamily (fieldStructure D) _ _ _) c' →
        (∀ s, lo (c' s) ≤ ((StructuredFamily.family
              (ρ : StructuredFamily (fieldStructure D) _ _ _)).intervals i).lo 0 s ∧
          ((StructuredFamily.family (ρ : StructuredFamily (fieldStructure D) _ _ _)).intervals
              i).hi (Fin.last _) s ≤ hi (c' s)) →
        InBox ((i : ℕ) + 1) (ρ : StructuredFamily (fieldStructure D) _ _ _) L H → Y.Mem ρ
  have hfine : Cuts.IsFine P (σ.family.intervals i) S := by
    intro u v huv hb d'' L'' ρ c' hρ hs hρbox
    let s₀ : Canon.TopologicalSimplex a.len := stdSimplex.vertex 0
    refine hY (Function.update L i (slotLo u s₀)) (Function.update H i (slotHi v s₀))
      (fun j hj ↦ by simp [Function.update_of_ne hj.ne'])
      (by simpa using hspan u v huv hb s₀) ρ c' hρ fun j hj s ↦ ?_
    rcases eq_or_ne j i with rfl | hne
    · simpa [Subsingleton.elim (c' s) s₀] using hs s
    · have hlt : (i : ℕ) < j := lt_of_le_of_ne hj fun e ↦ hne (Fin.ext e.symm)
      simpa [Function.update_of_ne hne] using hρbox j hlt s
  obtain ⟨θ, hθ⟩ := hτ.pullback i (Nat.lt_succ_self _)
  refine Local.le_locallyMarked (Stage.validMarking Y i) (Stage.fieldPullbacks D)
    Stage.validMarking_pull (S := S) ⟨fun q hq ↦ hθ.isPlaced (hp q hq), fun q hq p hpτ hpq ↦ ?_,
      hθ.isFine (fun lo hi hP d'' L'' ρ c' hρ hs ↦ ?_) hp hfine⟩
  · obtain ⟨β, hβ⟩ := mem_iUnion.1 hpτ
    have ht := ((StructuredFamily.family
      (τ : StructuredFamily (fieldStructure D) _ _ _)).isBordismFamily β).mem_box p hβ
    rw [hτ.verticalTangent_eq hpτ]
    exact hreg q hq _ (hτ.mem_total p hpτ) hpq fun j hj ↦
      ⟨(hbox j hj p.2).1.trans (ht j).1.le, (ht j).2.le.trans (hbox j hj p.2).2⟩
  · exact hP ρ (c.comp c') ((hτ.mono (Nat.le_succ _)).trans hρ) hs fun j hj s ↦
      ⟨(hbox j hj (c' s)).1.trans (hρ.span j s).1, (hρ.span j s).2.trans (hbox j hj (c' s)).2⟩

/-- Regular gaps give a placed chain of cuts at most `4 (k + 2) d` apart among intervals of width
at most `d`. -/
theorem exists_chain {X : Type*} {t : X → Fin n → ℝ} {C : Set X} {i : Fin n} {L H : Fin n → ℝ}
    {d : ℝ} (h : HasRegularGaps t C i L H d) (hd : 0 < d) {q l : ℕ}
    [Subsingleton (Canon.TopologicalSimplex l)] (I : IntervalFamily q l)
    (hw : ∀ j s, I.hi j s - I.lo j s ≤ d) :
    ∃ S : CutChain, Cuts.IsPlacedChain I S ∧
      (∀ c ∈ S.cuts, ∀ x ∈ C, t x i ∈ Icc (c.1 : ℝ) c.2 →
        ¬ ∀ j, i < j → t x j ∈ Icc (L j) (H j)) ∧
      ∀ u v : Cuts.Slot I S, slotKey u ≤ slotKey v →
        (∀ c : ↥(Cuts.insideCuts I S), ¬(slotKey u < slotKey (.inr c : Cuts.Slot I S) ∧
          slotKey (.inr c : Cuts.Slot I S) < slotKey v)) →
        ∀ s, slotHi v s - slotLo u s ≤ 4 * ((q : ℝ) + 2) * d := by
  classical
  let s₀ : Canon.TopologicalSimplex l := stdSimplex.vertex 0
  let F : Set ℝ := ⋃ j, Icc (I.lo j s₀) (I.hi j s₀)
  obtain ⟨S₀, w, hw0, hS₀, -, hex⟩ :=
    exists_spaced_cuts h hd (I.lo 0 s₀) (I.hi (Fin.last _) s₀) F
  let S : CutChain :=
    { cuts := S₀.image fun x ↦ (x, x + w)
      lt := fun c hc ↦ by
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hc
        exact lt_add_of_pos_right x hw0
      chain := fun c hc c' hc' _ ↦ by
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc)
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc')
        rcases le_total x y with e | e
        · exact Or.inl ⟨e, add_le_add e le_rfl⟩
        · exact Or.inr ⟨e, add_le_add e le_rfl⟩ }
  have hcut : ∀ c ∈ S.cuts, ∃ x ∈ S₀, c = (x, x + w) := fun c hc ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨x, hx, rfl⟩
  have hplaced : Cuts.IsPlacedChain I S := fun c hc ↦ by
    obtain ⟨x, hx, rfl⟩ := hcut c hc
    refine Cuts.IsPlaced.of_pointwise (S.lt _ hc) fun j s ↦ ?_
    rw [Subsingleton.elim s s₀]
    obtain ⟨-, -, hdis, -⟩ := hS₀ x hx
    have hno : ∀ y : ℝ, (x : ℝ) ≤ y → y ≤ (x : ℝ) + w →
        ¬(I.lo j s₀ ≤ y ∧ y ≤ I.hi j s₀) := fun y h₁ h₂ h₃ ↦
      Set.disjoint_left.1 hdis ⟨h₁, h₂⟩ (mem_iUnion.2 ⟨j, h₃⟩)
    have hw0' : (0 : ℝ) < w := by exact_mod_cast hw0
    push_cast
    by_cases hhi : I.hi j s₀ ≤ x
    · exact Or.inl hhi
    push Not at hhi
    refine Or.inr ⟨le_of_not_gt fun hlo ↦ hno x le_rfl (by linarith) ⟨hlo.le, hhi.le⟩, ?_⟩
    exact le_of_not_gt fun hlt ↦ hno _ hhi.le hlt.le ⟨(I.lo_lt_hi j s₀).le, le_rfl⟩
  refine ⟨S, hplaced, fun c hc y hy hyi ↦ ?_, fun u v huv hb s ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hcut c hc
    obtain ⟨-, -, -, hr⟩ := hS₀ x hx
    exact hr y hy (by simpa using hyi)
  rw [Subsingleton.elim s s₀]
  by_contra hlt
  push Not at hlt
  have hu0 := (hplaced.slot_le (Cuts.slotKey_inl_zero_le u) s₀).1
  have hv1 := (hplaced.slot_le (Cuts.slotKey_le_inl_last v) s₀).2
  have hmeet : ∀ e : Fin (q + 2), ∃ j : Fin (q + 1), ∃ y : ℝ,
      y ∈ Icc (slotLo u s₀ + 4 * d * (e : ℕ)) (slotLo u s₀ + 4 * d * (e : ℕ) + 2 * d) ∧
        y ∈ Icc (I.lo j s₀) (I.hi j s₀) := by
    intro e
    by_contra hno
    push Not at hno
    have he : ((e : ℕ) : ℝ) + 1 ≤ (q : ℝ) + 2 := by exact_mod_cast e.2
    have he' : 4 * d * (((e : ℕ) : ℝ) + 1) ≤ 4 * d * ((q : ℝ) + 2) :=
      mul_le_mul_of_nonneg_left he (by linarith)
    have he0 : 0 ≤ 4 * d * ((e : ℕ) : ℝ) := by positivity
    change slotHi (.inl (Fin.last _)) s₀ ≥ _ at hv1
    change I.lo 0 s₀ ≤ _ at hu0
    obtain ⟨x, hx, hx₁, hx₂⟩ := hex (slotLo u s₀ + 4 * d * (e : ℕ)) (by linarith)
      (by
        change slotHi v s₀ ≤ I.hi (Fin.last _) s₀ at hv1
        linarith)
      (Set.disjoint_left.2 fun y hy hyF ↦ by
        obtain ⟨j, hj⟩ := mem_iUnion.1 hyF
        exact hno j y hy hj)
    have hc : (x, x + w) ∈ S.cuts := Finset.mem_image_of_mem _ hx
    change slotHi v s₀ ≤ I.hi (Fin.last _) s₀ at hv1
    have hin : (x, x + w) ∈ Cuts.insideCuts I S := Cuts.mem_insideCuts.2 ⟨hc, fun hf ↦ by
      have := (hf s₀).1
      linarith, by
      by_contra hf
      have := ((hplaced _ hc).le_of_not_first hf s₀).2
      push_cast at this
      linarith⟩
    refine hb ⟨_, hin⟩ ⟨lt_of_not_ge fun hle ↦ ?_, lt_of_not_ge fun hle ↦ ?_⟩
    · have : (x : ℝ) ≤ slotLo u s₀ := (hplaced.slot_le hle s₀).1
      linarith
    · have : slotHi v s₀ ≤ ((x + w : ℚ) : ℝ) := (hplaced.slot_le hle s₀).2
      push_cast at this
      linarith
  choose J y hyI hyJ using hmeet
  obtain ⟨e, e', hne, hee⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt J (by simp)
  have key : ∀ e e' : Fin (q + 2), J e = J e' → e < e' → False := fun e e' hJ hlt' ↦ by
    have he : ((e : ℕ) : ℝ) + 1 ≤ (e' : ℕ) := by exact_mod_cast Fin.lt_def.1 hlt'
    have he' : 4 * d * (((e : ℕ) : ℝ) + 1) ≤ 4 * d * ((e' : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left he (by linarith)
    have h₁ := hyJ e
    rw [hJ] at h₁
    linarith [(hyI e).2, (hyI e').1, h₁.1, (hyJ e').2, hw (J e') s₀]
  rcases lt_or_gt_of_ne hne with e₁ | e₁
  exacts [key _ _ hee e₁, key _ _ hee.symm e₁]

/-- The member at a single parameter over a closed box inside the open box is compact. -/
theorem isCompact_memberOver [Subsingleton (Canon.TopologicalSimplex a.len)]
    (σ : BordismFamily n m k a.len) (s : Canon.TopologicalSimplex a.len) (r : Scale a.len)
    (hr : ∀ u, r.1 u < 1) :
    IsCompact (Generic.memberOver σ s (fun j ↦ (trimGrid r σ.intervals j).lo 0 s)
      fun j ↦ (trimGrid r σ.intervals j).hi (Fin.last _) s) := by
  have hK : IsCompact (σ.total ∩ timeParam ⁻¹' closedTimeBox (trimGrid r σ.intervals)) := by
    rw [show σ.total = ⋃ β, σ.part β from rfl, iUnion_inter]
    exact isCompact_iUnion fun β ↦ (σ.isBordismFamily β).proper _
      (isCompact_closedTimeBox _) (closedTimeBox_trimGrid_subset_box r hr _)
  convert hK.image continuous_fst using 1
  ext e
  refine ⟨fun he ↦ ⟨(e, s), ⟨he.1, fun j ↦ ⟨he.2.1 j, he.2.2 j⟩⟩, rfl⟩, ?_⟩
  rintro ⟨⟨e, u⟩, ⟨he, hb⟩, rfl⟩
  obtain rfl := Subsingleton.elim u s
  exact ⟨he, fun j ↦ (hb j).1, fun j ↦ (hb j).2⟩

/-- A scale at most one half makes finitely many intervals shorter than given lengths. -/
theorem exists_scale_le [Subsingleton (Canon.TopologicalSimplex a.len)]
    (I : IntervalGrid k a.len) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    ∃ (c : ℝ) (hc : c ∈ Ioc (0 : ℝ) 1), c ≤ 1 / 2 ∧
      ∀ i j s, (trimGrid (Scale.const a.len c hc) I i).hi j s -
        (trimGrid (Scale.const a.len c hc) I i).lo j s ≤ d i := by
  let s₀ : Canon.TopologicalSimplex a.len := stdSimplex.vertex 0
  let f : ∀ i, Fin (k i + 1) → ℝ := fun i j ↦ ((I i).hi j s₀ - (I i).lo j s₀) / d i
  have hf : ∀ i j, 0 ≤ f i j := fun i j ↦
    div_nonneg (sub_nonneg.2 ((I i).lo_lt_hi j s₀).le) (hd i).le
  let B : ℝ := 1 + ∑ i, ∑ j, f i j
  have hB : 1 ≤ B :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hf i j)
  have hc : (2 * B)⁻¹ ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
  refine ⟨_, hc, by rw [one_div]; exact inv_anti₀ two_pos (by linarith), fun i j s ↦ ?_⟩
  obtain rfl := Subsingleton.elim s s₀
  rw [trimGrid_hi_sub_lo]
  change (2 * B)⁻¹ * _ ≤ _
  have h₁ : f i j ≤ B := le_trans
    ((Finset.single_le_sum (fun j _ ↦ hf i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j, f i j)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hf i j) (Finset.mem_univ i)))
    (le_add_of_nonneg_left zero_le_one)
  rw [inv_mul_le_iff₀ (by positivity)]
  have h₂ := (div_le_iff₀ (hd i)).1 h₁
  nlinarith [hd i]

/-- Over a compact window with totally disconnected fibres, in which every value has one of two
open properties, the pieces over small boxes are locally small. -/
theorem exists_containsPieces_locallySmallSub [Subsingleton (Canon.TopologicalSimplex a.len)]
    {U : Fin (1 + 1) → D.Value → Prop} (hU : ∀ i, IsOpen {v | U i v})
    (σ : StructuredFamily (fieldStructure D) m k a) (s₀ : Canon.TopologicalSimplex a.len)
    {lo hi : Fin n → ℝ} (hT : IsCompact (Generic.memberOver σ.family s₀ lo hi))
    (hF : ∀ y, IsTotallyDisconnected {e | e ∈ Generic.memberOver σ.family s₀ lo hi ∧ e.2 = y})
    (hcov : ∀ p, ∃ i, U i (value σ p)) :
    ∃ δ > 0, ∀ L H : Fin n → ℝ, (∀ i, H i - L i ≤ δ) → lo ≤ L → H ≤ hi →
      ContainsPieces (Opens.locallySmallSub D U) 0 σ L H := by
  classical
  let T := Generic.memberOver σ.family s₀ lo hi
  have : CompactSpace ↥T := isCompact_iff_compactSpace.1 hT
  let t : ↥T → Fin n → ℝ := fun e ↦ e.1.2
  let pt : ↥T → σ.family.total := fun e ↦ ⟨(e.1, s₀), e.2.1⟩
  have hpt : Continuous pt := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  let A : Fin (1 + 1) → Set ↥T := fun i ↦ {e | U i (value σ (pt e))}
  have hA : ∀ i, IsOpen (A i) := fun i ↦
    (hU i).preimage ((σ.str : TangentField D _).continuous_value.comp hpt)
  have hAcov : A 0 ∪ A 1 = univ := eq_univ_of_forall fun e ↦ by
    obtain ⟨i, hi⟩ := hcov (pt e)
    fin_cases i
    exacts [Or.inl hi, Or.inr hi]
  have hFt : ∀ v, IsTotallyDisconnected (t ⁻¹' {v}) := fun v S hS hpre e he e' he' ↦
    Subtype.ext <| hF v (Subtype.val '' S)
      (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z.2, hS hz⟩)
      (hpre.image _ continuous_subtype_val.continuousOn) ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  obtain ⟨δ, hδ, hsplit⟩ :=
    exists_split (t := t) continuous_subtype_val.snd (hA 0) (hA 1) hAcov hFt
  refine ⟨δ, hδ, fun L H hLH hlo hhi d' L' τ c hτ hbox ↦ ?_⟩
  obtain ⟨O, W, hO, hW, hOW, hOA, hWA, hcovOW⟩ := hsplit L H hLH
  let τ' : StructuredFamily (fieldStructure D) _ _ L'.unop := τ
  have hin : ∀ p : τ'.family.total, p.1.1.2 ∈ Icc L H := fun p ↦ by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    have hb := (τ'.family.isBordismFamily β).mem_box p.1 hβ
    exact ⟨fun i ↦ ((hbox i (Nat.zero_le _) p.1.2).1.trans (hb i).1.le),
      fun i ↦ ((hb i).2.le.trans (hbox i (Nat.zero_le _) p.1.2).2)⟩
  have hmem : ∀ p : τ'.family.total, p.1.1 ∈ T := fun p ↦ by
    have h₁ : (p.1.1, c p.1.2) ∈ σ.family.total := hτ.mem_total p.1 p.2
    rw [Subsingleton.elim (c p.1.2) s₀] at h₁
    exact ⟨h₁, hlo.trans (hin p).1, (hin p).2.trans hhi⟩
  let g : τ'.family.total → ↥T := fun p ↦ ⟨p.1.1, hmem p⟩
  have hg : Continuous g := (continuous_subtype_val.fst).subtype_mk _
  have hgin : ∀ p, g p ∈ O ∪ W := fun p ↦ hcovOW (hin p)
  refine Opens.smallSub_le_locallySmallSub D U τ
    ⟨fun p ↦ if g p ∈ O then 0 else 1, (IsLocallyConstant.iff_eventually_eq _).2 fun p ↦ ?_,
      fun p ↦ ?_⟩
  · by_cases h : g p ∈ O
    · filter_upwards [(hO.preimage hg).eventually_mem h] with q hq
      rw [if_pos (show g q ∈ O from hq), if_pos h]
    · filter_upwards [(hW.preimage hg).eventually_mem ((hgin p).resolve_left h)] with q hq
      rw [if_neg (Set.disjoint_right.1 hOW (show g q ∈ W from hq)), if_neg h]
  · have hv : value τ' p = value σ (pt (g p)) := (hτ.value_eq p.1 p.2).trans
      (congrArg (value σ) (Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))))
    rw [show value (τ : StructuredFamily (fieldStructure D) _ _ _) p = value τ' p from rfl, hv]
    by_cases h : g p ∈ O
    · simp only [if_pos h]
      exact hOA h
    · simp only [if_neg h]
      exact hWA ((hgin p).resolve_left h)

/-- Meshes of regular cuts carry pieces in small boxes up the tower. -/
theorem containsPieces_stageTower [Subsingleton (Canon.TopologicalSimplex a.len)]
    {Y : Local.Sub (fieldBord D)} {σ : StructuredFamily (fieldStructure D) m k a} {X : Type*}
    {t : X → Fin n → ℝ} {C : Fin n → Set X} {δ : Fin (n + 1) → ℝ} (hδ : ∀ j, 0 < δ j)
    (hanti : Antitone δ)
    (hreg : ∀ (i : Fin n) p, p ∈ σ.family.total →
      ¬SurjectsOntoTimesFrom (verticalTangent σ.family.total p) i → ∃ x ∈ C i, t x = p.1.2)
    (hgaps : ∀ (i : Fin n) (L H : Fin n → ℝ), (∀ j, i < j → H j - L j ≤ δ i.succ) →
      HasRegularGaps t (C i) i L H (δ i.castSucc / (4 * ((k i : ℝ) + 2))))
    (hwidth : ∀ i j s, (σ.family.intervals i).hi j s - (σ.family.intervals i).lo j s ≤
      δ i.castSucc / (4 * ((k i : ℝ) + 2)))
    (h₀ : ∀ L H : Fin n → ℝ, (∀ i, H i - L i ≤ δ 0) → ContainsPieces Y 0 σ L H) :
    ∀ (j : ℕ) (hj : j ≤ n) (L H : Fin n → ℝ),
      (∀ i : Fin n, j ≤ (i : ℕ) → H i - L i ≤ δ ⟨j, Nat.lt_succ_of_le hj⟩) →
        ContainsPieces (stageTower Y j) j σ L H := by
  intro j
  induction j with
  | zero => exact fun _ L H hLH ↦ h₀ L H fun i ↦ hLH i (Nat.zero_le _)
  | succ j ih =>
    intro hj L H hLH
    let i : Fin n := ⟨j, hj⟩
    rw [Stage.stageTower_succ hj]
    obtain ⟨S, hS, hSreg, hSspan⟩ := exists_chain (hgaps i L H fun i' hi' ↦ hLH i' hi')
      (div_pos (hδ _) (by positivity)) (σ.family.intervals i) (hwidth i)
    intro d' L'' τ c hτ hbox
    refine containsPieces_nextStage (L := L) (H := H) (i := i) hS
      (fun q hq p hp hpi hpbox ↦ ?_) hSspan
      (fun L' H' hL hw {d'} {L''} ↦ ih (Nat.le_of_succ_le hj) L' H' fun i' hi' ↦ ?_) τ c hτ hbox
    · by_contra hns
      obtain ⟨x, hx, hxt⟩ := hreg i p hp hns
      exact hSreg q hq x hx (by rwa [hxt]) (by rwa [hxt])
    · rcases eq_or_ne i' i with rfl | hne
      · refine hw.trans (le_of_eq ?_)
        field_simp
        rfl
      · have hlt : i < i' := lt_of_le_of_ne hi' hne.symm
        rw [(hL i' hlt).1, (hL i' hlt).2]
        exact (hLH i' hlt).trans (hanti (Nat.le_succ j :
          (⟨j, _⟩ : Fin (n + 1)) ≤ ⟨j + 1, Nat.lt_succ_of_le hj⟩))

/-- A member at a single parameter whose critical values on the lines in its box trimmed by one
half have empty interior, and whose pieces over small boxes there are in a subdiagram, is in the
last stage over that subdiagram when trimmed enough. -/
theorem exists_trim_mem_stageTower_of_small {Y : Local.Sub (fieldBord D)} {d : Local.Index n}
    (y : ((fieldBord D).obj d) _⦋0⦌) {lo hi : Fin n → ℝ}
    (hlo : ∀ j, lo j ≤ (trimGrid (halfScale 0) (StructuredFamily.family
      (y : StructuredFamily (fieldStructure D) _ _ _)).intervals j).lo 0 (stdSimplex.vertex 0))
    (hhi : ∀ j, (trimGrid (halfScale 0) (StructuredFamily.family
      (y : StructuredFamily (fieldStructure D) _ _ _)).intervals j).hi (Fin.last _)
        (stdSimplex.vertex 0) ≤ hi j)
    (hthin : Generic.IsThinOver (StructuredFamily.family
      (y : StructuredFamily (fieldStructure D) _ _ _)) (stdSimplex.vertex 0) lo hi)
    (hsmall : ∃ δ > 0, ∀ L H : Fin n → ℝ, (∀ i, H i - L i ≤ δ) → lo ≤ L → H ≤ hi →
      ContainsPieces Y 0 (y : StructuredFamily (fieldStructure D) _ _ _) L H) :
    ∃ (c : ℝ) (hc : c ∈ Ioc (0 : ℝ) 1),
      (stageTower Y n).Mem (Tower.trim (a := ⦋0⦌) (Scale.const 0 c hc) y) := by
  have hsub : Subsingleton (Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len) :=
    inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
  let y' : StructuredFamily (fieldStructure D) _ _ ⦋0⦌ := y
  let s₀ : Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len := stdSimplex.vertex 0
  let Lo : Fin n → ℝ := fun j ↦ (trimGrid (halfScale 0) y'.family.intervals j).lo 0 s₀
  let Hi : Fin n → ℝ := fun j ↦ (trimGrid (halfScale 0) y'.family.intervals j).hi (Fin.last _) s₀
  let T := Generic.memberOver y'.family s₀ Lo Hi
  have hth : Generic.IsThinOver y'.family s₀ Lo Hi := hthin.mono hlo hhi
  have : CompactSpace ↥T := isCompact_iff_compactSpace.1 <|
    isCompact_memberOver y'.family s₀ (halfScale 0) fun _ ↦ show (1 / 2 : ℝ) < 1 by norm_num
  let t : ↥T → Fin n → ℝ := fun e ↦ e.1.2
  let C : Fin n → Set ↥T := fun j ↦
    {e | ¬SurjectsOntoTimesFrom (verticalTangent y'.family.total (e.1, s₀)) j}
  have hC : ∀ j, IsClosed (C j) := fun j ↦ isOpen_compl_iff.1 <| isOpen_iff_mem_nhds.2 fun e he ↦ by
    have hev := (continuous_subtype_val.prodMk continuous_const).continuousAt.eventually
      (eventually_surjectsOntoTimesFrom y'.family.isBordismFamily_total e.2.1 (not_not.1 he))
    filter_upwards [hev] with e' he'
    exact not_not.2 (he' e'.2.1)
  have hCi : ∀ (j : Fin n) (v : Fin n → ℝ),
      interior ((fun e ↦ t e j) '' (C j ∩ {e | ∀ i, j < i → t e i = v i})) = ∅ := fun j v ↦ by
    refine subset_empty_iff.1 ?_
    rw [← hth.interior_critical j v]
    refine interior_mono ?_
    rintro _ ⟨e, ⟨hec, he⟩, rfl⟩
    exact ⟨e.1, ⟨e.2, he, hec⟩, rfl⟩
  obtain ⟨δ₀, hδ₀, hY⟩ := hsmall
  obtain ⟨δ, hδ, hanti, hzero, hgaps⟩ := exists_mesh (t := t) continuous_subtype_val.snd hC hCi
    (K := fun j ↦ 4 * (((d.2.unop j).len : ℝ) + 2)) (fun j ↦ by positivity) hδ₀
  obtain ⟨c, hc, hhalf, hwidth⟩ := exists_scale_le (a := ⦋0⦌) y'.family.intervals
    (d := fun j ↦ δ j.castSucc / (4 * (((d.2.unop j).len : ℝ) + 2)))
    fun j ↦ div_pos (hδ _) (by positivity)
  refine ⟨c, hc, ?_⟩
  let σ : StructuredFamily (fieldStructure D) _ _ ⦋0⦌ := trim (Scale.const 0 c hc) y'
  have hpiece : IsPiece 0 y' σ (ContinuousMap.id _) := isPiece_trim _ _
  -- the trimmed box lies in the box trimmed by one half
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
  -- the points of the trimmed member are points of the compact member
  have hmemT : ∀ p ∈ σ.family.total, p.1 ∈ T := fun p hp ↦ by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
    have hb := (mem_trim_part_iff.1 hβ).1
    obtain ⟨e, s⟩ := p
    obtain rfl := Subsingleton.elim s s₀
    exact ⟨hpiece.mem_total _ hp, fun j ↦ (hbox j s₀).1.trans (hb j).1.le,
      fun j ↦ (hb j).2.le.trans (hbox j s₀).2⟩
  refine containsPieces_stageTower (a := ⦋0⦌) (σ := σ) (t := t) (C := C) hδ hanti
    (fun i p hp hns ↦ ⟨⟨p.1, hmemT p hp⟩, fun hsur ↦ hns ?_, rfl⟩) hgaps hwidth
    (fun L H hLH {d'} {L'} τ c' hτ hτbox ↦ hY (L ⊔ Lo) (H ⊓ Hi) (fun i ↦ ?_)
      (fun i ↦ (hlo i).trans le_sup_right) (fun i ↦ inf_le_right.trans (hhi i)) τ _
      (hpiece.trans hτ) fun j hj s ↦ ?_)
    n le_rfl (fun _ ↦ 0) (fun _ ↦ 0) (fun i hi ↦ absurd i.2 (not_lt.2 hi)) (d' := d)
    (L' := op ⦋0⦌) σ (ContinuousMap.id _) (IsPiece.refl _ _)
    fun i hi ↦ absurd i.2 (not_lt.2 hi)
  · rw [hpiece.verticalTangent_eq hp]
    simpa [Subsingleton.elim p.2 s₀] using hsur
  · have h₁ := hLH i
    rw [hzero] at h₁
    have h₂ : L i ≤ (L ⊔ Lo) i := le_sup_left
    have h₃ : (H ⊓ Hi) i ≤ H i := inf_le_left
    linarith
  · exact ⟨sup_le (hτbox j hj s).1 ((hbox j (c' s)).1.trans (hτ.span j s).1),
      le_inf (hτbox j hj s).2 ((hτ.span j s).2.trans (hbox j (c' s)).2)⟩

section Member

variable {U : Fin (1 + 1) → D.Value → Prop} (hU : ∀ i, IsOpen {v | U i v})

include hU in
/-- A member at a single parameter, thin over its box trimmed by one half and with each value in
one of two open properties, is in the last stage when trimmed enough. -/
theorem exists_trim_mem_stageTower_point {d : Local.Index n} (y : ((fieldBord D).obj d) _⦋0⦌)
    (hcov : ∀ p, ∃ i, U i (value (y : StructuredFamily (fieldStructure D) _ _ _) p))
    {lo hi : Fin n → ℝ}
    (hlo : ∀ j, lo j ≤ (trimGrid (halfScale 0) (StructuredFamily.family
      (y : StructuredFamily (fieldStructure D) _ _ _)).intervals j).lo 0 (stdSimplex.vertex 0))
    (hhi : ∀ j, (trimGrid (halfScale 0) (StructuredFamily.family
      (y : StructuredFamily (fieldStructure D) _ _ _)).intervals j).hi (Fin.last _)
        (stdSimplex.vertex 0) ≤ hi j)
    (hthin : Generic.IsThinOver (StructuredFamily.family
      (y : StructuredFamily (fieldStructure D) _ _ _)) (stdSimplex.vertex 0) lo hi) :
    ∃ (c : ℝ) (hc : c ∈ Ioc (0 : ℝ) 1), (stageTower (Opens.locallySmallSub D U) n).Mem
      (Tower.trim (a := ⦋0⦌) (Scale.const 0 c hc) y) := by
  have hsub : Subsingleton (Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len) :=
    inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
  have hth := hthin.mono hlo hhi
  exact exists_trim_mem_stageTower_of_small y (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hth
    (exists_containsPieces_locallySmallSub (a := ⦋0⦌) hU _ _
      (isCompact_memberOver _ _ (halfScale 0) fun _ ↦ show (1 / 2 : ℝ) < 1 by norm_num)
      hth.isTotallyDisconnected hcov)

end Member

end CobordismLow.Tower
