import Canon.CobordismLow.Structured.Proofs.Tower.Margin
import Canon.CobordismProgram.Strata.Proofs.Excision.Stage

/-!
# Margins of the tower with admissible cuts

The side condition is open along the compact closed windows of a family.  So a family whose member
at one parameter has the side condition has it near this parameter after trimming more, and the
cuts inside admissible cuts of a window are admissible over nearby parameters.  With this the
tower of stages with admissible cuts over a subdiagram with margins for windows has margins,
inside the families with the side condition.

## Main results

* `CobordismProgram.Excision.hasMargin_sideSub`.
* `CobordismProgram.Excision.exists_nhds_mem_sideTower`, `hasMargin_sideTower`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open scoped Topology
open CobordismLow (Opens.fieldBord)

noncomputable section

namespace CobordismProgram.Excision

open CobordismLow

variable {n m m' : ℕ} {k k' : Fin n → ℕ} {a : SimplexCategory} {D : FieldType n} {S : Side D}
  {σ : StructuredFamily (fieldStructure D) m k a} {r : Tower.Scale a.len}
  {x : TopologicalSimplex a.len} {c : Tower.Scale 0}

/-- A point condition that holds on a window at the points in a closed set holds at those of them
in its closed windows over nearby parameters. -/
theorem eventually_closedWindow {P : Tower.PointProperty D} (hP : Tower.IsPointProperty P)
    {j : ℕ} {ρ : StructuredFamily (fieldStructure D) m' k' (SimplexCategory.mk 0)}
    (hw : Tower.IsWindowAt σ x c j ρ) (hc : ∀ s, r.1 x < c.1 s) {c₀ : ℝ} (h₀ : 0 < c₀)
    (h₁ : c₀ < 1) {lo hi : Fin n → C(TopologicalSimplex a.len, ℝ)}
    (hlohi : ∀ i : Fin n, j ≤ (i : ℕ) → ∀ s, (ρ.family.intervals i).lo 0 s < lo i x ∧
      hi i x < (ρ.family.intervals i).hi (Fin.last _) s)
    {F : Set (Point n a.len)} (hF : IsClosed F)
    (hρ : ∀ q : ρ.family.total, ((q.1.1, x) : Point n a.len) ∈ F → P ρ q) :
    ∀ᶠ s in 𝓝 x, ∀ z ∈ Tower.closedWindow σ r c₀ j lo hi, z.2 = s → z ∈ F →
      ∀ hz : z ∈ σ.family.total, P σ ⟨z, hz⟩ := by
  refine Tower.eventually_forall_fibre continuous_snd
    (Tower.isCompact_closedWindow σ r h₀ h₁ j lo hi) fun z hz hzx ↦ ?_
  by_cases hzF : z ∈ F
  · subst hzx
    have hzρ := hw.mem_total_of_mem_closedWindow hc hlohi hz rfl (stdSimplex.vertex 0)
    have hmem : (⟨z, hz.1⟩ : σ.family.total) ∈ {p | P σ p} :=
      (hP.congr (hw.isAlikeAt ⟨_, hzρ⟩)).1 (hρ ⟨_, hzρ⟩ hzF)
    obtain ⟨V, hV, hVP⟩ := isOpen_induced_iff.1 (hP.isOpen σ)
    rw [← hVP] at hmem
    filter_upwards [hV.mem_nhds hmem] with y hy _ _ hyσ
    exact (Set.ext_iff.1 hVP ⟨y, hyσ⟩).1 hy
  · exact (hF.isOpen_compl.eventually_mem hzF).mono fun y hy _ hyF ↦ absurd hyF hy

/-- The window of a family trimmed by a number at a parameter, in every direction. -/
theorem isWindowAt_trim {d : Local.Index n} {l : ℕ}
    (y : ((Opens.fieldBord D).obj d) _⦋l⦌) (s : TopologicalSimplex l) {c : ℝ}
    (hc : c ∈ Ioc (0 : ℝ) 1) :
    Tower.IsWindowAt (y : StructuredFamily (fieldStructure D) _ _ (SimplexCategory.mk l)) s
      (Tower.Scale.const 0 c hc) n
      (Tower.trim (Tower.Scale.const 0 c hc) (DimensionOne.pullField (a := SimplexCategory.mk 0)
        (ContinuousMap.const (TopologicalSimplex 0) s)
          (y : StructuredFamily (fieldStructure D) _ _ (SimplexCategory.mk l)))) := by
  refine ⟨fun q ↦ ⟨fun h ↦ ?_, fun ⟨hbox, h⟩ ↦ ?_⟩, fun _ _ ↦ rfl,
    fun i _ ↦ ⟨OrderHom.id, Cuts.isPullback_id _⟩⟩
  · obtain ⟨β, hβ⟩ := mem_iUnion.1 h
    exact ⟨(Tower.mem_trim_part_iff.1 hβ).1, ((Stage.isPiece_pullField 0 _ _).trans
      (Tower.isPiece_trim _ _)).mem_total q h⟩
  · obtain ⟨β, hβ⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨β, Tower.mem_trim_part_iff.2 ⟨hbox, hβ⟩⟩

variable (S) in
/-- The families with a side condition have margins. -/
theorem hasMargin_sideSub : Tower.HasMargin (sideSub S) := by
  intro d l y r s c hc hy hrs
  let ys : StructuredFamily (fieldStructure D) _ _ (SimplexCategory.mk l) := y
  let ρ : StructuredFamily (fieldStructure D) _ _ (SimplexCategory.mk 0) :=
    Tower.trim (Tower.Scale.const 0 c hc) (DimensionOne.pullField (a := SimplexCategory.mk 0)
      (ContinuousMap.const (TopologicalSimplex 0) s) ys)
  have hρ : IsAdmissible S ρ := hy
  have hw := isWindowAt_trim y s hc
  let c₀ : ℝ := (r.1 s + 1) / 2
  have hr : r.1 s < 1 := hrs.trans_le hc.2
  have hrc : r.1 s < c₀ := by simp only [c₀]; linarith
  have h₀ : 0 < c₀ := by simp only [c₀]; linarith [(r.2 s).1]
  have h₁ : c₀ < 1 := by simp only [c₀]; linarith
  let lo : Fin n → C(TopologicalSimplex l, ℝ) := fun _ ↦ 0
  have hlohi : ∀ i : Fin n, n ≤ (i : ℕ) → ∀ t, (ρ.family.intervals i).lo 0 t < lo i s ∧
      lo i s < (ρ.family.intervals i).hi (Fin.last _) t := fun i hi ↦ absurd hi (not_le.2 i.2)
  let F : ∀ i, Fin ((d.2.unop i).len + 1) → Set (Point n l) := fun i j ↦
    {z | (Tower.trimGrid r ys.family.intervals i).lo j z.2 ≤ z.1.2 i ∧
      z.1.2 i ≤ (Tower.trimGrid r ys.family.intervals i).hi j z.2}
  have hF : ∀ i j, IsClosed (F i j) := fun i j ↦ by
    have ht : Continuous fun z : Point n l ↦ z.1.2 i :=
      (continuous_apply i).comp (continuous_snd.comp continuous_fst)
    exact (isClosed_le (((Tower.trimGrid r ys.family.intervals i).continuous_lo j).comp
      continuous_snd) ht).inter (isClosed_le ht
        (((Tower.trimGrid r ys.family.intervals i).continuous_hi j).comp continuous_snd))
  have hall := eventually_closedWindow (r := r) S.isPointProperty_everywhere hw (fun _ ↦ hrs)
    h₀ h₁ hlohi isClosed_univ fun q _ ↦ hρ.1 q
  have hcut : ∀ i j, ∀ᶠ t in 𝓝 s, ∀ z ∈ Tower.closedWindow ys r c₀ n lo lo, z.2 = t →
      z ∈ F i j → ∀ hz : z ∈ ys.family.total, S.overCut i ys ⟨z, hz⟩ := fun i j ↦ by
    refine eventually_closedWindow (r := r) (S.isPointProperty_overCut i) hw (fun _ ↦ hrs)
      h₀ h₁ hlohi (hF i j) fun q hq ↦ hρ.2 i j q ?_
    obtain ⟨hl, hh⟩ := Tower.pointIntervals_lt_trimGrid (r := r) (x := s)
      (c := Tower.Scale.const 0 c hc) (fun _ ↦ hrs) ys.family.intervals i j q.1.2
    exact ⟨hl.le.trans hq.1, hq.2.trans hh.le⟩
  have hnear := (((isOpen_lt r.1.continuous continuous_const).eventually_mem hrc).and hall).and
    (eventually_all.2 fun i ↦ eventually_all.2 (hcut i))
  obtain ⟨O, hsub, hO, hs⟩ := mem_nhds_iff.1 hnear
  refine ⟨O, hO, hs, fun {l'} u hu ↦ ?_⟩
  let τ := DimensionOne.pullField (a := SimplexCategory.mk l') u (Tower.trim r ys)
  have hτ : Stage.IsPiece n (Tower.trim r ys) τ u := Stage.isPiece_pullField n _ u
  have hτσ : Stage.IsPiece 0 ys τ u := (Tower.isPiece_trim r ys).trans (hτ.mono (Nat.zero_le _))
  have hus : ∀ t, u t ∈ O := fun t ↦ hu ⟨t, rfl⟩
  have hz : ∀ p : τ.family.total, ((p.1.1, u p.1.2) : Point n l) ∈
      Tower.closedWindow ys r c₀ n lo lo := fun p ↦
    Tower.mem_closedWindow_of_isPiece hτ (fun i hi ↦ absurd hi (not_le.2 i.2)) p.2
      (hsub (hus p.1.2)).1.1.le
  exact ⟨fun p ↦ (S.isPointProperty_everywhere.congr (Tower.isAlikeAt_of_isPiece hτσ p)).2
      ((hsub (hus p.1.2)).1.2 _ (hz p) rfl trivial _),
    fun i j p hp ↦ ((S.isPointProperty_overCut i).congr (Tower.isAlikeAt_of_isPiece hτσ p)).2
      ((hsub (hus p.1.2)).2 i j _ (hz p) rfl hp _)⟩

variable {Y : Local.Sub (Opens.fieldBord D)} (hY : Tower.HasWindowMargin Y)

include hY in
/-- **Margins of one window.** A window of a family at a parameter, for a number above the scale,
in a member of the tower with admissible cuts gives a neighbourhood over which the pieces of the
trimmed family strictly inside the window lie in that member. -/
theorem exists_nhds_mem_sideTower (hc : ∀ s, r.1 x < c.1 s) {j : ℕ} (hj : j ≤ n)
    {d : Local.Index n} {ρ : ((Opens.fieldBord D).obj d).obj (op (SimplexCategory.mk 0))}
    (hw : Tower.IsWindowAt σ x c j (ρ : StructuredFamily (fieldStructure D) _ _ _))
    (hρ : (sideTower S Y j).Mem ρ)
    (lo hi : Fin n → C(TopologicalSimplex a.len, ℝ))
    (hlohi : ∀ i : Fin n, j ≤ (i : ℕ) → ∀ s,
      ((StructuredFamily.family (ρ : StructuredFamily (fieldStructure D) _ _ _)).intervals i).lo 0 s
          < lo i x ∧
        hi i x < ((StructuredFamily.family
          (ρ : StructuredFamily (fieldStructure D) _ _ _)).intervals i).hi (Fin.last _) s) :
    ∃ O ∈ 𝓝 x, ∀ {d' : Local.Index n} {L' : SimplexCategoryᵒᵖ}
      (τ : ((Opens.fieldBord D).obj d').obj L')
      (u : C(TopologicalSimplex L'.unop.len, TopologicalSimplex a.len)), range u ⊆ O →
        Stage.IsPiece j (Tower.trim r σ) (τ : StructuredFamily (fieldStructure D) _ _ _) u →
        (∀ i : Fin n, j ≤ (i : ℕ) → ∀ s, lo i (u s) ≤ ((StructuredFamily.family
            (τ : StructuredFamily (fieldStructure D) _ _ _)).intervals i).lo 0 s ∧
          ((StructuredFamily.family
            (τ : StructuredFamily (fieldStructure D) _ _ _)).intervals i).hi (Fin.last _) s ≤
              hi i (u s)) →
        (sideTower S Y j).Mem τ := by
  classical
  induction j generalizing d lo hi with
  | zero =>
    obtain ⟨O, hO, h⟩ := hY hc hw hρ lo hi fun i ↦ hlohi i (Nat.zero_le _)
    exact ⟨O, hO, fun τ u hu hτ hspan ↦ h τ u hu hτ fun i ↦ hspan i (Nat.zero_le _)⟩
  | succ j ih =>
  let i : Fin n := ⟨j, hj⟩
  rw [sideTower_succ hj] at hρ ⊢
  let ρs : StructuredFamily (fieldStructure D) _ _ _ := ρ
  let pt : TopologicalSimplex 0 := stdSimplex.vertex 0
  have hr : r.1 x < 1 := (hc pt).trans_le (c.2 pt).2
  let c₀ : ℝ := (r.1 x + 1) / 2
  have hrc : r.1 x < c₀ := by simp only [c₀]; linarith
  have h₀ : 0 < c₀ := by simp only [c₀]; linarith [(r.2 x).1]
  have h₁ : c₀ < 1 := by simp only [c₀]; linarith
  -- the chain of the window and a strictly placed one inside it
  obtain ⟨C, O₀, -, hpt, hO₀⟩ := hρ pt
  obtain ⟨hC, hCadm⟩ : (sidedMarking S (sideTower S Y j) i).Holds ρ C :=
    hO₀ (m := 0) (ContinuousMap.id _) fun y _ ↦ by rwa [Tower.point_eq y pt]
  obtain ⟨θ, hθ⟩ := hw.intervals i (Nat.lt_succ_self j)
  let I := Tower.pointIntervals σ.family.intervals x c i
  let I' := Tower.pointIntervals σ.family.intervals x (Tower.Scale.const 0 (r.1 x) (r.2 x)) i
  have hCI : Cuts.IsPlacedChain I C := fun q hq ↦ hθ.isPlaced (hC.placed q hq)
  have hin : ∀ y, I.lo y pt < I'.lo y pt ∧ I'.hi y pt < I.hi y pt :=
    fun y ↦ Tower.pointIntervals_lt_trimGrid hc σ.family.intervals i y pt
  obtain ⟨T, hTC, hCT, hT⟩ := Cuts.exists_strict_refinement hCI (fun y ↦ (hin y).1)
    (fun y ↦ (hin y).2)
    fun y y' ↦ Tower.pointIntervals_hi_lt_hi σ.family.intervals _ i y y' pt hr
  have hTI' : Cuts.IsPlacedChain I' T := (Tower.isPlacedChain_of_strict (J := I') hT
    fun q _ y s ↦ by rw [Tower.point_eq s pt]; exact ⟨id, id⟩).1
  -- positions, regularity and admissibility of the cuts persist
  let It := Tower.trimGrid r σ.family.intervals i
  have hnear := Tower.eventually_strictPositions (r := r) (x := x) σ.family.intervals i T.cuts
  have hreg := hw.eventually_regular hc (c₀ := c₀) h₀ h₁ hlohi i (T := T.cuts) hC.regular hTC
  have hadm : ∀ᶠ s in 𝓝 x, ∀ q ∈ T.cuts, ∀ z ∈ Tower.closedWindow σ r c₀ (j + 1) lo hi,
      z.2 = s → z ∈ (fun z : Point n a.len ↦ z.1.2 i) ⁻¹' Icc (q.1 : ℝ) q.2 →
        ∀ hz : z ∈ σ.family.total, S.overCut i σ ⟨z, hz⟩ := by
    refine T.cuts.eventually_all.2 fun q hq ↦ eventually_closedWindow
      (S.isPointProperty_overCut i) hw hc h₀ h₁ hlohi
      (isClosed_Icc.preimage ((continuous_apply i).comp (continuous_snd.comp continuous_fst)))
      fun p hp ↦ ?_
    obtain ⟨q', hq', h₁', h₂'⟩ := hTC q hq
    exact (hCadm q' hq').mono h₁'.le h₂'.le p hp
  -- the slabs
  let fLo : Cuts.Slot I' T → C(TopologicalSimplex a.len, ℝ) :=
    Sum.elim (fun y ↦ ⟨It.lo y, It.continuous_lo y⟩) fun q ↦ ContinuousMap.const _ (q.1.1 : ℝ)
  let fHi : Cuts.Slot I' T → C(TopologicalSimplex a.len, ℝ) :=
    Sum.elim (fun y ↦ ⟨It.hi y, It.continuous_hi y⟩) fun q ↦ ContinuousMap.const _ (q.1.2 : ℝ)
  have hfx : ∀ e : Cuts.Slot I' T,
      Cuts.slotLo e pt = fLo e x ∧ Cuts.slotHi e pt = fHi e x := by
    rintro (y | q) <;> exact ⟨rfl, rfl⟩
  let between : Cuts.Slot I' T → Cuts.Slot I' T → Prop := fun u' v' ↦
    Cuts.slotKey u' ≤ Cuts.slotKey v' ∧ ∀ q : ↥(Cuts.insideCuts I' T),
      ¬(Cuts.slotKey u' < Cuts.slotKey (Sum.inr q : Cuts.Slot I' T) ∧
        Cuts.slotKey (Sum.inr q : Cuts.Slot I' T) < Cuts.slotKey v')
  have hslab : ∀ u' v' : Cuts.Slot I' T, ∃ O ∈ 𝓝 x, between u' v' →
      ∀ {d' : Local.Index n} {L' : SimplexCategoryᵒᵖ} (τ : ((Opens.fieldBord D).obj d').obj L')
        (u : C(TopologicalSimplex L'.unop.len, TopologicalSimplex a.len)), range u ⊆ O →
        Stage.IsPiece j (Tower.trim r σ) (τ : StructuredFamily (fieldStructure D) _ _ _) u →
        (∀ i' : Fin n, j ≤ (i' : ℕ) → ∀ s,
          Function.update lo i (fLo u') i' (u s) ≤ ((StructuredFamily.family
            (τ : StructuredFamily (fieldStructure D) _ _ _)).intervals i').lo 0 s ∧
          ((StructuredFamily.family
            (τ : StructuredFamily (fieldStructure D) _ _ _)).intervals i').hi (Fin.last _) s ≤
              Function.update hi i (fHi v') i' (u s)) →
        (sideTower S Y j).Mem τ := by
    intro u' v'
    by_cases hb : between u' v'
    swap
    · exact ⟨univ, univ_mem, fun h ↦ absurd h hb⟩
    obtain ⟨d₁, ρ₁, hρ₁, hw₁, hspan₁, hbox₁⟩ := hw.exists_slab_of_refines (i := i) hC hTI'
      (fun y ↦ (hin y).1) (fun y ↦ (hin y).2) hCT hb.2
    obtain ⟨O, hO, h⟩ := ih (Nat.le_of_succ_le hj) hw₁ hρ₁ (Function.update lo i (fLo u'))
      (Function.update hi i (fHi v')) fun i' hi' s ↦ by
        obtain rfl := Tower.point_eq s pt
        rcases eq_or_ne i' i with rfl | hne
        · rw [Function.update_self, Function.update_self, ← (hfx u').1, ← (hfx v').2]
          exact hspan₁
        · rw [(hbox₁ i' hne _).1, (hbox₁ i' hne _).2, Function.update_of_ne hne,
            Function.update_of_ne hne]
          exact hlohi i' (lt_of_le_of_ne hi' fun e ↦ hne (Fin.ext e.symm)) _
    exact ⟨O, hO, fun _ ↦ h⟩
  choose O hO hOY using hslab
  have hall := ((((isOpen_lt r.1.continuous continuous_const).eventually_mem hrc).and hnear).and
    (hreg.and hadm)).and (eventually_all.2 fun e ↦ eventually_all.2 fun e' ↦ hO e e')
  refine ⟨_, hall, fun {d' L'} τ u hu hτ hspan ↦ ?_⟩
  let τs : StructuredFamily (fieldStructure D) _ _ _ := τ
  obtain ⟨θ', hθ'⟩ := hτ.pullback i (Nat.lt_succ_self j)
  let J := DimensionOne.pullGrid u (Tower.trimGrid r σ.family.intervals) i
  have hJτ : Cuts.IsPullback J (τs.family.intervals i) id θ' := fun y s ↦ hθ' y s
  obtain ⟨-, hTJ, hiff⟩ := Tower.isPlacedChain_of_strict (J := J) hT
    fun q hq y s ↦ (hu ⟨s, rfl⟩).1.1.2 q hq y
  obtain ⟨hcuts, hφ⟩ := Tower.exists_slot_map_of_first_iff hiff
  let φ : Cuts.Slot J T → Cuts.Slot I' T := Sum.map id fun q ↦ ⟨q.1, hcuts ▸ q.2⟩
  have hτσ : Stage.IsPiece 0 σ τs u :=
    (Tower.isPiece_trim r σ).trans (hτ.mono (Nat.zero_le _))
  have hwin : ∀ p ∈ τs.family.total, ((p.1, u p.2) : Point n a.len) ∈
      Tower.closedWindow σ r c₀ (j + 1) lo hi := fun p hp ↦
    Tower.mem_closedWindow_of_isPiece hτ hspan hp (hu ⟨p.2, rfl⟩).1.1.1.le
  have hval : (sidedMarking S (sideTower S Y j) i).Holds τ T := by
    refine ⟨⟨fun q hq ↦ hJτ.isPlaced (hTJ q hq), fun q hq p hp hpq ↦ ?_,
      hJτ.isFine (P := Stage.slabCondition (sideTower S Y j) i τs)
        (fun _ _ h ↦ h) hTJ fun e e' hee' hbetween ↦ ?_⟩, fun q hq p hp ↦ ?_⟩
    · rw [hτσ.verticalTangent_eq hp]
      exact (hu ⟨p.2, rfl⟩).1.2.1 _ (hwin p hp) rfl q hq hpq
    · intro d'' L'' ω u'' hω hωspan
      have hfe : ∀ f : Cuts.Slot J T, ∀ s,
          Cuts.slotLo f s = fLo (φ f) (u s) ∧ Cuts.slotHi f s = fHi (φ f) (u s) := by
        rintro (y | q) s <;> exact ⟨rfl, rfl⟩
      refine hOY (φ e) (φ e') ⟨by rw [hφ, hφ]; exact hee', fun q hq ↦ ?_⟩ ω (u.comp u'') ?_
        ((hτ.mono (Nat.le_succ j)).trans hω) fun i' hi' s ↦ ?_
      · rw [hφ e, hφ e'] at hq
        have hmem : q.1 ∈ Cuts.insideCuts J T := by rw [hcuts]; exact q.2
        refine hbetween ⟨q.1, hmem⟩ ?_
        rw [← hφ (Sum.inr ⟨q.1, hmem⟩)]
        exact hq
      · rintro _ ⟨s, rfl⟩
        exact (hu ⟨u'' s, rfl⟩).2 _ _
      · rcases eq_or_ne i' i with rfl | hne
        · rw [Function.update_self, Function.update_self]
          refine ⟨le_of_eq_of_le ?_ (hωspan s).1, le_of_le_of_eq (hωspan s).2 ?_⟩
          · exact (hfe e (u'' s)).1.symm
          · exact (hfe e' (u'' s)).2
        · rw [Function.update_of_ne hne, Function.update_of_ne hne]
          have hle : j + 1 ≤ (i' : ℕ) := lt_of_le_of_ne hi' fun e ↦ hne (Fin.ext e.symm)
          exact ⟨(hspan i' hle _).1.trans (hω.span i' s).1,
            (hω.span i' s).2.trans (hspan i' hle _).2⟩
    · exact ((S.isPointProperty_overCut i).congr (Tower.isAlikeAt_of_isPiece hτσ p)).2
        ((hu ⟨p.1.2, rfl⟩).1.2.2 q hq _ (hwin p.1 p.2) rfl hp _)
  exact Local.le_locallyMarked (sidedMarking S (sideTower S Y j) i)
    (Stage.fieldPullbacks D) (fun v _ _ h ↦ sidedMarking_pull v h) hval

include hY in
/-- **Margins.** The last member of the tower with admissible cuts, inside the families with the
side condition, has margins. -/
theorem hasMargin_sideTower :
    Tower.HasMargin (Local.Sub.inter (sideTower S Y n) (sideSub S)) := by
  intro d l y r s c hc hy hrs
  obtain ⟨O, hO, h⟩ := exists_nhds_mem_sideTower (r := r) hY (fun _ ↦ hrs) le_rfl
    (isWindowAt_trim y s hc) hy.1 (fun _ ↦ 0) (fun _ ↦ 0) fun i hi ↦ absurd hi (not_le.2 i.2)
  obtain ⟨O', hsub, hopen, hmem⟩ := mem_nhds_iff.1 hO
  obtain ⟨O'', hopen', hmem', h'⟩ := hasMargin_sideSub S y r s c hc hy.2 hrs
  exact ⟨O' ∩ O'', hopen.inter hopen', ⟨hmem, hmem'⟩, fun {l'} u hu ↦
    ⟨h _ u (hu.trans (inter_subset_left.trans hsub)) (Stage.isPiece_pullField n _ u)
      fun i hi ↦ absurd hi (not_le.2 i.2), h' u (hu.trans inter_subset_right)⟩⟩

end CobordismProgram.Excision
