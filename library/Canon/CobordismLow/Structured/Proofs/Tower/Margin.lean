import Canon.CobordismLow.Structured.Proofs.Stage.Small
import Canon.CobordismLow.Structured.Proofs.Tower.Narrow
import Canon.CobordismLow.Structured.Proofs.Tower.Open
import Canon.CobordismLow.Structured.Proofs.Tower.Robust
import Canon.CobordismLow.Structured.Proofs.Tower.Window

/-!
# The margin property of the tower

When a family at one parameter, trimmed by a number, lies in a member of a tower of stages, so do,
near this parameter, its trimmings by scales below that number, provided that this holds for
windows in the first member: the cuts of a valid chain have cuts inside them which stay strictly
placed among the narrower intervals, and regularity is open along the compact closed windows.
The locally small bordisms of open properties are such a first member, as colourings by open
properties extend to nearby parameters.  The proof is by induction on the direction, for all
windows.

## Main definitions

* `CobordismLow.Tower.HasWindowMargin Y`: the margin property for windows.

## Main results

* `CobordismLow.Tower.exists_nhds_mem_stageTower`: the statement for one window.
* `CobordismLow.Tower.hasMargin_stageTower_of_windowMargin`, `hasMargin_stageTower`: the margin
  property.
-/

open CategoryTheory Opposite Set Filter Canon Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismLow.Tower

open Opens (fieldBord value locallySmallSub smallSub)

variable {n N m m' m'' : ℕ} {k k' k'' : Fin n → ℕ} {a b : SimplexCategory} {D : FieldType n}
  {σ : StructuredFamily (fieldStructure D) m k a} {r : Scale a.len}
  {x : TopologicalSimplex a.len} {c : Scale 0}

/-- There is one parameter in degree zero. -/
theorem point_eq (s t : TopologicalSimplex 0) : s = t :=
  Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) s t

/-- With a smaller scale the trimmed intervals at a parameter lie strictly inside. -/
theorem pointIntervals_lt_trimGrid (hc : ∀ s, r.1 x < c.1 s) (I : IntervalGrid k a.len)
    (i : Fin n) (y : Fin (k i + 1)) (s : TopologicalSimplex 0) :
    (pointIntervals I x c i).lo y s < (trimGrid r I i).lo y x ∧
      (trimGrid r I i).hi y x < (pointIntervals I x c i).hi y s := by
  change (1 + c.1 s) / 2 * (I i).lo y x + (1 - c.1 s) / 2 * (I i).hi y x <
      (1 + r.1 x) / 2 * (I i).lo y x + (1 - r.1 x) / 2 * (I i).hi y x ∧
    (1 - r.1 x) / 2 * (I i).lo y x + (1 + r.1 x) / 2 * (I i).hi y x <
      (1 - c.1 s) / 2 * (I i).lo y x + (1 + c.1 s) / 2 * (I i).hi y x
  constructor <;> nlinarith [hc s, (I i).lo_lt_hi y x]

/-- Over the parameter a closed window for a smaller scale lies in the window. -/
theorem IsWindowAt.mem_total_of_mem_closedWindow {j : ℕ}
    {ρ : StructuredFamily (fieldStructure D) m' k' (SimplexCategory.mk 0)}
    (hw : IsWindowAt σ x c j ρ) (hc : ∀ s, r.1 x < c.1 s) {c₀ : ℝ}
    {lo hi : Fin n → C(TopologicalSimplex a.len, ℝ)}
    (hlohi : ∀ i : Fin n, j ≤ (i : ℕ) → ∀ s, (ρ.family.intervals i).lo 0 s < lo i x ∧
      hi i x < (ρ.family.intervals i).hi (Fin.last _) s)
    {p : Point n a.len} (hp : p ∈ closedWindow σ r c₀ j lo hi) (hx : p.2 = x)
    (s : TopologicalSimplex 0) : ((p.1, s) : Point n 0) ∈ ρ.family.total := by
  obtain ⟨hσ, hbox, -, hwin⟩ := hp
  subst hx
  refine (hw.mem_iff _).2 ⟨fun i => ?_, hσ⟩
  rcases lt_or_ge (i : ℕ) j with hi' | hi'
  · obtain ⟨θ, hθ⟩ := hw.intervals i hi'
    have h₀ := (pointIntervals_lt_trimGrid hc σ.family.intervals i 0 s).1
    have h₁ := (pointIntervals_lt_trimGrid hc σ.family.intervals i (Fin.last _) s).2
    rw [(hθ 0 s).1] at h₀
    rw [(hθ (Fin.last _) s).2] at h₁
    exact ⟨(((ρ.family.intervals i).monotone_lo s (Fin.zero_le _)).trans_lt h₀).trans_le
        (hbox i).1,
      ((hbox i).2.trans_lt h₁).trans_le ((ρ.family.intervals i).monotone_hi s (Fin.le_last _))⟩
  · exact ⟨(hlohi i hi' s).1.trans_le (hwin i hi').1, (hwin i hi').2.trans_lt (hlohi i hi' s).2⟩

/-- The points of a piece of a trimmed family inside spans lie over the closed window. -/
theorem mem_closedWindow_of_isPiece {j : ℕ} {τ : StructuredFamily (fieldStructure D) m' k' b}
    {u : C(TopologicalSimplex b.len, TopologicalSimplex a.len)}
    (hτ : Stage.IsPiece j (trim r σ) τ u) {c₀ : ℝ} {j' : ℕ}
    {lo hi : Fin n → C(TopologicalSimplex a.len, ℝ)}
    (hspan : ∀ i : Fin n, j' ≤ (i : ℕ) → ∀ s, lo i (u s) ≤ (τ.family.intervals i).lo 0 s ∧
      (τ.family.intervals i).hi (Fin.last _) s ≤ hi i (u s))
    {p : Point n b.len} (hp : p ∈ τ.family.total) (hr : r.1 (u p.2) ≤ c₀) :
    ((p.1, u p.2) : Point n a.len) ∈ closedWindow σ r c₀ j' lo hi := by
  have hbox := τ.family.isBordismFamily_total.mem_box p hp
  obtain ⟨β, hβ⟩ := mem_iUnion.1 (hτ.mem_total p hp)
  obtain ⟨htrim, hβσ⟩ := mem_trim_part_iff.1 hβ
  exact ⟨mem_iUnion.2 ⟨β, hβσ⟩, fun i => ⟨(htrim i).1.le, (htrim i).2.le⟩, hr, fun i hi' =>
    ⟨(hspan i hi' p.2).1.trans (hbox i).1.le, (hbox i).2.le.trans (hspan i hi' p.2).2⟩⟩

/-- The margin property for windows: when a window of a family at a parameter, for a number
above the scale, lies in `Y`, near the parameter all pieces of the trimmed family inside spans
strictly inside the window lie in `Y`. -/
def HasWindowMargin (Y : Local.Sub (fieldBord D)) : Prop :=
  ∀ {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory} {σ : StructuredFamily (fieldStructure D) m k a}
    {r : Scale a.len} {x : TopologicalSimplex a.len} {c : Scale 0}, (∀ s, r.1 x < c.1 s) →
    ∀ {d : Local.Index n} {ρ : ((fieldBord D).obj d).obj (op (SimplexCategory.mk 0))},
    IsWindowAt σ x c 0 (ρ : StructuredFamily (fieldStructure D) _ _ _) → Y.Mem ρ →
    ∀ lo hi : Fin n → C(TopologicalSimplex a.len, ℝ),
    (∀ (i : Fin n) s,
      ((StructuredFamily.family (ρ : StructuredFamily (fieldStructure D) _ _ _)).intervals i).lo 0 s
          < lo i x ∧
        hi i x < ((StructuredFamily.family
          (ρ : StructuredFamily (fieldStructure D) _ _ _)).intervals i).hi (Fin.last _) s) →
    ∃ O ∈ 𝓝 x, ∀ {d' : Local.Index n} {L' : SimplexCategoryᵒᵖ}
      (τ : ((fieldBord D).obj d').obj L')
      (u : C(TopologicalSimplex L'.unop.len, TopologicalSimplex a.len)), range u ⊆ O →
        Stage.IsPiece 0 (trim r σ) (τ : StructuredFamily (fieldStructure D) _ _ _) u →
        (∀ (i : Fin n) s, lo i (u s) ≤ ((StructuredFamily.family
            (τ : StructuredFamily (fieldStructure D) _ _ _)).intervals i).lo 0 s ∧
          ((StructuredFamily.family
            (τ : StructuredFamily (fieldStructure D) _ _ _)).intervals i).hi (Fin.last _) s ≤
              hi i (u s)) →
        Y.Mem τ

variable {U : Fin (N + 1) → D.Value → Prop} (hU : ∀ i, IsOpen {v | U i v})

include hU in
/-- The locally small bordisms of open properties have the margin property for windows. -/
theorem hasWindowMargin_locallySmallSub : HasWindowMargin (locallySmallSub D U) := by
  intro m k a σ r x c hc d ρ hw hρ lo hi hlohi
  classical
  let ρs : StructuredFamily (fieldStructure D) _ _ _ := ρ
  let pt : TopologicalSimplex 0 := stdSimplex.vertex 0
  have hr : r.1 x < 1 := (hc pt).trans_le (c.2 pt).2
  let c₀ : ℝ := (r.1 x + 1) / 2
  have hrc : r.1 x < c₀ := by simp only [c₀]; linarith
  obtain ⟨O₀, -, hpt, hO₀⟩ := (Opens.mem_locallySmallSub_iff D U ρ).1 hρ pt
  obtain ⟨col, hcol, hcolU⟩ := hO₀ (l := 0) (ContinuousMap.id _) fun y _ => by
    rwa [point_eq y pt]
  have hin : ∀ z : Point n a.len, z ∈ closedWindow σ r c₀ 0 lo hi → z.2 = x →
      ((z.1, pt) : Point n 0) ∈ ρs.family.total :=
    fun z hz hx => hw.mem_total_of_mem_closedWindow hc (fun i _ => hlohi i) hz hx pt
  have hval := (σ.str : TangentField D σ.family.total).continuous_value
  choose V hV hVU using fun i => isOpen_induced_iff.1 ((hU i).preimage hval)
  have hmemV : ∀ i (q : σ.family.total), q.1 ∈ V i ↔ U i (value σ q) :=
    fun i q => Set.ext_iff.1 (hVU i) q
  let col' : ↥(closedWindow σ r c₀ 0 lo hi ∩ Prod.snd ⁻¹' {x}) → Fin (N + 1) :=
    fun z => col ⟨(z.1.1, pt), hin z.1 z.2.1 z.2.2⟩
  have hcol' : IsLocallyConstant col' := hcol.comp_continuous
    ((continuous_subtype_val.fst.prodMk continuous_const).subtype_mk _)
  obtain ⟨O, hO, e, he, heV⟩ := exists_colouring_nhds (X := Point n a.len) continuous_snd
    (isCompact_closedWindow σ r (by linarith [(r.2 x).1]) (by simp only [c₀]; linarith) 0 lo hi)
    hV hcol' fun z => by
      obtain ⟨⟨q, s⟩, hz, rfl⟩ := z
      refine (hmemV _ ⟨(q, s), hz.1⟩).2 ?_
      exact (hw.value_eq _ (hin _ hz rfl)) ▸ hcolU ⟨(q, pt), hin _ hz rfl⟩
  refine ⟨O ∩ {s | r.1 s < c₀},
    inter_mem hO ((isOpen_lt r.1.continuous continuous_const).mem_nhds hrc),
    fun {d' L'} τ u hu hτ hspan => ?_⟩
  let τs : StructuredFamily (fieldStructure D) _ _ _ := τ
  have hτσ : Stage.IsPiece 0 σ τs u := (isPiece_trim r σ).trans hτ
  have hz : ∀ q : τs.family.total, ((q.1.1, u q.1.2) : Point n a.len) ∈
      closedWindow σ r c₀ 0 lo hi ∩ Prod.snd ⁻¹' O := fun q =>
    ⟨mem_closedWindow_of_isPiece hτ (fun i _ => hspan i) q.2 (hu ⟨_, rfl⟩).2.le, (hu ⟨_, rfl⟩).1⟩
  refine Opens.smallSub_le_locallySmallSub D U τ
    ⟨fun q => e ⟨_, hz q⟩, he.comp_continuous ((continuous_subtype_val.fst.prodMk
      (u.continuous.comp continuous_subtype_val.snd)).subtype_mk _), fun q => ?_⟩
  rw [show value τs q = value σ _ from hτσ.value_eq q.1 q.2]
  exact (hmemV _ ⟨_, hτσ.mem_total q.1 q.2⟩).1 (heV ⟨_, hz q⟩)

/-- Among intervals trimmed by a number below one, one with a later start has a later end. -/
theorem pointIntervals_hi_lt_hi (I : IntervalGrid k a.len) (c : Scale 0) (i : Fin n)
    (y y' : Fin (k i + 1)) (s : TopologicalSimplex 0) (hc : c.1 s < 1)
    (h : (pointIntervals I x c i).lo y s < (pointIntervals I x c i).lo y' s) :
    (pointIntervals I x c i).hi y s < (pointIntervals I x c i).hi y' s := by
  change (1 + c.1 s) / 2 * (I i).lo y x + (1 - c.1 s) / 2 * (I i).hi y x <
    (1 + c.1 s) / 2 * (I i).lo y' x + (1 - c.1 s) / 2 * (I i).hi y' x at h
  change (1 - c.1 s) / 2 * (I i).lo y x + (1 + c.1 s) / 2 * (I i).hi y x <
    (1 - c.1 s) / 2 * (I i).lo y' x + (1 + c.1 s) / 2 * (I i).hi y' x
  rcases le_total y y' with hy | hy
  · nlinarith [(I i).monotone_lo x hy, (I i).monotone_hi x hy, (c.2 s).1, hc]
  · nlinarith [(I i).monotone_lo x hy, (I i).monotone_hi x hy, (c.2 s).1, hc]

/-- Strict positions of finitely many cuts among the trimmed intervals at a parameter persist near
it. -/
theorem eventually_strictPositions (I : IntervalGrid k a.len) (i : Fin n) (T : Finset (ℚ × ℚ)) :
    ∀ᶠ s in 𝓝 x, ∀ q ∈ T, ∀ y,
      (Cuts.IsStrictlyBefore (pointIntervals I x (Scale.const 0 (r.1 x) (r.2 x)) i) q y
          (stdSimplex.vertex 0) → Cuts.IsStrictlyBefore (trimGrid r I i) q y s) ∧
        (Cuts.IsStrictlyAfter (pointIntervals I x (Scale.const 0 (r.1 x) (r.2 x)) i) q y
          (stdSimplex.vertex 0) → Cuts.IsStrictlyAfter (trimGrid r I i) q y s) := by
  refine T.eventually_all.2 fun q _ => Filter.eventually_all.2 fun y => ?_
  rw [eventually_and]
  have hlo := ((trimGrid r I i).continuous_lo y).tendsto x
  have hhi := ((trimGrid r I i).continuous_hi y).tendsto x
  constructor <;> rw [eventually_imp_distrib_left] <;> intro h
  · exact (hlo.eventually_const_lt h.1).and (hhi.eventually_const_lt h.2)
  · exact (hlo.eventually_lt_const h.1).and (hhi.eventually_lt_const h.2)

/-- Cuts inside regular cuts of a window are regular along its closed window over nearby
parameters. -/
theorem IsWindowAt.eventually_regular {j : ℕ}
    {ρ : StructuredFamily (fieldStructure D) m' k' (SimplexCategory.mk 0)}
    (hw : IsWindowAt σ x c j ρ) (hc : ∀ s, r.1 x < c.1 s) {c₀ : ℝ} (h₀ : 0 < c₀) (h₁ : c₀ < 1)
    {lo hi : Fin n → C(TopologicalSimplex a.len, ℝ)}
    (hlohi : ∀ i : Fin n, j ≤ (i : ℕ) → ∀ s, (ρ.family.intervals i).lo 0 s < lo i x ∧
      hi i x < (ρ.family.intervals i).hi (Fin.last _) s)
    (i : Fin n) {S T : Finset (ℚ × ℚ)} (hS : ∀ q ∈ S, Cuts.IsRegularCut ρ.family i q)
    (hTS : ∀ q ∈ T, ∃ c' ∈ S, c'.1 < q.1 ∧ q.2 < c'.2) :
    ∀ᶠ s in 𝓝 x, ∀ z ∈ closedWindow σ r c₀ j lo hi, z.2 = s → ∀ q ∈ T,
      z.1.2 i ∈ Icc (q.1 : ℝ) q.2 →
        SurjectsOntoTimesFrom (verticalTangent σ.family.total z) i := by
  refine eventually_forall_fibre continuous_snd
    (isCompact_closedWindow σ r h₀ h₁ j lo hi) fun z hz hzx => ?_
  have hti : Continuous fun y : Point n a.len => y.1.2 i :=
    (continuous_apply i).comp (continuous_snd.comp continuous_fst)
  have : ∀ᶠ y in 𝓝 z, ∀ q ∈ T, y ∈ closedWindow σ r c₀ j lo hi →
      y.1.2 i ∈ Icc (q.1 : ℝ) q.2 →
        SurjectsOntoTimesFrom (verticalTangent σ.family.total y) i := by
    refine T.eventually_all.2 fun q hq => ?_
    by_cases hzq : z.1.2 i ∈ Icc (q.1 : ℝ) q.2
    · obtain ⟨c', hc', h₁', h₂'⟩ := hTS q hq
      have hzρ := hw.mem_total_of_mem_closedWindow hc hlohi hz hzx (stdSimplex.vertex 0)
      have hsur := hS c' hc' _ hzρ
        ⟨(Rat.cast_le.2 h₁'.le).trans hzq.1, hzq.2.trans (Rat.cast_le.2 h₂'.le)⟩
      rw [hw.verticalTangent_eq hzρ,
        show ((z.1, x) : Point n a.len) = z from Prod.ext rfl hzx.symm] at hsur
      exact (eventually_surjectsOntoTimesFrom σ.family.isBordismFamily_total hz.1 hsur).mono
        fun y hy hyZ _ => hy hyZ.1
    · exact ((isClosed_Icc.preimage hti).isOpen_compl.eventually_mem hzq).mono
        fun y hy _ hyq => absurd hyq hy
  exact this.mono fun y hy hyZ q hq => hy q hq hyZ

/-- Two families of intervals among which a chain is placed alike have the same slots, with the
same keys. -/
theorem exists_slot_map_of_first_iff {k l l' : ℕ} {I : IntervalFamily k l}
    {I' : IntervalFamily k l'} {T : Cuts.CutChain}
    (h : ∀ q ∈ T.cuts, ∀ y, Cuts.First I q y ↔ Cuts.First I' q y) :
    ∃ hcuts : Cuts.insideCuts I T = Cuts.insideCuts I' T, ∀ e : Cuts.Slot I T,
      Cuts.slotKey (Sum.map id (fun q => (⟨q.1, hcuts ▸ q.2⟩ : ↥(Cuts.insideCuts I' T))) e :
        Cuts.Slot I' T) = Cuts.slotKey e := by
  classical
  refine ⟨Finset.ext fun q => ?_, ?_⟩
  · rw [Cuts.mem_insideCuts, Cuts.mem_insideCuts]
    exact and_congr_right fun hq => by rw [h q hq, h q hq]
  rintro (y | q)
  · rfl
  · have : Cuts.position I' q.1 = Cuts.position I q.1 := by
      refine congrArg Finset.card (Finset.filter_congr fun y _ => not_congr ?_)
      exact (h q.1 (Cuts.mem_insideCuts.1 q.2).1 y).symm
    exact congrArg (fun k : ℕ => toLex (2 * k, toLex q.1)) this

/-- Between neighbouring slots of a chain finer than that of a window, and of narrower intervals,
lies a window of the direction below whose ends lie strictly outside. -/
theorem IsWindowAt.exists_slab_of_refines {i : Fin n} {d : Local.Index n}
    {ρ : ((fieldBord D).obj d).obj (op (SimplexCategory.mk 0))} {Y : Local.Sub (fieldBord D)}
    {S T : Cuts.CutChain}
    (hw : IsWindowAt σ x c ((i : ℕ) + 1) (ρ : StructuredFamily (fieldStructure D) _ _ _))
    (hS : Stage.IsValidChain Y i (ρ : StructuredFamily (fieldStructure D) _ _ _) S)
    {I' : IntervalFamily (k i) 0} {s₀ : TopologicalSimplex 0}
    (hT : Cuts.IsPlacedChain I' T)
    (hlo : ∀ y, (pointIntervals σ.family.intervals x c i).lo y s₀ < I'.lo y s₀)
    (hhi : ∀ y, I'.hi y s₀ < (pointIntervals σ.family.intervals x c i).hi y s₀)
    (href : ∀ c' ∈ S.cuts, ∃ q ∈ T.cuts, c'.1 < q.1 ∧ q.2 < c'.2) {u' v' : Cuts.Slot I' T}
    (hbetween : ∀ q : ↥(Cuts.insideCuts I' T),
      ¬(Cuts.slotKey u' < Cuts.slotKey (Sum.inr q : Cuts.Slot I' T) ∧
        Cuts.slotKey (Sum.inr q : Cuts.Slot I' T) < Cuts.slotKey v')) :
    ∃ (d' : Local.Index n) (ρ' : ((fieldBord D).obj d').obj (op (SimplexCategory.mk 0))),
      Y.Mem ρ' ∧ IsWindowAt σ x c i (ρ' : StructuredFamily (fieldStructure D) _ _ _) ∧
      (((StructuredFamily.family
          (ρ' : StructuredFamily (fieldStructure D) _ _ _)).intervals i).lo 0 s₀ <
            Cuts.slotLo u' s₀ ∧
        Cuts.slotHi v' s₀ < ((StructuredFamily.family
          (ρ' : StructuredFamily (fieldStructure D) _ _ _)).intervals i).hi (Fin.last _) s₀) ∧
      ∀ j, j ≠ i → ∀ p, ((StructuredFamily.family
          (ρ' : StructuredFamily (fieldStructure D) _ _ _)).intervals j).lo 0 p =
          ((StructuredFamily.family
            (ρ : StructuredFamily (fieldStructure D) _ _ _)).intervals j).lo 0 p ∧
        ((StructuredFamily.family
          (ρ' : StructuredFamily (fieldStructure D) _ _ _)).intervals j).hi (Fin.last _) p =
          ((StructuredFamily.family
            (ρ : StructuredFamily (fieldStructure D) _ _ _)).intervals j).hi (Fin.last _) p := by
  classical
  obtain ⟨θ, hθ⟩ := hw.intervals i (Nat.lt_succ_self _)
  obtain ⟨u, v, huv, hbetween', hlo', hhi'⟩ := Cuts.exists_slots_of_refines
    (fun q hq => hθ.isPlaced (hS.placed q hq)) hT hlo hhi href hbetween
  have hsub := Finset.Subset.refl S.cuts
  let um := Cuts.slotMap hθ hS.placed hsub u
  let vm := Cuts.slotMap hθ hS.placed hsub v
  have hum : Cuts.slotLo um = Cuts.slotLo u :=
    funext fun s => (Cuts.slotLo_slotMap hθ hS.placed hsub u s).1
  have hvm : Cuts.slotHi vm = Cuts.slotHi v :=
    funext fun s => (Cuts.slotLo_slotMap hθ hS.placed hsub v s).2
  have hY : Stage.slabCondition Y i (ρ : StructuredFamily (fieldStructure D) _ _ _)
      (Cuts.slotLo um) (Cuts.slotHi vm) := by
    rw [hum, hvm]
    exact hθ.isFine (P' := Stage.slabCondition Y i (ρ : StructuredFamily (fieldStructure D) _ _ _))
      (fun _ _ h => h) hS.placed hS.fine u v huv hbetween'
  obtain ⟨d₁, ρ₁, hρ₁, hw₁, hspan₁, hbox₁⟩ := hw.exists_slab (i := i) hS
    (u := um) (v := vm) (Cuts.slotKey_slotMap_le hθ hS.placed hsub huv) hY
  refine ⟨d₁, ρ₁, hρ₁, hw₁, ?_, hbox₁⟩
  rw [(hspan₁ _).1, (hspan₁ _).2, hum, hvm]
  exact ⟨hlo', hhi'⟩

/-- A chain strictly placed among intervals at one parameter, and likewise among further ones, is
placed among both, with the same cuts first. -/
theorem isPlacedChain_of_strict {k l : ℕ} {I : IntervalFamily k 0} {J : IntervalFamily k l}
    {T : Cuts.CutChain} {pt : TopologicalSimplex 0}
    (hT : ∀ q ∈ T.cuts, ∀ y, Cuts.IsStrictlyBefore I q y pt ∨ Cuts.IsStrictlyAfter I q y pt)
    (h : ∀ q ∈ T.cuts, ∀ y s, (Cuts.IsStrictlyBefore I q y pt → Cuts.IsStrictlyBefore J q y s) ∧
      (Cuts.IsStrictlyAfter I q y pt → Cuts.IsStrictlyAfter J q y s)) :
    Cuts.IsPlacedChain I T ∧ Cuts.IsPlacedChain J T ∧
      ∀ q ∈ T.cuts, ∀ y, Cuts.First J q y ↔ Cuts.First I q y := by
  have hI₁ : ∀ q y, Cuts.IsStrictlyBefore I q y pt → Cuts.First I q y := fun q y hb s => by
    rw [point_eq s pt]
    exact ⟨hb.1.le, hb.2.le⟩
  have hI₂ : ∀ q y, Cuts.IsStrictlyAfter I q y pt → Cuts.After I q y := fun q y ha =>
    Or.inl fun s => by
      rw [point_eq s pt]
      exact ⟨ha.1, ha.2.le⟩
  have hJ₁ : ∀ q ∈ T.cuts, ∀ y, Cuts.IsStrictlyBefore I q y pt → Cuts.First J q y :=
    fun q hq y hb s => ⟨((h q hq y s).1 hb).1.le, ((h q hq y s).1 hb).2.le⟩
  have hJ₂ : ∀ q ∈ T.cuts, ∀ y, Cuts.IsStrictlyAfter I q y pt → Cuts.After J q y :=
    fun q hq y ha => Or.inl fun s => ⟨((h q hq y s).2 ha).1, ((h q hq y s).2 ha).2.le⟩
  refine ⟨fun q hq y => (hT q hq y).imp (hI₁ q y) (hI₂ q y),
    fun q hq y => (hT q hq y).imp (hJ₁ q hq y) (hJ₂ q hq y), fun q hq y => ?_⟩
  rcases hT q hq y with hb | ha
  · exact iff_of_true (hJ₁ q hq y hb) (hI₁ q y hb)
  · exact iff_of_false (fun hf => (hJ₂ q hq y ha).not_first (stdSimplex.vertex 0) (hf _))
      fun hf => (hI₂ q y ha).not_first pt (hf _)

variable {Y : Local.Sub (fieldBord D)} (hY : HasWindowMargin Y)

include hY in
/-- **Margins of one window.** A window of a family at a parameter, for a number above the scale,
in a member of the tower gives a neighbourhood over which all pieces of the trimmed family inside
spans strictly inside the window lie in the member. -/
theorem exists_nhds_mem_stageTower (hc : ∀ s, r.1 x < c.1 s) {j : ℕ} (hj : j ≤ n)
    {d : Local.Index n} {ρ : ((fieldBord D).obj d).obj (op (SimplexCategory.mk 0))}
    (hw : IsWindowAt σ x c j (ρ : StructuredFamily (fieldStructure D) _ _ _))
    (hρ : (Stage.stageTower Y j).Mem ρ)
    (lo hi : Fin n → C(TopologicalSimplex a.len, ℝ))
    (hlohi : ∀ i : Fin n, j ≤ (i : ℕ) → ∀ s,
      ((StructuredFamily.family (ρ : StructuredFamily (fieldStructure D) _ _ _)).intervals i).lo 0 s
          < lo i x ∧
        hi i x < ((StructuredFamily.family
          (ρ : StructuredFamily (fieldStructure D) _ _ _)).intervals i).hi (Fin.last _) s) :
    ∃ O ∈ 𝓝 x, ∀ {d' : Local.Index n} {L' : SimplexCategoryᵒᵖ}
      (τ : ((fieldBord D).obj d').obj L')
      (u : C(TopologicalSimplex L'.unop.len, TopologicalSimplex a.len)), range u ⊆ O →
        Stage.IsPiece j (trim r σ) (τ : StructuredFamily (fieldStructure D) _ _ _) u →
        (∀ i : Fin n, j ≤ (i : ℕ) → ∀ s, lo i (u s) ≤ ((StructuredFamily.family
            (τ : StructuredFamily (fieldStructure D) _ _ _)).intervals i).lo 0 s ∧
          ((StructuredFamily.family
            (τ : StructuredFamily (fieldStructure D) _ _ _)).intervals i).hi (Fin.last _) s ≤
              hi i (u s)) →
        (Stage.stageTower Y j).Mem τ := by
  classical
  induction j generalizing d lo hi with
  | zero =>
    obtain ⟨O, hO, h⟩ := hY hc hw hρ lo hi fun i => hlohi i (Nat.zero_le _)
    exact ⟨O, hO, fun τ u hu hτ hspan => h τ u hu hτ fun i => hspan i (Nat.zero_le _)⟩
  | succ j ih =>
  let i : Fin n := ⟨j, hj⟩
  rw [Stage.stageTower_succ hj] at hρ ⊢
  let ρs : StructuredFamily (fieldStructure D) _ _ _ := ρ
  let pt : TopologicalSimplex 0 := stdSimplex.vertex 0
  have hr : r.1 x < 1 := (hc pt).trans_le (c.2 pt).2
  let c₀ : ℝ := (r.1 x + 1) / 2
  have hrc : r.1 x < c₀ := by simp only [c₀]; linarith
  -- the chain of the window and a strictly placed one inside it
  obtain ⟨S, O₀, -, hpt, hO₀⟩ := hρ pt
  have hS : Stage.IsValidChain (Stage.stageTower Y j) i ρs S :=
    hO₀ (m := 0) (ContinuousMap.id _) fun y _ => by rwa [point_eq y pt]
  obtain ⟨θ, hθ⟩ := hw.intervals i (Nat.lt_succ_self j)
  let I := pointIntervals σ.family.intervals x c i
  let I' := pointIntervals σ.family.intervals x (Scale.const 0 (r.1 x) (r.2 x)) i
  have hSI : Cuts.IsPlacedChain I S := fun q hq => hθ.isPlaced (hS.placed q hq)
  have hin : ∀ y, I.lo y pt < I'.lo y pt ∧ I'.hi y pt < I.hi y pt :=
    fun y => pointIntervals_lt_trimGrid hc σ.family.intervals i y pt
  obtain ⟨T, hTS, hST, hT⟩ := Cuts.exists_strict_refinement hSI (fun y => (hin y).1)
    (fun y => (hin y).2)
    fun y y' => pointIntervals_hi_lt_hi σ.family.intervals _ i y y' pt hr
  have hTI' : Cuts.IsPlacedChain I' T := (isPlacedChain_of_strict (J := I') hT
    fun q _ y s => by rw [point_eq s pt]; exact ⟨id, id⟩).1
  -- strict positions and regularity persist
  let It := trimGrid r σ.family.intervals i
  have hnear := eventually_strictPositions (r := r) (x := x) σ.family.intervals i T.cuts
  let Z := closedWindow σ r c₀ (j + 1) lo hi
  have hreg := hw.eventually_regular hc (c₀ := c₀) (by linarith [(r.2 x).1])
    (by simp only [c₀]; linarith) hlohi i (T := T.cuts) hS.regular hTS
  -- the slabs
  let fLo : Cuts.Slot I' T → C(TopologicalSimplex a.len, ℝ) :=
    Sum.elim (fun y => ⟨It.lo y, It.continuous_lo y⟩) fun q => ContinuousMap.const _ (q.1.1 : ℝ)
  let fHi : Cuts.Slot I' T → C(TopologicalSimplex a.len, ℝ) :=
    Sum.elim (fun y => ⟨It.hi y, It.continuous_hi y⟩) fun q => ContinuousMap.const _ (q.1.2 : ℝ)
  have hfx : ∀ e : Cuts.Slot I' T,
      Cuts.slotLo e pt = fLo e x ∧ Cuts.slotHi e pt = fHi e x := by
    rintro (y | q) <;> exact ⟨rfl, rfl⟩
  have hslab : ∀ u' v' : Cuts.Slot I' T, ∃ O ∈ 𝓝 x, Cuts.slotKey u' ≤ Cuts.slotKey v' →
      (∀ q : ↥(Cuts.insideCuts I' T), ¬(Cuts.slotKey u' <
        Cuts.slotKey (Sum.inr q : Cuts.Slot I' T) ∧
          Cuts.slotKey (Sum.inr q : Cuts.Slot I' T) < Cuts.slotKey v')) →
      ∀ {d' : Local.Index n} {L' : SimplexCategoryᵒᵖ} (τ : ((fieldBord D).obj d').obj L')
        (u : C(TopologicalSimplex L'.unop.len, TopologicalSimplex a.len)), range u ⊆ O →
        Stage.IsPiece j (trim r σ) (τ : StructuredFamily (fieldStructure D) _ _ _) u →
        (∀ i' : Fin n, j ≤ (i' : ℕ) → ∀ s,
          Function.update lo i (fLo u') i' (u s) ≤ ((StructuredFamily.family
            (τ : StructuredFamily (fieldStructure D) _ _ _)).intervals i').lo 0 s ∧
          ((StructuredFamily.family
            (τ : StructuredFamily (fieldStructure D) _ _ _)).intervals i').hi (Fin.last _) s ≤
              Function.update hi i (fHi v') i' (u s)) →
        (Stage.stageTower Y j).Mem τ := by
    intro u' v'
    by_cases hb : Cuts.slotKey u' ≤ Cuts.slotKey v' ∧ ∀ q : ↥(Cuts.insideCuts I' T),
      ¬(Cuts.slotKey u' < Cuts.slotKey (Sum.inr q : Cuts.Slot I' T) ∧
        Cuts.slotKey (Sum.inr q : Cuts.Slot I' T) < Cuts.slotKey v')
    swap
    · exact ⟨univ, univ_mem, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hb⟩
    obtain ⟨d₁, ρ₁, hρ₁, hw₁, hspan₁, hbox₁⟩ := hw.exists_slab_of_refines (i := i) hS hTI'
      (fun y => (hin y).1) (fun y => (hin y).2) hST hb.2
    obtain ⟨O, hO, h⟩ := ih (Nat.le_of_succ_le hj) hw₁ hρ₁ (Function.update lo i (fLo u'))
      (Function.update hi i (fHi v')) fun i' hi' s => by
        obtain rfl := point_eq s pt
        rcases eq_or_ne i' i with rfl | hne
        · rw [Function.update_self, Function.update_self, ← (hfx u').1, ← (hfx v').2]
          exact hspan₁
        · rw [(hbox₁ i' hne _).1, (hbox₁ i' hne _).2, Function.update_of_ne hne,
            Function.update_of_ne hne]
          exact hlohi i' (lt_of_le_of_ne hi' fun e => hne (Fin.ext e.symm)) _
    exact ⟨O, hO, fun _ _ => h⟩
  choose O hO hOY using hslab
  refine ⟨{s | r.1 s < c₀} ∩ ({s | ∀ q ∈ T.cuts, ∀ y,
      (Cuts.IsStrictlyBefore I' q y pt → Cuts.IsStrictlyBefore It q y s) ∧
        (Cuts.IsStrictlyAfter I' q y pt → Cuts.IsStrictlyAfter It q y s)} ∩
      ({s | ∀ z ∈ Z, z.2 = s → ∀ q ∈ T.cuts, z.1.2 i ∈ Icc (q.1 : ℝ) q.2 →
        SurjectsOntoTimesFrom (verticalTangent σ.family.total z) i} ∩ ⋂ e, ⋂ e', O e e')),
    inter_mem ((isOpen_lt r.1.continuous continuous_const).mem_nhds hrc) (inter_mem hnear
      (inter_mem hreg (Filter.iInter_mem.2 fun e => Filter.iInter_mem.2 (hO e)))),
    fun {d' L'} τ u hu hτ hspan => ?_⟩
  let τs : StructuredFamily (fieldStructure D) _ _ _ := τ
  have hus : ∀ s, r.1 (u s) < c₀ ∧ _ := fun s => hu ⟨s, rfl⟩
  obtain ⟨θ', hθ'⟩ := hτ.pullback i (Nat.lt_succ_self j)
  let J := DimensionOne.pullGrid u (trimGrid r σ.family.intervals) i
  have hJτ : Cuts.IsPullback J (τs.family.intervals i) id θ' := fun y s => hθ' y s
  obtain ⟨-, hTJ, hiff⟩ := isPlacedChain_of_strict (J := J) hT
    fun q hq y s => (hus s).2.1 q hq y
  obtain ⟨hcuts, hφ⟩ := exists_slot_map_of_first_iff hiff
  let φ : Cuts.Slot J T → Cuts.Slot I' T := Sum.map id fun q => ⟨q.1, hcuts ▸ q.2⟩
  have hτσ : Stage.IsPiece 0 σ τs u := (isPiece_trim r σ).trans (hτ.mono (Nat.zero_le _))
  have hval : Stage.IsValidChain (Stage.stageTower Y j) i τs T := by
    refine ⟨fun q hq => hJτ.isPlaced (hTJ q hq), fun q hq p hp hpq => ?_,
      hJτ.isFine (P := Stage.slabCondition (Stage.stageTower Y j) i τs)
        (fun _ _ h => h) hTJ fun e e' hee' hbetween => ?_⟩
    · rw [hτσ.verticalTangent_eq hp]
      exact (hus p.2).2.2.1 _
        (mem_closedWindow_of_isPiece hτ hspan hp (hus p.2).1.le) rfl q hq hpq
    · intro d'' L'' ω u'' hω hωspan
      have hfe : ∀ f : Cuts.Slot J T, ∀ s,
          Cuts.slotLo f s = fLo (φ f) (u s) ∧ Cuts.slotHi f s = fHi (φ f) (u s) := by
        rintro (y | q) s <;> exact ⟨rfl, rfl⟩
      refine hOY (φ e) (φ e') (by rw [hφ, hφ]; exact hee') (fun q hq => ?_) ω (u.comp u'') ?_
        ((hτ.mono (Nat.le_succ j)).trans hω) fun i' hi' s => ?_
      · rw [hφ e, hφ e'] at hq
        have hmem : q.1 ∈ Cuts.insideCuts J T := by rw [hcuts]; exact q.2
        refine hbetween ⟨q.1, hmem⟩ ?_
        rw [← hφ (Sum.inr ⟨q.1, hmem⟩)]
        exact hq
      · rintro _ ⟨s, rfl⟩
        exact mem_iInter.1 (mem_iInter.1 (hus (u'' s)).2.2.2 _) _
      · rcases eq_or_ne i' i with rfl | hne
        · rw [Function.update_self, Function.update_self]
          refine ⟨le_of_eq_of_le ?_ (hωspan s).1, le_of_le_of_eq (hωspan s).2 ?_⟩
          · exact (hfe e (u'' s)).1.symm
          · exact (hfe e' (u'' s)).2
        · rw [Function.update_of_ne hne, Function.update_of_ne hne]
          have hle : j + 1 ≤ (i' : ℕ) := lt_of_le_of_ne hi' fun e => hne (Fin.ext e.symm)
          exact ⟨(hspan i' hle _).1.trans (hω.span i' s).1,
            (hω.span i' s).2.trans (hspan i' hle _).2⟩
  exact Local.le_locallyMarked (Stage.validMarking (Stage.stageTower Y j) i)
    (Stage.fieldPullbacks D) (fun v _ _ h => Stage.validMarking_pull v h) hval

include hY in
/-- **Margins.** When the first member of a tower has the margin property for windows, the last
member has the margin property. -/
theorem hasMargin_stageTower_of_windowMargin : HasMargin (Stage.stageTower Y n) := by
  intro d l y r s c hc hy hrs
  let ys : StructuredFamily (fieldStructure D) _ _ (SimplexCategory.mk l) := y
  have hw : IsWindowAt ys s (Scale.const 0 c hc) n
      (trim (Scale.const 0 c hc) (DimensionOne.pullField (a := SimplexCategory.mk 0)
        (ContinuousMap.const (TopologicalSimplex 0) s) ys)) := by
    have hiff : ∀ q : Point n 0, q ∈ (trim (Scale.const 0 c hc)
        (DimensionOne.pullField (a := SimplexCategory.mk 0)
          (ContinuousMap.const (TopologicalSimplex 0) s) ys)).family.total ↔
        timeParam q ∈ (trim (Scale.const 0 c hc)
          (DimensionOne.pullField (a := SimplexCategory.mk 0)
            (ContinuousMap.const (TopologicalSimplex 0) s) ys)).family.intervals.box ∧
          ((q.1, s) : Point n l) ∈ ys.family.total := fun q => by
      refine ⟨fun h => ?_, fun ⟨hbox, h⟩ => ?_⟩
      · obtain ⟨β, hβ⟩ := mem_iUnion.1 h
        exact ⟨(mem_trim_part_iff.1 hβ).1, ((Stage.isPiece_pullField 0 _ _).trans
          (isPiece_trim _ _)).mem_total q h⟩
      · obtain ⟨β, hβ⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨β, mem_trim_part_iff.2 ⟨hbox, hβ⟩⟩
    exact ⟨hiff, fun _ _ => rfl, fun i _ => ⟨OrderHom.id, Cuts.isPullback_id _⟩⟩
  obtain ⟨O, hO, h⟩ := exists_nhds_mem_stageTower (r := r) hY (fun _ => hrs) le_rfl hw hy
    (fun _ => 0) (fun _ => 0) fun i hi => absurd hi (not_le.2 i.2)
  obtain ⟨O', hsub, hopen, hmem⟩ := mem_nhds_iff.1 hO
  exact ⟨O', hopen, hmem, fun {l'} u hu => h _ u (hu.trans hsub)
    (Stage.isPiece_pullField n _ u) fun i hi => absurd hi (not_le.2 i.2)⟩

include hU in
/-- The last member of the tower over the locally small bordisms of open properties has the
margin property. -/
theorem hasMargin_stageTower : HasMargin (Stage.stageTower (locallySmallSub D U) n) :=
  hasMargin_stageTower_of_windowMargin (hasWindowMargin_locallySmallSub hU)

end CobordismLow.Tower
