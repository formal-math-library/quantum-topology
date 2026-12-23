import Canon.HigherFusion.Ribbon.Proofs.Bead.LineHeights
import Canon.HigherFusion.Ribbon.Proofs.Bead.PointFamilies
import Canon.HigherFusion.Ribbon.Proofs.Bead.StrandFamilies

/-!
# Families of vertical lines

Points of the first two directions with a colour and a chain of zones, and over each a height
along the last direction of that chain, make a family with beads of vertical lines.

## Main definitions

* `HigherFusion.Bead.linePoint e t`, `HigherFusion.Bead.lineFoot p`: the point of a line at a
  time and the foot of a point.
* `HigherFusion.Bead.lineMember`: the lines over a configuration.

## Main results

* `HigherFusion.Bead.isBeadFamily_lineMember`: they form families with beads.
-/

open CategoryTheory Set Filter Canon.Bordism HigherBord HigherTangle
open CobordismLow (totalSet)
open TangleGeneral.Continuous
open TangleGeneral.Excision (timesInside)
open TangleGeneral.Labels (PathSpace union_eq_part)
open scoped Topology unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace HigherFusion.Bead

/-- The numbers of intervals of the first two directions. -/
abbrev baseLengths (K : Fin (2 + 1) → ℕ) : Fin (2 + 0) → ℕ :=
  fun i ↦ K i.castSucc

/-- The point of a vertical line at a time. -/
def linePoint (e : Canon.Bordism.Ambient (2 + 0)) (t : ℝ) : Canon.Bordism.Ambient (2 + 1) :=
  (e.1, Fin.snoc e.2 t)

/-- The foot of a point in the first two directions. -/
def lineFoot (p : Canon.Bordism.Ambient (2 + 1)) : Canon.Bordism.Ambient (2 + 0) :=
  (p.1, fun i ↦ p.2 i.castSucc)

/-- The foot of a point of a line. -/
theorem lineFoot_linePoint (e : Canon.Bordism.Ambient (2 + 0)) (t : ℝ) :
    lineFoot (linePoint e t) = e :=
  Prod.ext rfl (funext fun _ ↦ Fin.snoc_castSucc (α := fun _ : Fin (2 + 1) ↦ ℝ) ..)

/-- The last time of a point of a line. -/
theorem linePoint_last (e : Canon.Bordism.Ambient (2 + 0)) (t : ℝ) :
    (linePoint e t).2 2 = t :=
  Fin.snoc_last (α := fun _ : Fin (2 + 1) ↦ ℝ) t e.2

/-- The other times of a point of a line. -/
theorem linePoint_castSucc (e : Canon.Bordism.Ambient (2 + 0)) (t : ℝ) (i : Fin (2 + 0)) :
    (linePoint e t).2 i.castSucc = e.2 i :=
  Fin.snoc_castSucc (α := fun _ : Fin (2 + 1) ↦ ℝ) ..

/-- A point is the point of the line over its foot at its last time. -/
theorem linePoint_lineFoot (p : Canon.Bordism.Ambient (2 + 1)) :
    linePoint (lineFoot p) (p.2 2) = p :=
  Prod.ext rfl (Fin.snoc_init_self (α := fun _ : Fin (2 + 1) ↦ ℝ) p.2)

/-- The points of lines are continuous. -/
theorem continuous_linePoint :
    Continuous fun a : Canon.Bordism.Ambient (2 + 0) × ℝ ↦ linePoint a.1 a.2 :=
  (continuous_fst.comp continuous_fst).prodMk
    (Continuous.finSnoc (continuous_snd.comp continuous_fst) continuous_snd)

/-- The feet are continuous. -/
theorem continuous_lineFoot : Continuous lineFoot := by
  unfold lineFoot
  fun_prop

variable {S : Type} [TopologicalSpace S] {c : ℕ} {K : Fin (2 + 1) → ℕ}

/-- A colour and a height, with the constant path. -/
def verticalLabel (x : S × ℝ) : PathSpace (beadPlane S) :=
  ⟨(x, ContinuousMap.const I (basePoint 0 2 1)), rfl⟩

/-- The points of the lines over a configuration. -/
def lineSet (μ : TangMember (chainPlane S c (SimplexCategory.mk (K 2))) (baseLengths K))
    (lo hi : Fin (K 2 + 1) → ℝ) : Set (Canon.Bordism.Ambient (2 + 1)) :=
  {p | lineFoot p ∈ μ.base.union ∧ p.2 2 ∈ Ioo (lo 0) (hi (Fin.last _))}

open Classical in
/-- **The lines over a configuration** with given intervals of the last direction and heights. -/
def lineMember (μ : TangMember (chainPlane S c (SimplexCategory.mk (K 2))) (baseLengths K))
    (lo hi : Fin (K 2 + 1) → ℝ) (h : Canon.Bordism.Ambient (2 + 0) → ℝ → ℝ) :
    TangMember (beadPlane S) K :=
  ⟨⟨Fin.lastCases (motive := fun i ↦ Fin (K i + 1) → ℝ) lo μ.base.lo,
      Fin.lastCases (motive := fun i ↦ Fin (K i + 1) → ℝ) hi μ.base.hi, fun _ ↦ lineSet μ lo hi⟩,
    fun p ↦ if p ∈ lineSet μ lo hi then
      (μ.label (lineFoot p)).map fun z ↦ verticalLabel (z.1.1.1, h (lineFoot p) (p.2 2))
    else none⟩

variable {μ : TangMember (chainPlane S c (SimplexCategory.mk (K 2))) (baseLengths K)}
  {lo hi : Fin (K 2 + 1) → ℝ} {h : Canon.Bordism.Ambient (2 + 0) → ℝ → ℝ}

/-- The intervals of the last direction of the lines. -/
theorem lineMember_lo_last : (lineMember μ lo hi h).base.lo 2 = lo := by
  change (lineMember μ lo hi h).base.lo (Fin.last 2) = lo
  simp only [lineMember, Fin.lastCases_last]

/-- Their right ends. -/
theorem lineMember_hi_last : (lineMember μ lo hi h).base.hi 2 = hi := by
  change (lineMember μ lo hi h).base.hi (Fin.last 2) = hi
  simp only [lineMember, Fin.lastCases_last]

/-- The intervals of the first directions of the lines. -/
theorem lineMember_lo_castSucc (i : Fin (2 + 0)) :
    (lineMember μ lo hi h).base.lo i.castSucc = μ.base.lo i :=
  Fin.lastCases_castSucc (motive := fun i : Fin (2 + 1) ↦ Fin (K i + 1) → ℝ) ..

/-- Their right ends. -/
theorem lineMember_hi_castSucc (i : Fin (2 + 0)) :
    (lineMember μ lo hi h).base.hi i.castSucc = μ.base.hi i :=
  Fin.lastCases_castSucc (motive := fun i : Fin (2 + 1) ↦ Fin (K i + 1) → ℝ) ..

/-- The points of the lines. -/
theorem union_lineMember : (lineMember μ lo hi h).base.union = lineSet μ lo hi :=
  union_eq_part _

/-- The labels of the lines. -/
theorem label_lineMember {p : Canon.Bordism.Ambient (2 + 1)} {z : PathSpace (beadPlane S)}
    (hz : (lineMember μ lo hi h).label p = some z) :
    p ∈ lineSet μ lo hi ∧ ∃ z₀, μ.label (lineFoot p) = some z₀ ∧
      z = verticalLabel (z₀.1.1.1, h (lineFoot p) (p.2 2)) := by
  simp only [lineMember] at hz
  split_ifs at hz with hp
  obtain ⟨z₀, h₀, rfl⟩ := Option.map_eq_some_iff.1 hz
  exact ⟨hp, z₀, h₀, rfl⟩

/-- Lines have constant paths. -/
theorem isVerticalMember_lineMember (e : Canon.Bordism.Ambient (2 + 1))
    (z : PathSpace (beadPlane S)) (hz : (lineMember μ lo hi h).label e = some z) :
    z.1.2 = ContinuousMap.const I (basePoint 0 2 1) := by
  obtain ⟨-, z₀, -, rfl⟩ := label_lineMember hz
  rfl

variable {P : Type} [TopologicalSpace P]
  {μ : P → TangMember (chainPlane S c (SimplexCategory.mk (K 2))) (baseLengths K)}
  {lo hi : Fin (K 2 + 1) → C(P, ℝ)} {h : P → Canon.Bordism.Ambient (2 + 0) → ℝ → ℝ}

/-- The times of the lines over a family of configurations. -/
def lineDomain (μ : P → TangMember (chainPlane S c (SimplexCategory.mk (K 2))) (baseLengths K))
    (lo hi : Fin (K 2 + 1) → C(P, ℝ)) : Set ((Canon.Bordism.Ambient (2 + 0) × P) × ℝ) :=
  {a | a.1 ∈ totalSet (fun s ↦ (μ s).base) ∧ a.2 ∈ Ioo (lo 0 a.1.2) (hi (Fin.last _) a.1.2)}

/-- The lines over a family of configurations form a family of tangles. -/
theorem isTangFamily_lineMember (hμ : IsTangFamily μ) (hlh : ∀ j s, lo j s < hi j s)
    (hlo : ∀ s, Monotone fun j ↦ lo j s) (hhi : ∀ s, Monotone fun j ↦ hi j s)
    (hh : ContinuousOn (fun a : (Canon.Bordism.Ambient (2 + 0) × P) × ℝ ↦ h a.1.2 a.1.1 a.2)
      (lineDomain μ lo hi)) :
    IsTangFamily fun s ↦ lineMember (μ s) (lo · s) (hi · s) (h s) := by
  obtain ⟨G, hG⟩ := hμ.isMemberFamily
  obtain ⟨w, hw, hwv⟩ := hμ.exists_label
  have hM := isParamFamilyIn_part G hG hμ
  have hpart : ∀ (e : Canon.Bordism.Ambient (2 + 0)) (s : P),
      (e, s) ∈ G.part 0 ↔ e ∈ (μ s).base.union := fun e s ↦
    Set.ext_iff.1 (fibre_part_eq_union G hG s) e
  have hlo₀ : ∀ s i j, (μ s).base.lo i j = G.grid.lo i j s := fun s i j ↦ by
    rw [← congrFun hG s]
    rfl
  have hhi₀ : ∀ s i j, (μ s).base.hi i j = G.grid.hi i j s := fun s i j ↦ by
    rw [← congrFun hG s]
    rfl
  let Gr : ParamGrid K P :=
    { lo := Fin.lastCases (motive := fun i ↦ Fin (K i + 1) → C(P, ℝ)) lo G.grid.lo
      hi := Fin.lastCases (motive := fun i ↦ Fin (K i + 1) → C(P, ℝ)) hi G.grid.hi
      lo_lt_hi := fun i ↦ by
        refine Fin.lastCases ?_ (fun i ↦ ?_) i
        · simp only [Fin.lastCases_last]
          exact hlh
        · simp only [Fin.lastCases_castSucc]
          exact G.grid.lo_lt_hi i
      monotone_lo := fun i ↦ by
        refine Fin.lastCases ?_ (fun i ↦ ?_) i
        · simp only [Fin.lastCases_last]
          exact hlo
        · simp only [Fin.lastCases_castSucc]
          exact G.grid.monotone_lo i
      monotone_hi := fun i ↦ by
        refine Fin.lastCases ?_ (fun i ↦ ?_) i
        · simp only [Fin.lastCases_last]
          exact hhi
        · simp only [Fin.lastCases_castSucc]
          exact G.grid.monotone_hi i }
  let proj : Canon.Bordism.Ambient (2 + 1) × P → Canon.Bordism.Ambient (2 + 0) × P :=
    fun q ↦ (lineFoot q.1, q.2)
  have hproj : Continuous proj :=
    (continuous_lineFoot.comp continuous_fst).prodMk continuous_snd
  have hmem : ∀ q : Canon.Bordism.Ambient (2 + 1) × P,
      q ∈ totalSet (fun s ↦ (lineMember (μ s) (lo · s) (hi · s) (h s)).base) ↔
        q.1 ∈ lineSet (μ q.2) (lo · q.2) (hi · q.2) := fun q ↦ by
    change q.1 ∈ (lineMember (μ q.2) (lo · q.2) (hi · q.2) (h q.2)).base.union ↔ _
    rw [union_lineMember]
  have hrange : IsOpen {q : Canon.Bordism.Ambient (2 + 1) × P |
      q.1.2 2 ∈ Ioo (lo 0 q.2) (hi (Fin.last _) q.2)} := by
    simp only [mem_Ioo, ofPred_and]
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
  refine isTangFamily_of_lastGraphs Gr (fun s i j ↦ ?_) (fun s i j ↦ ?_)
    (fun q hq ↦ hμ.fst_eq_zero q.2 _ ((hmem q).1 hq).1) (fun q hq i ↦ ?_)
    (fun q hq hbox ↦ ?_) (fun q hq i hi' j ↦ ?_) (fun s p hp ↦ ?_) (fun q hq ↦ ?_) ?_
  · revert j
    refine Fin.lastCases (fun j ↦ ?_) (fun i j ↦ ?_) i
    · simp only [lineMember, Gr, Fin.lastCases_last]
    · simp [lineMember, Gr, hlo₀]
  · revert j
    refine Fin.lastCases (fun j ↦ ?_) (fun i j ↦ ?_) i
    · simp only [lineMember, Gr, Fin.lastCases_last]
    · simp [lineMember, Gr, hhi₀]
  · obtain ⟨h₁, h₂⟩ := (hmem q).1 hq
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp only [lineMember, Fin.lastCases_last]
      exact h₂
    · simp only [lineMember, Fin.lastCases_castSucc, hlo₀, hhi₀]
      exact hM.mem_box (proj q) ((hpart _ _).2 h₁) i
  · refine (hmem q).2 ⟨(hpart _ _).1 (hM.isClosed (proj q) (map_mem_closure hproj hq fun x hx ↦
      (hpart _ _).2 ((hmem x).1 hx).1) fun i ↦ ?_), ?_⟩
    · have hb := hbox i.castSucc
      simp only [lineMember, Fin.lastCases_castSucc, hlo₀, hhi₀] at hb
      exact hb
    · change q.1.2 (Fin.last 2) ∈ Ioo _ _
      have hb : q.1.2 (Fin.last 2) ∈ Ioo ((lineMember (μ q.2) (lo · q.2) (hi · q.2) (h q.2)).base.lo
          (Fin.last 2) 0) ((lineMember (μ q.2) (lo · q.2) (hi · q.2) (h q.2)).base.hi (Fin.last 2)
            (Fin.last _)) := hbox (Fin.last 2)
      simp only [lineMember, Fin.lastCases_last] at hb
      exact hb
  · obtain ⟨i, rfl⟩ : ∃ i' : Fin (2 + 0), i'.castSucc = i := Fin.exists_castSucc_eq.2 hi'
    simp only [lineMember, Fin.lastCases_castSucc]
    exact notMem_Icc_of_point hμ (q := proj q) ((hmem q).1 hq).1 i j
  · rw [union_lineMember] at hp
    simp only [lineMember, if_neg hp]
  · obtain ⟨hfoot, ht⟩ := (hmem q).1 hq
    obtain ⟨U, W, b, hU, hW, hqW, hb, hbmem, huniq⟩ := exists_pointSection hμ (q := proj q) hfoot
    let base : P → GraphSpace := fun s ↦ (0, Fin.snoc (b s).2 0)
    let ρ : ℝ × P → GraphSpace := fun x ↦ base x.2 + x.1 • lastAxis
    let O : Set (ℝ × P) := {x | x.2 ∈ U ∧ x.1 ∈ Ioo (lo 0 x.2) (hi (Fin.last _) x.2)}
    have hbc : ContinuousOn base U :=
      continuousOn_const.prodMk ((Continuous.finSnoc continuous_id continuous_const :
        Continuous fun u : Fin (2 + 0) → ℝ ↦ (Fin.snoc u 0 : Fin (2 + 1) → ℝ)).comp_continuousOn
          (continuous_snd.comp_continuousOn hb))
    have hO : IsOpen O := by
      change IsOpen (Prod.snd ⁻¹' U ∩
        ({x : ℝ × P | lo 0 x.2 < x.1} ∩ {x | x.1 < hi (Fin.last _) x.2}))
      refine (hU.preimage continuous_snd).inter ?_
      exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
    have hρ : IsSmoothAlongFibres ρ O :=
      (isSmoothAlongFibres_of_snd (f := base) (hbc.comp continuousOn_snd fun x hx ↦ hx.1)).add
        (IsSmoothAlongFibres.comp_left (f := fun x : ℝ × P ↦ x.1)
          (IsSmoothAlongFibres.of_contDiff (g := fun t : ℝ ↦ t) contDiff_id)
          ((ContinuousLinearMap.id ℝ ℝ).smulRight lastAxis))
    have hincl : ∀ s t, (b s, s) ∈ totalSet (fun s ↦ (μ s).base) →
        inclLinear (2 + 1) 0 (ρ (t, s)) = linePoint (b s) t := fun s t hs ↦ by
      refine Prod.ext ((funext fun j ↦ by simp [inclLinear]).trans
        (hμ.fst_eq_zero s _ hs).symm) (funext fun i ↦ ?_)
      change (Fin.snoc (b s).2 0 : Fin (2 + 1) → ℝ) i + t * (Pi.single 2 1 : Fin (2 + 1) → ℝ) i =
        (Fin.snoc (b s).2 t : Fin (2 + 1) → ℝ) i
      refine Fin.lastCases ?_ (fun i ↦ ?_) i
      · rw [Fin.snoc_last, Fin.snoc_last, show Fin.last 2 = 2 from rfl, Pi.single_eq_same]
        ring
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc,
          Pi.single_eq_of_ne (show i.castSucc ≠ (2 : Fin (2 + 1)) from (Fin.castSucc_lt_last i).ne)]
        ring
    refine ⟨O, proj ⁻¹' W ∩ {q | q.1.2 2 ∈ Ioo (lo 0 q.2) (hi (Fin.last _) q.2)}, ρ,
      ⟨hO, (hW.preimage hproj).inter hrange, hρ, fun x hx ↦ ?_, fun x hx ↦ ?_,
        fun x hx hxM ↦ ?_⟩, ⟨hqW, ht⟩, fun z hz ↦ ?_⟩
    · rw [hmem]
      change inclLinear (2 + 1) 0 (ρ (x.1, x.2)) ∈ _
      rw [hincl x.2 x.1 (hbmem _ hx.1)]
      refine ⟨?_, ?_⟩
      · rw [lineFoot_linePoint]
        exact hbmem _ hx.1
      · rw [linePoint_last]
        exact hx.2
    · change lastTime (base x.2 + x.1 • lastAxis) = x.1
      rw [map_add, map_smul, lastTime_lastAxis, smul_eq_mul, mul_one]
      have h0 : lastTime (base x.2) = 0 :=
        Fin.snoc_last (α := fun _ : Fin (2 + 1) ↦ ℝ) 0 (b x.2).2
      rw [h0, zero_add]
    · obtain ⟨hxU, hxb⟩ := huniq _ hx.1 ((hmem x).1 hxM).1
      refine ⟨⟨hxU, hx.2⟩, ?_⟩
      rw [hincl x.2 _ (hbmem _ hxU), hxb]
      exact linePoint_lineFoot x.1
    · rw [isVerticalMember_lineMember _ _ hz]
      have hD : toEuclid (2 + 1) (graphVelocity ρ (q.1.2 2, q.2)) = verticalVector := by
        have hd : fibreDeriv ρ (q.1.2 2, q.2) 1 = lastAxis :=
          (DFunLike.congr_fun ((((hasDerivAt_id (q.1.2 2)).smul_const lastAxis).const_add
            (base q.2)).hasFDerivAt.fderiv) 1).trans (by simp)
        simp only [graphVelocity, hd]
        ext (i | i)
        · exact i.elim0
        · change (Pi.single 2 (1 : ℝ) : Fin (2 + 1) → ℝ) i = verticalVector (.inr i)
          simp [verticalVector, Pi.single_apply]
      change (basePoint 0 2 1).1 _ = 0
      rw [hD]
      exact basePoint_apply_verticalVector
  · let i₀ : totalSet (fun s ↦ (lineMember (μ s) (lo · s) (hi · s) (h s)).base) →
        totalSet fun s ↦ (μ s).base := fun p ↦ ⟨proj p.1, ((hmem p.1).1 p.2).1⟩
    have hi₀ : Continuous i₀ := (hproj.comp continuous_subtype_val).subtype_mk _
    let f₁ : totalSet (fun s ↦ (lineMember (μ s) (lo · s) (hi · s) (h s)).base) →
        (Canon.Bordism.Ambient (2 + 0) × P) × ℝ := fun p ↦ (proj p.1, p.1.1.2 2)
    have hf₁ : Continuous f₁ := (hproj.comp continuous_subtype_val).prodMk
      ((continuous_apply 2).comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)))
    have hheight : Continuous fun p ↦ h (f₁ p).1.2 (f₁ p).1.1 (f₁ p).2 :=
      hh.comp_continuous hf₁ fun p ↦ (hmem p.1).1 p.2
    have hwi : Continuous fun p ↦ (w (i₀ p)).1.1.1 :=
      continuous_fst.comp (continuous_fst.comp (continuous_subtype_val.comp (hw.comp hi₀)))
    refine ⟨fun p ↦ verticalLabel ((w (i₀ p)).1.1.1, h (f₁ p).1.2 (f₁ p).1.1 (f₁ p).2),
      ((hwi.prodMk hheight).prodMk continuous_const).subtype_mk _, fun p ↦ ?_⟩
    simp only [lineMember, if_pos ((hmem p.1).1 p.2)]
    rw [show (μ p.1.2).label (lineFoot p.1.1) = _ from (hwv (i₀ p)).1, Option.map_some]

/-- **Lines with heights of their chains form families with beads.** -/
theorem isBeadFamily_lineMember (hμ : IsTangFamily μ) (hlh : ∀ j s, lo j s < hi j s)
    (hlo : ∀ s, Monotone fun j ↦ lo j s) (hhi : ∀ s, Monotone fun j ↦ hi j s)
    (hh : ContinuousOn (fun a : (Canon.Bordism.Ambient (2 + 0) × P) × ℝ ↦ h a.1.2 a.1.1 a.2)
      (lineDomain μ lo hi))
    (hline : ∀ s e z, (μ s).label e = some z →
      IsLineHeight c (lo · s) (hi · s) z.1.1.2.1 (h s e)) :
    IsBeadFamily c fun s ↦ lineMember (μ s) (lo · s) (hi · s) (h s) := by
  have hv := isTangFamily_lineMember hμ hlh hlo hhi hh
  refine isBeadFamily_iff.2 ⟨hv, fun s ↦ (isPassingUp_iff_isCrossingUp hv
    fun e z hz _ ↦ isUpright_of_const (isVerticalMember_lineMember e z hz)).2 fun p z hz hm ↦ ?_,
    fun s p z hz hm i j hij ↦ ?_⟩
  · obtain ⟨⟨hfoot, ht⟩, z₀, hz₀, rfl⟩ := label_lineMember hz
    have hc := ((hline s _ z₀ hz₀).crossing _ ht hm)
    rw [union_lineMember]
    have hc' : ∀ᶠ p' in 𝓝[lineSet (μ s) (lo · s) (hi · s)] p,
        (p'.2 2 < p.2 2 → h s (lineFoot p) (p'.2 2) < h s (lineFoot p) (p.2 2)) ∧
          (p.2 2 < p'.2 2 → h s (lineFoot p) (p.2 2) < h s (lineFoot p) (p'.2 2)) :=
      (((continuous_apply 2).comp continuous_snd).tendsto p).mono_left nhdsWithin_le_nhds
        |>.eventually hc
    have hfeq : ∀ᶠ p' in 𝓝[lineSet (μ s) (lo · s) (hi · s)] p, lineFoot p' = lineFoot p := by
      filter_upwards [((continuous_lineFoot.tendsto p).mono_left nhdsWithin_le_nhds).eventually
        (eventually_eq_point hμ (q := (lineFoot p, s)) hfoot), self_mem_nhdsWithin] with p' h' hp'
      exact h' hp'.1
    filter_upwards [hc', hfeq] with p' h' he z' hz'
    obtain ⟨-, z₀', hz₀', rfl⟩ := label_lineMember hz'
    change (p'.2 2 < p.2 2 → h s (lineFoot p') _ < _) ∧ (p.2 2 < p'.2 2 → _ < h s (lineFoot p') _)
    rw [he]
    exact h'
  · obtain ⟨⟨hfoot, ht⟩, z₀, hz₀, rfl⟩ := label_lineMember hz
    revert j
    refine Fin.lastCases (fun j hij ↦ ?_) (fun i j hij ↦ ?_) i
    · simp only [lineMember, Fin.lastCases_last] at hij
      exact (hline s _ z₀ hz₀).avoid _ ht hm j hij
    · simp only [lineMember, Fin.lastCases_castSucc] at hij
      exact notMem_Icc_of_point hμ (q := (lineFoot p, s)) hfoot i j hij

end HigherFusion.Bead

end
