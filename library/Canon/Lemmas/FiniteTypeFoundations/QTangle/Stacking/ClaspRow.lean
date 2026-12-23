import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ClaspDiagram
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.JuxtaposedPresents
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.ClaspPicture
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.StandardEnds
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.WordDrawing

/-!
# A row of clasps presents the tangle of the clasps

Every diagram of clasps side by side presents the framed tangle of the hooks of a row of clasps
in the box of width and height two, whose end points are the standard ones.

## Main definitions and results

* `FiniteTypeFoundations.IsClaspTangle`: the tangle of a row of hooks.
* `FiniteTypeFoundations.IsClaspRow.presents`: rows of clasps present it.
-/

open Set Real TangleB
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

open CompositeKernel

/-- `S` is the framed tangle of the hooks of a row of `g` clasps, with their framings, in the box
of width and height two. -/
def IsClaspTangle {g : ℕ} (S : FramedTangleB (g + g) 0) : Prop :=
  S.width = 2 ∧ S.height = 2 ∧
    ∀ a, S.arc (finSumFinEquiv a) = (fun t => Knot.coords3 (claspCore a t) + (1, 0, 1)) ∧
      S.arcFrame (finSumFinEquiv a) = fun t => Knot.coords3 (claspFrame a t)

/-- The tangle of a row of clasps exists. -/
theorem exists_isClaspTangle (g : ℕ) :
    ∃ S : FramedTangleB (g + g) 0,
      AreTubesOf S (claspTube (g := g)) (fun j => j.elim0) ∧ IsClaspTangle S := by
  obtain ⟨S, hS, hw, hh, hS'⟩ := exists_claspTangle g
  exact ⟨S, hS, hw, hh, hS'⟩

/-- The arcs of the tangle end at the standard points. -/
theorem IsClaspTangle.hasStandardEnds {g : ℕ} {S : FramedTangleB (g + g) 0}
    (hS : IsClaspTangle S) : HasStandardEnds S := by
  obtain ⟨hw, hh, hA⟩ := hS
  intro a b
  have h0 : ‖(0 : ℂ)‖ ≤ 3 := by norm_num
  have key : ∀ t, boxToCube S.toTangleB (S.arc (finSumFinEquiv a) t) = claspCore a t := fun t => by
    rw [(hA a).1]
    ext k
    fin_cases k <;> simp [boxToCube, hw, hh, Knot.coords3]
  cases b
  · exact (key 0).trans (claspTube_zero a h0)
  · exact (key 1).trans (claspTube_one a h0)

/-- The points of the tangle are close to the middles of their pairs. -/
theorem IsClaspTangle.exists_pair_near {g : ℕ} {S : FramedTangleB (g + g) 0}
    (hS : IsClaspTangle S) {p : ℝ × ℝ × ℝ} (hp : p ∈ S.carrier) :
    ∃ (i : Fin g) (r : ℝ), |r| ≤ 5 / 12 ∧ p.1 = 2 * ((i : ℕ) + 1 + r) / ((g : ℝ) + 1) := by
  rcases hp with hp | hp
  swap
  · exact (mem_iUnion.1 hp).elim fun j _ => j.elim0
  obtain ⟨n, t, -, rfl⟩ := mem_iUnion.1 hp
  obtain ⟨a, rfl⟩ := (finSumFinEquiv (m := g) (n := g)).surjective n
  refine ⟨Clasp.pair a, _, (abs_claspTube_le a t (w := 0) (by simp)).1, ?_⟩
  have hg : (g : ℝ) + 1 ≠ 0 := by positivity
  rw [(hS.2.2 a).1]
  simp [handleCoord, claspCore, Knot.coords3]
  field_simp

namespace QTangleDecomposition

variable {X : Type} {a c : ℕ} {D D' : QTangleDecomposition X} {e : X ≃ Fin a ⊕ Fin c}

/-- A diagram with the same picture presents the same. -/
theorem Presents.congr_diagram {L : FramedTangleB a c} (h : D.Presents e L)
    (hl : D.levels = D'.levels) (ht : D.top = D'.top) (hc : D.closed = D'.closed)
    (hw : D.walk = D'.walk) : D'.Presents e L := by
  cases D
  cases D'
  subst hl ht hc hw
  exact h

/-- A tangle with the same arcs and framings in the same box is presented with it. -/
theorem Presents.congr_arcs {L L' : FramedTangleB a 0} {e : X ≃ Fin a ⊕ Fin 0}
    (h : D.Presents e L) (hw : L.width = L'.width) (hh : L.height = L'.height)
    (hA : ∀ i, L'.arc i = L.arc i) (hF : ∀ i, L'.arcFrame i = L.arcFrame i) :
    D.Presents e L' := by
  obtain ⟨T, T₁, hb, hd, hR, F, hFs, h0, φ, ψ, ⟨w, ht, hφ, hψ⟩, hf, hg⟩ := h
  exact ⟨T, T₁, hb, hd, hR, F, hFs, h0, φ, ψ,
    ⟨w.trans hw, ht.trans hh, fun i => ⟨(hφ i).1, (hφ i).2.1, (hφ i).2.2.1,
      fun t hti => (congrFun (hA i) t).trans ((hφ i).2.2.2 t hti)⟩, fun j => j.elim0⟩,
    fun i t hti => (congrFun (hF i) t).trans (hf i t hti), fun j => j.elim0⟩

/-- A diagram without levels presents a tangle without components. -/
theorem presents_of_isEmpty {D : QTangleDecomposition X} {e : X ≃ Fin 0 ⊕ Fin 0}
    (hl : D.levels = []) (ht : D.top = 1) (S : FramedTangleB 0 0) : D.Presents e S := by
  have hj : ∀ j ∉ (∅ : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))), j ∉ S.toTangleB.jets := fun j _ h => by
    rcases h with ⟨i, -⟩ | ⟨i, -⟩ <;> exact i.elim0
  have hlev : ∀ z, S.toTangleB.IsLevelWord 0 S.width z [] := fun z =>
    ⟨fun j h _ => absurd h (hj j (by simp)), [],
      fun j => ⟨fun h => absurd h List.not_mem_nil, fun h => absurd h.1 (hj j (by simp))⟩,
      List.Pairwise.nil, by simp, rfl⟩
  have hw : ∀ p q, S.toTangleB.IsWordIn 0 S.width p q [] [] := fun p q =>
    ⟨[], [], List.Pairwise.nil, by simp, List.Forall₂.nil, rfl,
      fun z _ _ => ⟨⟨[], hlev z⟩, by simp⟩⟩
  refine ⟨S, S, ⟨fun i => i.elim0, fun j => j.elim0⟩,
    ⟨fun x => isEmptyElim (e x), fun _ => S.height / 2, ?_, by linarith [S.height_pos],
      by linarith [S.height_pos], hw _ _, hw _ _, fun j => ?_, fun j => ⟨?_, fun x => ?_⟩⟩,
    FramedTangleB.IsRescaling.refl S, fun _ => S, FramedTangleB.isSmoothFamily_const _,
    ⟨fun i => i.elim0, fun j => j.elim0, ⟨rfl, rfl, fun i => i.elim0, fun j => j.elim0⟩,
      fun i => i.elim0, fun j => j.elim0⟩,
    ⟨fun i => i.elim0, fun j => j.elim0, ⟨rfl, rfl, fun i => i.elim0, fun j => j.elim0⟩,
      fun i => i.elim0, fun j => j.elim0⟩⟩
  · simp [hl]
  · exact absurd j.2 (by simp [hl])
  · have hj0 : (j : ℕ) = 0 := by have := j.2; simp only [hl, List.length_nil] at this; omega
    rw [hj0]
    simpa [QTangle.dirs, hl, ht, Kontsevich.Level.signList] using hlev (S.height / 2)
  · exact isEmptyElim (e x)

end QTangleDecomposition

/-- The components of a row of clasps as components of a tangle. -/
abbrev claspComponents (g : ℕ) : ArcIndex g g ≃ Fin (g + g) ⊕ Fin 0 :=
  finSumFinEquiv.trans (Equiv.sumEmpty _ _).symm

/-- **One clasp.** -/
theorem presents_tangleT {S : FramedTangleB (1 + 1) 0} (hS : IsClaspTangle S) :
    (QTangleDecomposition.tangleT.renamed
      ((Equiv.prodUnique (Fin 2) (Fin 1)).symm.trans (claspArc 1))).Presents
        (claspComponents 1) S := by
  set R := QTangleDecomposition.tangleT.renamed
    ((Equiv.prodUnique (Fin 2) (Fin 1)).symm.trans (claspArc 1)) with hR
  have hW : (Clasp.stageTangle 1).toTangleB.IsMorseWord R.slabWord :=
    Clasp.isMorseWord_stageTangle
  have htop : boundarySigns R.top = (Clasp.stageTangle 1).topWord :=
    (isPath_unique (List.cons_ne_nil _ _) R.isPath_slabWord hW.isPath).2
  obtain ⟨z, hC⟩ := DrawnTangle.exists_isCut_of_levels R.joins hW htop
  obtain ⟨D₀, hl₀, ht₀, hb₀, hd₀⟩ := hC.exists_draws (claspComponents 1)
  have h0 : D₀.Presents (claspComponents 1) (Clasp.stageTangle 1) :=
    ⟨_, _, Clasp.isBlackboard_stageTangle, hd₀, FramedTangleB.IsRescaling.refl _,
      fun _ => Clasp.stageTangle 1, FramedTangleB.isSmoothFamily_const _,
      ⟨fun _ t => t, fun j => j.elim0,
        ⟨rfl, rfl, fun _ => ⟨TangleB.isIncrDiffeo_id, rfl, rfl, fun _ _ => rfl⟩, fun j => j.elim0⟩,
        fun _ _ _ => rfl, fun j => j.elim0⟩,
      ⟨fun _ t => t, fun j => j.elim0,
        ⟨rfl, rfl, fun _ => ⟨TangleB.isIncrDiffeo_id, rfl, rfl, fun _ _ => rfl⟩, fun j => j.elim0⟩,
        fun _ _ _ => rfl, fun j => j.elim0⟩⟩
  have hclass := h0.isClassOf_slabWord.of_freeEndIsotopic
    (Clasp.freeEndIsotopic_stageTangle hS.1 hS.2.1 hS.2.2).symm
  obtain ⟨D, hl, ht, -, hD⟩ :=
    QTangleDecomposition.exists_presents_of_isClassOf D₀ (claspComponents 1) rfl rfl rfl hclass
  obtain ⟨ρ, hρ, hwalk⟩ := D.exists_equiv_of_levels_eq R (hl.trans hl₀) (ht.trans ht₀)
  have hrank : pairRank 1 0 false = 0 ∧ pairRank 1 0 true = 1 := by
    have hlt : pairPoint 1 0 false < pairPoint 1 0 true := by norm_num [pairPoint]
    refine ⟨?_, ?_⟩
    · rw [pairRank, ncard_eq_zero]
      refine eq_empty_of_forall_notMem fun p hp => ?_
      obtain ⟨i, r⟩ := p
      obtain rfl := Subsingleton.elim i 0
      cases r
      · exact lt_irrefl _ (mem_ofPred_eq.mp hp)
      · exact lt_asymm hlt (mem_ofPred_eq.mp hp)
    · rw [pairRank, ncard_eq_one]
      refine ⟨(0, false), eq_singleton_iff_unique_mem.2 ⟨hlt, fun p hp => ?_⟩⟩
      obtain ⟨i, r⟩ := p
      obtain rfl := Subsingleton.elim i 0
      cases r
      · rfl
      · exact absurd (mem_ofPred_eq.mp hp) (lt_irrefl _)
  have hfix : ∀ y, ρ y = y := fun y => by
    have hDc : ∀ y, D.closed y = false := fun y => by
      obtain ⟨T, -, -, ⟨hc, -⟩, -⟩ := hD
      simpa using hc y
    refine D.eq_of_entryPlace_eq (hDc _) (hDc _) ?_
    rw [hS.hasStandardEnds.entryPlace_eq hD (a := y) rfl, hρ.entry y rfl]
    rcases y with i | i <;> obtain rfl := Subsingleton.elim i 0 <;>
      simp only [endPlace, Bool.not_false, hrank.1, hrank.2] <;> rfl
  refine hD.congr_diagram (hl.trans hl₀) (ht.trans ht₀) (funext fun y => ?_) (funext fun y => ?_)
  · rw [← hρ.closed y, hfix]
  · rw [← hwalk y, hfix]

/-- **Two rows side by side.** -/
theorem presents_besideArcs {a b : ℕ} {A : QTangleDecomposition (ArcIndex a a)}
    {B : QTangleDecomposition (ArcIndex b b)} {D : QTangleDecomposition (ArcIndex a a ⊕ ArcIndex b b)}
    (hD : D.IsBeside A B) {SA : FramedTangleB (a + a) 0} {SB : FramedTangleB (b + b) 0}
    {S : FramedTangleB ((a + b) + (a + b)) 0} (hSA : IsClaspTangle SA) (hSB : IsClaspTangle SB)
    (hS : IsClaspTangle S) (hA : A.Presents (claspComponents a) SA)
    (hB : B.Presents (claspComponents b) SB) :
    (D.renamed (besideArcs a b)).Presents (claspComponents (a + b)) S := by
  set G : ℝ := ((a + b : ℕ) : ℝ) + 1 with hG
  have hG0 : 0 < G := by positivity
  let χ : ℝ × ℝ → ℝ := fun p => ((a : ℝ) + 1) / G * p.1
  let χ' : ℝ × ℝ → ℝ := fun p => ((b : ℝ) + 1) / G * p.1 + 2 * a / G
  have hx : ∀ p ∈ SA.carrier, 0 < χ (p.1, p.2.2) ∧ χ (p.1, p.2.2) < (2 * a + 1) / G := by
    intro p hp
    obtain ⟨i, r, hr, e⟩ := hSA.exists_pair_near hp
    have hi : ((i : ℕ) : ℝ) + 1 ≤ a := by exact_mod_cast i.2
    have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    rw [abs_le] at hr
    have ec : χ (p.1, p.2.2) = 2 * ((i : ℕ) + 1 + r) / G := by
      simp only [χ, e]
      field_simp
    rw [ec, div_pos_iff_of_pos_right hG0, div_lt_div_iff_of_pos_right hG0]
    constructor <;> linarith
  have hx' : ∀ p ∈ SB.carrier, (2 * a + 1) / G < χ' (p.1, p.2.2) ∧ χ' (p.1, p.2.2) < 2 := by
    intro p hp
    obtain ⟨i, r, hr, e⟩ := hSB.exists_pair_near hp
    have hi : ((i : ℕ) : ℝ) + 1 ≤ b := by exact_mod_cast i.2
    have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    rw [abs_le] at hr
    have ec : χ' (p.1, p.2.2) = 2 * ((a : ℝ) + ((i : ℕ) + 1 + r)) / G := by
      simp only [χ', e]
      field_simp
      ring
    rw [ec, div_lt_div_iff_of_pos_right hG0, div_lt_iff₀ hG0, hG, Nat.cast_add]
    constructor <;> linarith
  have hk : ∀ {n : ℕ} {T : FramedTangleB n 0}, T.height = 2 →
      TangleB.IsIncrDiffeo (fun z => 2 / T.height * z) ∧ 2 / T.height * T.height = 2 :=
    fun hT => ⟨TangleB.isIncrDiffeo_mul_left (by rw [hT]; norm_num), by rw [hT]; norm_num⟩
  have hab : (a : ℝ) + b + 1 = G := by rw [hG, Nat.cast_add]
  have hL : IsLayerEmbedding SA.toTangleB χ (fun z => 2 / SA.height * z) 2 2 :=
    ⟨two_pos, contDiff_const.mul contDiff_fst,
      fun x z _ => by simpa [χ] using div_pos (show (0 : ℝ) < a + 1 by positivity) hG0,
      (hk hSA.2.1).1, mul_zero _, (hk hSA.2.1).2, fun p hp => ⟨(hx p hp).1,
        (hx p hp).2.trans (by
          rw [div_lt_iff₀ hG0]; linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)])⟩⟩
  have hL' : IsLayerEmbedding SB.toTangleB χ' (fun z => 2 / SB.height * z) 2 2 :=
    ⟨two_pos, (contDiff_const.mul contDiff_fst).add contDiff_const,
      fun x z _ => by simpa [χ'] using div_pos (show (0 : ℝ) < b + 1 by positivity) hG0,
      (hk hSB.2.1).1, mul_zero _, (hk hSB.2.1).2,
      fun p hp => ⟨lt_trans (by positivity) (hx' p hp).1, (hx' p hp).2⟩⟩
  have hd : Disjoint hL.image.carrier hL'.image.carrier :=
    disjoint_image_of_seam (m := fun _ => (2 * a + 1) / G) hL hL' (fun p hp => (hx p hp).2)
      fun p hp => (hx' p hp).1
  let σ : Fin (a + a) ⊕ Fin (b + b) ≃ Fin ((a + b) + (a + b)) :=
    (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
      ((besideArcs a b).trans finSumFinEquiv)
  have h := (hD.presents hA hB σ (Equiv.sumEmpty _ _) hL hL' (m := fun _ => (2 * a + 1) / G)
    (fun p hp => (hx p hp).2) (fun p hp => (hx' p hp).1) hd).renamed (besideArcs a b)
  have he : (besideArcs a b).symm.trans ((Equiv.sumCongr (claspComponents a)
      (claspComponents b)).trans (unionComponents σ (Equiv.sumEmpty _ _))) =
        claspComponents (a + b) := by
    ext x
    obtain ⟨y, rfl⟩ := (besideArcs a b).surjective x
    rcases y with y | y <;> simp [unionComponents, σ, -finSumFinEquiv_apply_left,
      -finSumFinEquiv_apply_right]
  rw [he] at h
  refine h.congr_arcs hS.1.symm hS.2.1.symm (fun n => ?_) fun n => ?_
  all_goals
    obtain ⟨x, rfl⟩ := (finSumFinEquiv (m := a + b) (n := a + b)).surjective n
    obtain ⟨y, rfl⟩ := (besideArcs a b).surjective x
  · rw [(hS.2.2 _).1]
    show _ = Sum.elim hL.image.arc hL'.image.arc (σ.symm (finSumFinEquiv (besideArcs a b y)))
    rw [show σ.symm (finSumFinEquiv (besideArcs a b y)) =
      Sum.map finSumFinEquiv finSumFinEquiv y by simp [σ]]
    funext t
    rcases y with (i | i) | (i | i) <;>
    · simp only [Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
      show _ = layerMap _ _ _
      first | rw [(hSA.2.2 _).1, hSA.2.1] | rw [(hSB.2.2 _).1, hSB.2.1]
      simp [layerMap, TangleB.xShearMap, χ, χ', besideArcs, claspCore, claspTube, handlePoint,
        Clasp.pair, Clasp.faceSign, Clasp.angle, Knot.coords3, hG]
      field_simp
      try ring
  · rw [(hS.2.2 _).2]
    show _ = Sum.elim hL.image.arcFrame hL'.image.arcFrame
      (σ.symm (finSumFinEquiv (besideArcs a b y)))
    rw [show σ.symm (finSumFinEquiv (besideArcs a b y)) =
      Sum.map finSumFinEquiv finSumFinEquiv y by simp [σ]]
    funext t
    have hχ : ∀ (r d : ℝ) (q v : ℝ × ℝ), fderiv ℝ (fun p : ℝ × ℝ => r * p.1 + d) q v = r * v.1 :=
      fun r d q v => by
        have h : HasFDerivAt (fun p : ℝ × ℝ => r * p.1 + d)
            (r • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_smul r).add_const d
        rw [h.fderiv]; rfl
    have hχ0 : ∀ (q v : ℝ × ℝ), fderiv ℝ χ q v = ((a : ℝ) + 1) / G * v.1 := fun q v => by
      simpa [χ] using hχ (((a : ℝ) + 1) / G) 0 q v
    have hχ1 : ∀ (q v : ℝ × ℝ), fderiv ℝ χ' q v = ((b : ℝ) + 1) / G * v.1 := fun q v =>
      hχ (((b : ℝ) + 1) / G) (2 * a / G) q v
    rcases y with (i | i) | (i | i) <;>
    · simp only [Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
      show _ = layerVec _ _ _ _
      first | rw [(hSA.2.2 _).2, hSA.2.1] | rw [(hSB.2.2 _).2, hSB.2.1]
      simp [layerVec, TangleB.xShearVec, hχ0, hχ1, besideArcs, claspFrame, Clasp.faceSign,
        Clasp.angle, Knot.coords3]
      simp [hG]
      field_simp

/-- **Rows of clasps present the tangle of the clasps.** -/
theorem IsClaspRow.presents {g : ℕ} {DT : QTangleDecomposition (ArcIndex g g)} {x : NonAssocWord Unit}
    (h : IsClaspRow DT x) :
    DT.top = bulletWord x ∧ DT.bottom = bulletWord x ∧
      ∀ S : FramedTangleB (g + g) 0, IsClaspTangle S → DT.Presents (claspComponents g) S := by
  induction h with
  | empty =>
    exact ⟨rfl, rfl, fun S _ => QTangleDecomposition.presents_of_isEmpty rfl rfl S⟩
  | single => exact ⟨rfl, rfl, fun S hS => presents_tangleT hS⟩
  | @beside a b A B D v w _ _ hD ihA ihB =>
    refine ⟨?_, ?_, fun S hS => ?_⟩
    · show D.top = _
      rw [hD.top, ihA.1, ihB.1, map_mul]
    · show D.bottom = _
      rw [hD.bottom, ihA.2.1, ihB.2.1, map_mul]
    · obtain ⟨SA, -, hSA⟩ := exists_isClaspTangle a
      obtain ⟨SB, -, hSB⟩ := exists_isClaspTangle b
      exact presents_besideArcs hD hSA hSB hS (ihA.2.2 SA hSA) (ihB.2.2 SB hSB)

end FiniteTypeFoundations

end
