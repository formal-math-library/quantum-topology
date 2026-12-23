/-
Diagrams with the places of standard ends are presented by tangles with standard ends.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.WordMoves
import Canon.Lemmas.FiniteTypeFoundations.QTangle.BoundaryPairs
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.CutComponents
import Canon.Lemmas.FiniteTypeFoundations.QTangle.RenumberedPresents
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.StandardEnds
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.WordDrawing
import Canon.Lemmas.Tangle.FramedXShear
import Canon.Lemmas.Tangle.PointPush
import Canon.Lemmas.Tangle.XShearIsotopy

/-!
# Diagrams with standard places are realised with standard ends

The word of a diagram is the diagram of a blackboard tangle, whose components can be numbered as
those of the diagram.  When the arcs join the places of the standard pairs, a horizontal shear
moves the ends to the standard points and keeps their order.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.exists_presents_standard`.
-/

open Set TangleB
open scoped ContDiff
open Autonomous.WordCat (Slab IsPath)

noncomputable section

namespace FiniteTypeFoundations

/-- Increasing diffeomorphisms move finitely many points of a segment to any others in the same
order. -/
theorem exists_isIncrDiffeo_apply {ι : Type*} [Fintype ι] {w : ℝ} (hw : 0 < w) (p q : ι → ℝ)
    (hp : ∀ i, p i ∈ Ioo 0 w) (hq : ∀ i, q i ∈ Ioo 0 w) (hinj : Function.Injective p)
    (hord : ∀ i i', p i < p i' → q i < q i') :
    ∃ χ : ℝ → ℝ, IsIncrDiffeo χ ∧ χ 0 = 0 ∧ χ w = w ∧ ∀ i, χ (p i) = q i := by
  classical
  let f : ι → ℝ → ℝ := fun i s =>
    p i + Real.smoothTransition s * (q i - p i)
  obtain ⟨l, hl, hsort⟩ : ∃ l : List ι, (∀ i, i ∈ l) ∧ l.Pairwise fun i i' => p i < p i' := by
    let s := (Finset.univ.image p).sort (· ≤ ·)
    have hs : ∀ x ∈ s, ∃ i, p i = x := fun x hx => by
      simpa [s] using hx
    refine ⟨s.pmap (fun x h => h.choose) hs, fun i => ?_, ?_⟩
    · refine List.mem_pmap.2 ⟨p i, by simp [s], hinj ?_⟩
      exact (hs _ (by simp [s])).choose_spec
    · refine List.Pairwise.pmap (Finset.sortedLT_sort _).pairwise hs fun x h y h' hxy => ?_
      rw [h.choose_spec, h'.choose_spec]
      exact hxy
  have hmem : ∀ (a b : ℝ), a ∈ Ioo 0 w → b ∈ Ioo 0 w → ∀ s,
      a + Real.smoothTransition s * (b - a) ∈ Ioo 0 w := fun a b ha hb s => by
    have h0 := Real.smoothTransition.nonneg s
    have h1 := Real.smoothTransition.le_one s
    constructor <;> rcases le_total a b with h | h <;> nlinarith [ha.1, ha.2, hb.1, hb.2]
  obtain ⟨χ, hc, hd, h0, hχw, -, hval⟩ := exists_contDiff_isIncrDiffeo_push hw (l.map f)
    (List.forall_mem_map.2 fun i _ => contDiff_const.add
      (Real.smoothTransition.contDiff.mul contDiff_const))
    (List.forall_mem_map.2 fun i _ => hmem _ _ (hp i) (hq i))
    (List.pairwise_map.2 (hsort.imp fun {i i'} h s => by
      have h' := hord i i' h
      have h0 := Real.smoothTransition.nonneg s
      have h1 := Real.smoothTransition.le_one s
      show p i + _ < p i' + _
      rcases h1.lt_or_eq with h1 | h1
      · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h)]
      · rw [h1]
        linarith))
  refine ⟨fun x => χ (0, x), hd 0, h0 0, hχw 0, fun i => ?_⟩
  have := hval (f i) (List.mem_map_of_mem (hl i)) 0
  simpa [f] using this

variable {a c : ℕ}

/-- On a boundary line the rank orders the end points. -/
theorem endRank_lt_endRank (T : TangleB a c) {e e' : Fin a × Bool}
    (h : T.IsTopEnd e ↔ T.IsTopEnd e') :
    endRank T e < endRank T e' ↔ (T.endPoint e).1 < (T.endPoint e').1 := by
  have mono : ∀ {d d' : Fin a × Bool}, (T.IsTopEnd d ↔ T.IsTopEnd d') →
      (T.endPoint d).1 < (T.endPoint d').1 → endRank T d < endRank T d' := fun {d d'} hd hlt => by
    refine ncard_lt_ncard ⟨fun x hx => ⟨hx.1.trans hd, hx.2.trans hlt⟩, fun hsub => ?_⟩
    exact lt_irrefl _ (hsub ⟨hd, hlt⟩).2
  refine ⟨fun hlt => ?_, mono h⟩
  by_contra hn
  rcases (not_lt.1 hn).eq_or_lt with he | hgt
  · have : endRank T e = endRank T e' := by
      unfold endRank
      congr 1
      ext x
      simp only [mem_ofPred_eq, h, he]
    omega
  · exact absurd (mono h.symm hgt) (by omega)

variable {g f : ℕ}

/-- The standard points lie inside the segment. -/
theorem endX_mem_Ioo (i : ArcIndex g f) (d : Bool) : ArcIndex.endX i d ∈ Ioo (-1 : ℝ) 1 := by
  have h : ∀ (n : ℕ) (j : Fin n) (r : Bool), pairPoint n j r ∈ Ioo (-1 : ℝ) 1 := fun n j r => by
    have h1 : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.2
    have h2 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    have h3 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    constructor
    · rw [pairPoint, lt_sub_iff_add_lt, lt_div_iff₀ h3]
      cases r <;> simp <;> nlinarith
    · rw [pairPoint, sub_lt_iff_lt_add, div_lt_iff₀ h3]
      cases r <;> simp <;> nlinarith
  rcases i with j | j <;> exact h _ _ _

/-- The standard points of a line stand in the order of their places. -/
theorem endX_lt_of_endPlace_lt {i i' : ArcIndex g f} {d d' : Bool} (hi : i.isTop = i'.isTop)
    (h : (endPlace i d).2 < (endPlace i' d').2) :
    ArcIndex.endX i d < ArcIndex.endX i' d' := by
  have hp : ∀ (n : ℕ) (j : Fin n) (r : Bool),
      pairPoint n j r = (((2 * (j : ℕ) + r.toNat : ℕ) : ℝ) + 3 / 2) / ((n : ℝ) + 1) - 1 := by
    intro n j r
    cases r <;> simp only [pairPoint, Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true,
      if_false, if_true] <;> push_cast <;> ring
  have key : ∀ (n : ℕ) (j j' : Fin n) (r r' : Bool), pairRank n j r < pairRank n j' r' →
      pairPoint n j r < pairPoint n j' r' := fun n j j' r r' hlt => by
    rw [pairRank_eq, pairRank_eq] at hlt
    rw [hp, hp, sub_lt_sub_iff_right, div_lt_div_iff_of_pos_right (by positivity),
      add_lt_add_iff_right]
    exact_mod_cast hlt
  rcases i with j | j <;> rcases i' with j' | j' <;> simp [ArcIndex.isTop] at hi <;>
    exact key _ _ _ _ _ h

namespace QTangleDecomposition

variable {g f k : ℕ}

/-- Equal parametrisations keep the numbers of the components. -/
theorem isNumberedReparam_of_eq {T T' : FramedTangleB a c} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (ha : ∀ i t, T'.arc i t = T.arc i t)
    (hc : ∀ j t, T'.circle j t = T.circle j t) (hA : ∀ i t, T'.arcFrame i t = T.arcFrame i t)
    (hC : ∀ j t, T'.circleFrame j t = T.circleFrame j t) : IsNumberedReparam T T' :=
  ⟨fun _ t => t, fun _ t => t, TangleB.IsReparamVia.of_forall hw hh
    (fun i => ⟨TangleB.isIncrDiffeo_id, rfl, rfl, fun t _ => ha i t⟩)
    (fun j => ⟨TangleB.isIncrDiffeo_id, fun _ => rfl, fun t => hc j t⟩), fun i t _ => hA i t, hC⟩

/-- A drawn blackboard tangle is presented. -/
theorem Draws.presents {X : Type} {D : QTangleDecomposition X} {e : X ≃ Fin a ⊕ Fin c}
    {T : FramedTangleB a c} (hb : T.IsBlackboard) (hd : D.Draws e T.toTangleB) : D.Presents e T :=
  have hrefl := isNumberedReparam_of_eq (T := T) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) fun _ _ => rfl
  ⟨T, T, hb, hd, FramedTangleB.IsRescaling.refl T, fun _ => T,
    FramedTangleB.isSmoothFamily_const T, hrefl, hrefl⟩

/-- A sheared drawn blackboard tangle is presented, the components keeping their numbers. -/
theorem Draws.presents_xShear {X : Type} {D : QTangleDecomposition X} {e : X ≃ Fin a ⊕ Fin c}
    {T : FramedTangleB a c} (hb : T.IsBlackboard) (hd : D.Draws e T.toTangleB) {χ : ℝ × ℝ → ℝ}
    (h : TangleB.IsXShear χ T.width) : D.Presents e (T.xShear χ h) := by
  have hl : ∀ s : ℝ,
      TangleB.IsXShear (fun p => p.1 + Real.smoothTransition s * (χ p - p.1)) T.width :=
    fun s => h.lerp_id (Real.smoothTransition.nonneg s) (Real.smoothTransition.le_one s)
  have hX : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      q.2.1 + Real.smoothTransition q.1 * (χ q.2 - q.2.1) :=
    contDiff_snd.fst.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((h.contDiff.comp contDiff_snd).sub contDiff_snd.fst))
  have e0 : (fun p : ℝ × ℝ => p.1 + Real.smoothTransition 0 * (χ p - p.1)) = Prod.fst := by
    funext p; simp
  have e1 : (fun p : ℝ × ℝ => p.1 + Real.smoothTransition 1 * (χ p - p.1)) = χ := by
    funext p; simp
  have hm : ∀ p : ℝ × ℝ × ℝ, xShearMap
      (fun p : ℝ × ℝ => p.1 + Real.smoothTransition 0 * (χ p - p.1)) p = p := fun p => by
    rw [e0]; rfl
  have hv : ∀ p v : ℝ × ℝ × ℝ, xShearVec
      (fun p : ℝ × ℝ => p.1 + Real.smoothTransition 0 * (χ p - p.1)) p v = v := fun p v => by
    rw [e0, xShearVec_fst]
  exact ⟨T, T, hb, hd, FramedTangleB.IsRescaling.refl T, fun s => T.xShear _ (hl s),
    (FramedTangleB.isSmoothFamily_const T).xShear hX hl,
    isNumberedReparam_of_eq rfl rfl (fun _ _ => hm _) (fun _ _ => hm _) (fun _ _ => hv _ _)
      (fun _ _ => hv _ _),
    isNumberedReparam_of_eq rfl rfl (fun _ _ => (congrArg (xShearMap · _) e1).symm)
      (fun _ _ => (congrArg (xShearMap · _) e1).symm)
      (fun _ _ => (congrArg (xShearVec · _ _) e1).symm)
      (fun _ _ => (congrArg (xShearVec · _ _) e1).symm)⟩

/-- **A diagram with the places of standard ends presents a tangle with standard ends.** -/
theorem exists_presents_standard {D : QTangleDecomposition (ArcIndex g f ⊕ Fin k)}
    (hcl : ∀ x, D.closed x = x.isRight)
    (hen : ∀ i, D.entryPlace (.inl i) = endPlace i false)
    (hex : ∀ i, D.exitPlace (.inl i) = endPlace i true) :
    ∃ S : FramedTangleB (g + f) k, HasStandardEnds S ∧
      D.Presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin k))) S := by
  obtain ⟨a', c', T, hb, -, ⟨hbot, htop⟩, hM⟩ :=
    exists_isMorseWord_of_isPath _ D.isPath_slabWord
  obtain ⟨z, hC⟩ := DrawnTangle.exists_isCut_of_levels (T := T.toTangleB) D.joins hM htop.symm
  obtain ⟨D₁, hl, ht, hbo, hdr⟩ := hC.exists_draws (Equiv.refl _)
  obtain ⟨π, hπ, hwalk⟩ := exists_equiv_of_levels_eq D₁ D hl ht
  have hdr' : D.Draws π T.toTangleB := by
    obtain ⟨hc1, z, h1, h2, h3, h4, h5, h6, h7⟩ := hdr
    obtain ⟨ls, t, b, joins, closed, walk, r1, r2, r3, r4, r5, r6⟩ := D₁
    dsimp only at hl ht hbo hc1 hwalk h1 h2 h3 h4 h5 h6 h7
    subst hl ht
    refine ⟨fun x => (hπ.closed x).symm.trans (hc1 _), z, h1, h2, h3, h4, h5, h6,
      fun j => ⟨(h7 j).1, fun x i hx => ?_⟩⟩
    rw [← hwalk x] at hx
    exact (h7 j).2 _ i hx
  have hright : ∀ x, (π x).isRight = x.isRight := fun x => by
    rw [← hcl x, hdr'.1 x]
  -- the numbers of the components
  have hcard : ∀ r : Bool, Fintype.card {x : ArcIndex g f ⊕ Fin k // x.isRight = r} =
      Fintype.card {y : Fin a' ⊕ Fin c' // y.isRight = r} := fun r =>
    Fintype.card_congr (π.subtypeEquiv fun x => by rw [hright])
  have hcards : ∀ (A B : Type) [Fintype A] [Fintype B],
      Fintype.card {x : A ⊕ B // x.isRight = false} = Fintype.card A ∧
        Fintype.card {x : A ⊕ B // x.isRight = true} = Fintype.card B := fun A B _ _ =>
    ⟨(Fintype.card_congr (Equiv.ofBijective (fun x : A => (⟨Sum.inl x, rfl⟩ :
        {x : A ⊕ B // x.isRight = false})) ⟨fun x y e => Sum.inl_injective (congrArg Subtype.val e),
        fun ⟨x, hx⟩ => by rcases x with x | x <;> simp at hx ⊢⟩)).symm,
      (Fintype.card_congr (Equiv.ofBijective (fun x : B => (⟨Sum.inr x, rfl⟩ :
        {x : A ⊕ B // x.isRight = true})) ⟨fun x y e => Sum.inr_injective (congrArg Subtype.val e),
        fun ⟨x, hx⟩ => by rcases x with x | x <;> simp at hx ⊢⟩)).symm⟩
  obtain rfl : a' = g + f := by
    have := hcard false
    rw [(hcards _ _).1, (hcards _ _).1] at this
    simpa using this.symm
  obtain rfl : c' = k := by
    have := hcard true
    rw [(hcards _ _).2, (hcards _ _).2] at this
    simpa using this.symm
  let std : ArcIndex g f ⊕ Fin c' ≃ Fin (g + f) ⊕ Fin c' :=
    Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin c'))
  obtain ⟨⟨σ, τ⟩, hστ⟩ : (π.symm.trans std : Equiv.Perm (Fin (g + f) ⊕ Fin c')) ∈
      (Equiv.Perm.sumCongrHom (Fin (g + f)) (Fin c')).range := by
    refine Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl ?_
    rintro _ ⟨i, rfl⟩
    have := hright (π.symm (Sum.inl i))
    rw [π.apply_symm_apply] at this
    rcases hx : π.symm (Sum.inl i) with x | x <;> rw [hx] at this <;> simp at this
    exact ⟨finSumFinEquiv x, by simp [std, hx]⟩
  let T₀ := renumbered T σ.symm τ.symm
  have hd₀ : D.Draws std T₀.toTangleB := by
    have := hdr'.renumbered σ.symm τ.symm
    have e : π.trans (Equiv.sumCongr σ.symm.symm τ.symm.symm) = std := by
      ext x
      have := congrArg (fun e : Equiv.Perm _ => e (π x)) hστ
      simpa [Equiv.Perm.sumCongrHom] using this
    rwa [e] at this
  have hb₀ : T₀.IsBlackboard := isBlackboard_renumbered hb
  have hP := hd₀.presents hb₀
  -- the ends stand in the order of the standard points
  have hend : ∀ (i : ArcIndex g f) (d : Bool),
      (T₀.IsTopEnd (finSumFinEquiv i, d) ↔ i.isTop = true) ∧
        endRank T₀.toTangleB (finSumFinEquiv i, d) = (endPlace i d).2 := fun i d => by
    have hi : std (Sum.inl i) = Sum.inl (finSumFinEquiv i) := rfl
    have hp : (endPlace i d).1 = i.isTop := by rcases i with i | i <;> rfl
    cases d
    · obtain ⟨h1, h2⟩ := hP.entryPlace_eq hi
      rw [hen] at h1 h2
      exact ⟨by rw [← h1, hp], h2.symm⟩
    · obtain ⟨h1, h2⟩ := hP.exitPlace_eq hi
      rw [hex] at h1 h2
      exact ⟨by rw [← h1, hp], h2.symm⟩
  let w := T₀.width
  have hw : 0 < w := T₀.width_pos
  let p : ArcIndex g f × Bool → ℝ := fun e => (T₀.endPoint (finSumFinEquiv e.1, e.2)).1
  let q : ArcIndex g f × Bool → ℝ := fun e => w * (ArcIndex.endX e.1 e.2 + 1) / 2
  have hline : ∀ top : Bool, ∃ χ : ℝ → ℝ, IsIncrDiffeo χ ∧ χ 0 = 0 ∧ χ w = w ∧
      ∀ e : ArcIndex g f × Bool, e.1.isTop = top → χ (p e) = q e := fun top => by
    let ι := {e : ArcIndex g f × Bool // e.1.isTop = top}
    have hpw : ∀ e : ι, p e.1 ∈ Ioo 0 w := fun e => by
      obtain ⟨h0, h1, -, -⟩ := T₀.endPoint_mem_endLines (finSumFinEquiv e.1.1, e.1.2)
      exact ⟨h0, h1⟩
    have hqw : ∀ e : ι, q e.1 ∈ Ioo 0 w := fun e => by
      obtain ⟨hl, hr⟩ := endX_mem_Ioo e.1.1 e.1.2
      constructor <;> simp only [q] <;> nlinarith
    have hinj : Function.Injective fun e : ι => p e.1 := by
      rintro ⟨e, he⟩ ⟨e', he'⟩ heq
      have ht : T₀.IsTopEnd (finSumFinEquiv e.1, e.2) ↔ T₀.IsTopEnd (finSumFinEquiv e'.1, e'.2) :=
        (hend e.1 e.2).1.trans (by rw [he, ← he', (hend e'.1 e'.2).1])
      have := eq_of_endRank_eq T₀.toTangleB ht (le_antisymm
        (not_lt.1 fun h => ((endRank_lt_endRank _ ht.symm).1 h).ne heq.symm)
        (not_lt.1 fun h => ((endRank_lt_endRank _ ht).1 h).ne heq))
      simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at this
      exact Subtype.ext (Prod.ext this.1 this.2)
    have hord : ∀ e e' : ι, p e.1 < p e'.1 → q e.1 < q e'.1 := by
      rintro ⟨⟨i, d⟩, he⟩ ⟨⟨i', d'⟩, he'⟩ hlt
      have h := (endRank_lt_endRank T₀.toTangleB
        ((hend i d).1.trans (by rw [show i.isTop = i'.isTop from he.trans he'.symm,
          (hend i' d').1]))).2 hlt
      rw [(hend i d).2, (hend i' d').2] at h
      have := endX_lt_of_endPlace_lt (he.trans he'.symm) h
      simp only [q]
      gcongr
    obtain ⟨χ, h1, h2, h3, h4⟩ := exists_isIncrDiffeo_apply hw (fun e : ι => p e.1)
      (fun e => q e.1) hpw hqw hinj hord
    exact ⟨χ, h1, h2, h3, fun e he => h4 ⟨e, he⟩⟩
  obtain ⟨χt, ht1, ht2, ht3, ht4⟩ := hline true
  obtain ⟨χb, hb1, hb2, hb3, hb4⟩ := hline false
  let ρ : ℝ → ℝ := fun z => Real.smoothTransition (z / T₀.height)
  have hχ : TangleB.IsXShear (fun p => (1 - ρ p.2) * χb p.1 + ρ p.2 * χt p.1) w :=
    TangleB.isXShear_lerp hb1 ht1 hb2 hb3 ht2 ht3
      (Real.smoothTransition.contDiff.comp (contDiff_id.div_const _))
      fun z => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  refine ⟨T₀.xShear _ hχ, fun i d => ?_, hd₀.presents_xShear hb₀ hχ⟩
  have hpt : (T₀.xShear _ hχ).endPoint (finSumFinEquiv i, d) =
      xShearMap (fun p => (1 - ρ p.2) * χb p.1 + ρ p.2 * χt p.1)
        (T₀.endPoint (finSumFinEquiv i, d)) := by
    cases d <;> rfl
  obtain ⟨-, -, hy, -⟩ := T₀.endPoint_mem_endLines (finSumFinEquiv i, d)
  have hh := T₀.height_pos
  have hz' : (T₀.endPoint (finSumFinEquiv i, d)).2.2 = if i.isTop then T₀.height else 0 := by
    cases htop' : i.isTop
    · exact (T₀.toTangleB.not_isTopEnd_iff _).1 fun h => by
        rw [(hend i d).1, htop'] at h
        simp at h
    · exact (hend i d).1.2 htop'
  have hx : (xShearMap (fun p => (1 - ρ p.2) * χb p.1 + ρ p.2 * χt p.1)
      (T₀.endPoint (finSumFinEquiv i, d))).1 = q (i, d) := by
    show (1 - ρ _) * χb (p (i, d)) + ρ _ * χt (p (i, d)) = _
    rw [hz']
    cases htop' : i.isTop
    · simp [ρ, hb4 (i, d) htop']
    · simp [ρ, hh.ne', ht4 (i, d) htop']
  rw [hpt]
  ext m
  fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [(coe_endPoint_zero i d).1]
    simp [boxToCube, hx, q, w, FramedTangleB.xShear, TangleB.xShear]
    have := T₀.width_pos
    field_simp
    ring
  · simp [boxToCube, xShearMap, hy, endPoint, facePoint, squarePoint]
    cases i.isTop <;>
      simp [coe_modelTop, coe_modelBottom,
        Set.projIcc_of_mem _ (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)]
  · simp [boxToCube, xShearMap, hz', (coe_endPoint_zero i d).2, FramedTangleB.xShear,
      TangleB.xShear]
    cases i.isTop <;> simp 
    all_goals field_simp; ring

end QTangleDecomposition

end FiniteTypeFoundations

end
