/-
One slice of a word traced along the link of a tangle that draws it.
-/
import Canon.Bridge.Proofs.Knot.MorseWord.Passages
import Canon.Bridge.Proofs.Knot.Link
import Canon.Lemmas.Kontsevich.Combinatorial.LinkBox
import Canon.Other.Proofs.Lemmas.Knot.CapMoves
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Traced

/-!
# A drawn slice is traced along the link

A slice of a sliced word gives a slab of the word of a drawn tangle.  The link of the tangle is
turned on its side, so that its height is the second coordinate of the shadow; then between two
regular levels around the node of the slab the link traces the slice.

## Main definitions

* `Canon.SlicedTangle.slabOfSlice`: the slab of a slice.
* `TangleB.drawnLink`: the link of a closed tangle, in period one, seen from the front.

## Main results

* `TangleB.exists_tracedSlice`
-/

noncomputable section

open Set Filter Topology Autonomous.WordCat
open scoped Real

namespace Canon.SlicedTangle

/-- The directions of a line, `true` for a strand that runs downwards. -/
def downs (l : List (TangleEnd Unit)) : List Bool := l.map fun a => !a.2

/-- The node of an elementary tangle without coupons. -/
def genOfGenerator : Generator Unit (NoCoupon Unit) → Gen TangleB.RibbonCat.sig
  | .crossing a b o => .box (o, !a.2, !b.2)
  | .cup a => .cup (!a.2)
  | .cap a => .cap a.2
  | .coupon box => box.elim

/-- The slab of a slice. -/
def slabOfSlice (x : Slice Unit (NoCoupon Unit)) : Slab TangleB.RibbonCat.sig :=
  ⟨downs x.left, genOfGenerator x.gen, downs x.right⟩

theorem dom_genOfGenerator : ∀ g : Generator Unit (NoCoupon Unit),
    (genOfGenerator g).dom = downs g.src
  | .crossing a b o => rfl
  | .cup a => rfl
  | .cap a => by simp [genOfGenerator, downs, Gen.dom, Generator.src, TangleEnd.flip]
  | .coupon box => box.elim

theorem cod_genOfGenerator : ∀ g : Generator Unit (NoCoupon Unit),
    (genOfGenerator g).cod = downs g.tgt
  | .crossing a b o => rfl
  | .cup a => by simp [genOfGenerator, downs, Gen.cod, Generator.tgt, TangleEnd.flip]
  | .cap a => rfl
  | .coupon box => box.elim

theorem src_slabOfSlice (x : Slice Unit (NoCoupon Unit)) :
    (slabOfSlice x).src = downs x.src := by
  simp [slabOfSlice, Slab.src, Slice.src, dom_genOfGenerator, downs]

theorem tgt_slabOfSlice (x : Slice Unit (NoCoupon Unit)) :
    (slabOfSlice x).tgt = downs x.tgt := by
  simp [slabOfSlice, Slab.tgt, Slice.tgt, cod_genOfGenerator, downs]

theorem isPath_slabOfSlice : ∀ {s t : List (TangleEnd Unit)}
    {v : List (Slice Unit (NoCoupon Unit))}, IsPath s v t →
      Autonomous.WordCat.IsPath (downs s) (v.map slabOfSlice) (downs t)
  | _, _, [], h => congrArg downs h
  | _, _, x :: _, h => ⟨(congrArg downs h.1).symm.trans (src_slabOfSlice x).symm,
      (tgt_slabOfSlice x).symm ▸ isPath_slabOfSlice h.2⟩

/-- Strands that move place by place are traced. -/
theorem tracedStrands_of_forall {L : Link} : ∀ {l : List (TangleEnd Unit)}
    {P Q : List (EuclideanSpace ℝ (Fin 3))}, P.length = l.length → Q.length = l.length →
      (∀ (i : ℕ) (hl : i < l.length) (hP : i < P.length) (hQ : i < Q.length),
        L.Moves (l[i]).2 P[i] Q[i]) → TracedStrands L l P Q
  | [], [], [], _, _, _ => .nil
  | _ :: _, _ :: _, _ :: _, hP, hQ, h =>
    .cons (h 0 (by simp) (by simp) (by simp))
      (tracedStrands_of_forall (by simpa using hP) (by simpa using hQ) fun i hl hi hi' =>
        h (i + 1) (by simpa using hl) (by simpa using hi) (by simpa using hi'))

end Canon.SlicedTangle

namespace TangleB

open Canon (SlicedTangle.downs SlicedTangle.slabOfSlice SlicedTangle.genOfGenerator)
open Kontsevich.CutWalk
open Diagram (simpleThrough)

variable {k : ℕ} {T : TangleB 0 k}

/-- A point of the box seen from the front: the height becomes the second coordinate. -/
def turned (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[p.1, p.2.2, -p.2.1]

theorem turned_injective : Function.Injective turned := fun p q h => by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp [turned] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h2 h1)

theorem groundPoint_turned (p : ℝ × ℝ × ℝ) : Canon.groundPoint (turned p) = proj p := by
  simp [Canon.groundPoint, turned, proj]

/-- The link of a closed tangle in period one, turned so that the height is the second
coordinate of its shadow. -/
def drawnLink (T : TangleB 0 k) : Canon.Link :=
  (Kontsevich.circleLink3 T).toPeriodOne.move (Canon.CapMoves.rotate (-(π / 2)))

theorem drawnLink_curve (T : TangleB 0 k) (i : Fin k) (u : ℝ) :
    (drawnLink T).curve i u = turned (T.circle i u) := by
  show (Canon.CapMoves.rotate (-(π / 2))).toFun 1 (Kontsevich.circleLink3 T i (2 * π * u)) = _
  rw [Canon.CapMoves.rotate_apply, Kontsevich.circleLink3_apply, Kontsevich.ofBoxSpace_apply,
    mul_div_cancel_left₀ u (by positivity : (2 * π : ℝ) ≠ 0)]
  ext j
  fin_cases j <;> simp [turned]

theorem drawnLink_shadow (T : TangleB 0 k) (i : Fin k) (u : ℝ) :
    (drawnLink T).shadow i u = proj (T.circle i u) := by
  rw [← groundPoint_turned, ← drawnLink_curve]
  rfl

theorem deriv_drawnLink_shadow (T : TangleB 0 k) (i : Fin k) (u : ℝ) :
    deriv ((drawnLink T).shadow i) u = proj (deriv (T.circle i) u) := by
  rw [show (drawnLink T).shadow i = fun u => proj (T.circle i u) from
    funext fun u => drawnLink_shadow T i u]
  exact (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).hasFDerivAt.comp_hasDerivAt u
      ((T.circle_contDiff i).differentiable (by simp) u).hasDerivAt).deriv

/-- A double point of the turned link shares its point of the plane with another point of the
tangle. -/
theorem exists_of_isDoublePoint {i : Fin k} {u : ℝ} (h : (drawnLink T).IsDoublePoint (i, u)) :
    ∃ i' u', T.circle i' u' ≠ T.circle i u ∧ proj (T.circle i' u') = proj (T.circle i u) := by
  obtain ⟨q, -, hne, hq⟩ := h
  refine ⟨q.1, q.2, fun e => hne ?_, ?_⟩
  · obtain ⟨h1, n, hn⟩ := T.circle_eq_imp e
    exact ⟨h1, -n, by push_cast; linarith⟩
  · exact (drawnLink_shadow T q.1 q.2).symm.trans (hq.trans (drawnLink_shadow T i u))

/-- The point at a place of one of two levels, the upper one for `true`, seen from the front. -/
def sidePoint (js₀ js₁ : List ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) (side : Bool) (a : ℕ) :
    EuclideanSpace ℝ (Fin 3) :=
  turned (((bif side then js₁ else js₀).map Prod.fst).getD a 0)

variable {lo hi ζ : ℝ} {s : Slab RibbonCat.sig} (hlo : lo < ζ) (hhi : ζ < hi)
  (hlay : T.IsLayerAt 0 T.width ζ s)
  (hreg : ∀ z ∈ Icc lo hi, z ≠ ζ → ∃ l, T.IsLevelWord 0 T.width z l)
include hlo hhi hlay hreg

/-- A point of a side is simple. -/
theorem isSimplePoint_of_mem_side {y : ℝ} (hy : y = lo ∨ y = hi) {l : List Bool}
    {js : List ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))} (hjs : T.IsLevelList y l js)
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ js) :
    (drawnLink T).IsSimplePoint (turned j.1) := by
  intro (i : Fin k) u e hd
  have e' : T.circle i u = j.1 := turned_injective ((drawnLink_curve T i u).symm.trans e)
  obtain ⟨i', u', hne, hp⟩ := exists_of_isDoublePoint hd
  have hz : circleHeight T i u = y := by
    show (T.circle i u).2.2 = y
    rw [e']
    exact ((hjs.1 j).1 hj).2.1
  have hzI : circleHeight T i u ∈ Icc lo hi := by
    rcases hy with rfl | rfl <;> rw [hz]
    exacts [⟨le_rfl, (hlo.trans hhi).le⟩, ⟨(hlo.trans hhi).le, le_rfl⟩]
  obtain ⟨b, x, -, hzζ, -⟩ := exists_box_of_proj_eq hlay hreg hzI hne hp
  rcases hy with rfl | rfl <;> linarith [hzζ.symm.trans hz]

variable {l₀ l₁ : List Bool} {js₀ js₁ : List ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}
  (h₀ : T.IsLevelList lo l₀ js₀) (h₁ : T.IsLevelList hi l₁ js₁)
include h₀ h₁

/-- **A strand through the window.** From a place of a side at which the strand runs into the
window the link leads to the place to which the row leads, through no double point unless the
place is one of the two of a crossing. -/
theorem exists_leads_through (side : Bool) {a : ℕ}
    (ha : a < (bif side then js₁ else js₀).length)
    (hdir : (bif side then l₁ else l₀).getD a false = side)
    (hfree : ∀ b, s.gen = .box b → a ≠ s.left.length ∧ a ≠ s.left.length + 1) :
    ∃ side' a', simpleThrough (slabRow s) (side, a) = (side', a') ∧
      a' < (bif side' then js₁ else js₀).length ∧
      (drawnLink T).Leads (sidePoint js₀ js₁ side a) (sidePoint js₀ js₁ side' a') := by
  have hlh := hlo.trans hhi
  let y : Bool → ℝ := fun b => bif b then hi else lo
  have hlist : ∀ b, T.IsLevelList (y b) (bif b then l₁ else l₀) (bif b then js₁ else js₀) :=
    fun b => by cases b; exacts [h₀, h₁]
  obtain ⟨κ, t, e, hy, hplace, hd⟩ := (hlist side).exists_param ha
  rw [List.getD_eq_getElem _ _ ((hlist side).length_eq ▸ ha)] at hdir
  have hv : (deriv (T.circle κ) t).2.2 ≠ 0 := by
    have := (hlist side).2.2.1 _ (List.getElem_mem ha)
    rwa [e] at this
  obtain ⟨t', hp⟩ := exists_isPassage_from (κ := κ) (t := t) hlh (by
    cases side
    · exact Or.inl ⟨hy, lt_of_le_of_ne
        (not_lt.1 fun h => Bool.false_ne_true (hdir.symm.trans (hd.2 h))) hv.symm⟩
    · exact Or.inr ⟨hy, hd.1 hdir⟩)
  have hside : decide (circleHeight T κ t = hi) = side := by
    cases side <;> simp [hy, y, hlh.ne]
  set side' := decide (circleHeight T κ t' = hi) with hside'
  have hy' : circleHeight T κ t' = y side' := by
    rcases hp.right with h | h <;> simp [hside', h, y, hlh.ne]
  obtain ⟨ha', e'⟩ := (hlist side').getElem_circlePlace hy'
  have hthrough := hp.simpleThrough_slabRow hlo hhi hlay hreg
  rw [hside, hplace] at hthrough
  refine ⟨side', circlePlace T κ t', hthrough, ha', κ, t, t', hp.lt, ?_, ?_, fun u hu hd' => ?_⟩
  · rw [drawnLink_curve, sidePoint, List.getD_eq_getElem _ _ (by simpa using ha),
      List.getElem_map, e]
  · rw [drawnLink_curve, sidePoint, List.getD_eq_getElem _ _ (by simpa using ha'),
      List.getElem_map, e']
  · obtain ⟨i', u', hne, hproj⟩ := exists_of_isDoublePoint hd'
    obtain ⟨b, x, hb, hzu, -, -⟩ := exists_box_of_proj_eq hlay hreg
      (Ioo_subset_Icc_self (hp.inside u hu)) hne hproj
    have hbr := hp.crossing_branch hlo hhi hlay hreg hb hu hzu hproj hne
    obtain ⟨h1, h2⟩ := hfree b hb
    rcases hp.left with h | h
    · have := hplace.symm.trans (hbr.1.1 h)
      split_ifs at this <;> omega
    · have := hplace.symm.trans (hbr.1.2 h)
      split_ifs at this <;> omega

/-- A strand of direction `d` between a lower and an upper place that the row joins. -/
theorem dirLeads_of_through {d : Bool} {a b : ℕ} (ha : a < js₀.length) (hb : b < js₁.length)
    (hda : l₀.getD a false = !d) (hdb : l₁.getD b false = !d)
    (hab : simpleThrough (slabRow s) (false, a) = (true, b))
    (hba : simpleThrough (slabRow s) (true, b) = (false, a))
    (hfree : ∀ g, s.gen = .box g →
      (a ≠ s.left.length ∧ a ≠ s.left.length + 1) ∧ b ≠ s.left.length ∧ b ≠ s.left.length + 1) :
    (drawnLink T).DirLeads d (sidePoint js₀ js₁ false a) (sidePoint js₀ js₁ true b) := by
  cases d
  · obtain ⟨side', a', e, -, hl⟩ := exists_leads_through hlo hhi hlay hreg h₀ h₁ true hb hdb
      fun g hg => (hfree g hg).2
    rw [hba] at e
    cases e
    exact hl
  · obtain ⟨side', a', e, -, hl⟩ := exists_leads_through hlo hhi hlay hreg h₀ h₁ false ha hda
      fun g hg => (hfree g hg).1
    rw [hab] at e
    cases e
    exact hl

/-- **A branch of a crossing.** Through a point of the tangle over the node of a crossing runs a
strand between the two places of the branch. -/
theorem dirLeads_branch {b : Bool × Bool × Bool} (hg : s.gen = .box b) {κ κ' : Fin k} {σ σ' : ℝ}
    (hz : circleHeight T κ σ = ζ) (hv : (deriv (T.circle κ) σ).2.2 ≠ 0)
    (hproj : proj (T.circle κ' σ') = proj (T.circle κ σ)) (hne : T.circle κ' σ' ≠ T.circle κ σ)
    {d : ℕ} (hd : (if circleSlope T κ' σ' < circleSlope T κ σ then 0 else 1) = d) {up : Bool}
    (hlow : l₀.getD (s.left.length + d) false = !up)
    (hupp : l₁.getD (s.left.length + (1 - d)) false = !up) :
    (drawnLink T).DirLeads up (sidePoint js₀ js₁ false (s.left.length + d))
        (turned (T.circle κ σ)) ∧
      (drawnLink T).DirLeads up (turned (T.circle κ σ))
        (sidePoint js₀ js₁ true (s.left.length + (1 - d))) := by
  have hlh := hlo.trans hhi
  obtain ⟨t, t', hp, hσ⟩ := exists_isPassage_through hlo hhi hreg hz hv
  have hbr := hp.crossing_branch hlo hhi hlay hreg hg hσ hz hproj hne
  rw [hd] at hbr
  obtain ⟨τ₁, -, -, huniq⟩ := hp.exists_hit hlo hhi hlay hreg
  have hσ₁ : σ = τ₁ := by
    by_contra h
    exact huniq σ hσ h hz
  subst hσ₁
  -- no double point on the two halves
  have hclear : ∀ u ∈ Ioo t t', u ≠ σ → ¬ (drawnLink T).IsDoublePoint (κ, u) := by
    intro u hu hne' hd'
    obtain ⟨i', u', h1, h2⟩ := exists_of_isDoublePoint hd'
    obtain ⟨-, -, -, hzu, -⟩ := exists_box_of_proj_eq hlay hreg
      (Ioo_subset_Icc_self (hp.inside u hu)) h1 h2
    exact huniq u hu hne' hzu
  -- the passage at the side `lo` and at the side `hi`
  have hends := hp.dir_ends fun y hy => by
    rcases hy with rfl | rfl
    exacts [⟨_, h₀.isLevelWord⟩, ⟨_, h₁.isLevelWord⟩]
  have low : ∀ u, circleHeight T κ u = lo → circlePlace T κ u = s.left.length + d →
      turned (T.circle κ u) = sidePoint js₀ js₁ false (s.left.length + d) ∧
        ((deriv (T.circle κ) u).2.2 < 0 ↔ up = false) := by
    intro u hu hpl
    obtain ⟨hi', e⟩ := h₀.getElem_circlePlace hu
    obtain ⟨κ₁, τ₁, e₁, -, -, hdd⟩ := h₀.exists_param hi'
    have hv' : (deriv (T.circle κ) u).2.2 = (deriv (T.circle κ₁) τ₁).2.2 :=
      congrArg (fun j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => j.2.2.2) (e.symm.trans e₁)
    rw [← hpl]
    refine ⟨?_, ?_⟩
    · rw [sidePoint, List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map]
      exact congrArg turned (congrArg Prod.fst e).symm
    · rw [hv', ← hdd, ← List.getD_eq_getElem _ false (h₀.length_eq ▸ hi'), hpl, hlow]
      simp
  have upp : ∀ u, circleHeight T κ u = hi → circlePlace T κ u = s.left.length + (1 - d) →
      turned (T.circle κ u) = sidePoint js₀ js₁ true (s.left.length + (1 - d)) ∧
        ((deriv (T.circle κ) u).2.2 < 0 ↔ up = false) := by
    intro u hu hpl
    obtain ⟨hi', e⟩ := h₁.getElem_circlePlace hu
    obtain ⟨κ₁, τ₁, e₁, -, -, hdd⟩ := h₁.exists_param hi'
    have hv' : (deriv (T.circle κ) u).2.2 = (deriv (T.circle κ₁) τ₁).2.2 :=
      congrArg (fun j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => j.2.2.2) (e.symm.trans e₁)
    rw [← hpl]
    refine ⟨?_, ?_⟩
    · rw [sidePoint, List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map]
      exact congrArg turned (congrArg Prod.fst e).symm
    · rw [hv', ← hdd, ← List.getD_eq_getElem _ false (h₁.length_eq ▸ hi'), hpl, hupp]
      simp
  have first : (drawnLink T).Leads (turned (T.circle κ t)) (turned (T.circle κ σ)) :=
    ⟨κ, t, σ, hσ.1, drawnLink_curve T κ t, drawnLink_curve T κ σ,
      fun u hu => hclear u ⟨hu.1, hu.2.trans hσ.2⟩ hu.2.ne⟩
  have second : (drawnLink T).Leads (turned (T.circle κ σ)) (turned (T.circle κ t')) :=
    ⟨κ, σ, t', hσ.2, drawnLink_curve T κ σ, drawnLink_curve T κ t',
      fun u hu => hclear u ⟨hσ.1.trans hu.1, hu.2⟩ hu.1.ne'⟩
  rcases hp.left with et | et <;> rcases hp.right with et' | et'
  · exact absurd (et.trans et'.symm) (hp.height_ne hlo hhi hlay hreg hσ hz hv)
  · obtain ⟨e, hdir⟩ := low t et (hbr.1.1 et)
    obtain ⟨e', -⟩ := upp t' et' (hbr.2.2 et')
    obtain rfl : up = true := by
      by_contra h
      exact lt_asymm (hends.1.1 et) (hdir.2 (by simpa using h))
    rw [← e, ← e']
    exact ⟨first, second⟩
  · obtain ⟨e, hdir⟩ := upp t et (hbr.1.2 et)
    obtain ⟨e', -⟩ := low t' et' (hbr.2.1 et')
    obtain rfl : up = false := hdir.1 (hends.1.2 et)
    rw [← e, ← e']
    exact ⟨second, first⟩
  · exact absurd (et.trans et'.symm) (hp.height_ne hlo hhi hlay hreg hσ hz hv)

end TangleB

end
