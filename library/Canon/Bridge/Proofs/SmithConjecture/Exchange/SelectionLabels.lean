/-
Labels of the tetrahedra with given jumps at a locus.
-/
import Canon.Bridge.Proofs.SmithConjecture.Exchange.Nodes

/-!
# Labels at a locus

A step along the arcs of an acyclic pattern with even sum at each point is the frontier of labels
of the tetrahedra with any jumps that split those of the step. Where the jumps lie on a locus and
the step in a selection, the value of such labels on the side of the locus outside the selection
is one constant, and shifted by it the labels lie in the selection and are equal along its pieces.

## Main definitions

* `SmithConjecture.Exchange.sideValue`: the value beside the selection.

## Main results

* `SmithConjecture.Exchange.Setting.exists_fill`: labels exist.
* `SmithConjecture.Exchange.Setting.exists_side_const`,
  `SmithConjecture.Exchange.Setting.eq_zero_off_selection`: they lie in the selection up to a shift.
* `SmithConjecture.Exchange.IsColour.weight_facts`,
  `SmithConjecture.Exchange.IsColour.label_pieceEnd`: weights and labels along pieces.
-/

open Finset

noncomputable section

namespace SmithConjecture.Exchange

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P Q : K.Pattern}
  {t s : Finset V × ℤ → ℝ} {γ : Finset (ArcPair V)} {a : Finset V × ℤ → ZMod 2} {F : Finset V}
  {y : Finset V × ℤ}

/-- Equality of pairs of arcs is decidable; found here before the classical instance. -/
local instance decEqArcPairSelectionLabels : DecidableEq (ArcPair V) := inferInstance

/-- Sums over the incidences are sums over both ends of the arcs. -/
theorem sum_arc_ends {M : Type*} [AddCommMonoid M] (g : Finset V → Finset V × ℤ → M) :
    ∑ x ∈ P.pts, ∑ F ∈ K.trianglesAt x.1, g F x =
      ∑ q ∈ P.arcs, (g q.1 q.2 + g q.1 (P.partner q.1 q.2)) := by
  classical
  have e : ∑ x ∈ P.pts, ∑ F ∈ K.trianglesAt x.1, g F x = ∑ q ∈ P.incidences, g q.1 q.2 := by
    rw [Pattern.incidences, Finset.sum_filter, Finset.sum_product_right]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_filter _ _
  rw [e, ← Finset.sum_filter_add_sum_filter_not P.incidences (· ∈ P.arcs), Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr (Finset.ext fun q => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.1 h).1, h⟩⟩
  · refine Finset.sum_nbij' (fun q => (q.1, P.partner q.1 q.2))
      (fun q => (q.1, P.partner q.1 q.2)) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨hq, hn⟩ := Finset.mem_filter.1 hq
      exact (Pattern.mem_arcs_partner_iff (Pattern.mem_incidences.1 hq)).2 hn
    · intro q hq
      have hi := isIncidence_of_mem_arcs (x := q.2) hq
      exact Finset.mem_filter.2 ⟨Pattern.mem_incidences.2 hi.partner,
        fun h => (Pattern.mem_arcs_partner_iff hi).1 h hq⟩
    · exact fun q hq => Prod.ext rfl
        (Pattern.mem_incidences.1 (Finset.mem_filter.1 hq).1).partner_partner
    · exact fun q hq => Prod.ext rfl (isIncidence_of_mem_arcs (x := q.2) hq).partner_partner
    · intro q hq
      rw [(Pattern.mem_incidences.1 (Finset.mem_filter.1 hq).1).partner_partner]

/-- Jumps of a cycle add up to zero. -/
theorem sum_jumps_eq_zero {z : Finset V → Finset V × ℤ → ZMod 2} {ζ : ArcPair V → ZMod 2}
    (hstep : ∀ F y, (F, y) ∈ P.arcs →
      z F (P.partner F y) = z F y + ∑ d ∈ onChord P t Q s F y, ζ d)
    (hcyc : ∀ x ∈ P.pts, ∑ F ∈ K.trianglesAt x.1, z F x = 0) :
    ∑ c ∈ crossings P t Q s, ζ c = 0 := by
  classical
  rw [← Finset.sum_eq_zero hcyc, sum_arc_ends,
    ← Finset.sum_fiberwise_of_maps_to (g := fun c : ArcPair V => (c.1, c.2.1)) (t := P.arcs)
      fun c hc => (mem_crossings.1 hc).2.2.1]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [hstep q.1 q.2 hq, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  refine Finset.sum_congr (Finset.ext fun c => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, mem_onChord, Prod.ext_iff]

/-- The value of labels with jumps `M` on the side of a crossing where the colour is zero. -/
def sideValue (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ)
    (γ : Finset (ArcPair V)) (a f : Finset V × ℤ → ZMod 2) (M : ArcPair V → ZMod 2)
    (c : ArcPair V) : ZMod 2 :=
  before P t Q s f M c + M c * before P t Q s a (jumpOf γ) c

/-- Steps given on each tetrahedron by the jumps in it: labels that jump by `M` and have the
frontier `z`. -/
theorem Setting.exists_fill (h : Setting P t Q s) {z : Finset V → Finset V × ℤ → ZMod 2}
    {ζ : ArcPair V → ZMod 2} {M : Finset V → ArcPair V → ZMod 2}
    (hM : ∀ T ∈ K.tets, ∀ c ∈ crossings P t Q s, c.1 ⊆ T → M T (mate P t Q s T c) = M T c)
    (hMζ : ∀ c ∈ crossings P t Q s, ∑ T ∈ K.tetsAt c.1, M T c = ζ c)
    (hstep : ∀ F y, (F, y) ∈ P.arcs →
      z F (P.partner F y) = z F y + ∑ d ∈ onChord P t Q s F y, ζ d)
    (hcyc : ∀ x ∈ P.pts, ∑ F ∈ K.trianglesAt x.1, z F x = 0) :
    ∃ X : Finset V → Finset V × ℤ → ZMod 2,
      (∀ T ∈ K.tets, ∀ F y, (F, y) ∈ P.arcs → F ⊆ T →
        X T (P.partner F y) = X T y + ∑ d ∈ onChord P t Q s F y, M T d) ∧
      ∀ F x, P.IsIncidence F x → ∑ T ∈ K.tetsAt F, X T x = z F x := by
  classical
  have hex : ∀ T C, ∃ g : Finset V × ℤ → ZMod 2, T ∈ K.tets → C ∈ P.curvesIn T →
      IsStep P t Q s T C g (M T) := by
    intro T C
    by_cases hTC : T ∈ K.tets ∧ C ∈ P.curvesIn T
    · obtain ⟨g, hg⟩ := h.exists_isStep hTC.1 hTC.2 (M T) fun d hd => by
        obtain ⟨hd, hdT, -⟩ := Finset.mem_filter.1 hd
        exact hM T hTC.1 d hd hdT
      exact ⟨g, fun _ _ => hg⟩
    · exact ⟨fun _ => 0, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hTC⟩
  choose g hg using hex
  let Y : Finset V → Finset V × ℤ → ZMod 2 := fun T x => g T (curveAt P T x) x
  have hY : ∀ T ∈ K.tets, ∀ F y, (F, y) ∈ P.arcs → F ⊆ T →
      Y T (P.partner F y) = Y T y + ∑ d ∈ onChord P t Q s F y, M T d := by
    intro T hT F y hy hFT
    have hi := isIncidence_of_mem_arcs hy
    obtain ⟨hC, hyC⟩ := curveAt_spec hT hi.2.1 (hi.2.2.trans hFT)
    simp only [Y, curveAt_partner hT hi hFT]
    exact hg T _ hT hC F hi.1 hFT y (mem_arcEnds.2 ⟨hyC, hy⟩)
  let w : Finset V → Finset V × ℤ → ZMod 2 := fun F x =>
    if P.IsIncidence F x then z F x + ∑ T ∈ K.tetsAt F, Y T x else 0
  have hw : w ∈ P.cycles := by
    refine ⟨⟨fun F x hn => if_neg hn, ?_⟩, LinearMap.mem_ker.2 (funext fun x => ?_)⟩
    · have along : ∀ F y, (F, y) ∈ P.arcs → w F (P.partner F y) = w F y := by
        intro F y hy
        have hi := isIncidence_of_mem_arcs hy
        have hsum : ∑ T ∈ K.tetsAt F, Y T (P.partner F y) =
            ∑ T ∈ K.tetsAt F, Y T y + ∑ d ∈ onChord P t Q s F y, ζ d := by
          rw [Finset.sum_congr (rfl : K.tetsAt F = K.tetsAt F) fun T (hT : T ∈ K.tetsAt F) =>
            hY T (Finset.mem_filter.1 hT).1 F y hy (Finset.mem_filter.1 hT).2,
            Finset.sum_add_distrib, Finset.sum_comm]
          refine congrArg (_ + ·) (Finset.sum_congr rfl fun d hd => ?_)
          obtain ⟨hd', rfl, -⟩ := mem_onChord.1 hd
          exact hMζ d hd'
        simp only [w, if_pos hi, if_pos hi.partner, hstep F y hy, hsum]
        have solve : ∀ p q r : ZMod 2, p + r + (q + r) = p + q := by decide
        exact solve _ _ _
      intro F x hi
      by_cases hx : (F, x) ∈ P.arcs
      · exact along F x hx
      · have e := along F _ ((Pattern.mem_arcs_partner_iff hi).2 hx)
        rw [hi.partner_partner] at e
        exact e.symm
    · simp only [Pattern.boundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      by_cases hx : x ∈ P.pts
      · simp only [w]
        rw [Finset.sum_congr rfl fun F hF => if_pos (Pattern.isIncidence_of_mem_trianglesAt hx hF),
          Finset.sum_add_distrib, hcyc x hx, zero_add,
          Finset.sum_comm' (t' := K.tetsAt x.1) (s' := fun T => {F ∈ K.trianglesAt x.1 | F ⊆ T})
            fun F T => ?_]
        · refine Finset.sum_eq_zero fun T hT => ?_
          rw [Finset.sum_const, sum_trianglesAt_in hT (P.card_fst hx), two_nsmul]
          exact CharTwo.add_self_eq_zero _
        · simp only [TetraComplex.tetsAt, Finset.mem_filter]
          exact ⟨fun ⟨hF, hT, hFT⟩ => ⟨⟨hF, hFT⟩, hT,
            (Finset.mem_filter.1 hF).2.trans hFT⟩, fun ⟨⟨hF, hFT⟩, hT, _⟩ => ⟨hF, hT, hFT⟩⟩
      · exact Finset.sum_eq_zero fun F _ => if_neg fun hi => hx hi.2.1
  obtain ⟨R, hR, hRw⟩ := Pattern.exists_region h.left_acyclic hw
  refine ⟨fun T x => R T x + Y T x, fun T hT F y hy hFT => ?_, fun F x hi => ?_⟩
  · dsimp only
    rw [hR.2 T F y hT (isIncidence_of_mem_arcs hy) hFT, hY T hT F y hy hFT, add_assoc]
  · have e := congrFun (congrFun hRw F) x
    rw [Pattern.frontier_apply hi] at e
    simp only [Finset.sum_add_distrib, e, w, if_pos hi]
    have solve : ∀ p q : ZMod 2, p + q + q = p := by decide
    exact solve _ _

/-- Weights equal along pieces are a step off which the side value is zero. -/
theorem IsColour.weight_facts (ha : IsColour P t Q s a (jumpOf γ)) (h : Setting P t Q s)
    (hγ : γ ⊆ crossings P t Q s) {W : Finset V → Node V → ZMod 2}
    (hW : ∀ F ∈ K.triangles, ∀ n ∈ nodesIn P γ a F,
      W F (pieceEnd P t Q s γ a F n) = W F n)
    {z : Finset V → Finset V × ℤ → ZMod 2} {ζ : ArcPair V → ZMod 2}
    (hz : ∀ F x, P.IsIncidence F x → z F x = weightEnd a (W F) x)
    (hζ : ∀ c ∈ crossings P t Q s, ζ c = weightJump γ (W c.1) c) :
    (∀ F y, (F, y) ∈ P.arcs → z F (P.partner F y) = z F y + ∑ d ∈ onChord P t Q s F y, ζ d) ∧
      ∀ c ∈ γ, sideValue P t Q s γ a (z c.1) ζ c = 0 := by
  classical
  have hW' : ∀ {F y}, (F, y) ∈ P.arcs → ∀ n ∈ arcNodes P t Q s γ a F y,
      W F (pieceEnd P t Q s γ a F n) = W F n := fun {F y} hy n hn =>
    hW F (isIncidence_of_mem_arcs hy).1 n
      ((mem_nodesIn_iff hγ).2 ⟨(nodeRep_eq hy hn).symm ▸ hy, (nodeRep_eq hy hn).symm ▸ hn⟩).1
  have hchord : ∀ {F y d}, d ∈ onChord P t Q s F y → ζ d = weightJump γ (W F) d := fun hd =>
    (hζ _ (mem_onChord.1 hd).1).trans (by rw [(mem_onChord.1 hd).2.1])
  refine ⟨fun F y hy => ?_, fun c hc => ?_⟩
  · rw [hz F _ (isIncidence_of_mem_arcs hy).partner, hz F y (isIncidence_of_mem_arcs hy),
      Finset.sum_congr rfl fun d hd => hchord hd]
    exact (ha.before_weight h hy (hW' hy)).1
  · have hcc := hγ hc
    obtain ⟨hi, -, hy, -, -⟩ := mem_crossings.1 hcc
    have e : before P t Q s (z c.1) ζ c =
        before P t Q s (weightEnd a (W c.1)) (weightJump γ (W c.1)) c :=
      congrArg₂ (· + ·) (hz _ _ hi)
        (Finset.sum_congr rfl fun d hd => hchord (Finset.mem_filter.1 hd).1)
    -- the weights with one added are equal along pieces too
    let W₁ : Node V → ZMod 2 := fun n => W c.1 n + 1
    have h₁ := (ha.before_weight h hy (W := W₁) fun n hn => congrArg (· + 1) (hW' hy n hn)).2 c
      (mem_onChord_self hcc)
    have h₀ := (ha.before_weight h hy (hW' hy)).2 c (mem_onChord_self hcc)
    have hlin : before P t Q s (weightEnd a W₁) (weightJump γ W₁) c =
        before P t Q s (weightEnd a (W c.1)) (weightJump γ (W c.1)) c +
          before P t Q s a (jumpOf γ) c := by
      simp only [before, weightEnd, weightJump, W₁, mul_add, mul_one, Finset.sum_add_distrib]
      abel
    have hWc : ζ c = W c.1 (Sum.inr c) := by
      rw [hζ c hcc]
      simp [weightJump, jumpOf, hc]
    rw [sideValue, e, hWc]
    have h₂ := h₁.2 hc
    rw [hlin] at h₂
    simp only [W₁] at h₂
    have solve : ∀ B A w : ZMod 2, (A = 0 → B = 0) → (w = 0 → B = 0) →
        (w + 1 = 0 → B + A = 0) → B + w * A = 0 := by decide
    exact solve _ _ _ h₀.1 (h₀.2 hc) h₂

/-- Along an arc the product of labels with the complementary colour changes only by the side
value at the locus. -/
theorem Setting.side_product (h : Setting P t Q s) (ha : IsColour P t Q s a (jumpOf γ))
    (hy : (F, y) ∈ P.arcs) {f : Finset V × ℤ → ZMod 2} {M : ArcPair V → ZMod 2}
    (hf : f (P.partner F y) = f y + ∑ d ∈ onChord P t Q s F y, M d)
    (hM : ∀ c, c ∉ γ → M c = 0) {κ : ZMod 2}
    (hside : ∀ c ∈ onChord P t Q s F y, c ∈ γ → sideValue P t Q s γ a f M c = κ) :
    f (P.partner F y) * (1 + a (P.partner F y)) =
        f y * (1 + a y) + κ * ∑ d ∈ onChord P t Q s F y, jumpOf γ d ∧
      ∀ c ∈ onChord P t Q s F y,
        before P t Q s f M c * (1 + before P t Q s a (jumpOf γ) c) = f y * (1 + a y) + κ *
          ∑ d ∈ onChord P t Q s F y with meetParam P t Q s d < meetParam P t Q s c,
            jumpOf γ d := by
  classical
  have hinj : Set.InjOn (meetParam P t Q s) (onChord P t Q s F y) := fun c hc d hd e => by
    obtain ⟨hc, cF, cy⟩ := mem_onChord.1 hc
    obtain ⟨hd, dF, dy⟩ := mem_onChord.1 hd
    exact h.meetParam_inj hc hd (cF.trans dF.symm) (cy.trans dy.symm) e
  -- the change over the crossings below any height
  have key : ∀ S ⊆ onChord P t Q s F y,
      (∀ c ∈ S, {d ∈ S | meetParam P t Q s d < meetParam P t Q s c} =
        {d ∈ onChord P t Q s F y | meetParam P t Q s d < meetParam P t Q s c}) →
      (f y + ∑ d ∈ S, M d) * ((1 + a y) + ∑ d ∈ S, jumpOf γ d) =
        f y * (1 + a y) + κ * ∑ d ∈ S, jumpOf γ d := by
    intro S hS hlow
    have hsum := sum_mul_step S (meetParam P t Q s) (hinj.mono (Finset.coe_subset.2 hS)) M
      (jumpOf γ) (f y) (1 + a y)
    have hterm : ∀ c ∈ S, ((f y + (∑ d ∈ S with meetParam P t Q s d < meetParam P t Q s c, M d) +
        M c) * ((1 + a y) + (∑ d ∈ S with meetParam P t Q s d < meetParam P t Q s c, jumpOf γ d) +
          jumpOf γ c) + (f y + ∑ d ∈ S with meetParam P t Q s d < meetParam P t Q s c, M d) *
            ((1 + a y) + ∑ d ∈ S with meetParam P t Q s d < meetParam P t Q s c, jumpOf γ d)) =
        κ * jumpOf γ c := by
      intro c hc
      rw [hlow c hc]
      obtain ⟨-, cF, cy⟩ := mem_onChord.1 (hS hc)
      by_cases hcγ : c ∈ γ
      · have e := hside c (hS hc) hcγ
        simp only [sideValue, before, cF, cy] at e
        simp only [jumpOf, if_pos hcγ] at e ⊢
        rw [← e]
        have solve : ∀ p m o q r : ZMod 2, o = 1 →
            (p + m) * (o + q + r + 1) + p * (o + q + r) = (p + m * (q + r)) * 1 := by decide
        exact solve _ _ _ _ _ rfl
      · simp only [jumpOf, if_neg hcγ, hM c hcγ, add_zero, mul_zero]
        exact CharTwo.add_self_eq_zero _
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hsum
    rw [← hsum]
    have solve : ∀ p q : ZMod 2, p = q + (p + q) := by decide
    exact solve _ _
  refine ⟨?_, fun c hc => ?_⟩
  · rw [hf, ha F y hy, ← key _ subset_rfl fun c _ => rfl]
    ring
  · obtain ⟨-, cF, cy⟩ := mem_onChord.1 hc
    rw [← key _ (Finset.filter_subset _ _) fun d hd => ?_]
    · simp only [before, cF, cy]
      ring
    · rw [Finset.filter_filter]
      exact Finset.filter_congr fun e _ => ⟨fun he => he.2,
        fun he => ⟨he.trans (Finset.mem_filter.1 hd).2, he⟩⟩

/-- Labels whose jumps lie on a locus, with side value zero after a shift, lie in the selection
after it. -/
theorem Setting.eq_zero_off_selection (h : Setting P t Q s) (hγ : IsLocus P t Q s γ)
    (ha : IsColour P t Q s a (jumpOf γ)) {z : Finset V → Finset V × ℤ → ZMod 2}
    (hz : ∀ F x, P.IsIncidence F x → z F x * (1 + a x) = 0)
    {X : Finset V → Finset V × ℤ → ZMod 2} {M : Finset V → ArcPair V → ZMod 2}
    (hX : ∀ T ∈ K.tets, ∀ F y, (F, y) ∈ P.arcs → F ⊆ T →
      X T (P.partner F y) = X T y + ∑ d ∈ onChord P t Q s F y, M T d)
    (hfr : ∀ F x, P.IsIncidence F x → ∑ T ∈ K.tetsAt F, X T x = z F x)
    (hM : ∀ T c, c ∉ γ → M T c = 0) {κ : ZMod 2}
    (hside : ∀ c ∈ γ, ∀ T ∈ K.tetsAt c.1, sideValue P t Q s γ a (X T) (M T) c = κ) :
    ∀ T ∈ K.tets, (∀ x ∈ P.ptsIn T, (X T x + κ) * (1 + a x) = 0) ∧
      ∀ c ∈ crossings P t Q s, c.1 ⊆ T →
        (before P t Q s (X T) (M T) c + κ) * (1 + before P t Q s a (jumpOf γ) c) = 0 := by
  classical
  let D : Finset V → Finset V × ℤ → ZMod 2 := fun T x =>
    if T ∈ K.tets ∧ x ∈ P.ptsIn T then (X T x + κ) * (1 + a x) else 0
  have hside' : ∀ {T F y}, T ∈ K.tets → F ⊆ T → ∀ c ∈ onChord P t Q s F y, c ∈ γ →
      sideValue P t Q s γ a (X T) (M T) c = κ := fun {T F y} hT hFT c hc hcγ =>
    hside c hcγ T (Finset.mem_filter.2 ⟨hT, (mem_onChord.1 hc).2.1.trans_le hFT⟩)
  have hD : D ∈ P.regions := by
    refine ⟨fun T x hn => if_neg (by tauto), ?_⟩
    have along : ∀ T F y, T ∈ K.tets → (F, y) ∈ P.arcs → F ⊆ T →
        D T (P.partner F y) = D T y := by
      intro T F y hT hy hFT
      have hi := isIncidence_of_mem_arcs hy
      obtain ⟨e₁, -⟩ := h.side_product ha hy (hX T hT F y hy hFT) (hM T) (hside' hT hFT)
      have e₂ := ha F y hy
      simp only [D]
      rw [if_pos ⟨hT, Finset.mem_filter.2 ⟨hi.partner.2.1, hi.partner.2.2.trans hFT⟩⟩,
        if_pos ⟨hT, Finset.mem_filter.2 ⟨hi.2.1, hi.2.2.trans hFT⟩⟩, add_mul, e₁, e₂]
      ring_nf
      have solve : ∀ p q k S : ZMod 2, p + k * S + k + k * q + k * S = p + k + k * q := by decide
      linear_combination solve (X T y + X T y * a y) (a y) κ (∑ d ∈ onChord P t Q s F y, jumpOf γ d)
    intro T F x hT hi hFT
    by_cases hx : (F, x) ∈ P.arcs
    · exact along T F x hT hx hFT
    · have e := along T F _ hT ((Pattern.mem_arcs_partner_iff hi).2 hx) hFT
      rw [hi.partner_partner] at e
      exact e.symm
  obtain ⟨u, hu⟩ := Pattern.eq_zero_or_one_of_frontier_eq_zero h.isPseudoManifold h.left_connected
    hD fun F x hi hb => by
      rw [Pattern.frontier_apply hi, Finset.sum_congr rfl fun T hT => if_pos
        ⟨(Finset.mem_filter.1 hT).1, Finset.mem_filter.2
          ⟨hi.2.1, hi.2.2.trans (Finset.mem_filter.1 hT).2⟩⟩, ← Finset.sum_mul,
        Finset.sum_add_distrib, hfr F x hi, Finset.sum_const,
        h.isPseudoManifold.card_tetsAt_eq hi.1 hb, two_nsmul, CharTwo.add_self_eq_zero, add_zero]
      exact hz F x hi
  have hgap : ∀ T ∈ K.tets, ∀ c ∈ crossings P t Q s, c.1 ⊆ T →
      (before P t Q s (X T) (M T) c + κ) * (1 + before P t Q s a (jumpOf γ) c) = u := by
    intro T hT c hc hcT
    obtain ⟨hi, -, hy, -, -⟩ := mem_crossings.1 hc
    have hmem : c.2.1 ∈ P.ptsIn T := Finset.mem_filter.2 ⟨hi.2.1, hi.2.2.trans hcT⟩
    have e := hu T hT c.2.1 hmem
    simp only [D, if_pos (And.intro hT hmem)] at e
    have e₁ := (h.side_product ha hy (hX T hT _ _ hy hcT) (hM T) (hside' hT hcT)).2 c
      (mem_onChord_self hc)
    rw [add_mul, e₁, ← e, before]
    ring_nf
    have solve : ∀ p q k S : ZMod 2, p + k * S + k + k * q + k * S = p + k + k * q := by decide
    linear_combination solve (X T c.2.1 + X T c.2.1 * a c.2.1) (a c.2.1) κ
      (∑ d ∈ onChord P t Q s c.1 c.2.1 with meetParam P t Q s d < meetParam P t Q s c, jumpOf γ d)
  -- at the locus the constant is zero
  obtain ⟨c, hc⟩ := hγ.nonempty
  have hcc := hγ.isMateClosed.subset hc
  obtain ⟨T, hT⟩ := tetsAt_nonempty (mem_crossings.1 hcc).1.1
  obtain ⟨hT', hcT⟩ := Finset.mem_filter.1 hT
  have hu0 : u = 0 := by
    have solve : ∀ B m A k u : ZMod 2, B + m * A = k → (B + k) * (1 + A) = u → u = 0 := by decide
    exact solve _ _ _ _ _ (hside c hc T hT) (hgap T hT' c hcc hcT)
  intro T hT
  refine ⟨fun x hx => ?_, fun c hc hcT => (hgap T hT c hc hcT).trans hu0⟩
  have e := hu T hT x hx
  simp only [D, if_pos (And.intro hT hx)] at e
  exact e.trans hu0

/-- The side values of fillings of a selected step are all alike, and zero if the locus meets the
boundary. -/
theorem Setting.exists_side_const (h : Setting P t Q s) (hγ : IsLocus P t Q s γ)
    (ha : IsColour P t Q s a (jumpOf γ)) {z : Finset V → Finset V × ℤ → ZMod 2}
    {ζ : ArcPair V → ZMod 2}
    (hzero : ∀ c ∈ γ, sideValue P t Q s γ a (z c.1) ζ c = 0)
    {X : Finset V → Finset V × ℤ → ZMod 2} {M : Finset V → ArcPair V → ZMod 2}
    (hM : ∀ T ∈ K.tets, ∀ c ∈ crossings P t Q s, c.1 ⊆ T → M T (mate P t Q s T c) = M T c)
    (hMζ : ∀ c ∈ crossings P t Q s, ∑ T ∈ K.tetsAt c.1, M T c = ζ c)
    (hX : ∀ T ∈ K.tets, ∀ F y, (F, y) ∈ P.arcs → F ⊆ T →
      X T (P.partner F y) = X T y + ∑ d ∈ onChord P t Q s F y, M T d)
    (hfr : ∀ F x, P.IsIncidence F x → ∑ T ∈ K.tetsAt F, X T x = z F x) :
    ∃ κ, (∀ c ∈ γ, ∀ T ∈ K.tetsAt c.1, sideValue P t Q s γ a (X T) (M T) c = κ) ∧
      (κ = 1 → ∀ c ∈ γ, ¬ K.IsBoundaryTriangle c.1) := by
  classical
  have hsum : ∀ c ∈ γ, ∑ T ∈ K.tetsAt c.1, sideValue P t Q s γ a (X T) (M T) c = 0 := by
    intro c hc
    have hcc := hγ.isMateClosed.subset hc
    simp only [sideValue, before, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [Finset.sum_comm, hfr _ _ (mem_crossings.1 hcc).1, hMζ c hcc,
      Finset.sum_congr rfl fun d hd => ?_]
    · exact hzero c hc
    · obtain ⟨hd, hdF, -⟩ := mem_onChord.1 (Finset.mem_filter.1 hd).1
      rw [← hdF]
      exact hMζ d hd
  obtain ⟨κ, hκ⟩ := hγ.edges_const h
    (M := fun T c => if c ∈ γ then sideValue P t Q s γ a (X T) (M T) c else 0)
    (fun T hT c hc hcT => by
      by_cases hcγ : c ∈ γ
      · rw [if_pos hcγ, if_pos (hγ.isMateClosed.mate_mem c hcγ T hT hcT)]
        obtain ⟨hm, hmT, -, hcurve⟩ := h.mate_mem hT hc hcT
        obtain ⟨hC, hcC⟩ := (curves_at hT hc hcT).1
        have hstep : IsStep P t Q s T (curveAt P T c.2.1) (X T) (M T) :=
          fun F _ hFT y hy => hX T hT F y (mem_arcEnds.1 hy).2 hFT
        have e := h.side_at_mate hT hC hstep
          (fun d hd => hM T hT d (Finset.mem_filter.1 hd).1 (Finset.mem_filter.1 hd).2.1)
          ha.isStep (fun d hd => h.jumpOf_mate hγ.isMateClosed hT (Finset.mem_filter.1 hd).1
            (Finset.mem_filter.1 hd).2.1)
          (Finset.mem_filter.2 ⟨hc, hcT, hcC⟩) (if_pos hcγ)
        simp only [sideValue, hM T hT c hc hcT]
        exact e.symm
      · rw [if_neg hcγ, if_neg (h.mate_notMem hγ.isMateClosed hT hc hcT hcγ)])
    fun c hc _ => by
      rw [Finset.sum_congr rfl fun T _ => if_pos hc]
      exact hsum c hc
  have hκ' : ∀ c ∈ γ, ∀ T ∈ K.tetsAt c.1, sideValue P t Q s γ a (X T) (M T) c = κ :=
    fun c hc T hT => (if_pos hc).symm.trans (hκ c hc T hT)
  refine ⟨κ, hκ', fun h1 c hc hb => ?_⟩
  obtain ⟨T, hT⟩ := Finset.card_eq_one.1 hb.2
  have e := hsum c hc
  rw [hT, Finset.sum_singleton, hκ' c hc T (by simp [hT]), h1] at e
  exact one_ne_zero e

/-- Labels inside the selection are equal along its pieces. -/
theorem IsColour.label_pieceEnd (ha : IsColour P t Q s a (jumpOf γ)) (h : Setting P t Q s)
    (hγ : γ ⊆ crossings P t Q s) {f : Finset V × ℤ → ZMod 2} {M : ArcPair V → ZMod 2}
    {T : Finset V} (hF : F ∈ K.triangles) (hFT : F ⊆ T)
    (hf : ∀ F y, (F, y) ∈ P.arcs → F ⊆ T →
      f (P.partner F y) = f y + ∑ d ∈ onChord P t Q s F y, M d)
    (hM : ∀ c, c ∉ γ → M c = 0)
    (hoff : (∀ x ∈ P.ptsIn T, f x * (1 + a x) = 0) ∧ ∀ c ∈ crossings P t Q s, c.1 ⊆ T →
      before P t Q s f M c * (1 + before P t Q s a (jumpOf γ) c) = 0)
    {n : Node V} (hn : n ∈ nodesIn P γ a F) :
    Sum.elim f M (pieceEnd P t Q s γ a F n) = Sum.elim f M n := by
  classical
  obtain ⟨hy, hn⟩ := (mem_nodesIn_iff hγ).1 ⟨hn, hF⟩
  set y := nodeRep P F n
  have hi := isIncidence_of_mem_arcs hy
  have hend : ∀ x, P.IsIncidence F x → weightEnd a (Sum.elim f M) x = f x := fun x hx => by
    have e := hoff.1 x (Finset.mem_filter.2 ⟨hx.2.1, hx.2.2.trans hFT⟩)
    have solve : ∀ p q : ZMod 2, p * (1 + q) = 0 → q * p = p := by decide
    exact solve _ _ e
  have hjump : ∀ d, weightJump γ (Sum.elim f M) d = M d := fun d => by
    by_cases hd : d ∈ γ <;> simp [weightJump, jumpOf, hd, hM d]
  refine ha.weight_pieceEnd h hy ?_ (fun d hd hdγ h0 => ?_) hn
  · rw [hend _ hi.partner, hend _ hi, Finset.sum_congr rfl fun d _ => hjump d]
    exact hf F y hy hFT
  · obtain ⟨hdc, hdF, -⟩ := mem_onChord.1 hd
    have e := hoff.2 d hdc (hdF.trans_le hFT)
    rw [h0, add_zero, mul_one] at e
    rw [← e]
    simp only [before]
    rw [hend _ (hdF ▸ (mem_crossings.1 hdc).1), Finset.sum_congr rfl fun d _ => hjump d]

end SmithConjecture.Exchange
