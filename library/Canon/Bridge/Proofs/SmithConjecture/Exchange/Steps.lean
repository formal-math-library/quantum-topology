/-
Step functions along the arcs of one of two patterns.
-/
import Canon.Bridge.Proofs.SmithConjecture.Exchange.Curves

/-!
# Step functions along arcs

A step function along the arcs of a pattern is given by its values at the points and its jumps at
the crossings with another pattern, so that on every arc the values at the two ends differ by the
jumps between them. On a closed set of points of a tetrahedron the jumps of a product of two step
functions add up to nothing, as every point belongs to two of the arcs.

## Main definitions

* `SmithConjecture.Exchange.onChord`, `SmithConjecture.Exchange.IsStep`,
  `SmithConjecture.Exchange.before`: step functions.

## Main results

* `SmithConjecture.Exchange.Setting.sum_jump_mul`: the jumps of a product add up to zero.
-/

open Finset

noncomputable section

namespace SmithConjecture.Exchange

open Canon Canon.TetraComplex SmithConjecture.Engine

/-- The jumps of a product of two step functions on a line add up to its change. -/
theorem sum_mul_step {α : Type*} [DecidableEq α] (S : Finset α) (key : α → ℝ)
    (hkey : Set.InjOn key S) (J I : α → ZMod 2) (a b : ZMod 2) :
    (a + ∑ c ∈ S, J c) * (b + ∑ c ∈ S, I c) + a * b =
      ∑ c ∈ S, ((a + (∑ d ∈ S with key d < key c, J d) + J c) *
          (b + (∑ d ∈ S with key d < key c, I d) + I c) +
        (a + ∑ d ∈ S with key d < key c, J d) * (b + ∑ d ∈ S with key d < key c, I d)) := by
  induction S using Finset.induction_on_max_value key with
  | empty => simpa using CharTwo.add_self_eq_zero (a * b)
  | insert m S hm hle ih =>
    have hlt : ∀ d ∈ S, key d < key m := fun d hd => (hle d hd).lt_of_ne fun e => hm
      (hkey (by simp [hd]) (by simp) e ▸ hd)
    have top : {d ∈ insert m S | key d < key m} = S := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun h => h.1.resolve_left fun e => by rw [e] at h; exact h.2.false,
        fun h => ⟨Or.inr h, hlt d h⟩⟩
    have low : ∀ c ∈ S, {d ∈ insert m S | key d < key c} = {d ∈ S | key d < key c} := by
      intro c hc
      rw [Finset.filter_insert, if_neg (hlt c hc).not_gt]
    simp only [Finset.sum_insert hm]
    rw [top, Finset.sum_congr rfl fun c hc => congrArg (fun R : Finset α =>
        (a + (∑ d ∈ R, J d) + J c) * (b + (∑ d ∈ R, I d) + I c) +
          (a + ∑ d ∈ R, J d) * (b + ∑ d ∈ R, I d)) (low c hc),
      ← ih (hkey.mono (Finset.coe_subset.2 (Finset.subset_insert _ _)))]
    have solve : ∀ a b A B j i : ZMod 2, (a + (j + A)) * (b + (i + B)) + a * b =
        (a + A + j) * (b + B + i) + (a + A) * (b + B) + ((a + A) * (b + B) + a * b) := by decide
    exact solve _ _ _ _ _ _

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P Q : K.Pattern}
  {t s : Finset V × ℤ → ℝ} {T F : Finset V} {C : Finset (Finset V × ℤ)} {x : Finset V × ℤ}

/-- The crossings on the arc at `x` in the triangle `F`. -/
def onChord (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ)
    (F : Finset V) (x : Finset V × ℤ) : Finset (ArcPair V) :=
  {c ∈ crossings P t Q s | c.1 = F ∧ c.2.1 = x}

/-- Membership in the crossings of an arc. -/
theorem mem_onChord {c : ArcPair V} :
    c ∈ onChord P t Q s F x ↔ c ∈ crossings P t Q s ∧ c.1 = F ∧ c.2.1 = x :=
  Finset.mem_filter

/-- A crossing is on its arc. -/
theorem mem_onChord_self {c : ArcPair V} (hc : c ∈ crossings P t Q s) :
    c ∈ onChord P t Q s c.1 c.2.1 :=
  mem_onChord.2 ⟨hc, rfl, rfl⟩

/-- The values `g` at the points and the jumps `J` at the crossings fit on the arcs of `C` in the
tetrahedron `T`. -/
def IsStep (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ)
    (T : Finset V) (C : Finset (Finset V × ℤ)) (g : Finset V × ℤ → ZMod 2)
    (J : ArcPair V → ZMod 2) : Prop :=
  ∀ F ∈ K.triangles, F ⊆ T → ∀ x ∈ arcEnds P C F,
    g (P.partner F x) = g x + ∑ c ∈ onChord P t Q s F x, J c

/-- The value just before a crossing. -/
def before (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ)
    (g : Finset V × ℤ → ZMod 2) (J : ArcPair V → ZMod 2) (c : ArcPair V) : ZMod 2 :=
  g c.2.1 + ∑ d ∈ onChord P t Q s c.1 c.2.1 with meetParam P t Q s d < meetParam P t Q s c, J d

/-- The crossings on the arcs of a set in a tetrahedron. -/
def crossingsIn (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ)
    (T : Finset V) (C : Finset (Finset V × ℤ)) : Finset (ArcPair V) :=
  {c ∈ crossings P t Q s | c.1 ⊆ T ∧ c.2.1 ∈ C}

/-- **The jumps of a product** of two step functions on a closed set add up to zero. -/
theorem Setting.sum_jump_mul (h : Setting P t Q s) (hT : T ∈ K.tets) (hC : P.IsClosedIn T C)
    {g g' : Finset V × ℤ → ZMod 2} {J J' : ArcPair V → ZMod 2} (hg : IsStep P t Q s T C g J)
    (hg' : IsStep P t Q s T C g' J') :
    ∑ c ∈ crossingsIn P t Q s T C,
      ((before P t Q s g J c + J c) * (before P t Q s g' J' c + J' c) +
        before P t Q s g J c * before P t Q s g' J' c) = 0 := by
  classical
  set φ := fun c => (before P t Q s g J c + J c) * (before P t Q s g' J' c + J' c) +
    before P t Q s g J c * before P t Q s g' J' c
  have per : ∀ F ∈ {F ∈ K.triangles | F ⊆ T}, ∑ c ∈ crossingsIn P t Q s T C with c.1 = F, φ c =
      ∑ x ∈ C with x.1 ⊆ F, g x * g' x := by
    intro F hF
    obtain ⟨hF, hFT⟩ := Finset.mem_filter.1 hF
    rw [sum_rim hC hF hFT fun x => g x * g' x]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun c : ArcPair V => c.2.1) (t := arcEnds P C F)
      fun c hc => by
        obtain ⟨hc, hcF⟩ := Finset.mem_filter.1 hc
        obtain ⟨hc, -, hcC⟩ := Finset.mem_filter.1 hc
        exact mem_arcEnds.2 ⟨hcC, hcF ▸ (mem_crossings.1 hc).2.2.1⟩]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hset : {c ∈ {c ∈ crossingsIn P t Q s T C | c.1 = F} | c.2.1 = x} =
        onChord P t Q s F x := by
      ext c
      simp only [crossingsIn, onChord, Finset.mem_filter]
      exact ⟨fun hc => ⟨hc.1.1.1, hc.1.2, hc.2⟩,
        fun hc => ⟨⟨⟨hc.1, hc.2.1.trans_le hFT, hc.2.2.symm ▸ (mem_arcEnds.1 hx).1⟩, hc.2.1⟩,
          hc.2.2⟩⟩
    rw [hset, hg F hF hFT x hx, hg' F hF hFT x hx, add_comm (g x * g' x),
      sum_mul_step (onChord P t Q s F x) (meetParam P t Q s) (fun c hc d hd e => by
        obtain ⟨hc, cF, cx⟩ := mem_onChord.1 hc
        obtain ⟨hd, dF, dx⟩ := mem_onChord.1 hd
        exact h.meetParam_inj hc hd (cF.trans dF.symm) (cx.trans dx.symm) e) J J']
    refine Finset.sum_congr rfl fun c hc => ?_
    obtain ⟨-, cF, cx⟩ := mem_onChord.1 hc
    simp only [φ, before, cF, cx]
  rw [← Finset.sum_fiberwise_of_maps_to (s := crossingsIn P t Q s T C) (g := Prod.fst)
    (t := {F ∈ K.triangles | F ⊆ T})
    (fun c hc => Finset.mem_filter.2 ⟨(mem_crossings.1 (Finset.mem_filter.1 hc).1).1.1,
      (Finset.mem_filter.1 hc).2.1⟩), Finset.sum_congr rfl per]
  simp only [Finset.sum_filter (s := C)]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun x hx => ?_
  have heq : {F ∈ K.triangles | F ⊆ T ∧ x.1 ⊆ F} = {F ∈ K.trianglesAt x.1 | F ⊆ T} := by
    ext F
    simp only [Finset.mem_filter, TetraComplex.trianglesAt]
    tauto
  rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, heq,
    sum_trianglesAt_in (Finset.mem_filter.2 ⟨hT, hC.subset x hx⟩) (P.card_fst (hC.mem_pts x hx)),
    two_nsmul]
  exact CharTwo.add_self_eq_zero _

end SmithConjecture.Exchange
