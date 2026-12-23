/-
The potential of weights of the selected pieces of two patterns.
-/
import Canon.Bridge.Proofs.SmithConjecture.Exchange.Splice

/-!
# Potentials

Weights mod 2 of the nodes of a splice, alike along pieces and at turns, have a potential: a
polynomial of degree two in the sides of the arcs of both patterns that changes exactly at the
weighted pieces. Along an edge it counts the weighted ends below, and it is alike at the two
nodes of a piece of weight zero.

## Main definitions

* `SmithConjecture.Exchange.coeffAt`, `SmithConjecture.Exchange.potential`: the potential.

## Main results

* `SmithConjecture.Exchange.Splice.potential_location`: the potential along an edge.
* `SmithConjecture.Exchange.Splice.potential_piece`: the potential along a piece.
-/

open Finset

noncomputable section

namespace SmithConjecture.Exchange

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P Q : K.Pattern}
  {t s : Finset V × ℤ → ℝ} {γ : Finset (ArcPair V)} {a b : Finset V × ℤ → ZMod 2} {F : Finset V}
  {U U' : Node V → ZMod 2} {y z : Finset V × ℤ} {r : ℝ}

/-- Equality of pairs of arcs is decidable; found here before the classical instance. -/
local instance decEqArcPairPotential : DecidableEq (ArcPair V) := inferInstance

/-- The representatives of the arcs in a triangle. -/
def arcsIn (P : K.Pattern) (F : Finset V) : Finset (Finset V × ℤ) :=
  {x ∈ P.pts | (F, x) ∈ P.arcs}

/-- Membership among the representatives. -/
theorem mem_arcsIn : y ∈ arcsIn P F ↔ (F, y) ∈ P.arcs :=
  ⟨fun h => (Finset.mem_filter.1 h).2,
    fun h => Finset.mem_filter.2 ⟨(isIncidence_of_mem_arcs h).2.1, h⟩⟩

/-- A sum over the points on a rim is one over both ends of the arcs. -/
theorem sum_arcsIn (hF : F ∈ K.triangles) (g : Finset V × ℤ → ZMod 2) :
    ∑ x ∈ P.pts with x.1 ⊆ F, g x = ∑ y ∈ arcsIn P F, (g y + g (P.partner F y)) := by
  classical
  rw [Finset.sum_add_distrib,
    ← Finset.sum_filter_add_sum_filter_not _ (fun x => (F, x) ∈ P.arcs)]
  congr 1
  · refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, mem_arcsIn]
    exact ⟨fun hx => hx.2, fun hx => ⟨⟨(isIncidence_of_mem_arcs hx).2.1,
      (isIncidence_of_mem_arcs hx).2.2⟩, hx⟩⟩
  · have inc : ∀ x ∈ {x ∈ {x ∈ P.pts | x.1 ⊆ F} | ¬ (F, x) ∈ P.arcs},
        P.IsIncidence F x ∧ ¬ (F, x) ∈ P.arcs := fun x hx =>
      have hx := Finset.mem_filter.1 hx
      ⟨⟨hF, (Finset.mem_filter.1 hx.1).1, (Finset.mem_filter.1 hx.1).2⟩, hx.2⟩
    refine Finset.sum_nbij' (P.partner F) (P.partner F) (fun x hx => ?_) (fun x hx => ?_)
      (fun x hx => (inc x hx).1.partner_partner)
      (fun x hx => (isIncidence_of_mem_arcs (mem_arcsIn.1 hx)).partner_partner)
      fun x hx => by rw [(inc x hx).1.partner_partner]
    · exact mem_arcsIn.2 ((Pattern.mem_arcs_partner_iff (inc x hx).1).2 (inc x hx).2)
    · have hi := isIncidence_of_mem_arcs (mem_arcsIn.1 hx)
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hi.partner.2.1, hi.partner.2.2⟩,
        fun e => (Pattern.mem_arcs_partner_iff hi).1 e (mem_arcsIn.1 hx)⟩

/-- The coefficient of the arc at `y`: the weight at its start less the jumps there. -/
def startCoeff (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ)
    (γ : Finset (ArcPair V)) (a : Finset V × ℤ → ZMod 2) (U : Node V → ZMod 2) (F : Finset V)
    (y : Finset V × ℤ) : ZMod 2 :=
  weightEnd a U y +
    ∑ z ∈ arcsIn Q F, weightJump γ U (F, y, z) * sideBit Q s F z (location y.1 (t y))

/-- The coefficient of the arc at `y` at the point `q`. -/
def coeffAt (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ)
    (γ : Finset (ArcPair V)) (a : Finset V × ℤ → ZMod 2) (U : Node V → ZMod 2) (F : Finset V)
    (y : Finset V × ℤ) (q : V → ℝ) : ZMod 2 :=
  startCoeff t Q s γ a U F y +
    ∑ z ∈ arcsIn Q F, weightJump γ U (F, y, z) * sideBit Q s F z q

/-- The potential of weights of the nodes. -/
def potential (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ)
    (γ : Finset (ArcPair V)) (a b : Finset V × ℤ → ZMod 2) (U U' : Node V → ZMod 2) (F : Finset V)
    (q : V → ℝ) : ZMod 2 :=
  ∑ y ∈ arcsIn P F, startCoeff t Q s γ a U F y * sideBit P t F y q +
    ∑ z ∈ arcsIn Q F, startCoeff s P t (γ.image flipPair) b U' F z * sideBit Q s F z q +
      ∑ y ∈ arcsIn P F, ∑ z ∈ arcsIn Q F,
        weightJump γ U (F, y, z) * (sideBit P t F y q * sideBit Q s F z q)

/-- The jumps of turned weights. -/
theorem weightJump_flip (hU : ∀ c ∈ γ, U' (.inr (flipPair c)) = U (.inr c)) (c : ArcPair V) :
    weightJump (γ.image flipPair) U' (flipPair c) = weightJump γ U c := by
  have hinj : Function.Injective (flipPair (V := V)) := fun c d e => by
    simpa [flipPair] using congrArg flipPair e
  by_cases hc : c ∈ γ
  · simp [weightJump, jumpOf, hc, hinj.mem_finset_image, hU c hc]
  · simp [weightJump, jumpOf, hc, hinj.mem_finset_image]

/-- The potential seen from the second pattern. -/
theorem potential_symm (hU : ∀ c ∈ γ, U' (.inr (flipPair c)) = U (.inr c)) (q : V → ℝ) :
    potential Q s P t (γ.image flipPair) b a U' U F q = potential P t Q s γ a b U U' F q := by
  have hback : ((γ.image flipPair).image flipPair) = γ := by
    rw [Finset.image_image]
    exact Finset.image_id'
  unfold potential
  rw [hback, add_comm (∑ z ∈ arcsIn Q F, _) (∑ y ∈ arcsIn P F, _)]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [show ((F, z, y) : ArcPair V) = flipPair (F, y, z) from rfl, weightJump_flip hU, mul_comm
    (sideBit Q s F z q)]

/-- The potential by the coefficients of the first pattern. -/
theorem potential_eq (q : V → ℝ) : potential P t Q s γ a b U U' F q =
    ∑ y ∈ arcsIn P F, sideBit P t F y q * coeffAt t Q s γ a U F y q +
      ∑ z ∈ arcsIn Q F, startCoeff s P t (γ.image flipPair) b U' F z * sideBit Q s F z q := by
  unfold potential coeffAt
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [add_right_comm]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun y _ => mul_comm _ _)
    (Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring)) rfl

/-- The potential depends only on the coordinates in the triangle. -/
theorem potential_congr {q q' : V → ℝ} (h : ∀ v ∈ F, q v = q' v) :
    potential P t Q s γ a b U U' F q = potential P t Q s γ a b U U' F q' := by
  have hP : ∀ y ∈ arcsIn P F, sideBit P t F y q = sideBit P t F y q' := fun y hy =>
    congrArg signBit (arcSide_congr (isIncidence_of_mem_arcs (mem_arcsIn.1 hy)) h)
  have hQ : ∀ z ∈ arcsIn Q F, sideBit Q s F z q = sideBit Q s F z q' := fun z hz =>
    congrArg signBit (arcSide_congr (isIncidence_of_mem_arcs (mem_arcsIn.1 hz)) h)
  unfold potential
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun y hy => by rw [hP y hy]
    · exact Finset.sum_congr rfl fun z hz => by rw [hQ z hz]
  · exact Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun z hz => by
      rw [hP y hy, hQ z hz]

/-- The coefficient of an arc along it is the step of the weights. -/
theorem coeffAt_onArc (h : Setting P t Q s) (hγ : γ ⊆ crossings P t Q s) (hy : (F, y) ∈ P.arcs)
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hjump : ∀ c ∈ onChord P t Q s F y, meetParam P t Q s c = r → weightJump γ U c = 0) :
    coeffAt t Q s γ a U F y (onArc P t F y r) = weightEnd a U y +
      ∑ c ∈ onChord P t Q s F y with meetParam P t Q s c < r, weightJump γ U c := by
  have hi := isIncidence_of_mem_arcs hy
  have zero : ∀ {z}, (F, y, z) ∉ onChord P t Q s F y → weightJump γ U (F, y, z) = 0 := by
    intro z hz
    rw [weightJump, jumpOf, if_neg fun hc => hz (mem_onChord.2 ⟨hγ hc, rfl, rfl⟩), zero_mul]
  rw [coeffAt, startCoeff, add_assoc, ← Finset.sum_add_distrib]
  refine congrArg (weightEnd a U y + ·) ?_
  refine (Finset.sum_bij_ne_zero (fun c _ _ => c.2.2) (fun c hc _ => ?_) (fun c hc _ d hd _ e => ?_)
    (fun z hz hne => ?_) fun c hc hne => ?_).symm
  · obtain ⟨hc, hcF, -⟩ := mem_onChord.1 (Finset.mem_filter.1 hc).1
    exact mem_arcsIn.2 (hcF ▸ (mem_crossings.1 hc).2.2.2.1)
  · obtain ⟨-, hcF, hcy⟩ := mem_onChord.1 (Finset.mem_filter.1 hc).1
    obtain ⟨-, hdF, hdy⟩ := mem_onChord.1 (Finset.mem_filter.1 hd).1
    exact Prod.ext (hcF.trans hdF.symm) (Prod.ext (hcy.trans hdy.symm) e)
  · -- a jump in the sum lies on the arc before the point
    have hz' := mem_arcsIn.1 hz
    by_cases hc : (F, y, z) ∈ onChord P t Q s F y
    swap
    · simp [zero hc] at hne
    have hj : weightJump γ U (F, y, z) ≠ 0 := fun e => hne (by simp [e])
    have hp : r ≠ meetParam P t Q s (F, y, z) := fun e => hj (hjump _ hc e.symm)
    have hs : Separates Q s P t (F, z, y) :=
      (h.separates_flip hi (isIncidence_of_mem_arcs hz')).2
        (mem_crossings.1 (mem_onChord.1 hc).1).2.2.2.2
    rw [h.sideBit_onArc hi (isIncidence_of_mem_arcs hz') hr hp, if_pos hs] at hne
    refine ⟨_, Finset.mem_filter.2 ⟨hc, by_contra fun hlt => hne ?_⟩, hj, rfl⟩
    rw [if_neg hlt, add_zero]
    exact CharTwo.add_self_eq_zero _
  · obtain ⟨hcm, hlt⟩ := Finset.mem_filter.1 hc
    obtain ⟨hcc, rfl, rfl⟩ := mem_onChord.1 hcm
    obtain ⟨-, iz, -, hz, hs⟩ := mem_crossings.1 hcc
    rw [h.sideBit_onArc hi iz hr hlt.ne', if_pos ((h.separates_flip hi iz).2 hs), if_pos hlt]
    have solve : ∀ j w : ZMod 2, j = j * w + j * (w + 1) := by decide
    exact solve _ _

/-- The coefficient of an arc at either end is the weight there. -/
theorem coeffAt_end (h : Splice P t Q s γ a b) (hy : (F, y) ∈ P.arcs)
    (hU : ∀ n ∈ arcNodes P t Q s γ a F y, U (pieceEnd P t Q s γ a F n) = U n) {x : Finset V × ℤ}
    (hx : x = y ∨ x = P.partner F y) :
    coeffAt t Q s γ a U F y (location x.1 (t x)) = weightEnd a U x := by
  have hi := isIncidence_of_mem_arcs hy
  have hsub := h.locus.isMateClosed.subset
  have inner : ∀ c ∈ onChord P t Q s F y, meetParam P t Q s c ∈ Set.Ioo (0 : ℝ) 1 := fun c hc =>
    (h.setting.meet_spec (mem_onChord.1 hc).1).1
  rcases hx with rfl | rfl
  · have e : location x.1 (t x) = onArc P t F x 0 := funext fun v => by simp [onArc]
    rw [e, coeffAt_onArc h.setting hsub hy ⟨le_rfl, zero_le_one⟩
      (fun c hc e => absurd e (inner c hc).1.ne'),
      Finset.filter_false_of_mem fun c hc => (inner c hc).1.not_gt, Finset.sum_empty, add_zero]
  · have e : location (P.partner F y).1 (t (P.partner F y)) = onArc P t F y 1 :=
      funext fun v => by simp [onArc]
    rw [e, coeffAt_onArc h.setting hsub hy ⟨zero_le_one, le_rfl⟩
      (fun c hc e => absurd e (inner c hc).2.ne),
      Finset.filter_true_of_mem fun c hc => (inner c hc).2,
      (h.left.before_weight h.setting hy hU).1]

open Classical in
/-- The number mod 2 of the ends of an arc on an edge below a height. -/
def endsBelow (P : K.Pattern) (t : Finset V × ℤ → ℝ) (F e : Finset V) (y : Finset V × ℤ) (τ : ℝ) :
    ZMod 2 :=
  (if e = y.1 ∧ t y < τ then 1 else 0) +
    (if e = (P.partner F y).1 ∧ t (P.partner F y) < τ then 1 else 0)

/-- The sides of the other pattern's arc at an end on an edge. -/
theorem Setting.sideBit_end (h : Setting P t Q s) (hx : P.IsIncidence F y)
    (hz : Q.IsIncidence F z) {lo hi : V} (hlt : lo < hi) (he : y.1 = {lo, hi}) :
    sideBit Q s F z (location {lo, hi} (t y)) =
      sideBit Q s F z (Pi.single lo 1) + endsBelow Q s F {lo, hi} z (t y) := by
  classical
  rw [sideBit_location h.right_reduced h.right_placing hz hlt (he ▸ hx.2.2)
    ⟨(h.left_placing.pos y hx.2.1).le, (h.left_placing.lt_one y hx.2.1).le⟩
    (fun e => h.noCommon y hx.2.1 z hz.2.1 (he.trans e.1) e.2)
    (fun e => h.noCommon y hx.2.1 _ hz.partner.2.1 (he.trans e.1) e.2), endsBelow]
  ring

variable (h : Splice P t Q s γ a b)
  (hU : ∀ y, (F, y) ∈ P.arcs → ∀ n ∈ arcNodes P t Q s γ a F y,
    U (pieceEnd P t Q s γ a F n) = U n)
  (hU' : ∀ z, (F, z) ∈ Q.arcs → ∀ n ∈ arcNodes Q s P t (γ.image flipPair) b F z,
    U' (pieceEnd Q s P t (γ.image flipPair) b F n) = U' n)
  (hturn : ∀ c ∈ γ, U' (.inr (flipPair c)) = U (.inr c))

include h hU hU' hturn in
open Classical in
/-- **The potential along an edge** counts the weights of the ends below. -/
theorem Splice.potential_location (hF : F ∈ K.triangles) {lo hi : V} (hlt : lo < hi)
    (he : {lo, hi} ⊆ F) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hoffP : ∀ x ∈ P.pts, x.1 = {lo, hi} → t x = τ → weightEnd a U x = 0)
    (hoffQ : ∀ x ∈ Q.pts, x.1 = {lo, hi} → s x = τ → weightEnd b U' x = 0) :
    potential P t Q s γ a b U U' F (location {lo, hi} τ) =
      potential P t Q s γ a b U U' F (Pi.single lo 1) +
        ((∑ x ∈ P.pts with x.1 = {lo, hi} ∧ t x < τ, weightEnd a U x) +
          ∑ x ∈ Q.pts with x.1 = {lo, hi} ∧ s x < τ, weightEnd b U' x) := by
  set e : Finset V := {lo, hi}
  set q := location e τ
  set q₀ : V → ℝ := Pi.single lo 1
  set A := fun y => endsBelow P t F e y τ
  set B := fun z => endsBelow Q s F e z τ
  set σ := fun y => sideBit P t F y q₀ + A y
  set ρ := fun z => sideBit Q s F z q₀ + B z
  set δ := fun y z => weightJump γ U (F, y, z)
  set u := startCoeff t Q s γ a U F
  set w := startCoeff s P t (γ.image flipPair) b U' F
  have hflip : ∀ y z, weightJump (γ.image flipPair) U' (F, z, y) = δ y z := fun y z =>
    weightJump_flip hturn (F, y, z)
  have hP : ∀ y ∈ arcsIn P F, sideBit P t F y q = σ y ∨
      (coeffAt t Q s γ a U F y q = 0 ∧ ∀ z ∈ arcsIn Q F, sideBit Q s F z q = ρ z) := by
    intro y hy
    have hy := mem_arcsIn.1 hy
    have hi := isIncidence_of_mem_arcs hy
    by_cases hend : ∃ x, (x = y ∨ x = P.partner F y) ∧ x.1 = e ∧ t x = τ
    · obtain ⟨x, hx, hxe, hxτ⟩ := hend
      have hix : P.IsIncidence F x := by rcases hx with rfl | rfl; exacts [hi, hi.partner]
      refine Or.inr ⟨?_, fun z hz => ?_⟩
      · rw [show q = location x.1 (t x) by rw [hxe, hxτ], coeffAt_end h hy (hU y hy) hx]
        exact hoffP x hix.2.1 hxe hxτ
      · have := h.setting.sideBit_end hix (isIncidence_of_mem_arcs (mem_arcsIn.1 hz)) hlt hxe
        rwa [hxτ] at this
    · simp only [not_exists, not_and] at hend
      refine Or.inl ?_
      show _ = sideBit P t F y q₀ + endsBelow P t F e y τ
      rw [sideBit_location h.setting.left_reduced h.setting.left_placing hi hlt he
        hτ (fun e' => hend y (Or.inl rfl) e'.1.symm e'.2.symm)
        (fun e' => hend _ (Or.inr rfl) e'.1.symm e'.2.symm), endsBelow]
      ring
  have hQ : ∀ z ∈ arcsIn Q F, sideBit Q s F z q = ρ z ∨
      (coeffAt s P t (γ.image flipPair) b U' F z q = 0 ∧
        ∀ y ∈ arcsIn P F, sideBit P t F y q = σ y) := by
    intro z hz
    have hz := mem_arcsIn.1 hz
    have hi := isIncidence_of_mem_arcs hz
    by_cases hend : ∃ x, (x = z ∨ x = Q.partner F z) ∧ x.1 = e ∧ s x = τ
    · obtain ⟨x, hx, hxe, hxτ⟩ := hend
      have hix : Q.IsIncidence F x := by rcases hx with rfl | rfl; exacts [hi, hi.partner]
      refine Or.inr ⟨?_, fun y hy => ?_⟩
      · rw [show q = location x.1 (s x) by rw [hxe, hxτ], coeffAt_end h.symm hz (hU' z hz) hx]
        exact hoffQ x hix.2.1 hxe hxτ
      · have := h.setting.symm.sideBit_end hix (isIncidence_of_mem_arcs (mem_arcsIn.1 hy)) hlt hxe
        rwa [hxτ] at this
    · simp only [not_exists, not_and] at hend
      refine Or.inl ?_
      show _ = sideBit Q s F z q₀ + endsBelow Q s F e z τ
      rw [sideBit_location h.setting.right_reduced h.setting.right_placing hi hlt he
        hτ (fun e' => hend z (Or.inl rfl) e'.1.symm e'.2.symm)
        (fun e' => hend _ (Or.inr rfl) e'.1.symm e'.2.symm), endsBelow]
      ring
  -- replace the sides by their counts
  have h₁ : potential P t Q s γ a b U U' F q =
      ∑ y ∈ arcsIn P F, σ y * u y + ∑ z ∈ arcsIn Q F, ρ z * w z +
        ∑ y ∈ arcsIn P F, ∑ z ∈ arcsIn Q F, δ y z * (σ y * ρ z) := by
    have s₁ : ∑ y ∈ arcsIn P F, sideBit P t F y q * coeffAt t Q s γ a U F y q =
        ∑ y ∈ arcsIn P F, σ y * coeffAt t Q s γ a U F y q := Finset.sum_congr rfl fun y hy => by
      rcases hP y hy with e' | ⟨e', -⟩
      · rw [e']
      · rw [e', mul_zero, mul_zero]
    have s₂ : ∑ z ∈ arcsIn Q F, sideBit Q s F z q * (w z + ∑ y ∈ arcsIn P F, δ y z * σ y) =
        ∑ z ∈ arcsIn Q F, ρ z * (w z + ∑ y ∈ arcsIn P F, δ y z * σ y) :=
      Finset.sum_congr rfl fun z hz => by
        rcases hQ z hz with e' | ⟨e', hσ⟩
        · rw [e']
        · rw [show w z + ∑ y ∈ arcsIn P F, δ y z * σ y = 0 by
            rw [← e', coeffAt]
            exact congrArg (w z + ·) (Finset.sum_congr rfl fun y hy => by rw [hflip, hσ y hy]),
            mul_zero, mul_zero]
    have swap : ∀ g : Finset V × ℤ → ZMod 2,
        ∑ y ∈ arcsIn P F, σ y * (u y + ∑ z ∈ arcsIn Q F, δ y z * g z) +
            ∑ z ∈ arcsIn Q F, w z * g z =
          ∑ y ∈ arcsIn P F, σ y * u y +
            ∑ z ∈ arcsIn Q F, g z * (w z + ∑ y ∈ arcsIn P F, δ y z * σ y) := by
      intro g
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm (s := arcsIn Q F) (t := arcsIn P F), add_assoc,
        add_comm _ (∑ z ∈ arcsIn Q F, w z * g z)]
      refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) (Finset.sum_congr rfl fun z _ => mul_comm _ _)
        (Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring))
    rw [potential_eq, s₁]
    refine (swap fun z => sideBit Q s F z q).trans ?_
    rw [s₂, ← swap ρ]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [add_right_comm]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun z _ => mul_comm _ _))
      (Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring)
  -- each jump is counted at the higher of the two ends
  have pair : ∀ y ∈ arcsIn P F, ∀ z ∈ arcsIn Q F,
      δ y z * (σ y * ρ z) = δ y z * (sideBit P t F y q₀ * sideBit Q s F z q₀) +
        (((if e = y.1 ∧ t y < τ then 1 else 0) * (δ y z * sideBit Q s F z (location y.1 (t y))) +
          (if e = (P.partner F y).1 ∧ t (P.partner F y) < τ then 1 else 0) *
            (δ y z * sideBit Q s F z (location (P.partner F y).1 (t (P.partner F y))))) +
        ((if e = z.1 ∧ s z < τ then 1 else 0) * (δ y z * sideBit P t F y (location z.1 (s z))) +
          (if e = (Q.partner F z).1 ∧ s (Q.partner F z) < τ then 1 else 0) *
            (δ y z * sideBit P t F y (location (Q.partner F z).1 (s (Q.partner F z)))))) := by
    intro y hy z hz
    have hiy := isIncidence_of_mem_arcs (mem_arcsIn.1 hy)
    have hiz := isIncidence_of_mem_arcs (mem_arcsIn.1 hz)
    have at_ : ∀ {x}, P.IsIncidence F x → (if e = x.1 ∧ t x < τ then (1 : ZMod 2) else 0) *
        sideBit Q s F z (location x.1 (t x)) = (if e = x.1 ∧ t x < τ then 1 else 0) *
          (sideBit Q s F z q₀ + endsBelow Q s F e z (t x)) := by
      intro x hix
      by_cases hx : e = x.1 ∧ t x < τ
      · rw [← h.setting.sideBit_end hix hiz hlt hx.1.symm]
        congr 1
        rw [← hx.1]
      · simp [if_neg hx]
    have at_' : ∀ {x}, Q.IsIncidence F x → (if e = x.1 ∧ s x < τ then (1 : ZMod 2) else 0) *
        sideBit P t F y (location x.1 (s x)) = (if e = x.1 ∧ s x < τ then 1 else 0) *
          (sideBit P t F y q₀ + endsBelow P t F e y (s x)) := by
      intro x hix
      by_cases hx : e = x.1 ∧ s x < τ
      · rw [← h.setting.symm.sideBit_end hix hiy hlt hx.1.symm]
        congr 1
        rw [← hx.1]
      · simp [if_neg hx]
    have bracket : ∀ {p w' : Finset V × ℤ}, P.IsIncidence F p → Q.IsIncidence F w' →
        (if e = p.1 ∧ t p < τ then (1 : ZMod 2) else 0) * (if e = w'.1 ∧ s w' < τ then 1 else 0) =
          (if e = p.1 ∧ t p < τ then 1 else 0) * (if e = w'.1 ∧ s w' < t p then 1 else 0) +
            (if e = w'.1 ∧ s w' < τ then 1 else 0) * (if e = p.1 ∧ t p < s w' then 1 else 0) := by
      intro p w' hp hw
      by_cases hep : e = p.1
      swap
      · simp [hep]
      by_cases hew : e = w'.1
      swap
      · simp [hew]
      simp only [← hep, ← hew, true_and]
      have hne := h.setting.noCommon p hp.2.1 w' hw.2.1 (hep.symm.trans hew)
      rcases hne.lt_or_gt with hl | hl
      · by_cases hw' : s w' < τ
        · simp [hl, hl.not_gt, hw', hl.trans hw']
        · simp [hl, hl.not_gt, hw']
      · by_cases hp' : t p < τ
        · simp [hl, hl.not_gt, hp', hl.trans hp']
        · simp [hl, hl.not_gt, hp']
    show δ y z * ((sideBit P t F y q₀ + endsBelow P t F e y τ) *
      (sideBit Q s F z q₀ + endsBelow Q s F e z τ)) = _
    simp only [mul_left_comm _ (δ y z), at_ hiy, at_ hiy.partner, at_' hiz, at_' hiz.partner,
      endsBelow]
    linear_combination δ y z * (bracket hiy hiz + bracket hiy hiz.partner +
      bracket hiy.partner hiz + bracket hiy.partner hiz.partner)
  -- collect at the ends
  have endP : ∀ {y x}, y ∈ arcsIn P F → (x = y ∨ x = P.partner F y) →
      u y + ∑ z ∈ arcsIn Q F, δ y z * sideBit Q s F z (location x.1 (t x)) = weightEnd a U x :=
    fun hy hx => coeffAt_end h (mem_arcsIn.1 hy) (hU _ (mem_arcsIn.1 hy)) hx
  have endQ : ∀ {z x}, z ∈ arcsIn Q F → (x = z ∨ x = Q.partner F z) →
      w z + ∑ y ∈ arcsIn P F, δ y z * sideBit P t F y (location x.1 (s x)) = weightEnd b U' x :=
    fun {z x} hz hx => by
      rw [← coeffAt_end h.symm (mem_arcsIn.1 hz) (hU' _ (mem_arcsIn.1 hz)) hx, coeffAt]
      exact congrArg (w z + ·) (Finset.sum_congr rfl fun y _ => by rw [hflip])
  have sumP : ∑ x ∈ P.pts with x.1 = e ∧ t x < τ, weightEnd a U x = ∑ y ∈ arcsIn P F,
      ((if e = y.1 ∧ t y < τ then 1 else 0) * weightEnd a U y +
        (if e = (P.partner F y).1 ∧ t (P.partner F y) < τ then 1 else 0) *
          weightEnd a U (P.partner F y)) := by
    rw [← sum_arcsIn hF fun x => (if e = x.1 ∧ t x < τ then 1 else 0) * weightEnd a U x,
      Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x.1 = e ∧ t x < τ
    · simp [hx.1, hx.2, he]
    · rw [if_neg hx, if_neg (c := e = x.1 ∧ t x < τ) fun h' => hx ⟨h'.1.symm, h'.2⟩]
      simp
  have sumQ : ∑ x ∈ Q.pts with x.1 = e ∧ s x < τ, weightEnd b U' x = ∑ z ∈ arcsIn Q F,
      ((if e = z.1 ∧ s z < τ then 1 else 0) * weightEnd b U' z +
        (if e = (Q.partner F z).1 ∧ s (Q.partner F z) < τ then 1 else 0) *
          weightEnd b U' (Q.partner F z)) := by
    rw [← sum_arcsIn hF fun x => (if e = x.1 ∧ s x < τ then 1 else 0) * weightEnd b U' x,
      Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x.1 = e ∧ s x < τ
    · simp [hx.1, hx.2, he]
    · rw [if_neg hx, if_neg (c := e = x.1 ∧ s x < τ) fun h' => hx ⟨h'.1.symm, h'.2⟩]
      simp
  have eP : ∀ y ∈ arcsIn P F,
      (if e = y.1 ∧ t y < τ then 1 else 0) * weightEnd a U y +
        (if e = (P.partner F y).1 ∧ t (P.partner F y) < τ then 1 else 0) *
          weightEnd a U (P.partner F y) =
      (if e = y.1 ∧ t y < τ then 1 else 0) *
          (u y + ∑ z ∈ arcsIn Q F, δ y z * sideBit Q s F z (location y.1 (t y))) +
        (if e = (P.partner F y).1 ∧ t (P.partner F y) < τ then 1 else 0) *
          (u y + ∑ z ∈ arcsIn Q F,
            δ y z * sideBit Q s F z (location (P.partner F y).1 (t (P.partner F y)))) := by
    intro y hy
    rw [endP hy (Or.inl rfl), endP hy (Or.inr rfl)]
  have eQ : ∀ z ∈ arcsIn Q F,
      (if e = z.1 ∧ s z < τ then 1 else 0) * weightEnd b U' z +
        (if e = (Q.partner F z).1 ∧ s (Q.partner F z) < τ then 1 else 0) *
          weightEnd b U' (Q.partner F z) =
      (if e = z.1 ∧ s z < τ then 1 else 0) *
          (w z + ∑ y ∈ arcsIn P F, δ y z * sideBit P t F y (location z.1 (s z))) +
        (if e = (Q.partner F z).1 ∧ s (Q.partner F z) < τ then 1 else 0) *
          (w z + ∑ y ∈ arcsIn P F,
            δ y z * sideBit P t F y (location (Q.partner F z).1 (s (Q.partner F z)))) := by
    intro z hz
    rw [endQ hz (Or.inl rfl), endQ hz (Or.inr rfl)]
  rw [h₁, sumP, sumQ, Finset.sum_congr rfl eP, Finset.sum_congr rfl eQ,
    Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl (pair y hy)]
  simp only [σ, ρ, A, B, endsBelow, potential, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, mul_comm, mul_left_comm, u, w, δ]
  simp only [Finset.sum_comm (s := arcsIn Q F) (t := arcsIn P F)]
  ring

include h hU' hturn in
/-- **The potential along a piece** of weight zero is constant. -/
theorem Splice.potential_piece (hF : F ∈ K.triangles) {n : Node V}
    (hn : n ∈ nodesIn P γ a F) (h0 : U n = 0)
    (hn0 : U (pieceEnd P t Q s γ a F n) = 0) :
    potential P t Q s γ a b U U' F (nodePoint P t Q s (pieceEnd P t Q s γ a F n)) =
      potential P t Q s γ a b U U' F (nodePoint P t Q s n) := by
  classical
  obtain ⟨hm, hrep, hback, -⟩ :=
    h.left.pieceEnd_spec h.setting h.locus.isMateClosed.subset hF hn
  wlog hlow : nodeKey P t Q s (nodeRep P F n) n ≤
      nodeKey P t Q s (nodeRep P F n) (pieceEnd P t Q s γ a F n) generalizing n
  · have key := this hm hn0 (by rw [hback]; exact h0) (by rw [hback]; exact hn)
      (by rw [hback, hrep]) (by rw [hback]) (by rw [hback, hrep]; exact (not_le.1 hlow).le)
    rw [hback] at key
    exact key.symm
  obtain ⟨hy, hmem⟩ := (mem_nodesIn_iff h.locus.isMateClosed.subset).1 ⟨hn, hF⟩
  have hmem' := ((mem_nodesIn_iff h.locus.isMateClosed.subset).1 ⟨hm, hF⟩).2
  rw [hrep] at hmem'
  set y := nodeRep P F n
  have hi := isIncidence_of_mem_arcs hy
  set n' := pieceEnd P t Q s γ a F n
  have unit : ∀ {m}, m ∈ arcNodes P t Q s γ a F y →
      nodeKey P t Q s y m ∈ Set.Icc (0 : ℝ) 1 := by
    intro m hm
    rcases m with x | c
    · simp only [nodeKey, Sum.elim_inl]
      split_ifs <;> simp
    · simp only [arcNodes, Finset.inr_mem_disjSum, Finset.mem_filter, mem_onChord] at hm
      exact Set.Ioo_subset_Icc_self (h.setting.meet_spec hm.1.1).1
  rw [nodePoint_eq hy hmem, nodePoint_eq hy hmem', ← potential_symm hturn, ← potential_symm hturn,
    potential_eq, potential_eq]
  have other : ∀ y' ∈ arcsIn P F, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      sideBit P t F y' (onArc P t F y r) =
        if y' = y then 0 else sideBit P t F y' (location y.1 (t y)) := by
    intro y' hy' r hr
    have hy' := mem_arcsIn.1 hy'
    split_ifs with e
    · subst e
      rw [sideBit, arcSide_onArc hi]
      simp [signBit]
    · exact sideBit_onArc_self h.setting.left_reduced h.setting.left_placing
        (isIncidence_of_mem_arcs hy') hi (Ne.symm e)
        (fun e' => (Pattern.mem_arcs_partner_iff (isIncidence_of_mem_arcs hy')).1 (e' ▸ hy) hy') hr
  have hback' : (γ.image flipPair).image flipPair = γ := by
    rw [Finset.image_image]
    exact Finset.image_id'
  simp only [hback']
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun z hz => ?_
    have hz' := mem_arcsIn.1 hz
    have iz := isIncidence_of_mem_arcs hz'
    have hcoeff : ∀ r ∈ Set.Icc (0 : ℝ) 1,
        coeffAt s P t (γ.image flipPair) b U' F z (onArc P t F y r) =
          coeffAt s P t (γ.image flipPair) b U' F z (onArc P t F y 0) := by
      intro r hr
      simp only [coeffAt]
      exact congrArg (HAdd.hAdd _) (Finset.sum_congr rfl fun y' hy' => by
        rw [other y' hy' r hr, other y' hy' 0 ⟨le_rfl, zero_le_one⟩])
    rw [hcoeff _ (unit hmem'), hcoeff _ (unit hmem)]
    by_cases hsep : Separates P t Q s (F, y, z) ∧
        meetParam P t Q s (F, y, z) ∈ Set.Icc (nodeKey P t Q s y n) (nodeKey P t Q s y n')
    · -- the arc of the other pattern is not weighted where it crosses the piece
      obtain ⟨hsep, hbet⟩ := hsep
      set d : ArcPair V := (F, y, z)
      have hd : d ∈ crossings P t Q s := mem_crossings.2 ⟨hi, iz, hy, hz', hsep⟩
      have hd' : d ∈ onChord P t Q s F y := mem_onChord.2 ⟨hd, rfl, rfl⟩
      have hfd : flipPair d ∈ onChord Q s P t F z :=
        mem_onChord.2 ⟨h.setting.flipPair_mem_crossings.2 hd, rfl, rfl⟩
      have hkey := nodeKey_injOn (γ := γ) (a := a) h.setting hy
      have hev := h.left.even_arcNodes hy
      have off : d ∈ γ → U (Sum.inr d) = 0 := fun hdγ => by
        have hdn : Sum.inr d ∈ arcNodes P t Q s γ a F y :=
          Finset.inr_mem_disjSum.2 (Finset.mem_filter.2 ⟨hd', hdγ⟩)
        rcases hbet.1.eq_or_lt with e | e
        · rw [← hkey hmem hdn e]; exact h0
        rcases hbet.2.eq_or_lt with e' | e'
        · rw [hkey hdn hmem' e']; exact hn0
        exact absurd rfl ((between_spec hkey hev hmem (a := meetParam P t Q s d) ⟨e, e'⟩).2.2 _ hdn)
      have hjump : weightJump (γ.image flipPair) U' (flipPair d) = 0 := by
        rw [weightJump_flip hturn]
        by_cases hdγ : d ∈ γ
        · rw [weightJump, off hdγ, mul_zero]
        · rw [weightJump, jumpOf, if_neg hdγ, zero_mul]
      have hstep : before Q s P t (weightEnd b U') (weightJump (γ.image flipPair) U') (flipPair d) =
          0 := by
        by_cases hdγ : d ∈ γ
        · exact ((h.right.before_weight h.setting.symm hz' (hU' z hz')).2 _ hfd).2
            (Finset.mem_image_of_mem _ hdγ) ((hturn d hdγ).trans (off hdγ))
        refine ((h.right.before_weight h.setting.symm hz' (hU' z hz')).2 _ hfd).1
          (h.apart d hd hdγ ?_)
        have strict : meetParam P t Q s d ∈
            Set.Ioo (nodeKey P t Q s y n) (nodeKey P t Q s y n') := by
          have nd : ∀ m ∈ arcNodes P t Q s γ a F y,
              nodeKey P t Q s y m ≠ meetParam P t Q s d := by
            rintro (x | c) hm e
            · have := (h.setting.meet_spec hd).1
              rw [← e] at this
              simp only [nodeKey, Sum.elim_inl] at this
              split_ifs at this <;> simp at this
            · simp only [arcNodes, Finset.inr_mem_disjSum, Finset.mem_filter, mem_onChord] at hm
              exact hdγ (h.setting.meetParam_inj hm.1.1 hd hm.1.2.1 hm.1.2.2 e ▸ hm.2)
          exact ⟨hbet.1.lt_of_ne (nd n hmem), hbet.2.lt_of_ne (Ne.symm (nd n' hmem'))⟩
        obtain ⟨hrk, he', -⟩ := between_spec hkey hev hmem strict
        rw [← rank_cast h.setting hy hd', hrk, Nat.cast_add, ZMod.natCast_eq_zero_iff_even.2 he',
          Nat.cast_one, zero_add]
      have key : coeffAt s P t (γ.image flipPair) b U' F z (onArc P t F y 0) = 0 := by
        obtain ⟨hr, hr', hpt⟩ := h.setting.meet_spec hd
        rw [← hcoeff _ (Set.Ioo_subset_Icc_self hr), ← hstep]
        refine Eq.trans ?_ (coeffAt_onArc h.setting.symm
          (h.setting.isMateClosed_flip h.locus.isMateClosed).subset hz'
          (Set.Ioo_subset_Icc_self hr') fun c hc e => ?_)
        · simp only [coeffAt]
          refine congrArg (HAdd.hAdd _) (Finset.sum_congr rfl fun y' hy' => ?_)
          rw [show sideBit P t F y' (onArc P t F y (meetParam P t Q s d)) = _ from
            congrArg signBit (arcSide_congr (isIncidence_of_mem_arcs (mem_arcsIn.1 hy')) hpt)]
          rfl
        · obtain ⟨hc, hcF, hcz⟩ := mem_onChord.1 hc
          rw [h.setting.symm.meetParam_inj hc (h.setting.flipPair_mem_crossings.2 hd) hcF hcz e]
          exact hjump
      rw [key, mul_zero, mul_zero]
    · have val : ∀ r ∈ Set.Icc (nodeKey P t Q s y n) (nodeKey P t Q s y n'),
          sideBit Q s F z (onArc P t F y r) = sideBit Q s F z (location y.1 (t y)) +
            if Separates Q s P t (F, z, y) then
              (if meetParam P t Q s (F, y, z) < nodeKey P t Q s y n then 1 else 0) else 0 := by
        intro r hr
        have hr' : r ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨(unit hmem).1.trans hr.1, hr.2.trans (unit hmem').2⟩
        by_cases hs : Separates Q s P t (F, z, y)
        · have hout := fun hh => hsep ⟨(h.setting.separates_flip hi iz).1 hs, hh⟩
          rw [h.setting.sideBit_onArc hi iz hr' fun e => hout (e ▸ hr), if_pos hs, if_pos hs]
          refine congrArg (_ + ·) (if_congr ⟨fun hh => ?_, fun hh => hh.trans_le hr.1⟩ rfl rfl)
          exact lt_of_not_ge fun hge => hout ⟨hge, hh.le.trans hr.2⟩
        · rw [if_neg hs, add_zero, sideBit, arcSide_onArc_eq iz]
          exact signBit_affine_const (h.setting.arcSide_end_ne hi iz)
            (h.setting.arcSide_end_ne hi.partner iz) hr' fun c hc e =>
              hs ((exists_zero_iff (h.setting.arcSide_end_ne hi iz)
                (h.setting.arcSide_end_ne hi.partner iz)).1 ⟨c, hc, e⟩)
      rw [val _ ⟨hlow, le_rfl⟩, val _ ⟨le_rfl, hlow⟩]
  · exact Finset.sum_congr rfl fun y' hy' => by
      rw [other y' hy' _ (unit hmem'), other y' hy' _ (unit hmem)]

end SmithConjecture.Exchange
