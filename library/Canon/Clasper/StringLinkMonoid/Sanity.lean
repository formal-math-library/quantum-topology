import Canon.Clasper.StringLinkMonoid
import Canon.Lemmas.ComparisonTheorems.StringLinkMonoid.Composition
import Canon.Lemmas.ComparisonTheorems.StringLinkMonoid.SurfaceIsotopy
import Canon.Lemmas.Clasper.ArcWinding
import Canon.Lemmas.Clasper.PantsCurve
import Canon.Lemmas.Clasper.PureBraidInverse
import Canon.Lemmas.Clasper.StringLinkClosure
import Canon.Lemmas.Clasper.TorusDoubleTurn
import Canon.Lemmas.Clasper.TorusStrand
import Canon.Lemmas.Clasper.VerticalStringLinkStack
import Canon.Lemmas.FundamentalGroup.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Tests for `Clasper.StringLinkClass.monoid` and `Clasper.StringLinkClass.pureBraids`

The examples live on the torus `Circle × Circle`, a closed connected oriented surface: the string
link with one strand that turns once around the first circle while it rises is a pure braid whose
class has infinite order in the monoid of string links.  In the thickened plane the twist, a pure
braid with two strands of which the second runs once around the first, is not isotopic to the
trivial string link although its strands are homotopic to the vertical ones: the Gauss linking
integral of the closures of the two strands tells them apart.  Over every surface the monoid is
compared with the string links of `Clasper.StringLink`, vertical near the two faces or not, up to
ambient isotopy relative to the end points: its elements are their classes, its unit is the class of
the trivial string link, and its product comes from composition.  On the torus and in the annulus no
such isotopy carries the strand that turns once onto the vertical strand.  In the thickened plane
without two points the strand that runs around the first point and the strand that runs around the
second have two different products: the left factor of a product is the lower string link, and the
monoid is not commutative.  A strand that crosses itself, or two strands that meet, form no string
link.
-/

namespace Clasper

open Set TorusStrand
open scoped Manifold ContDiff Topology Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}
  {x : Fin n ↪ I.interior S}

/-! ### String links in vertical position -/

namespace VerticalStringLink

/-- Value: the `i`-th strand of the trivial string link is the vertical arc over `x i`. -/
theorem trivial_strand_height (x : Fin n ↪ I.interior S) (i : Fin n) (t : ℝ) :
    (trivial x).strand i t = x i ∧ (trivial x).height i t = t :=
  ⟨rfl, rfl⟩

/-- The strands of a string link stay in the cylinder `S × [0, 1]`, and they run from the bottom
face to the top face: the `i`-th strand starts at `(x i, 0)` and ends at `(x i, 1)`. -/
theorem strand_height_mem (γ : VerticalStringLink I x) (i : Fin n) {t : ℝ} (ht : t ∈ Icc 0 1) :
    γ.height i t ∈ Icc (0 : ℝ) 1 ∧ (γ.strand i 0 = x i ∧ γ.height i 0 = 0) ∧
      γ.strand i 1 = x i ∧ γ.height i 1 = 1 := by
  refine ⟨⟨?_, γ.height_le_one i ht.2⟩, ⟨γ.strand_of_nonpos i le_rfl, γ.height_of_nonpos i le_rfl⟩,
    γ.strand_of_one_le i le_rfl, γ.height_of_one_le i le_rfl⟩
  rcases ht.1.eq_or_lt with rfl | h
  · exact (γ.height_of_nonpos i le_rfl).ge
  · exact (γ.height_pos i h).le

/-- Distinct strands of a string link are disjoint, and no strand crosses itself. -/
theorem strand_injective (γ : VerticalStringLink I x) :
    Function.Injective fun p : Fin n × ℝ => (γ.strand p.1 p.2, γ.height p.1 p.2) := by
  rintro ⟨i, t⟩ ⟨j, t'⟩ h
  obtain ⟨rfl, rfl⟩ := γ.eq_of_eq (congrArg Prod.fst h) (congrArg Prod.snd h)
  rfl

/-- Example: on the torus, the strand that turns once around the first circle while its height
follows `dip c`, for `0 ≤ c < 3 / 8`, is a string link with one strand in vertical position. -/
theorem isVerticalStringLink_torus (x : Fin 1 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle))
    {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 3 / 8) :
    IsVerticalStringLink ((𝓡 1).prod (𝓡 1)) x (fun i t => (turn (x i).1.1 t, (x i).1.2))
      fun _ t => dip c t := by
  refine ⟨fun i => contMDiff_torus (x i).1, fun _ => contDiff_dip c, ⟨1 / 4, by norm_num,
    fun i t ht => ?_⟩, fun i t => mem_interior_torus _,
    fun _ t h0 h1 => dip_mem_Ioo hc0 hc h0 h1, fun i t => ?_, fun i j t t' hs hh => ?_⟩
  · show (turn (x i).1.1 t, (x i).1.2) = (x i).1 ∧ dip c t = t
    rcases ht with ht | ht
    · rw [turn_of_le _ ht, dip_of_le c (by linarith)]
      exact ⟨rfl, rfl⟩
    · rw [turn_of_ge _ (by linarith), dip_of_ge c (by linarith)]
      exact ⟨rfl, rfl⟩
  · show mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (fun t => (turn (x i).1.1 t, (x i).1.2)) t ≠ 0 ∨
      deriv (dip c) t ≠ 0
    rcases le_or_gt t (1 / 4) with h1 | h1
    · exact Or.inr (by rw [deriv_dip_of_lt c (by linarith)]; exact one_ne_zero)
    rcases le_or_gt (3 / 4) t with h2 | h2
    · exact Or.inr (by rw [deriv_dip_of_gt c (by linarith)]; exact one_ne_zero)
    · exact Or.inl (mfderiv_torus_ne_zero (x i).1 h1 h2)
  · obtain rfl : i = j := Subsingleton.elim i j
    exact ⟨rfl, eq_of_turn_eq _ c (congrArg Prod.fst hs) hh⟩

/-- The string link on the torus with one strand, which turns once around the first circle
while its height follows `dip c`. -/
noncomputable def torus (x : Fin 1 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle)) (c : ℝ)
    (hc0 : 0 ≤ c) (hc : c < 3 / 8) : VerticalStringLink ((𝓡 1).prod (𝓡 1)) x :=
  ⟨(fun i t => (turn (x i).1.1 t, (x i).1.2), fun _ t => dip c t),
    isVerticalStringLink_torus x hc0 hc⟩

/-- Non-example: on the torus, let the first strand turn once around the first circle at the
height `t` and let the second strand be the vertical arc over the point that the first strand
passes at the time `1 / 2`.  The two strands meet, so that they form no string link. -/
theorem not_isVerticalStringLink_crossing
    (x : Fin 2 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle))
    (hx : (x 1 : Circle × Circle) = (turn (x 0).1.1 (1 / 2), (x 0).1.2)) :
    ¬ IsVerticalStringLink ((𝓡 1).prod (𝓡 1)) x
      (fun i t => if i = 0 then (turn (x 0).1.1 t, (x 0).1.2) else x 1) fun _ t => t := by
  intro h
  have h01 := (h.2.2.2.2.2.2 0 1 (1 / 2) (1 / 2) (by
    show (if (0 : Fin 2) = 0 then (turn (x 0).1.1 (1 / 2), (x 0).1.2) else (x 1).1) =
      if (1 : Fin 2) = 0 then (turn (x 0).1.1 (1 / 2), (x 0).1.2) else (x 1).1
    rw [if_pos rfl, if_neg (by decide), hx]) rfl).1
  exact absurd h01 (by decide)

/-- The two points of the non-example exist: the point that the turning strand passes at the
time `1 / 2` is not its starting point. -/
theorem exists_embedding_crossing :
    ∃ x : Fin 2 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle),
      (x 1 : Circle × Circle) = (turn (x 0).1.1 (1 / 2), (x 0).1.2) := by
  refine ⟨⟨![⟨(1, 1), mem_interior_torus _⟩,
    ⟨(turn 1 (1 / 2), 1), mem_interior_torus _⟩], fun i j h => ?_⟩, rfl⟩
  have hne : turn (1 : Circle) (1 / 2) ≠ 1 := turn_half_ne 1
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd (congrArg (fun p => p.1.1) h).symm hne
  · exact absurd (congrArg (fun p => p.1.1) h) hne
  · rfl

/-- Non-example: on the torus, let the strand turn twice around the first circle while its
height follows `dip (5 / 16)`.  At the times `3 / 16` and `1 / 2` the strand is at the same
point of the torus at the same height `3 / 16`: it crosses itself, so that it forms no string
link.  A strand of a string link is an embedded arc, and string links are not taken up to
homotopies in which a strand passes through itself. -/
theorem not_isVerticalStringLink_selfCrossing
    (x : Fin 1 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle)) :
    ¬ IsVerticalStringLink ((𝓡 1).prod (𝓡 1)) x
      (fun i t => (turnTwice (x i).1.1 t, (x i).1.2)) fun _ t => dip (5 / 16) t := by
  intro h
  have h2 := (h.2.2.2.2.2.2 0 0 (3 / 16) (1 / 2) (by
    show (turnTwice (x 0).1.1 (3 / 16), (x 0).1.2) = (turnTwice (x 0).1.1 (1 / 2), (x 0).1.2)
    rw [turnTwice_of_le _ (by norm_num), turnTwice_half]) (by
    show dip (5 / 16) (3 / 16) = dip (5 / 16) (1 / 2)
    rw [dip_of_le _ (by norm_num), dip_half]
    norm_num)).2
  norm_num at h2

/-! ### The loop of a strand -/

/-- The `i`-th strand of a string link, pushed down to `S`, is a loop at the point `x i`. -/
def loop (γ : VerticalStringLink I x) (i : Fin n) : Path (x i : S) (x i) where
  toFun t := γ.strand i t
  continuous_toFun := (γ.contMDiff_strand i).continuous.comp continuous_subtype_val
  source' := γ.strand_of_nonpos i le_rfl
  target' := γ.strand_of_one_le i le_rfl

/-- The loops of the strands of the trivial string link are constant. -/
theorem loop_trivial (x : Fin n ↪ I.interior S) (i : Fin n) :
    (trivial x).loop i = Path.refl (x i : S) :=
  rfl

/-- The loop of a strand of a stack runs along the loop of the strand of the lower string link
and then along that of the upper one. -/
theorem loop_stack (γ γ' : VerticalStringLink I x) (i : Fin n) :
    (stack (1 / 2) one_half_pos one_half_lt_one γ γ').loop i = (γ.loop i).trans (γ'.loop i) := by
  ext t
  rw [Path.trans_apply]
  show (stack (1 / 2) one_half_pos one_half_lt_one γ γ').strand i t = _
  rw [stack_strand, rescale_strand, rescale_strand]
  split_ifs with h
  · show γ.strand i (((t : ℝ) - 0) / (1 / 2)) = γ.strand i (2 * (t : ℝ))
    congr 1
    ring
  · show γ'.strand i (((t : ℝ) - 1 / 2) / (1 - 1 / 2)) = γ'.strand i (2 * (t : ℝ) - 1)
    congr 1
    ring

/-- Along an isotopy of string links the loop of each strand moves by a homotopy of loops. -/
theorem Isotopic.loop_homotopic {γ γ' : VerticalStringLink I x} (h : γ.Isotopic γ')
    (i : Fin n) : (γ.loop i).Homotopic (γ'.loop i) := by
  obtain ⟨Γ, hΓ, rfl, rfl⟩ := h
  refine ⟨{ toFun := fun p => (Γ p.1).strand i p.2
            continuous_toFun := (hΓ.2.1 i).continuous.comp
              ((continuous_subtype_val.comp continuous_fst).prodMk
                (continuous_subtype_val.comp continuous_snd))
            map_zero_left := fun t => rfl
            map_one_left := fun t => rfl
            prop' := fun s t ht => ?_ }⟩
  rcases ht with rfl | rfl
  · exact ((Γ s).strand_of_nonpos i le_rfl).trans ((Γ 0).strand_of_nonpos i le_rfl).symm
  · exact ((Γ s).strand_of_one_le i le_rfl).trans ((Γ 0).strand_of_one_le i le_rfl).symm

end VerticalStringLink

/-! ### The monoid of string links -/

namespace StringLinkClass

open VerticalStringLink

/-- Value: the product of the classes of `γ` and of `γ'` is the class of the stack of `γ` and
`γ'` at the height `1 / 2`. -/
theorem monoid_mul_mk (γ γ' : VerticalStringLink I x) :
    monoid.mul (mk γ) (mk γ') = mk (stack (1 / 2) one_half_pos one_half_lt_one γ γ') :=
  rfl

/-- Value: the unit of the monoid is the class of the trivial string link. -/
theorem monoid_one : (monoid.one : StringLinkClass I x) = mk (trivial x) :=
  rfl

/-- The product does not depend on the height of the stack: the class of the stack of `γ` and
`γ'` at any height `a` is the product of their classes. -/
theorem monoid_mul_mk_eq_mk_stack (γ γ' : VerticalStringLink I x) {a : ℝ} (h0 : 0 < a)
    (h1 : a < 1) : monoid.mul (mk γ) (mk γ') = mk (stack a h0 h1 γ γ') :=
  mk_eq_mk (isotopic_stack_stack one_half_pos one_half_lt_one h0 h1 γ γ')

/-- A string link squeezed between two heights has the class of the string link itself. -/
theorem mk_rescale (γ : VerticalStringLink I x) {a l : ℝ} (ha : 0 ≤ a) (hl : 0 < l)
    (hal : a + l ≤ 1) : mk (γ.rescale a l ha hl hal) = mk γ :=
  mk_eq_mk (isotopic_rescale γ ha hl hal)

/-- The class of a string link with the trivial string link stacked on top of it, or below it,
is the class of the string link: the two unit laws of `monoid`, on representatives. -/
theorem mk_stack_trivial (γ : VerticalStringLink I x) :
    mk (stack (1 / 2) one_half_pos one_half_lt_one γ (trivial x)) = mk γ ∧
      mk (stack (1 / 2) one_half_pos one_half_lt_one (trivial x) γ) = mk γ :=
  ⟨monoid.mul_one (mk γ), monoid.one_mul (mk γ)⟩

/-- A string link represents the unit of the monoid if and only if it is isotopic to the trivial
string link: the classes are the classes of an equivalence relation, isotopy. -/
theorem mk_eq_monoid_one_iff (γ : VerticalStringLink I x) :
    mk γ = monoid.one ↔ γ.Isotopic (trivial x) :=
  mk_eq_mk_iff

/-- Edge case `n = 0`: there is just one string link without strands, and the monoid is
trivial. -/
theorem eq_monoid_one_of_isEmpty (x : Fin 0 ↪ I.interior S) (a : StringLinkClass I x) :
    a = monoid.one := by
  obtain ⟨γ, rfl⟩ := exists_mk_eq a
  exact congrArg mk (VerticalStringLink.ext (fun i => i.elim0) fun i => i.elim0)

/-- The class in the fundamental group of `S` at `x i` of the loop of the `i`-th strand of a
string link depends only on the class of the string link. -/
def loopClass (i : Fin n) : StringLinkClass I x → FundamentalGroup S (x i) :=
  Quot.lift (fun γ => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.loop i)))
    fun _ _ h => congrArg FundamentalGroup.fromPath (Quotient.sound (h.loop_homotopic i))

theorem loopClass_mk (γ : VerticalStringLink I x) (i : Fin n) :
    loopClass i (mk γ) = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.loop i)) :=
  rfl

/-- The loop of the `i`-th strand turns the product of `monoid` into the product of the
fundamental group of `S` at `x i`, in which the loop of the right factor is run last. -/
theorem loopClass_monoid_mul (i : Fin n) (a b : StringLinkClass I x) :
    loopClass i (monoid.mul a b) = loopClass i b * loopClass i a := by
  obtain ⟨γ, rfl⟩ := exists_mk_eq a
  obtain ⟨γ', rfl⟩ := exists_mk_eq b
  rw [monoid_mul_mk, loopClass_mk, loopClass_mk, loopClass_mk, loop_stack]
  rfl

/-- The loops of the strands of the unit of `monoid` are trivial. -/
theorem loopClass_monoid_one (i : Fin n) :
    loopClass i (monoid.one : StringLinkClass I x) = 1 :=
  rfl

/-! ### One strand in the thickened torus -/

section Torus

variable (x : Fin 1 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle))

/-- The number of turns around the first circle of the torus that the strand of a string link
with one strand makes: the winding number of the loop of the strand, pushed down to the first
circle.  It depends only on the class of the string link. -/
noncomputable def torusWinding (a : StringLinkClass ((𝓡 1).prod (𝓡 1)) x) : ℤ :=
  Multiplicative.toAdd (Circle.fundamentalGroupEquiv (x 0).1.1
    (FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ (x 0 : Circle × Circle) (loopClass 0 a)))

/-- The number of turns of a product in `monoid` is the sum of the numbers of turns. -/
theorem torusWinding_monoid_mul (a b : StringLinkClass ((𝓡 1).prod (𝓡 1)) x) :
    torusWinding x (monoid.mul a b) = torusWinding x a + torusWinding x b := by
  rw [torusWinding, loopClass_monoid_mul, map_mul, map_mul, toAdd_mul, add_comm]
  rfl

/-- The unit of `monoid` makes no turn. -/
theorem torusWinding_monoid_one : torusWinding x monoid.one = 0 := by
  rw [torusWinding, loopClass_monoid_one, map_one, map_one, toAdd_one]

/-- Value: the strand of the string link `torus x c` turns once around the first circle. -/
theorem torusWinding_mk_torus {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 3 / 8) :
    torusWinding x (mk (VerticalStringLink.torus x c hc0 hc)) = 1 := by
  obtain ⟨a₀, ha₀⟩ := Circle.exp_surjective (x 0).1.1
  have hΓ : Continuous fun t : unitInterval => a₀ + 2 * π * ramp t :=
    continuous_const.add (continuous_const.mul
      (contDiff_ramp.continuous.comp continuous_subtype_val))
  have key := (Circle.fundamentalGroupEquiv_apply_eq_iff
    (((VerticalStringLink.torus x c hc0 hc).loop 0).map continuous_fst) ⟨_, hΓ⟩ (fun t => by
      show Circle.exp (a₀ + 2 * π * ramp t) = turn (x 0).1.1 t
      rw [← ha₀, turn_exp]) 1).2 (by
      show a₀ + 2 * π * ramp ((1 : unitInterval) : ℝ) =
        a₀ + 2 * π * ramp ((0 : unitInterval) : ℝ) + ((1 : ℤ) : ℝ) * (2 * π)
      rw [Set.Icc.coe_one, Set.Icc.coe_zero, ramp_of_ge (by norm_num), ramp_of_le (by norm_num)]
      push_cast
      ring)
  exact congrArg Multiplicative.toAdd key

/-- The number of turns of a power in `monoid` is the multiple of the number of turns. -/
theorem torusWinding_monoid_npow (a : StringLinkClass ((𝓡 1).prod (𝓡 1)) x) (k : ℕ) :
    torusWinding x (monoid.npow k a) = k * torusWinding x a := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact (congrArg (torusWinding x) (pow_zero a)).trans (torusWinding_monoid_one x)
  | succ k ih =>
    refine (congrArg (torusWinding x) (pow_succ a k)).trans ?_
    rw [Nat.cast_succ, add_mul, one_mul, ← ih]
    exact torusWinding_monoid_mul x _ a

/-- Example: the monoid of the string links with one strand in the thickened torus carries an
additive function to the integers that takes the value `1`. -/
theorem exists_additive_monoid_torus :
    ∃ w : StringLinkClass ((𝓡 1).prod (𝓡 1)) x → ℤ,
      (∀ a b, w (monoid.mul a b) = w a + w b) ∧ ∃ a, w a = 1 :=
  ⟨torusWinding x, torusWinding_monoid_mul x,
    _, torusWinding_mk_torus x le_rfl (by norm_num : (0 : ℝ) < 3 / 8)⟩

/-- Non-example: in the thickened torus not every string link with one strand is isotopic to the
trivial one: the class of the strand that turns once around the first circle is not the unit
of the monoid. -/
theorem exists_ne_monoid_one_torus :
    ∃ a : StringLinkClass ((𝓡 1).prod (𝓡 1)) x, a ≠ monoid.one := by
  refine ⟨mk (VerticalStringLink.torus x 0 le_rfl (by norm_num)), fun h => ?_⟩
  have h1 := torusWinding_mk_torus x le_rfl (by norm_num : (0 : ℝ) < 3 / 8)
  rw [h, torusWinding_monoid_one] at h1
  exact zero_ne_one h1

/-- The powers of the class of the strand that turns once around the first circle of the torus
are distinct: the monoid of the string links with one strand in the thickened torus is
infinite. -/
theorem exists_injective_monoid_npow_torus :
    ∃ a : StringLinkClass ((𝓡 1).prod (𝓡 1)) x,
      Function.Injective fun k : ℕ => monoid.npow k a := by
  refine ⟨mk (VerticalStringLink.torus x 0 le_rfl (by norm_num)), fun k l h => ?_⟩
  have h1 := congrArg (torusWinding x) h
  simp only [torusWinding_monoid_npow,
    torusWinding_mk_torus x le_rfl (by norm_num : (0 : ℝ) < 3 / 8), mul_one] at h1
  exact_mod_cast h1

/-- Lowering the dip of the height is an isotopy: the class of the string link `torus x c`
does not depend on `c`. -/
theorem mk_torus_eq_mk_torus {c c' : ℝ} (hc0 : 0 ≤ c) (hc : c < 3 / 8) (hc0' : 0 ≤ c')
    (hc' : c' < 3 / 8) :
    mk (VerticalStringLink.torus x c hc0 hc) = mk (VerticalStringLink.torus x c' hc0' hc') := by
  have ρ0 : ∀ s, 0 ≤ Real.smoothTransition s := Real.smoothTransition.nonneg
  have ρ1 : ∀ s, Real.smoothTransition s ≤ 1 := Real.smoothTransition.le_one
  have e : ∀ s, c + (c' - c) * Real.smoothTransition s =
      c * (1 - Real.smoothTransition s) + c' * Real.smoothTransition s := fun s => by ring
  have m0 : ∀ s, 0 ≤ c + (c' - c) * Real.smoothTransition s := fun s => by
    rw [e]
    exact add_nonneg (mul_nonneg hc0 (by linarith [ρ1 s])) (mul_nonneg hc0' (ρ0 s))
  have m1 : ∀ s, c + (c' - c) * Real.smoothTransition s < 3 / 8 := fun s => by
    rw [e]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 / 8 - c) (by linarith [ρ1 s] :
      (0 : ℝ) ≤ 1 - Real.smoothTransition s), mul_nonneg (by linarith : (0 : ℝ) ≤ 3 / 8 - c')
      (ρ0 s), ρ0 s, ρ1 s]
  have congr : ∀ {a b : ℝ} (ha0 : 0 ≤ a) (ha : a < 3 / 8) (hb0 : 0 ≤ b) (hb : b < 3 / 8),
      a = b → VerticalStringLink.torus x a ha0 ha = VerticalStringLink.torus x b hb0 hb := by
    intro a b ha0 ha hb0 hb hab
    subst hab
    rfl
  refine mk_eq_mk ⟨fun s => VerticalStringLink.torus x _ (m0 s) (m1 s),
    ⟨⟨1 / 4, by norm_num, fun s i t ht => ?_⟩, fun i => ?_, fun i => ?_⟩, ?_, ?_⟩
  · show (turn (x i).1.1 t, (x i).1.2) = (x i).1 ∧ dip _ t = t
    rcases ht with ht | ht
    · rw [turn_of_le _ ht, dip_of_le _ (by linarith)]
      exact ⟨rfl, rfl⟩
    · rw [turn_of_ge _ (by linarith), dip_of_ge _ (by linarith)]
      exact ⟨rfl, rfl⟩
  · exact (contMDiff_torus (x i).1).comp contDiff_snd.contMDiff
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      p.2 - (c + (c' - c) * Real.smoothTransition p.1) * bump p.2
    exact contDiff_snd.sub ((contDiff_const.add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp contDiff_fst))).mul (contDiff_bump.comp contDiff_snd))
  · exact congr _ _ _ _ (by rw [Real.smoothTransition.zero, mul_zero, add_zero])
  · exact congr _ _ _ _ (by rw [Real.smoothTransition.one, mul_one, add_sub_cancel])

end Torus

end StringLinkClass

/-! ### Pure braids -/

namespace VerticalStringLink

/-- A string link whose strands are parametrised by the height is a pure braid. -/
theorem isPureBraid_of_height_eq {γ : VerticalStringLink I x}
    (h : ∀ i t, γ.height i t = t) : γ.IsPureBraid := fun i t => by
  rw [show γ.height i = fun t => t from funext (h i), deriv_id'']
  exact one_pos

/-- Every level `S × {s}` with `0 ≤ s ≤ 1` meets each strand of a pure braid in just one
point. -/
theorem IsPureBraid.existsUnique_height_eq
    {γ : VerticalStringLink I x} (hγ : γ.IsPureBraid) (i : Fin n) {s : ℝ} (hs : s ∈ Icc 0 1) :
    ∃! t, t ∈ Icc (0 : ℝ) 1 ∧ γ.height i t = s := by
  have hmono : StrictMono (γ.height i) := strictMono_of_deriv_pos (hγ i)
  have hsub := intermediate_value_Icc (zero_le_one' ℝ) (γ.contDiff_height i).continuous.continuousOn
  rw [γ.height_of_nonpos i le_rfl, γ.height_of_one_le i le_rfl] at hsub
  obtain ⟨t, ht, hts⟩ := hsub hs
  exact ⟨t, ⟨ht, hts⟩, fun u hu => hmono.injective (hu.2.trans hts.symm)⟩

/-- Non-example: a string link in the thickened torus whose strand has the height `dip (1 / 8)`
is no pure braid: at some point the strand is horizontal. -/
theorem not_isPureBraid_of_height_eq_dip
    (x : Fin 1 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle))
    (γ : VerticalStringLink ((𝓡 1).prod (𝓡 1)) x) (h : ∀ t, γ.height 0 t = dip (1 / 8) t) :
    ¬ γ.IsPureBraid := fun hγ => by
  obtain ⟨t, ht⟩ := exists_deriv_dip_eq_zero
  have h0 := hγ 0 t
  rw [show γ.height 0 = dip (1 / 8) from funext h, ht] at h0
  exact lt_irrefl _ h0

/-- There is a string link as in the non-example: `torus x (1 / 8)`. -/
theorem exists_height_eq_dip
    (x : Fin 1 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle)) :
    ∃ γ : VerticalStringLink ((𝓡 1).prod (𝓡 1)) x, ∀ t, γ.height 0 t = dip (1 / 8) t :=
  ⟨VerticalStringLink.torus x (1 / 8) (by norm_num) (by norm_num), fun _ => rfl⟩

end VerticalStringLink

namespace StringLinkClass

open VerticalStringLink

/-- Example: the unit of the monoid, the class of the trivial string link, is in `pureBraids`. -/
theorem monoid_one_mem_pureBraids : (monoid.one : StringLinkClass I x) ∈ pureBraids :=
  pureBraids.one_mem

/-- The product of two classes in `pureBraids` is in `pureBraids`: the stack of two pure braids
is a pure braid. -/
theorem monoid_mul_mem_pureBraids {a b : StringLinkClass I x} (ha : a ∈ pureBraids)
    (hb : b ∈ pureBraids) : monoid.mul a b ∈ pureBraids :=
  pureBraids.mul_mem ha hb

/-- The class of a string link whose strands are parametrised by the height is in
`pureBraids`. -/
theorem mk_mem_pureBraids_of_height_eq {γ : VerticalStringLink I x}
    (h : ∀ i t, γ.height i t = t) : mk γ ∈ pureBraids :=
  ⟨γ, isPureBraid_of_height_eq h, rfl⟩

/-- The classes in `pureBraids` are invertible in the monoid of string links: the inverse of the
class of a pure braid is the class of the braid run backwards. -/
theorem exists_monoid_mul_eq_one_of_mem_pureBraids {a : StringLinkClass I x}
    (ha : a ∈ pureBraids) :
    ∃ b : StringLinkClass I x, monoid.mul a b = monoid.one ∧ monoid.mul b a = monoid.one := by
  obtain ⟨u, rfl⟩ := isUnit_of_mem_pureBraids ha
  exact ⟨((u⁻¹ : (StringLinkClass I x)ˣ) : StringLinkClass I x), u.mul_inv, u.inv_mul⟩

/-- The classes in `pureBraids` form a group: the inverse of the class of a pure braid in the
monoid of string links is again in `pureBraids`, being the class of the braid run backwards,
which is a pure braid. -/
theorem exists_mem_pureBraids_monoid_mul_eq_one {a : StringLinkClass I x} (ha : a ∈ pureBraids) :
    ∃ b ∈ pureBraids, monoid.mul a b = monoid.one ∧ monoid.mul b a = monoid.one := by
  obtain ⟨γ, hγ, rfl⟩ := ha
  obtain ⟨β, hγβ, hβ⟩ := hγ.exists_isotopic_height_eq
  obtain ⟨β', hβ', hs', hiso⟩ := exists_isotopic_stack_trivial β hβ
  obtain ⟨β'', hβ'', hs'', hiso'⟩ := exists_isotopic_stack_trivial β' hβ'
  have e : β'' = β := VerticalStringLink.ext
    (fun i t => by rw [hs'', hs', sub_sub_cancel]) fun i t => by rw [hβ'', hβ]
  rw [e] at hiso'
  rw [mk_eq_mk hγβ]
  exact ⟨mk β', ⟨β', isPureBraid_of_height_eq hβ', rfl⟩, mk_eq_mk hiso, mk_eq_mk hiso'⟩

/-- Edge case `n = 0`: the only class is in `pureBraids`. -/
theorem pureBraids_eq_top_of_isEmpty (x : Fin 0 ↪ I.interior S) :
    (pureBraids : Submonoid (StringLinkClass I x)) = ⊤ :=
  top_unique fun a _ => (eq_monoid_one_of_isEmpty x a).symm ▸ monoid_one_mem_pureBraids

section Torus

variable (x : Fin 1 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle))

/-- Example: in the thickened torus the class of the strand that turns once around the first
circle is in `pureBraids` for every dip of the height, although for the dip `1 / 8` the string
link itself is no pure braid: a class is in `pureBraids` as soon as one of its string links is
a pure braid. -/
theorem mk_torus_mem_pureBraids {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 3 / 8) :
    mk (VerticalStringLink.torus x c hc0 hc) ∈ pureBraids := by
  rw [mk_torus_eq_mk_torus x hc0 hc le_rfl (by norm_num : (0 : ℝ) < 3 / 8)]
  exact mk_mem_pureBraids_of_height_eq fun _ t => dip_zero t

/-- A class in `pureBraids` may contain string links that are no pure braids. -/
theorem exists_mk_mem_pureBraids_not_isPureBraid :
    ∃ γ : VerticalStringLink ((𝓡 1).prod (𝓡 1)) x, mk γ ∈ pureBraids ∧ ¬ γ.IsPureBraid :=
  ⟨VerticalStringLink.torus x (1 / 8) (by norm_num) (by norm_num),
    mk_torus_mem_pureBraids x _ _,
    VerticalStringLink.not_isPureBraid_of_height_eq_dip x _ fun _ => rfl⟩

/-- Example: in the thickened torus `pureBraids` is not trivial: the class of the strand that
turns once around the first circle is in it and is not the unit of the monoid. -/
theorem exists_mem_pureBraids_ne_monoid_one :
    ∃ a ∈ (pureBraids : Submonoid (StringLinkClass ((𝓡 1).prod (𝓡 1)) x)), a ≠ monoid.one := by
  refine ⟨mk (VerticalStringLink.torus x 0 le_rfl (by norm_num)),
    mk_torus_mem_pureBraids x _ _, fun h => ?_⟩
  have h1 := torusWinding_mk_torus x le_rfl (by norm_num : (0 : ℝ) < 3 / 8)
  rw [h, torusWinding_monoid_one] at h1
  exact zero_ne_one h1

end Torus

/-! ### The levels of a pure braid -/

/-- The class of a pure braid is in `pureBraids`, and every level `S × {s}` with `0 ≤ s ≤ 1`
meets the braid in `n` distinct points, one on each strand: a pure braid is a loop of
configurations of `n` distinct points of the surface. -/
theorem mk_mem_pureBraids_and_exists_level {γ : VerticalStringLink I x} (hγ : γ.IsPureBraid) :
    mk γ ∈ pureBraids ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∃ c : Fin n ↪ S,
      ∀ i, ∃ t ∈ Icc (0 : ℝ) 1, γ.height i t = s ∧ γ.strand i t = c i := by
  refine ⟨⟨γ, hγ, rfl⟩, fun s hs => ?_⟩
  choose t ht using fun i => (hγ.existsUnique_height_eq i hs).exists
  exact ⟨⟨fun i => γ.strand i (t i), fun i j hij =>
    (γ.eq_of_eq hij ((ht i).2.trans (ht j).2.symm)).1⟩, fun i => ⟨t i, (ht i).1, (ht i).2, rfl⟩⟩

/-- Example: the class of a pure braid with two strands in the thickened torus is in
`pureBraids`, and two points of its two strands at the same height lie over different points of
the torus. -/
theorem mk_mem_pureBraids_and_strand_ne_torus
    (x : Fin 2 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle))
    (γ : VerticalStringLink ((𝓡 1).prod (𝓡 1)) x) (hγ : γ.IsPureBraid) :
    mk γ ∈ pureBraids ∧
      ∀ t t', γ.height 0 t = γ.height 1 t' → γ.strand 0 t ≠ γ.strand 1 t' :=
  ⟨⟨γ, hγ, rfl⟩, fun _ _ hh hs => absurd (γ.eq_of_eq hs hh).1 (by decide)⟩

/-! ### The links of `Clasper.StringLink` -/

section Link

variable [FiniteDimensional ℝ E] [T2Space S] [IsManifold I ∞ S]

/-- Link with `Clasper.StringLink.IsTrivial`: the unit of the monoid is the class of a string
link in vertical position whose link in the thickened manifold `S × [0, 1]` is the trivial
string link. -/
theorem exists_mk_eq_monoid_one_isTrivial (x : Fin n ↪ I.interior S) :
    ∃ δ : VerticalStringLink I x, mk δ = monoid.one ∧ δ.toStringLink.IsTrivial :=
  ⟨trivial x, rfl, isTrivial_toStringLink_trivial x⟩

/-- Link with `Clasper.StringLink.IsStacking`: the product of the classes of two string links in
vertical position is the class of a string link whose link in the thickened manifold is the
stacking of their links, the first in the lower half and the second in the upper half. -/
theorem exists_mk_eq_monoid_mul_isStacking (γ γ' : VerticalStringLink I x) :
    ∃ δ : VerticalStringLink I x, mk δ = monoid.mul (mk γ) (mk γ') ∧
      StringLink.IsStacking γ.toStringLink γ'.toStringLink δ.toStringLink :=
  ⟨_, rfl, isStacking_toStringLink_stack γ γ'⟩

/-- Over a surface, two string links in vertical position have the same class if and only if an
ambient isotopy relative to the end points carries the link of the one onto the link of the
other. -/
theorem mk_eq_mk_iff_equivalent (hE : Module.finrank ℝ E = 2) {γ γ' : VerticalStringLink I x} :
    mk γ = mk γ' ↔ γ.toStringLink.Equivalent γ'.toStringLink :=
  mk_eq_mk_iff.trans (ComparisonTheorems.StringLinkMonoid.isotopic_iff_equivalent_toStringLink hE)

/-- **The monoid of all string links.**  Over a surface, each string link `γ` of
`Clasper.StringLink`, vertical near the two faces or not, has a class `c γ` in the monoid.  Every
element of the monoid is such a class, and two string links have the same class exactly when an
ambient isotopy relative to the end points carries the one onto the other.  The unit is the class
of the trivial string link, and the product of the classes of `γ` and `γ'` is the class of every
composition of `γ` and `γ'`. -/
theorem exists_class_stringLink (hE : Module.finrank ℝ E = 2) (x : Fin n ↪ I.interior S) :
    ∃ c : (StringLink I fun i => (x i : S)) → StringLinkClass I x,
      Function.Surjective c ∧ (∀ γ γ', c γ = c γ' ↔ γ.Equivalent γ') ∧
      (∀ γ : VerticalStringLink I x, c γ.toStringLink = mk γ) ∧
      (∀ γ, γ.IsTrivial → c γ = monoid.one) ∧
      ∀ γ γ' δ, IsComposition γ γ' δ → c δ = monoid.mul (c γ) (c γ') := by
  choose v hv using
    ComparisonTheorems.StringLinkMonoid.exists_equivalent_toStringLink (I := I) (S := S) (x := x)
  have hc : ∀ γ γ', mk (v γ) = mk (v γ') ↔ γ.Equivalent γ' := fun γ γ' =>
    (mk_eq_mk_iff_equivalent hE).trans
      ⟨fun h => (hv γ).trans (h.trans (hv γ').symm), fun h => (hv γ).symm.trans (h.trans (hv γ'))⟩
  have hm : ∀ {γ} {w : VerticalStringLink I x}, γ.Equivalent w.toStringLink → mk (v γ) = mk w :=
    fun {γ w} h => (mk_eq_mk_iff_equivalent hE).2 ((hv γ).symm.trans h)
  refine ⟨fun γ => mk (v γ), fun a => ?_, hc, fun γ => hm (.refl _), fun γ h => ?_,
    fun γ γ' δ h => ?_⟩
  · obtain ⟨w, rfl⟩ := exists_mk_eq a
    exact ⟨w.toStringLink, hm (.refl _)⟩
  · exact hm (Link.equivalent_of_range_arc_eq fun i =>
      (isTrivial_toStringLink_trivial x i).trans (h i).symm)
  · obtain ⟨w, w', h1, h2, h3⟩ :=
      ComparisonTheorems.StringLinkMonoid.exists_equivalent_toStringLink_stack h
    simp only [hm h1, hm h2, hm h3, monoid_mul_mk]

/-- On the torus, no ambient isotopy relative to the end points carries the strand that turns once
around the first circle onto the vertical strand. -/
theorem not_equivalent_toStringLink_aroundTorus
    (x : Fin 1 ↪ ((𝓡 1).prod (𝓡 1)).interior (Circle × Circle)) :
    ¬ (aroundTorus x).toStringLink.Equivalent (trivial x).toStringLink := fun h =>
  not_isotopic_aroundTorus_trivial x (mk_eq_mk_iff.1 ((mk_eq_mk_iff_equivalent (by simp)).2 h))

end Link

/-! ### One strand in the thickened annulus -/

/-- Example: in the annulus `Circle × [0, 1]`, a surface with boundary, the strand that turns once
around the core while it rises at unit speed is a string link in vertical position. -/
theorem isVerticalStringLink_annulus
    (x : Fin 1 ↪ ((𝓡 1).prod (𝓡∂ 1)).interior (Circle × unitInterval)) :
    IsVerticalStringLink ((𝓡 1).prod (𝓡∂ 1)) x (fun i t => (turn (x i).1.1 t, (x i).1.2))
      fun _ t => t := by
  refine ⟨fun i => (contMDiff_turn _).prodMk contMDiff_const, fun _ => contDiff_id,
    ⟨1 / 4, by norm_num, fun i t ht => ⟨?_, rfl⟩⟩, fun i t => ?_, fun _ t h0 h1 => ⟨h0, h1⟩,
    fun i t => .inr (by rw [deriv_id'']; exact one_ne_zero),
    fun i j t t' _ hh => ⟨Subsingleton.elim i j, hh⟩⟩
  · show (turn (x i).1.1 t, (x i).1.2) = (x i).1
    rcases ht with ht | ht
    · rw [turn_of_le _ ht]
    · rw [turn_of_ge _ (by linarith)]
  · have h := (Set.ext_iff.1 ModelWithCorners.interior_prod (x i).1).1 (x i).2
    exact (Set.ext_iff.1 ModelWithCorners.interior_prod _).2
      ⟨BoundarylessManifold.isInteriorPoint' _, h.2⟩

/-- In the annulus, no ambient isotopy relative to the end points carries the strand that turns once
around the core onto the vertical strand, and the class of the strand is not the unit. -/
theorem not_equivalent_toStringLink_annulus
    (x : Fin 1 ↪ ((𝓡 1).prod (𝓡∂ 1)).interior (Circle × unitInterval))
    {γ : VerticalStringLink ((𝓡 1).prod (𝓡∂ 1)) x}
    (h : ∀ t, γ.strand 0 t = (turn (x 0).1.1 t, (x 0).1.2)) :
    mk γ ≠ monoid.one ∧ ¬ γ.toStringLink.Equivalent (trivial x).toStringLink := by
  have h1 : mk γ ≠ monoid.one := fun h1 => by
    obtain ⟨a, ha⟩ := Circle.exp_surjective (x 0).1.1
    have key := (mk_eq_mk_iff.1 h1).angle_sub_eq (w := Prod.fst) continuous_fst 0
      (β := fun t => a + 2 * π * ramp t) (β' := fun _ => a)
      (continuous_const.add (continuous_const.mul contDiff_ramp.continuous)) continuous_const
      (fun s => by rw [h, ← turn_exp, ha]) fun _ => ha.symm
    rw [ramp_of_ge (by norm_num), ramp_of_le (by norm_num)] at key
    linarith [Real.two_pi_pos]
  exact ⟨h1, fun h => h1 ((mk_eq_mk_iff_equivalent (by simp)).2 h)⟩

/-! ### Two strands in the thickened plane -/

section Plane

open StringLinkClosure

/-- Value: the first strand of the twist is the vertical arc over the origin; the second starts
and ends over the point `(log (3 / 2), 0)` and runs along the loop `twistLoop` around the origin
in between; both are parametrised by the height. -/
theorem twist_strand_height (t : ℝ) :
    twist.strand 0 t = 0 ∧ twist.strand 1 t = twistLoop (2 * π * ramp t) ∧
      (twistPoints 1 : EuclideanSpace ℝ (Fin 2)) = !₂[Real.log (3 / 2), 0] ∧
      ∀ i, twist.height i t = t :=
  ⟨rfl, rfl, twistPoints_one, fun _ => rfl⟩

/-- The Gauss linking integral of the closures of the two strands of a string link in the
thickened plane, obtained by wrapping the thickened plane around an axis of `ℝ³`, depends only
on the class of the string link: it does not change along an isotopy. -/
noncomputable def planeLinking
    (x : Fin 2 ↪ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).interior (EuclideanSpace ℝ (Fin 2))) :
    StringLinkClass 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x → ℝ :=
  Quot.lift (fun γ => Knot.linkingIntegral (closure γ 0) (closure γ 1))
    fun _ _ h => linking_eq_of_isotopic h (i := 0) (j := 1) (by decide)

theorem planeLinking_mk
    {x : Fin 2 ↪ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).interior (EuclideanSpace ℝ (Fin 2))}
    (γ : VerticalStringLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    planeLinking x (mk γ) = Knot.linkingIntegral (closure γ 0) (closure γ 1) :=
  rfl

/-- Value: over two points of a horizontal line of the plane the unit of the monoid has linking
integral `0`. -/
theorem planeLinking_monoid_one
    (x : Fin 2 ↪ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).interior (EuclideanSpace ℝ (Fin 2)))
    (hx : (x 0 : EuclideanSpace ℝ (Fin 2)) 1 = (x 1 : EuclideanSpace ℝ (Fin 2)) 1) :
    planeLinking x monoid.one = 0 :=
  linking_eq_zero_of_coplanar (trivial x) (k := (x 1 : EuclideanSpace ℝ (Fin 2)) 1)
    (fun _ => hx) fun _ => rfl

/-- Value: the class of the twist has a negative linking integral: its two strands are linked
like the circles of the Hopf link. -/
theorem planeLinking_mk_twist : planeLinking twistPoints (mk twist) < 0 :=
  linking_twist_neg

/-- Example: two strands in the thickened plane.  The class of the twist is in `pureBraids`, and
the loops of its strands have the classes of the loops of the trivial string link, the plane
being simply connected; yet the class of the twist is not the unit of the monoid.  The classes
of string links are finer than the homotopy classes of their strands. -/
theorem mk_twist_mem_pureBraids_and_ne_monoid_one :
    mk twist ∈ pureBraids ∧ (∀ i, loopClass i (mk twist) = loopClass i monoid.one) ∧
      mk twist ≠ monoid.one := by
  refine ⟨mk_mem_pureBraids_of_height_eq fun _ _ => rfl, fun i =>
    congrArg FundamentalGroup.fromPath (Quotient.sound
      (SimplyConnectedSpace.paths_homotopic _ _)), fun h => ?_⟩
  have h1 := planeLinking_mk_twist
  rw [h, planeLinking_monoid_one twistPoints] at h1
  · exact lt_irrefl _ h1
  · show (0 : EuclideanSpace ℝ (Fin 2)) 1 = (twistLoop 0) 1
    rw [twistLoop_zero]
    rfl

/-- Example: in the thickened plane, a simply connected surface, there is a pure braid with two
strands whose class, which is in `pureBraids`, is not the unit of the monoid: string links whose
strands are homotopic, strand by strand, need not be isotopic. -/
theorem exists_isPureBraid_ne_monoid_one_plane :
    ∃ (x : Fin 2 ↪ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).interior (EuclideanSpace ℝ (Fin 2)))
      (γ : VerticalStringLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x),
      γ.IsPureBraid ∧ mk γ ∈ pureBraids ∧ mk γ ≠ monoid.one :=
  ⟨twistPoints, twist, isPureBraid_of_height_eq fun _ _ => rfl,
    mk_twist_mem_pureBraids_and_ne_monoid_one.1, mk_twist_mem_pureBraids_and_ne_monoid_one.2.2⟩

end Plane

/-! ### One strand in the thickened plane without two points -/

section Pants

open Surface.PointPush PantsCurve

/-- Example: in the plane without the points `0` and `1`, a smooth curve that rests at the point
`1/2` up to the time `1 / 4` and from the time `3 / 4` on, taken at the height `t` at the time
`t`, is a string link with one strand over the point `1/2` in vertical position. -/
theorem isVerticalStringLink_pants {c : ℝ → ↥twicePuncturedPlane}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ c) (hcol : ∀ t, t ≤ 1 / 4 ∨ 3 / 4 ≤ t → c t = pantsBase) :
    IsVerticalStringLink 𝓘(ℝ, ℂ) PantsCurve.point (fun _ => c) fun _ t => t := by
  refine ⟨fun _ => hc, fun _ => contDiff_id, ⟨1 / 4, by norm_num, fun i t ht => ⟨?_, rfl⟩⟩,
    fun _ t => PantsCurve.mem_interior _, fun _ t h0 h1 => ⟨h0, h1⟩, fun i t => Or.inr ?_,
    fun i j t t' _ hh => ⟨Subsingleton.elim i j, hh⟩⟩
  · exact hcol t (ht.imp id fun h => by linarith)
  · show deriv (fun t : ℝ => t) t ≠ 0
    rw [deriv_id'']
    exact one_ne_zero

/-- The string link with one strand over the point `1/2` of the plane without the points `0` and
`1` whose strand runs once around `0` along `curveZero`, at the height `t` at the time `t`. -/
noncomputable def pantsZero : VerticalStringLink 𝓘(ℝ, ℂ) PantsCurve.point :=
  ⟨(fun _ => curveZero, fun _ t => t), isVerticalStringLink_pants contMDiff_curveZero
    fun _ ht => ht.elim curveZero_of_le curveZero_of_ge⟩

/-- The string link with one strand over the point `1/2` of the plane without the points `0` and
`1` whose strand runs once around `1` along `curveOne`, at the height `t` at the time `t`. -/
noncomputable def pantsOne : VerticalStringLink 𝓘(ℝ, ℂ) PantsCurve.point :=
  ⟨(fun _ => curveOne, fun _ t => t), isVerticalStringLink_pants contMDiff_curveOne
    fun _ ht => ht.elim curveOne_of_le curveOne_of_ge⟩

/-- Value, and the order of the factors.  In the thickened plane without the points `0` and `1`
there are string links `γ` and `γ'` with one strand over the point `1/2`, the strand of `γ`
running once around `0` along `curveZero` and that of `γ'` once around `1` along `curveOne`.
The strand of every string link in the class `monoid.mul (mk γ) (mk γ')` is homotopic, as a loop
at `1/2`, to the loop around `0` followed by the loop around `1`: the left factor of a product
is the lower string link, run first. -/
theorem exists_monoid_mul_strand_homotopic_pants :
    ∃ γ γ' : VerticalStringLink 𝓘(ℝ, ℂ) PantsCurve.point,
      (∀ t, γ.strand 0 t = curveZero t) ∧ (∀ t, γ'.strand 0 t = curveOne t) ∧
      ∀ δ : VerticalStringLink 𝓘(ℝ, ℂ) PantsCurve.point,
        mk δ = monoid.mul (mk γ) (mk γ') → ∀ p : Path pantsBase pantsBase,
          (∀ t : unitInterval, p t = δ.strand 0 t) →
            p.Homotopic (pantsLoopZero.trans pantsLoopOne) := by
  refine ⟨pantsZero, pantsOne, fun _ => rfl, fun _ => rfl, fun δ hδ p hp => ?_⟩
  have h1 : p = δ.loop 0 := Path.ext (funext hp)
  rw [h1]
  refine ((mk_eq_mk_iff.1 (hδ.trans (monoid_mul_mk _ _))).loop_homotopic 0).trans ?_
  rw [loop_stack]
  exact Path.Homotopic.hcomp (homotopic_pantsLoopZero fun _ => rfl)
    (homotopic_pantsLoopOne fun _ => rfl)

/-- The monoid of string links is not commutative in general.  In the thickened plane without
the points `0` and `1`, the product of the class of the strand around `0` and of the class of
the strand around `1` changes with the order of the factors: the loop around `0` followed by
the loop around `1` is not homotopic to the loop around `1` followed by the loop around `0`. -/
theorem monoid_mul_pants_ne :
    monoid.mul (mk pantsZero) (mk pantsOne) ≠ monoid.mul (mk pantsOne) (mk pantsZero) := by
  intro h
  have h0 := (mk_eq_mk_iff.1 (((monoid_mul_mk _ _).symm.trans h).trans
    (monoid_mul_mk _ _))).loop_homotopic 0
  rw [loop_stack, loop_stack] at h0
  exact not_homotopic_pantsLoop_comm (((Path.Homotopic.hcomp
    (homotopic_pantsLoopZero fun _ => rfl) (homotopic_pantsLoopOne fun _ => rfl)).symm.trans
    h0).trans (Path.Homotopic.hcomp (homotopic_pantsLoopOne fun _ => rfl)
    (homotopic_pantsLoopZero fun _ => rfl)))

end Pants

end StringLinkClass

end Clasper
