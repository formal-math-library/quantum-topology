import Canon.FockGoncharov.Atlas
import Canon.FockGoncharov.Atlas.Witnesses.Decorated
import Canon.FockGoncharov.DecorationInvolution
import Canon.FockGoncharov.Flip.Sanity
import Canon.Lemmas.FockGoncharov.PositiveValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Tests for the positive atlases of the two moduli spaces

The changes of coordinates under a flip are compared with the pictures (12.10) and (12.11) of
the source, in general position and on the examples of the tests for trivalent ribbon graphs
and their flips: the theta graph on the torus, the dumbbell graph and the tetrahedron graph. A
second flip at the same edge undoes the first, and all the coordinates of all the charts are
rational functions without subtraction. The horocycle lengths of the holes of the examples are
computed; the horocycle length of a hole does not depend on the triangulation, that is, it
does not change under a flip, by the Ptolemy relation at the four corners of the quadrilateral
of the flip; the involution of a hole inverts the horocycle length of that hole and keeps those
of the other holes; and the involutions generate an action of a product of groups of order two.
The projection of the `A`-space to the `X`-space carries the flips of the one to the flips of
the other and does not see the involutions of the holes. With the exchange matrix of the graph
the projection and the two rules of a flip are the formulas (9.6), (10.2) and (10.3) of the
source, the last two where no edge meets the flipped edge on both sides. An edge with an end
just after an end of the flipped edge and the other end just before one, as on an eye or a
virus of the source, has the entry zero in the exchange matrix, and its coordinate is
multiplied by the coordinate of the flipped edge: the geometric rule of Figure 10.6 of the
source, which is not the mutation (10.2) there. The products of the coordinates around the
holes, which the monodromies around the holes determine, are the same in all the charts, and
on an eye this forces the geometric rule. The involutions of the
holes commute with the flips, so that the image of a chart of a ribbon graph under an involution
is that chart rescaled at the holes. On a graph with a virus, the involution
of the hole inside the circle is the exchange at the circle: the coordinate of the circle is
replaced by the coordinate of the stem divided by it. Every coordinate of every chart has a
tropical value at every point with integer coordinates, and the tropical limits of the rules
(12.10) and (12.11) for a flip are the rules (12.5) and (12.9) of the source for the
coordinates of laminations. At every positive point the projection carries each chart of the one
atlas to the chart of the other; both atlases satisfy the pentagon relation; and the images of the
charts under the involution of all the holes are not charts of ribbon graphs, their coordinates
being of the opposite degree.

The rules for a flip are computed from the definition of the coordinates, which fixes their
orientation. A framed `PGL₂`-local system on the graph, with any monodromy, is given up to
isomorphism by the cross-ratios of the flags around the edges, a twisted decorated `SL₂`-local
system by the areas of the vectors beside the edges. These numbers change under a flip by the rules
(12.11) and (12.10), so the charts of each atlas are the coordinates of one local system on all the
graphs, and the projection is the passage from the vectors to their lines. On a surface with an
ideal triangulation this is `FurtherNotions.CrossRatioFlip.exists_hasCrossRatios_xAtlas`. The left and
right turns of a curve (p.173) give the same orientation. Section 9 of the source uses the inverse
coordinates of the `X`-space and the exchange matrix of the opposite sign, and its formula (9.6)
holds for them.
-/

namespace FockGoncharov

namespace AtlasSanity

open TrivalentRibbonGraph RibbonGraphSanity FlipSanity

section XSpace

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E)

variable {K : Type*} [Field K]

/-- At a loop the coordinates of the `X`-space do not change. -/
theorem xFlip_of_isLoop (h : Γ.IsLoop k) (x : E → K) : xFlip Γ k x = x :=
  if_pos h

/-- The coordinate of the flipped edge is inverted. -/
theorem xFlip_self (h : ¬ Γ.IsLoop k) (x : E → K) : xFlip Γ k x k = (x k)⁻¹ := by
  simp [xFlip, h]

/-- The coordinate of an edge without an end at the two vertices of the flipped edge does not
change. -/
theorem xFlip_of_ne (x : E → K) (e : E) (he : e ≠ k) (hp : (Γ.rot (k, false)).1 ≠ e)
    (hq : (Γ.rot (Γ.rot (k, false))).1 ≠ e) (hr : (Γ.rot (k, true)).1 ≠ e)
    (hs : (Γ.rot (Γ.rot (k, true))).1 ≠ e) : xFlip Γ k x e = x e := by
  by_cases h : Γ.IsLoop k
  · rw [xFlip_of_isLoop Γ k h]
  · simp [xFlip, h, he, hp, hq, hr, hs]

/-- When the four edges around the flipped edge `k` are different, the coordinates of the two
that follow the ends of `k` in the cyclic order are multiplied by `1 + x k` and the coordinates
of the other two by `(1 + (x k)⁻¹)⁻¹`. Here the ends at the two vertices of `k` are
`(k, false), p, q` and `(k, true), r, s` in the cyclic order. -/
theorem xFlip_generic (h : ¬ Γ.IsLoop k) (x : E → K) {p q r s : E × Bool}
    (hp : Γ.rot (k, false) = p) (hq : Γ.rot p = q) (hr : Γ.rot (k, true) = r) (hs : Γ.rot r = s)
    (hne : [p.1, q.1, r.1, s.1].Nodup) :
    xFlip Γ k x p.1 = x p.1 * (1 + x k) ∧ xFlip Γ k x q.1 = x q.1 * (1 + (x k)⁻¹)⁻¹ ∧
      xFlip Γ k x r.1 = x r.1 * (1 + x k) ∧ xFlip Γ k x s.1 = x s.1 * (1 + (x k)⁻¹)⁻¹ := by
  obtain ⟨h1, h2, h3, h4⟩ := fst_ne_of_not_isLoop Γ k h
  subst hp hq hr hs
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hne
  obtain ⟨⟨hpq, hpr, hps⟩, ⟨hqr, hqs⟩, hrs⟩ := hne
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [xFlip, h, h1, Ne.symm hpq, Ne.symm hpr, Ne.symm hps]
  · simp [xFlip, h, h2, hpq, Ne.symm hqr, Ne.symm hqs]
  · simp [xFlip, h, h3, hpr, hqr, Ne.symm hrs]
  · simp [xFlip, h, h4, hps, hqs, hrs]

/-- A second flip at the same edge gives the first coordinates back. -/
theorem xFlip_xFlip (x : E → K) (hx : 1 + x k ≠ 0) :
    xFlip (Γ.flip k) k (xFlip Γ k x) = x := by
  by_cases h : Γ.IsLoop k
  · rw [flip_of_isLoop Γ k h, xFlip_of_isLoop Γ k h, xFlip_of_isLoop Γ k h]
  have h' := not_isLoop_flip Γ k h
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := flip_rot Γ k h
  funext e
  by_cases he : e = k
  · subst he
    rw [xFlip_self _ _ h', xFlip_self _ _ h, inv_inv]
  · have e1 : xFlip (Γ.flip k) k (xFlip Γ k x) e = xFlip Γ k x e *
        ((if (Γ.rot (Γ.rot (k, false))).1 = e then 1 + xFlip Γ k x k else 1) *
          (if (Γ.rot (Γ.rot (k, true))).1 = e then 1 + xFlip Γ k x k else 1)) *
        ((if (Γ.rot (k, true)).1 = e then (1 + (xFlip Γ k x k)⁻¹)⁻¹ else 1) *
          (if (Γ.rot (k, false)).1 = e then (1 + (xFlip Γ k x k)⁻¹)⁻¹ else 1)) := by
      conv_lhs => rw [xFlip, if_neg h']
      simp only [if_neg he, r1, r2, r4, r5]
    have e2 : xFlip Γ k x e = x e *
        ((if (Γ.rot (k, false)).1 = e then 1 + x k else 1) *
          (if (Γ.rot (k, true)).1 = e then 1 + x k else 1)) *
        ((if (Γ.rot (Γ.rot (k, false))).1 = e then (1 + (x k)⁻¹)⁻¹ else 1) *
          (if (Γ.rot (Γ.rot (k, true))).1 = e then (1 + (x k)⁻¹)⁻¹ else 1)) := by
      rw [xFlip, if_neg h]
      simp only [if_neg he]
    rw [e1, e2, xFlip_self _ _ h, inv_inv]
    by_cases h0 : x k = 0
    · simp [h0]
    · have hx' : x k + 1 ≠ 0 := by rwa [add_comm]
      split_ifs <;> field_simp

/-- The product of all the coordinates of the `X`-space does not change under a flip: the
coordinate of the flipped edge is inverted, and the factors of the four ends around it multiply
to its square. -/
theorem prod_xFlip [Fintype E] (x : E → K) (h0 : x k ≠ 0) (h1 : 1 + x k ≠ 0) :
    ∏ e, xFlip Γ k x e = ∏ e, x e := by
  by_cases h : Γ.IsLoop k
  · rw [xFlip_of_isLoop Γ k h]
  obtain ⟨hp, hq, hr, hs⟩ := fst_ne_of_not_isLoop Γ k h
  have h1' : x k + 1 ≠ 0 := by rwa [add_comm]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ x (Finset.mem_univ k), xFlip_self Γ k h]
  have e1 : ∀ e ∈ Finset.univ.erase k, xFlip Γ k x e = x e *
      ((if (Γ.rot (k, false)).1 = e then 1 + x k else 1) *
        (if (Γ.rot (k, true)).1 = e then 1 + x k else 1)) *
      ((if (Γ.rot (Γ.rot (k, false))).1 = e then (1 + (x k)⁻¹)⁻¹ else 1) *
        (if (Γ.rot (Γ.rot (k, true))).1 = e then (1 + (x k)⁻¹)⁻¹ else 1)) := by
    intro e he
    rw [xFlip, if_neg h]
    simp only [if_neg (Finset.ne_of_mem_erase he)]
  rw [Finset.prod_congr rfl e1]
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_erase, Finset.mem_univ,
    and_true, if_pos hp, if_pos hq, if_pos hr, if_pos hs]
  field_simp
  ring

end XSpace

section ASpace

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E)

variable {K : Type*} [Field K]

/-- At a loop the coordinates of the `A`-space do not change. -/
theorem aFlip_of_isLoop (h : Γ.IsLoop k) (a : E → K) : aFlip Γ k a = a :=
  if_pos h

/-- The product of the old and the new coordinate of the flipped edge is the sum of the two
products of the coordinates of opposite edges around it. -/
theorem aFlip_self_mul (h : ¬ Γ.IsLoop k) (a : E → K) (hk : a k ≠ 0) :
    aFlip Γ k a k * a k = a (Γ.rot (k, false)).1 * a (Γ.rot (k, true)).1 +
      a (Γ.rot (Γ.rot (k, false))).1 * a (Γ.rot (Γ.rot (k, true))).1 := by
  rw [aFlip, if_neg h, Function.update_self, div_mul_cancel₀ _ hk]

/-- The coordinates of the other edges do not change. -/
theorem aFlip_of_ne (a : E → K) (e : E) (he : e ≠ k) : aFlip Γ k a e = a e := by
  by_cases h : Γ.IsLoop k
  · rw [aFlip_of_isLoop Γ k h]
  · rw [aFlip, if_neg h, Function.update_of_ne he]

/-- A second flip at the same edge gives the first coordinates back. -/
theorem aFlip_aFlip (a : E → K) (hk : a k ≠ 0)
    (hs : a (Γ.rot (k, false)).1 * a (Γ.rot (k, true)).1 +
      a (Γ.rot (Γ.rot (k, false))).1 * a (Γ.rot (Γ.rot (k, true))).1 ≠ 0) :
    aFlip (Γ.flip k) k (aFlip Γ k a) = a := by
  by_cases h : Γ.IsLoop k
  · rw [flip_of_isLoop Γ k h, aFlip_of_isLoop Γ k h, aFlip_of_isLoop Γ k h]
  have h' := not_isLoop_flip Γ k h
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := flip_rot Γ k h
  obtain ⟨hp, hq, hr, hs'⟩ := fst_ne_of_not_isLoop Γ k h
  funext e
  by_cases he : e = k
  · subst he
    have e1 : aFlip (Γ.flip e) e (aFlip Γ e a) e =
        (aFlip Γ e a (Γ.rot (Γ.rot (e, false))).1 * aFlip Γ e a (Γ.rot (Γ.rot (e, true))).1 +
          aFlip Γ e a (Γ.rot (e, true)).1 * aFlip Γ e a (Γ.rot (e, false)).1) /
            aFlip Γ e a e := by
      conv_lhs => rw [aFlip, if_neg h', Function.update_self]
      simp only [r1, r2, r4, r5]
    have e2 : aFlip Γ e a e = (a (Γ.rot (e, false)).1 * a (Γ.rot (e, true)).1 +
        a (Γ.rot (Γ.rot (e, false))).1 * a (Γ.rot (Γ.rot (e, true))).1) / a e := by
      rw [aFlip, if_neg h, Function.update_self]
    rw [e1, aFlip_of_ne Γ e a _ hp, aFlip_of_ne Γ e a _ hq, aFlip_of_ne Γ e a _ hr,
      aFlip_of_ne Γ e a _ hs', e2,
      show a (Γ.rot (Γ.rot (e, false))).1 * a (Γ.rot (Γ.rot (e, true))).1 +
          a (Γ.rot (e, true)).1 * a (Γ.rot (e, false)).1 =
        a (Γ.rot (e, false)).1 * a (Γ.rot (e, true)).1 +
          a (Γ.rot (Γ.rot (e, false))).1 * a (Γ.rot (Γ.rot (e, true))).1 by ring]
    field_simp
  · rw [aFlip_of_ne _ _ _ _ he, aFlip_of_ne _ _ _ _ he]

end ASpace

section Holes

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

variable {K : Type*} [Field K]

/-- The horocycle length has degree `-1` in the coordinates. -/
theorem horocycleLength_smul (t : K) (a : E → K) (p : Γ.Hole) :
    horocycleLength Γ (fun e => t * a e) p = t⁻¹ * horocycleLength Γ a p := by
  rw [horocycleLength, horocycleLength, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs
  · by_cases ht : t = 0
    · simp [ht]
    · field_simp
  · rw [mul_zero]

end Holes

section SubtractionFree

variable {E : Type*}

/-- The rational functions without subtraction: those that are built from the variables by
sums, products and inverses. -/
inductive SubtractionFree : FractionRing (MvPolynomial E ℤ) → Prop
  | coord (e : E) : SubtractionFree (coord e)
  | one : SubtractionFree 1
  | add {f g : FractionRing (MvPolynomial E ℤ)} :
      SubtractionFree f → SubtractionFree g → SubtractionFree (f + g)
  | mul {f g : FractionRing (MvPolynomial E ℤ)} :
      SubtractionFree f → SubtractionFree g → SubtractionFree (f * g)
  | inv {f : FractionRing (MvPolynomial E ℤ)} : SubtractionFree f → SubtractionFree f⁻¹

/-- A rational function without subtraction is not zero: it has a positive value at the point
with all coordinates `1`. -/
theorem SubtractionFree.ne_zero {f : FractionRing (MvPolynomial E ℤ)} (h : SubtractionFree f) :
    f ≠ 0 := by
  have key : ∃ c, HasPositiveValue (fun _ : E => (1 : ℚ)) f c := by
    induction h with
    | coord e => exact ⟨_, hasPositiveValue_X e one_pos⟩
    | one => exact ⟨_, hasPositiveValue_one⟩
    | add _ _ ih ih' =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨c', hc'⟩ := ih'
      exact ⟨_, hc.add hc'⟩
    | mul _ _ ih ih' =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨c', hc'⟩ := ih'
      exact ⟨_, hc.mul hc'⟩
    | inv _ ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨_, hc.inv⟩
  obtain ⟨c, hc⟩ := key
  exact hc.ne_zero

/-- A quotient of rational functions without subtraction is one. -/
theorem SubtractionFree.div {f g : FractionRing (MvPolynomial E ℤ)} (hf : SubtractionFree f)
    (hg : SubtractionFree g) : SubtractionFree (f / g) := by
  rw [div_eq_mul_inv]
  exact hf.mul hg.inv

/-- A rational function given by cases. -/
theorem SubtractionFree.ite {P : Prop} [Decidable P] {f g : FractionRing (MvPolynomial E ℤ)}
    (hf : SubtractionFree f) (hg : SubtractionFree g) :
    SubtractionFree (if P then f else g) := by
  split_ifs
  · exact hf
  · exact hg

/-- A sum of rational functions without subtraction over a finite set that is not empty. -/
theorem SubtractionFree.sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → FractionRing (MvPolynomial E ℤ)} (h : ∀ i ∈ s, SubtractionFree (f i)) :
    SubtractionFree (∑ i ∈ s, f i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h
  | cons a s ha hs ih =>
    rw [Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).add
      (ih fun i hi => h i (Finset.mem_cons.mpr (Or.inr hi)))

variable [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E)

/-- The flipped coordinates of the `X`-space are rational functions without subtraction of the
coordinates before the flip. -/
theorem subtractionFree_xFlip {x : E → FractionRing (MvPolynomial E ℤ)}
    (h : ∀ e, SubtractionFree (x e)) (e : E) : SubtractionFree (xFlip Γ k x e) := by
  by_cases hl : Γ.IsLoop k
  · rw [xFlip_of_isLoop Γ k hl]
    exact h e
  · by_cases he : e = k
    · subst he
      rw [xFlip_self _ _ hl]
      exact (h e).inv
    · have H1 := SubtractionFree.one.add (h k)
      have H2 := (SubtractionFree.one.add (h k).inv).inv
      simp only [xFlip, if_neg hl, if_neg he]
      exact ((h e).mul ((H1.ite .one).mul (H1.ite .one))).mul ((H2.ite .one).mul (H2.ite .one))

/-- The flipped coordinates of the `A`-space are rational functions without subtraction of the
coordinates before the flip. -/
theorem subtractionFree_aFlip {a : E → FractionRing (MvPolynomial E ℤ)}
    (h : ∀ e, SubtractionFree (a e)) (e : E) : SubtractionFree (aFlip Γ k a e) := by
  by_cases hl : Γ.IsLoop k
  · rw [aFlip_of_isLoop Γ k hl]
    exact h e
  · by_cases he : e = k
    · subst he
      simp only [aFlip, if_neg hl, Function.update_self]
      exact (((h _).mul (h _)).add ((h _).mul (h _))).div (h e)
    · rw [aFlip_of_ne _ _ _ _ he]
      exact h e

variable [Fintype E]

/-- The horocycle length of a hole is a rational function without subtraction of the
coordinates of the `A`-space: it is a sum, over the corners at the hole, of quotients of
coordinates, and every hole has a corner. -/
theorem subtractionFree_horocycleLength {a : E → FractionRing (MvPolynomial E ℤ)}
    (h : ∀ e, SubtractionFree (a e)) (p : Γ.Hole) : SubtractionFree (horocycleLength Γ a p) := by
  rw [horocycleLength, ← Finset.sum_filter]
  refine SubtractionFree.sum ?_ fun d _ => (h _).div ((h _).mul (h _))
  obtain ⟨d, rfl⟩ := hole_surjective Γ p
  exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, rfl⟩⟩

/-- The rescaled coordinates are rational functions without subtraction of the coordinates. -/
theorem subtractionFree_twist {a : E → FractionRing (MvPolynomial E ℤ)}
    (h : ∀ e, SubtractionFree (a e)) (σ : Finset Γ.Hole) (e : E) :
    SubtractionFree (twist Γ σ a e) :=
  ((h e).mul ((subtractionFree_horocycleLength Γ h _).ite .one)).mul
    ((subtractionFree_horocycleLength Γ h _).ite .one)

end SubtractionFree

section Atlases

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E)

/-- The graph obtained from `Γ` by flipping the edges of a list one after the other. -/
def flips (Γ : TrivalentRibbonGraph E) (w : List E) : TrivalentRibbonGraph E :=
  w.foldl (fun Γ' k => Γ'.flip k) Γ

/-- The first chart of the atlas of the `X`-space is the chart of the graph itself. -/
theorem xAtlas_nil : xAtlas Γ [] = coord :=
  rfl

/-- The atlas of the `X`-space is positive: every coordinate of every chart is a rational
function without subtraction of the coordinates of the first chart. -/
theorem subtractionFree_xAtlas (w : List E) (e : E) : SubtractionFree (xAtlas Γ w e) := by
  have key : ∀ (Γ : TrivalentRibbonGraph E) (x : E → FractionRing (MvPolynomial E ℤ)),
      (∀ e, SubtractionFree (x e)) → SubtractionFree (xChart Γ x w e) := by
    induction w with
    | nil => exact fun Γ x h => h e
    | cons k w ih => exact fun Γ x h => ih (Γ.flip k) _ fun e => subtractionFree_xFlip Γ k h e
  exact key Γ coord SubtractionFree.coord

/-- No coordinate of a chart of the `X`-space is zero. -/
theorem xAtlas_ne_zero (w : List E) (e : E) : xAtlas Γ w e ≠ 0 :=
  (subtractionFree_xAtlas Γ w e).ne_zero

/-- No inverse of zero is taken when a chart of the atlas of the `X`-space is flipped: for a
coordinate `X` of a chart, the sums `1 + X` and `1 + X⁻¹` are not zero. -/
theorem one_add_xAtlas_ne_zero (w : List E) (e : E) :
    1 + xAtlas Γ w e ≠ 0 ∧ 1 + (xAtlas Γ w e)⁻¹ ≠ 0 :=
  ⟨(SubtractionFree.one.add (subtractionFree_xAtlas Γ w e)).ne_zero,
    (SubtractionFree.one.add (subtractionFree_xAtlas Γ w e).inv).ne_zero⟩

/-- The chart after one more flip is obtained from the chart before by the rule for the flip of
the graph that was reached. -/
theorem xAtlas_concat (w : List E) : xAtlas Γ (w ++ [k]) = xFlip (flips Γ w) k (xAtlas Γ w) := by
  have key : ∀ (Γ : TrivalentRibbonGraph E) (x : E → FractionRing (MvPolynomial E ℤ)),
      xChart Γ x (w ++ [k]) = xFlip (flips Γ w) k (xChart Γ x w) := by
    induction w with
    | nil => exact fun Γ x => rfl
    | cons j w ih => exact fun Γ x => ih (Γ.flip j) (xFlip Γ j x)
  exact key Γ coord

/-- A flip at a loop does not change the chart. -/
theorem xAtlas_concat_of_isLoop (w : List E) (h : (flips Γ w).IsLoop k) :
    xAtlas Γ (w ++ [k]) = xAtlas Γ w := by
  rw [xAtlas_concat, xFlip_of_isLoop _ _ h]

/-- After a flip the coordinate of the flipped edge is inverted. -/
theorem xAtlas_flip_self (h : ¬ Γ.IsLoop k) : xAtlas Γ [k] k = (coord k)⁻¹ :=
  xFlip_self Γ k h coord

/-- The picture (12.11) of the source: when the four edges around the flipped edge `k` are
different, the coordinates of the two that follow the ends of `k` in the cyclic order are
multiplied by `1 + X_k` and the coordinates of the other two by `(1 + X_k⁻¹)⁻¹`. Here the ends
at the two vertices of `k` are `(k, false), p, q` and `(k, true), r, s` in the cyclic order,
which the pictures of the source show clockwise: `k, p, q, r, s` are the edges
`X₀, X₁, X₂, X₃, X₄` of the picture. -/
theorem xAtlas_flip_generic (h : ¬ Γ.IsLoop k) {p q r s : E × Bool}
    (hp : Γ.rot (k, false) = p) (hq : Γ.rot p = q) (hr : Γ.rot (k, true) = r) (hs : Γ.rot r = s)
    (hne : [p.1, q.1, r.1, s.1].Nodup) :
    xAtlas Γ [k] p.1 = coord p.1 * (1 + coord k) ∧
      xAtlas Γ [k] q.1 = coord q.1 * (1 + (coord k)⁻¹)⁻¹ ∧
      xAtlas Γ [k] r.1 = coord r.1 * (1 + coord k) ∧
      xAtlas Γ [k] s.1 = coord s.1 * (1 + (coord k)⁻¹)⁻¹ :=
  xFlip_generic Γ k h coord hp hq hr hs hne

/-- The coordinate of an edge without an end at the two vertices of the flipped edge does not
change. -/
theorem xAtlas_flip_of_ne (e : E) (he : e ≠ k) (hp : (Γ.rot (k, false)).1 ≠ e)
    (hq : (Γ.rot (Γ.rot (k, false))).1 ≠ e) (hr : (Γ.rot (k, true)).1 ≠ e)
    (hs : (Γ.rot (Γ.rot (k, true))).1 ≠ e) : xAtlas Γ [k] e = coord e :=
  xFlip_of_ne Γ k coord e he hp hq hr hs

/-- Two flips at the same edge, one after the other, lead back to the same chart, after any
sequence of flips. -/
theorem xAtlas_flip_flip (w : List E) : xAtlas Γ (w ++ [k, k]) = xAtlas Γ w := by
  have h1 : w ++ [k, k] = (w ++ [k]) ++ [k] := by simp
  have h2 : flips Γ (w ++ [k]) = (flips Γ w).flip k := by simp [flips]
  rw [h1, xAtlas_concat, xAtlas_concat, h2]
  exact xFlip_xFlip _ k _ (SubtractionFree.one.add (subtractionFree_xAtlas Γ w k)).ne_zero

/-- The first chart of the atlas of the `A`-space is the chart of the graph itself. -/
theorem aAtlas_nil : aAtlas Γ [] = coord :=
  rfl

/-- The atlas of the `A`-space is positive: every coordinate of every chart is a rational
function without subtraction of the coordinates of the first chart. -/
theorem subtractionFree_aAtlas (w : List E) (e : E) : SubtractionFree (aAtlas Γ w e) := by
  have key : ∀ (Γ : TrivalentRibbonGraph E) (a : E → FractionRing (MvPolynomial E ℤ)),
      (∀ e, SubtractionFree (a e)) → SubtractionFree (aChart Γ a w e) := by
    induction w with
    | nil => exact fun Γ a h => h e
    | cons k w ih => exact fun Γ a h => ih (Γ.flip k) _ fun e => subtractionFree_aFlip Γ k h e
  exact key Γ coord SubtractionFree.coord

/-- No coordinate of a chart of the atlas of the `A`-space is zero. -/
theorem aAtlas_ne_zero (w : List E) (e : E) : aAtlas Γ w e ≠ 0 :=
  (subtractionFree_aAtlas Γ w e).ne_zero

/-- The chart after one more flip is obtained from the chart before by the rule for the flip of
the graph that was reached. -/
theorem aAtlas_concat (w : List E) : aAtlas Γ (w ++ [k]) = aFlip (flips Γ w) k (aAtlas Γ w) := by
  have key : ∀ (Γ : TrivalentRibbonGraph E) (a : E → FractionRing (MvPolynomial E ℤ)),
      aChart Γ a (w ++ [k]) = aFlip (flips Γ w) k (aChart Γ a w) := by
    induction w with
    | nil => exact fun Γ a => rfl
    | cons j w ih => exact fun Γ a => ih (Γ.flip j) (aFlip Γ j a)
  exact key Γ coord

/-- The picture (12.10) of the source, the Ptolemy relation: the product of the old and the new
coordinate of the flipped edge is the sum of the two products of the coordinates of opposite
edges around it. Here the ends at the two vertices of `k` are `(k, false), p, q` and
`(k, true), r, s` counterclockwise. -/
theorem aAtlas_flip_self_mul (h : ¬ Γ.IsLoop k) {p q r s : E × Bool}
    (hp : Γ.rot (k, false) = p) (hq : Γ.rot p = q) (hr : Γ.rot (k, true) = r) (hs : Γ.rot r = s) :
    aAtlas Γ [k] k * coord k = coord p.1 * coord r.1 + coord q.1 * coord s.1 := by
  subst hp hq hr hs
  exact aFlip_self_mul Γ k h coord (SubtractionFree.coord k).ne_zero

/-- Two flips at the same edge, one after the other, lead back to the same chart, after any
sequence of flips. -/
theorem aAtlas_flip_flip (w : List E) : aAtlas Γ (w ++ [k, k]) = aAtlas Γ w := by
  have h1 : w ++ [k, k] = (w ++ [k]) ++ [k] := by simp
  have h2 : flips Γ (w ++ [k]) = (flips Γ w).flip k := by simp [flips]
  have hv := fun e => subtractionFree_aAtlas Γ w e
  rw [h1, aAtlas_concat, aAtlas_concat, h2]
  exact aFlip_aFlip _ k _ (hv k).ne_zero
    ((((hv _).mul (hv _)).add ((hv _).mul (hv _))).ne_zero)

variable [Fintype E]

/-- The product of all the coordinates of the `X`-space is the same function in every chart. -/
theorem prod_xAtlas (w : List E) : ∏ e, xAtlas Γ w e = ∏ e, coord e := by
  have key : ∀ (Γ : TrivalentRibbonGraph E) (x : E → FractionRing (MvPolynomial E ℤ)),
      (∀ e, SubtractionFree (x e)) → ∏ e, xChart Γ x w e = ∏ e, x e := by
    induction w with
    | nil => exact fun Γ x _ => rfl
    | cons k w ih =>
      intro Γ x hx
      rw [xChart, ih (Γ.flip k) _ fun e => subtractionFree_xFlip Γ k hx e]
      exact prod_xFlip Γ k x (hx k).ne_zero (SubtractionFree.one.add (hx k)).ne_zero
  exact key Γ coord SubtractionFree.coord

/-- The coordinate systems of the trivalent ribbon graphs on the `A`-space and their images under
the involutions of the holes: the chart of the set `σ` of holes and of the flips of `w` is the
chart of `w` pulled back by the involution of `σ`. -/
noncomputable def extendedChart (c : Finset Γ.Hole × List E) (e : E) :
    FractionRing (MvPolynomial E ℤ) :=
  decorationInvolution Γ c.1 (aAtlas Γ c.2 e)

/-- The involution of a set of holes takes a coordinate of the chart of the graph to the rescaled
coordinate. -/
theorem decorationInvolution_coord (σ : Finset Γ.Hole) (e : E) :
    decorationInvolution Γ σ (coord e) = twist Γ σ coord e :=
  rescaleSubst_coord Γ σ e

/-- A chart pulled back by an involution is reached from the rescaled coordinates of the graph by
the flips of the chart. -/
theorem extendedChart_eq (c : Finset Γ.Hole × List E) :
    extendedChart Γ c = aChart Γ (twist Γ c.1 coord) c.2 := by
  funext e
  exact (map_aChart Γ (rescaleSubst Γ c.1) coord c.2 e).trans
    (by rw [funext (rescaleSubst_coord Γ c.1)])

/-- With no hole, the pulled-back charts are the charts of the ribbon graphs. -/
theorem extendedChart_empty (w : List E) : extendedChart Γ (∅, w) = aAtlas Γ w := by
  rw [extendedChart_eq, twist_empty]
  rfl

/-- The pulled-back chart for no hole and no flip is the chart of the graph itself. -/
theorem extendedChart_empty_nil : extendedChart Γ (∅, []) = coord :=
  extendedChart_empty Γ []

/-- The atlas of the `A`-space is positive: every coordinate of every chart is a rational
function without subtraction of the coordinates of the first chart. -/
theorem subtractionFree_extendedChart (c : Finset Γ.Hole × List E) (e : E) :
    SubtractionFree (extendedChart Γ c e) := by
  have key : ∀ (w : List E) (Γ : TrivalentRibbonGraph E) (a : E → FractionRing (MvPolynomial E ℤ)),
      (∀ e, SubtractionFree (a e)) → SubtractionFree (aChart Γ a w e) := by
    intro w
    induction w with
    | nil => exact fun Γ a h => h e
    | cons k w ih => exact fun Γ a h => ih (Γ.flip k) _ fun e => subtractionFree_aFlip Γ k h e
  rw [extendedChart_eq]
  exact key c.2 Γ _ (subtractionFree_twist Γ SubtractionFree.coord c.1)

/-- No coordinate of a chart of the `A`-space is zero. -/
theorem extendedChart_ne_zero (c : Finset Γ.Hole × List E) (e : E) : extendedChart Γ c e ≠ 0 :=
  (subtractionFree_extendedChart Γ c e).ne_zero

/-- The horocycle length of a hole is not zero as a function of the coordinates. -/
theorem horocycleLength_coord_ne_zero (p : Γ.Hole) :
    horocycleLength Γ (coord : E → FractionRing (MvPolynomial E ℤ)) p ≠ 0 :=
  (subtractionFree_horocycleLength Γ SubtractionFree.coord p).ne_zero

/-- The chart after one more flip is obtained from the chart before by the rule for the flip of
the graph that was reached. -/
theorem extendedChart_concat (σ : Finset Γ.Hole) (w : List E) :
    extendedChart Γ (σ, w ++ [k]) = aFlip (flips Γ w) k (extendedChart Γ (σ, w)) := by
  have key : ∀ (Γ : TrivalentRibbonGraph E) (a : E → FractionRing (MvPolynomial E ℤ)),
      aChart Γ a (w ++ [k]) = aFlip (flips Γ w) k (aChart Γ a w) := by
    induction w with
    | nil => exact fun Γ a => rfl
    | cons j w ih => exact fun Γ a => ih (Γ.flip j) (aFlip Γ j a)
  rw [extendedChart_eq, extendedChart_eq]
  exact key Γ _

/-- A flip changes the coordinate of the flipped edge only. -/
theorem extendedChart_concat_of_ne (σ : Finset Γ.Hole) (w : List E) (e : E) (he : e ≠ k) :
    extendedChart Γ (σ, w ++ [k]) e = extendedChart Γ (σ, w) e := by
  rw [extendedChart_concat, aFlip_of_ne _ _ _ _ he]

/-- Two flips at the same edge, one after the other, lead back to the same chart, after any
rescaling and any sequence of flips. -/
theorem extendedChart_flip_flip (σ : Finset Γ.Hole) (w : List E) :
    extendedChart Γ (σ, w ++ [k, k]) = extendedChart Γ (σ, w) := by
  have h1 : w ++ [k, k] = (w ++ [k]) ++ [k] := by simp
  have h2 : flips Γ (w ++ [k]) = (flips Γ w).flip k := by simp [flips]
  have hv := fun e => subtractionFree_extendedChart Γ (σ, w) e
  rw [h1, extendedChart_concat, extendedChart_concat, h2]
  exact aFlip_aFlip _ k _ (hv k).ne_zero
    ((((hv _).mul (hv _)).add ((hv _).mul (hv _))).ne_zero)

/-- The involution of a hole inverts the horocycle length of that hole and keeps the horocycle
lengths of the other holes: in the chart of the atlas of the `A`-space for the set `σ` of
holes, the horocycle lengths of the holes of `σ` are the inverses of those in the first chart. -/
theorem horocycleLength_extendedChart (σ : Finset Γ.Hole) (q : Γ.Hole) :
    horocycleLength Γ (extendedChart Γ (σ, [])) q =
      if q ∈ σ then (horocycleLength Γ coord q)⁻¹ else horocycleLength Γ coord q :=
  (extendedChart_eq Γ (σ, [])).symm ▸
    horocycleLength_twist Γ σ coord (fun p _ => horocycleLength_coord_ne_zero Γ p) q

/-- The involutions of the holes are involutions and commute: the rescaling at the holes of `τ`
takes the chart of the set `σ` of holes to the chart of the set of the holes that belong to
exactly one of `σ` and `τ`. -/
theorem twist_extendedChart (σ τ : Finset Γ.Hole) :
    twist Γ τ (extendedChart Γ (σ, [])) = extendedChart Γ (symmDiff τ σ, []) := by
  rw [extendedChart_eq, extendedChart_eq]
  exact twist_twist Γ τ σ coord (horocycleLength_coord_ne_zero Γ)

end Atlases

section FlipInvariance

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E)

variable {K : Type*} [Field K]

omit [DecidableEq E] in
/-- The Ptolemy relation at a corner of the quadrilateral that is cut by the old diagonal `k`:
the two terms of the triangles with sides `P, Q, k` and `R, S, k` add up to the term of the
triangle with sides `P, S` and the new diagonal `n / k`, where `n = P * R + Q * S`. -/
theorem ptolemy_corner_add (P Q R S k n : K) (hP : P ≠ 0) (hS : S ≠ 0) (hk : k ≠ 0)
    (e : n = P * R + Q * S) : Q / (P * k) + R / (k * S) = n / k / (P * S) := by
  subst e
  field_simp
  ring

omit [DecidableEq E] in
/-- The Ptolemy relation at a corner of the quadrilateral that is cut by the new diagonal
`n / k`, where `n = P * R + Q * S`: the term of the triangle with sides `P, Q, k` is the sum of
the two terms of the triangles with sides `Q, R` and `S, P` and the new diagonal. -/
theorem ptolemy_corner_split (P Q R S k n : K) (hP : P ≠ 0) (hQ : Q ≠ 0) (hk : k ≠ 0)
    (hn : n ≠ 0) (e : n = P * R + Q * S) :
    k / (Q * P) = R / (Q * (n / k)) + S / (n / k * P) := by
  field_simp
  exact e

/-- The corners of the quadrilateral of a flip. Let `d` be an oriented edge other than the
flipped edge `k`. The term of the corner after `d` in the horocycle length, together with the
term of the next corner when the face path runs along `k`, is the same before and after the
flip, by the Ptolemy relation. -/
theorem corner_flip (h : ¬ Γ.IsLoop k) (A : E → K) (hA : ∀ e, A e ≠ 0)
    (hk : aFlip Γ k A k ≠ 0) (d : E × Bool) (hd : d.1 ≠ k) :
    A (Γ.right d).1 / (A d.1 * A (Γ.left d).1) +
        (if (Γ.left d).1 = k ∧ ¬ Γ.IsLoop k then
          A (Γ.right (Γ.left d)).1 / (A (Γ.left d).1 * A (Γ.left (Γ.left d)).1) else 0) =
      aFlip Γ k A ((Γ.flip k).right d).1 /
          (aFlip Γ k A d.1 * aFlip Γ k A ((Γ.flip k).left d).1) +
        if ((Γ.flip k).left d).1 = k ∧ ¬ Γ.IsLoop k then
          aFlip Γ k A ((Γ.flip k).right ((Γ.flip k).left d)).1 /
            (aFlip Γ k A ((Γ.flip k).left d).1 *
              aFlip Γ k A ((Γ.flip k).left ((Γ.flip k).left d)).1)
        else 0 := by
  obtain ⟨hp, hq, hr, hs⟩ := fst_ne_of_not_isLoop Γ k h
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := flip_rot Γ k h
  obtain ⟨la, lb⟩ := left_ends Γ k
  obtain ⟨la', lb'⟩ := flip_left_ends Γ k h
  have hkk : aFlip Γ k A k = (A (Γ.rot (k, false)).1 * A (Γ.rot (k, true)).1 +
      A (Γ.rot (Γ.rot (k, false))).1 * A (Γ.rot (Γ.rot (k, true))).1) / A k := by
    simp [aFlip, h]
  have hne : ∀ e, e ≠ k → aFlip Γ k A e = A e := fun e he => aFlip_of_ne Γ k A e he
  have ra : Γ.right (k, false) = Γ.rot (k, true) := rfl
  have rb : Γ.right (k, true) = Γ.rot (k, false) := rfl
  have ra' : (Γ.flip k).right (k, false) = Γ.rot (Γ.rot (k, true)) := f4
  have rb' : (Γ.flip k).right (k, true) = Γ.rot (Γ.rot (k, false)) := f1
  rw [hkk] at hk
  have hn : A (Γ.rot (k, false)).1 * A (Γ.rot (k, true)).1 +
      A (Γ.rot (Γ.rot (k, false))).1 * A (Γ.rot (Γ.rot (k, true))).1 ≠ 0 := fun e =>
    hk (by rw [e, zero_div])
  rcases flip_left_cases Γ k h rfl rfl rfl rfl d with
    ⟨x, e, e'⟩ | ⟨x, e, e'⟩ | ⟨x, e, e'⟩ | ⟨x, e, e'⟩ | ⟨n1, n2, n3, n4⟩
  · have hd1 : d.1 = (Γ.rot (k, false)).1 := (congrArg Prod.fst x : (otherEnd d).1 = _)
    have r1 : Γ.right d = Γ.rot (Γ.rot (k, false)) := congrArg Γ.rot x
    have r1' : (Γ.flip k).right d = (k, true) := (congrArg (Γ.flip k).rot x).trans f6
    rw [r1, r1', e, e', hd1, if_pos ⟨rfl, h⟩, if_neg (fun h' => hs h'.1), la, ra, hkk,
      hne _ hp, hne _ hs, add_zero]
    exact ptolemy_corner_add _ _ _ _ _ _ (hA _) (hA _) (hA _) rfl
  · have hd1 : d.1 = (Γ.rot (Γ.rot (k, false))).1 := (congrArg Prod.fst x : (otherEnd d).1 = _)
    have r1 : Γ.right d = (k, false) := (congrArg Γ.rot x).trans (Γ.rot_rot_rot _)
    have r1' : (Γ.flip k).right d = Γ.rot (k, true) := (congrArg (Γ.flip k).rot x).trans f2
    rw [r1, r1', e, e', hd1, if_neg (fun h' => hp h'.1), if_pos ⟨rfl, h⟩, la', ra', hkk,
      hne _ hp, hne _ hq, hne _ hr, hne _ hs, add_zero]
    exact ptolemy_corner_split _ _ _ _ _ _ (hA _) (hA _) (hA _) hn rfl
  · have hd1 : d.1 = (Γ.rot (k, true)).1 := (congrArg Prod.fst x : (otherEnd d).1 = _)
    have r1 : Γ.right d = Γ.rot (Γ.rot (k, true)) := congrArg Γ.rot x
    have r1' : (Γ.flip k).right d = (k, false) := (congrArg (Γ.flip k).rot x).trans f3
    rw [r1, r1', e, e', hd1, if_pos ⟨rfl, h⟩, if_neg (fun h' => hq h'.1), lb, rb, hkk,
      hne _ hr, hne _ hq, add_zero]
    exact ptolemy_corner_add _ _ _ _ _ _ (hA _) (hA _) (hA _) (by ring)
  · have hd1 : d.1 = (Γ.rot (Γ.rot (k, true))).1 := (congrArg Prod.fst x : (otherEnd d).1 = _)
    have r1 : Γ.right d = (k, true) := (congrArg Γ.rot x).trans (Γ.rot_rot_rot _)
    have r1' : (Γ.flip k).right d = Γ.rot (k, false) := (congrArg (Γ.flip k).rot x).trans f5
    rw [r1, r1', e, e', hd1, if_neg (fun h' => hr h'.1), if_pos ⟨rfl, h⟩, lb', rb', hkk,
      hne _ hp, hne _ hq, hne _ hr, hne _ hs, add_zero]
    exact ptolemy_corner_split _ _ _ _ _ _ (hA _) (hA _) (hA _) hn (by ring)
  · obtain ⟨e', e, er', er⟩ := flip_left_of_ne Γ k d hd n1 n2 n3 n4
    rw [er', e', if_neg (fun h' => e h'.1), if_neg (fun h' => e h'.1), hne _ er, hne _ hd,
      hne _ e]

variable [Fintype E]

/-- The horocycle length of a hole does not depend on the triangulation: it is the same function
of the coordinates of the chart before a flip and of the coordinates of the chart after it. -/
theorem horocycleLength_flipHole (A : E → K) (hA : ∀ e, A e ≠ 0) (hk : aFlip Γ k A k ≠ 0)
    (p : Γ.Hole) :
    horocycleLength (Γ.flip k) (aFlip Γ k A) (flipHole Γ k p) = horocycleLength Γ A p := by
  refine sum_cycle_eq_of_return (dσ := inferInstanceAs (DecidableEq Γ.Hole))
    (dτ := inferInstanceAs (DecidableEq (Γ.flip k).Hole))
    Γ.left (Γ.flip k).left (fun d => d.1 = k ∧ ¬ Γ.IsLoop k) _ _ _
    (fun d => A (Γ.right d).1 / (A d.1 * A (Γ.left d).1))
    (fun d => aFlip Γ k A ((Γ.flip k).right d).1 /
      (aFlip Γ k A d.1 * aFlip Γ k A ((Γ.flip k).left d).1)) ?_ p
  intro d hd
  by_cases h : Γ.IsLoop k
  · rw [if_neg fun h' => h'.2 h, if_neg fun h' => h'.2 h, flip_of_isLoop Γ k h,
      aFlip_of_isLoop Γ k h]
  · exact corner_flip Γ k h A hA hk d fun e => hd ⟨e, h⟩

/-- The horocycle length of the hole on the left of an oriented edge other than the flipped one
is the same before and after the flip. -/
theorem horocycleLength_flip (A : E → K) (hA : ∀ e, A e ≠ 0) (hk : aFlip Γ k A k ≠ 0)
    (d : E × Bool) (hd : d.1 ≠ k) :
    horocycleLength (Γ.flip k) (aFlip Γ k A) ((Γ.flip k).hole d) =
      horocycleLength Γ A (Γ.hole d) := by
  rw [← flipHole_hole Γ k d hd, horocycleLength_flipHole Γ k A hA hk]

/-- The holes of the graph reached by a sequence of flips are the holes of the graph: the
correspondences of the single flips, one after the other. -/
def flipsHole : (Γ : TrivalentRibbonGraph E) → (w : List E) → Γ.Hole ≃ (flips Γ w).Hole
  | _, [] => Equiv.refl _
  | Γ, k :: w => (flipHole Γ k).trans (flipsHole (Γ.flip k) w)

/-- The horocycle length of a hole is the same function in all the charts joined by flips:
after any sequence of flips, the horocycle length in the coordinates of the chart reached is the
horocycle length in the coordinates of the first chart. -/
theorem horocycleLength_aChart (A : E → FractionRing (MvPolynomial E ℤ))
    (hA : ∀ e, SubtractionFree (A e)) (w : List E) (p : Γ.Hole) :
    horocycleLength (flips Γ w) (aChart Γ A w) (flipsHole Γ w p) = horocycleLength Γ A p := by
  induction w generalizing Γ A with
  | nil => rfl
  | cons k w ih =>
    have h := ih (Γ.flip k) (aFlip Γ k A) (fun e => subtractionFree_aFlip Γ k hA e)
      (flipHole Γ k p)
    exact h.trans (horocycleLength_flipHole Γ k A (fun e => (hA e).ne_zero)
      (subtractionFree_aFlip Γ k hA k).ne_zero p)

/-- The horocycle length does not depend on the triangulation. In the chart of the atlas of the
`A`-space for the set `σ` of holes and any sequence of flips, the horocycle length of a hole,
computed on the graph reached by the flips, is the horocycle length in the first chart, and its
inverse for the holes of `σ`. -/
theorem horocycleLength_extendedChart_flips (σ : Finset Γ.Hole) (w : List E) (p : Γ.Hole) :
    horocycleLength (flips Γ w) (extendedChart Γ (σ, w)) (flipsHole Γ w p) =
      if p ∈ σ then (horocycleLength Γ coord p)⁻¹ else horocycleLength Γ coord p := by
  rw [extendedChart_eq, horocycleLength_aChart Γ _
    (fun e => subtractionFree_twist Γ SubtractionFree.coord σ e) w p]
  exact horocycleLength_twist Γ σ coord (fun p _ => horocycleLength_coord_ne_zero Γ p) p

/-- The horocycle length of a hole is the same function in every chart of the atlas of the
`A`-space. -/
theorem horocycleLength_aAtlas_flips (w : List E) (p : Γ.Hole) :
    horocycleLength (flips Γ w) (aAtlas Γ w) (flipsHole Γ w p) = horocycleLength Γ coord p :=
  horocycleLength_aChart Γ coord SubtractionFree.coord w p

/-- The horocycle length of the hole on the left of an oriented edge is the same function in
the first chart of the atlas of the `A`-space and in the chart after the flip of another
edge. -/
theorem horocycleLength_aAtlas_flip (d : E × Bool) (hd : d.1 ≠ k) :
    horocycleLength (Γ.flip k) (aAtlas Γ [k]) ((Γ.flip k).hole d) =
      horocycleLength Γ coord (Γ.hole d) := by
  rw [← horocycleLength_aAtlas_flips Γ [k] (Γ.hole d), ← flipHole_hole Γ k d hd]
  rfl

end FlipInvariance

section Projection

variable {E : Type*} (Γ : TrivalentRibbonGraph E)

variable {K : Type*} [Field K]

/-- The projection of the `A`-space to the `X`-space in the chart of `Γ`, in the form of the
formula (9.6) of the source, for the coordinates of p.12: the `X`-coordinate of an edge is the
product of the `A`-coordinates of the two edges whose ends follow the two ends of the edge
counterclockwise, divided by the product of the `A`-coordinates of the two edges whose ends precede
them. -/
def toX (a : E → K) : E → K := fun e =>
  a (Γ.rot (e, false)).1 * a (Γ.rot (e, true)).1 /
    (a (Γ.rot (Γ.rot (e, false))).1 * a (Γ.rot (Γ.rot (e, true))).1)

/-- The projection of an edge is the product of the quotients at its two ends. -/
theorem toX_apply (a : E → K) (e : E) :
    toX Γ a e = a (Γ.rot (e, false)).1 / a (Γ.rot (Γ.rot (e, false))).1 *
      (a (Γ.rot (e, true)).1 / a (Γ.rot (Γ.rot (e, true))).1) :=
  (div_mul_div_comm _ _ _ _).symm

/-- The product of all the `X`-coordinates of a point of the image of the `A`-space is one. -/
theorem prod_toX [Fintype E] (a : E → K) (ha : ∀ e, a e ≠ 0) : ∏ e, toX Γ a e = 1 := by
  have key : ∀ g : Equiv.Perm (E × Bool), ∏ e, a (g (e, false)).1 * a (g (e, true)).1 =
      ∏ e, a e * a e := by
    intro g
    have h1 : ∏ d : E × Bool, a (g d).1 = ∏ d : E × Bool, a d.1 :=
      Equiv.prod_comp g fun d => a d.1
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type] at h1
    simp only [Fintype.prod_bool] at h1
    simp only [mul_comm (a (g (_, false)).1)]
    exact h1
  have h0 : ∏ e, a e * a e ≠ 0 := Finset.prod_ne_zero_iff.2 fun e _ => mul_ne_zero (ha e) (ha e)
  have h2 := key (Γ.rot * Γ.rot)
  simp only [Equiv.Perm.coe_mul, Function.comp_apply] at h2
  simp only [toX, Finset.prod_div_distrib]
  rw [key Γ.rot, h2, div_self h0]

variable [DecidableEq E] (k : E)

omit [DecidableEq E] in
/-- The quotient at an edge end that follows an end of the flipped edge: here `P, Q` and `R, S`
are the coordinates of the edges around the two ends of the flipped edge with coordinate `k`. -/
theorem ratio_follow (P Q R S k : K) (hQ : Q ≠ 0) (hS : S ≠ 0) (hk : k ≠ 0) :
    (P * R + Q * S) / k / S = Q / k * (1 + P * R / (Q * S)) := by
  field_simp
  ring

omit [DecidableEq E] in
/-- The quotient at an edge end that precedes an end of the flipped edge. -/
theorem ratio_precede (P Q R S k : K) (hP : P ≠ 0) (hR : R ≠ 0) (hk : k ≠ 0) :
    R / ((P * R + Q * S) / k) = k / P * (1 + (P * R / (Q * S))⁻¹)⁻¹ := by
  have e : (1 + (P * R / (Q * S))⁻¹)⁻¹ = P * R / (P * R + Q * S) := by
    rw [inv_div, add_comm, div_add_one (mul_ne_zero hP hR), inv_div, add_comm]
  rw [e]
  field_simp

/-- An edge end is one of the two ends of its edge. -/
theorem ite_ends_mul (x : E × Bool) (e : E) (v : K) :
    (if (e, false) = x then v else 1) * (if (e, true) = x then v else 1) =
      if x.1 = e then v else 1 := by
  obtain ⟨e', b⟩ := x
  by_cases he : e' = e
  · subst he
    cases b <;> simp
  · have h1 : ((e, false) : E × Bool) ≠ (e', b) := fun h => he (congrArg Prod.fst h).symm
    have h2 : ((e, true) : E × Bool) ≠ (e', b) := fun h => he (congrArg Prod.fst h).symm
    rw [if_neg h1, if_neg h2, if_neg he, one_mul]

/-- The quotient of the `A`-coordinates at an end of an edge other than the flipped one, before
and after the flip: it gets the factor `1 + X` at the two ends that follow an end of the flipped
edge, the factor `(1 + X⁻¹)⁻¹` at the two ends that precede one, and does not change
elsewhere, where `X` is the projection of the flipped edge. -/
theorem end_ratio_flip (h : ¬ Γ.IsLoop k) (a : E → K) (ha : ∀ e, a e ≠ 0) (d : E × Bool)
    (hd : d.1 ≠ k) :
    aFlip Γ k a ((Γ.flip k).rot d).1 / aFlip Γ k a ((Γ.flip k).rot ((Γ.flip k).rot d)).1 =
      a (Γ.rot d).1 / a (Γ.rot (Γ.rot d)).1 *
        ((if d = Γ.rot (k, false) then 1 + toX Γ a k else 1) *
          (if d = Γ.rot (k, true) then 1 + toX Γ a k else 1)) *
        ((if d = Γ.rot (Γ.rot (k, false)) then (1 + (toX Γ a k)⁻¹)⁻¹ else 1) *
          (if d = Γ.rot (Γ.rot (k, true)) then (1 + (toX Γ a k)⁻¹)⁻¹ else 1)) := by
  obtain ⟨⟨hpq, hpr, hps, hqr, hqs, hrs⟩, -, -⟩ := ends_ne Γ k h
  obtain ⟨hp, hq, hr, hs⟩ := fst_ne_of_not_isLoop Γ k h
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := flip_rot Γ k h
  have hkk : aFlip Γ k a k = (a (Γ.rot (k, false)).1 * a (Γ.rot (k, true)).1 +
      a (Γ.rot (Γ.rot (k, false))).1 * a (Γ.rot (Γ.rot (k, true))).1) / a k := by
    simp [aFlip, h]
  have hne : ∀ e, e ≠ k → aFlip Γ k a e = a e := fun e he => aFlip_of_ne Γ k a e he
  have hda : d ≠ (k, false) := fun e => hd (congrArg Prod.fst e)
  have hdb : d ≠ (k, true) := fun e => hd (congrArg Prod.fst e)
  have hX : toX Γ a k = a (Γ.rot (k, false)).1 * a (Γ.rot (k, true)).1 /
      (a (Γ.rot (Γ.rot (k, false))).1 * a (Γ.rot (Γ.rot (k, true))).1) := rfl
  by_cases e1 : d = Γ.rot (k, false)
  · subst e1
    rw [if_pos rfl, if_neg hpr, if_neg hpq, if_neg hps, f6, f4, Γ.rot_rot_rot, hkk, hne _ hs, hX,
      mul_one, mul_one, mul_one]
    exact ratio_follow _ _ _ _ _ (ha _) (ha _) (ha _)
  by_cases e2 : d = Γ.rot (Γ.rot (k, false))
  · subst e2
    rw [if_neg hpq.symm, if_neg hqr, if_pos rfl, if_neg hqs, f2, f3, Γ.rot_rot_rot, hkk,
      hne _ hr, hX, mul_one, mul_one, mul_one]
    exact ratio_precede _ _ _ _ _ (ha _) (ha _) (ha _)
  by_cases e3 : d = Γ.rot (k, true)
  · subst e3
    rw [if_neg hpr.symm, if_pos rfl, if_neg hqr.symm, if_neg hrs, f3, f1, Γ.rot_rot_rot, hkk,
      hne _ hq, hX, one_mul, mul_one, mul_one]
    rw [mul_comm (a (Γ.rot (Γ.rot (k, false))).1) (a (Γ.rot (Γ.rot (k, true))).1)]
    exact ratio_follow _ _ _ _ _ (ha _) (ha _) (ha _)
  by_cases e4 : d = Γ.rot (Γ.rot (k, true))
  · subst e4
    rw [if_neg hps.symm, if_neg hrs.symm, if_neg hqs.symm, if_pos rfl, f5, f6, Γ.rot_rot_rot,
      hkk, hne _ hp, hX, mul_one, mul_one, one_mul]
    rw [mul_comm (a (Γ.rot (k, false)).1) (a (Γ.rot (k, true)).1),
      mul_comm (a (Γ.rot (Γ.rot (k, false))).1) (a (Γ.rot (Γ.rot (k, true))).1)]
    exact ratio_precede _ _ _ _ _ (ha _) (ha _) (ha _)
  have r1 : (Γ.flip k).rot d = Γ.rot d := flip_rot_of_ne Γ k d hda hdb e1 e2 e3 e4
  have r2 : (Γ.flip k).rot (Γ.rot d) = Γ.rot (Γ.rot d) :=
    flip_rot_of_ne Γ k _ (fun e => e2 (by rw [← Γ.rot_rot_rot d, e]))
      (fun e => e4 (by rw [← Γ.rot_rot_rot d, e])) (fun e => hda (Γ.rot.injective e))
      (fun e => e1 (Γ.rot.injective e)) (fun e => hdb (Γ.rot.injective e))
      (fun e => e3 (Γ.rot.injective e))
  have n1 : (Γ.rot d).1 ≠ k := fst_ne_of_ne k _ (fun e => e2 (by rw [← Γ.rot_rot_rot d, e]))
    (fun e => e4 (by rw [← Γ.rot_rot_rot d, e]))
  have n2 : (Γ.rot (Γ.rot d)).1 ≠ k := fst_ne_of_ne k _
    (fun e => e1 (by rw [← Γ.rot_rot_rot d, e])) (fun e => e3 (by rw [← Γ.rot_rot_rot d, e]))
  rw [r1, r2, hne _ n1, hne _ n2, if_neg e1, if_neg e2, if_neg e3, if_neg e4, mul_one, mul_one,
    mul_one]

/-- The flips of the `A`-space cover the flips of the `X`-space: the projection of the flipped
`A`-coordinates is obtained from the projection of the `A`-coordinates by the rule for the flip
of the `X`-coordinates. -/
theorem toX_aFlip (a : E → K) (ha : ∀ e, a e ≠ 0) :
    toX (Γ.flip k) (aFlip Γ k a) = xFlip Γ k (toX Γ a) := by
  by_cases h : Γ.IsLoop k
  · rw [flip_of_isLoop Γ k h, aFlip_of_isLoop Γ k h, xFlip_of_isLoop Γ k h]
  obtain ⟨hp, hq, hr, hs⟩ := fst_ne_of_not_isLoop Γ k h
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := flip_rot Γ k h
  have hne : ∀ e, e ≠ k → aFlip Γ k a e = a e := fun e he => aFlip_of_ne Γ k a e he
  funext e
  by_cases he : e = k
  · subst he
    rw [xFlip_self Γ e h]
    show aFlip Γ e a ((Γ.flip e).rot (e, false)).1 * aFlip Γ e a ((Γ.flip e).rot (e, true)).1 /
        (aFlip Γ e a ((Γ.flip e).rot ((Γ.flip e).rot (e, false))).1 *
          aFlip Γ e a ((Γ.flip e).rot ((Γ.flip e).rot (e, true))).1) = (toX Γ a e)⁻¹
    rw [f1, f2, f4, f5, hne _ hp, hne _ hq, hne _ hr, hne _ hs, toX, inv_div,
      mul_comm (a (Γ.rot (e, false)).1)]
  · have e1 : xFlip Γ k (toX Γ a) e = toX Γ a e *
        ((if (Γ.rot (k, false)).1 = e then 1 + toX Γ a k else 1) *
          (if (Γ.rot (k, true)).1 = e then 1 + toX Γ a k else 1)) *
        ((if (Γ.rot (Γ.rot (k, false))).1 = e then (1 + (toX Γ a k)⁻¹)⁻¹ else 1) *
          (if (Γ.rot (Γ.rot (k, true))).1 = e then (1 + (toX Γ a k)⁻¹)⁻¹ else 1)) := by
      rw [xFlip, if_neg h]
      simp only [if_neg he]
    rw [e1, toX_apply, end_ratio_flip Γ k h a ha (e, false) he,
      end_ratio_flip Γ k h a ha (e, true) he, toX_apply Γ a e, ← ite_ends_mul (Γ.rot (k, false)),
      ← ite_ends_mul (Γ.rot (k, true)), ← ite_ends_mul (Γ.rot (Γ.rot (k, false))),
      ← ite_ends_mul (Γ.rot (Γ.rot (k, true)))]
    ring

/-- The charts of the `A`-space joined by flips project to the charts of the `X`-space joined
by the same flips. -/
theorem toX_aChart (a : E → FractionRing (MvPolynomial E ℤ)) (ha : ∀ e, SubtractionFree (a e))
    (w : List E) : toX (flips Γ w) (aChart Γ a w) = xChart Γ (toX Γ a) w := by
  induction w generalizing Γ a with
  | nil => rfl
  | cons k w ih =>
    have h := ih (Γ.flip k) (aFlip Γ k a) fun e => subtractionFree_aFlip Γ k ha e
    rw [toX_aFlip Γ k a fun e => (ha e).ne_zero] at h
    exact h

omit [DecidableEq E] in
/-- The hole on the other side of the edge end that follows the oriented edge `d`
counterclockwise is the hole on the left of `d`. -/
theorem hole_otherEnd_rot (d : E × Bool) : Γ.hole (otherEnd (Γ.rot d)) = Γ.hole d := by
  have h : Γ.left (otherEnd (Γ.rot d)) = d :=
    (left_eq_iff Γ _ _).2 (otherEnd_otherEnd _).symm
  rw [← hole_left, h]

variable [Fintype E]

/-- The involutions of the holes act trivially on the image of the `A`-space in the `X`-space:
rescaling the decorations at some holes by their horocycle lengths does not change the
projection. -/
theorem toX_twist (σ : Finset Γ.Hole) (a : E → K) (hσ : ∀ p ∈ σ, horocycleLength Γ a p ≠ 0) :
    toX Γ (twist Γ σ a) = toX Γ a := by
  obtain ⟨f, hf⟩ : ∃ f : Γ.Hole → K, ∀ h, f h = if h ∈ σ then horocycleLength Γ a h else 1 :=
    ⟨_, fun _ => rfl⟩
  have hf0 : ∀ h : Γ.Hole, f h ≠ 0 := by
    intro h
    rw [hf]
    split_ifs with hh
    · exact hσ h hh
    · exact one_ne_zero
  have tw : ∀ d : E × Bool, twist Γ σ a d.1 = a d.1 * f (Γ.hole d) * f (Γ.hole (otherEnd d)) := by
    intro d
    rw [twist_fst, hf, hf]
  funext e
  have h2 : Γ.hole (otherEnd (Γ.rot (e, false))) = Γ.hole (Γ.rot (Γ.rot (e, true))) := by
    rw [hole_otherEnd_rot, ← (left_ends Γ e).1, hole_left]
  have h4 : Γ.hole (otherEnd (Γ.rot (e, true))) = Γ.hole (Γ.rot (Γ.rot (e, false))) := by
    rw [hole_otherEnd_rot, ← (left_ends Γ e).2, hole_left]
  have hG : f (Γ.hole (Γ.rot (e, false))) * f (Γ.hole (Γ.rot (Γ.rot (e, false)))) *
      (f (Γ.hole (Γ.rot (e, true))) * f (Γ.hole (Γ.rot (Γ.rot (e, true))))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hf0 _) (hf0 _)) (mul_ne_zero (hf0 _) (hf0 _))
  rw [toX, toX, tw, tw, tw, tw, hole_otherEnd_rot Γ (Γ.rot (e, false)),
    hole_otherEnd_rot Γ (Γ.rot (e, true)), h2, h4]
  conv_rhs => rw [← mul_div_mul_right _ _ hG]
  congr 1 <;> ring

/-- The projections of all the charts of the atlas of the `A`-space, for every set of holes and
every sequence of flips, are the charts of the `X`-space reached by the same flips from the
projection of the first chart. -/
theorem toX_extendedChart (σ : Finset Γ.Hole) (w : List E) :
    toX (flips Γ w) (extendedChart Γ (σ, w)) = xChart Γ (toX Γ coord) w := by
  have h := toX_aChart Γ (twist Γ σ coord)
    (fun e => subtractionFree_twist Γ SubtractionFree.coord σ e) w
  rw [toX_twist Γ σ coord fun p _ => horocycleLength_coord_ne_zero Γ p] at h
  rw [extendedChart_eq]
  exact h

/-- The projection carries the atlas of the `A`-space to that of the `X`-space: every chart of a
ribbon graph to the chart of the same graph, read at the projection of the first chart. -/
theorem toX_aAtlas (w : List E) : toX (flips Γ w) (aAtlas Γ w) = xChart Γ (toX Γ coord) w := by
  rw [← extendedChart_empty]
  exact toX_extendedChart Γ ∅ w

end Projection

section Exchange

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E)

variable {K : Type*} [Field K]

/-- The exchange matrix of the graph `Γ`, the matrix `ε` of p.169 of the source: the entry at the
edges `i` and `j` is the number of the ends of `i` that are followed counterclockwise by an end of
`j`, minus the number of the ends of `i` that follow an end of `j`. -/
def exchange (i j : E) : ℤ :=
  ∑ b : Bool, ((if (Γ.rot (i, b)).1 = j then 1 else 0) -
    (if (Γ.rot (Γ.rot (i, b))).1 = j then 1 else 0))

/-- An edge end is an end of the edge `j` when it is one of the two ends of `j`. -/
theorem ite_fst_eq (x : E × Bool) (j : E) :
    (if x.1 = j then (1 : ℤ) else 0) =
      (if x = (j, false) then 1 else 0) + (if x = (j, true) then 1 else 0) := by
  obtain ⟨e, b⟩ := x
  by_cases he : e = j
  · subst he
    cases b <;> simp
  · simp [he]

/-- The ends of `i` that follow an end of `j` are as many as the ends of `j` that are followed
by an end of `i`. -/
theorem sum_rot_rot_fst (i j : E) :
    ∑ b : Bool, (if (Γ.rot (Γ.rot (i, b))).1 = j then (1 : ℤ) else 0) =
      ∑ b : Bool, if (Γ.rot (j, b)).1 = i then 1 else 0 := by
  have key : ∀ b b' : Bool, Γ.rot (Γ.rot (i, b)) = (j, b') ↔ Γ.rot (j, b') = (i, b) := by
    intro b b'
    constructor
    · intro h
      rw [← h, Γ.rot_rot_rot]
    · intro h
      rw [← h, Γ.rot_rot_rot]
  simp only [ite_fst_eq, Fintype.sum_bool, key]
  ring

/-- The exchange matrix is skew-symmetric. -/
theorem exchange_antisymm (i j : E) : exchange Γ j i = -exchange Γ i j := by
  simp only [exchange, Finset.sum_sub_distrib, sum_rot_rot_fst]
  ring

/-- The formula (9.6) of the source, for the coordinates of p.12 and the matrix of p.169: the
projection of the `A`-space to the `X`-space is the monomial map whose exponents are the entries of
the exchange matrix. -/
theorem toX_eq_prod [Fintype E] (a : E → K) (ha : ∀ e, a e ≠ 0) (i : E) :
    toX Γ a i = ∏ j, a j ^ exchange Γ i j := by
  have h1 : ∀ (x : E × Bool) (j : E), a j ^ (if x.1 = j then (1 : ℤ) else 0) =
      if x.1 = j then a j else 1 := by
    intro x j
    split_ifs
    · rw [zpow_one]
    · rw [zpow_zero]
  have h2 : ∀ j, a j ^ exchange Γ i j =
      (if (Γ.rot (i, false)).1 = j then a j else 1) *
        (if (Γ.rot (i, true)).1 = j then a j else 1) /
      ((if (Γ.rot (Γ.rot (i, false))).1 = j then a j else 1) *
        (if (Γ.rot (Γ.rot (i, true))).1 = j then a j else 1)) := by
    intro j
    rw [← h1, ← h1, ← h1, ← h1, ← zpow_add₀ (ha j), ← zpow_add₀ (ha j), ← zpow_sub₀ (ha j)]
    congr 1
    simp only [exchange, Fintype.sum_bool]
    ring
  simp only [h2, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq,
    Finset.mem_univ, if_true]
  rfl

variable (k : E)

/-- The row of the exchange matrix at the edge `k`, with the ends `(k, false), p, q` and
`(k, true), r, s` at its two vertices: the edges of `p` and `r` count positively, those of `q`
and `s` negatively. -/
theorem exchange_apply (j : E) :
    exchange Γ k j =
      ((if (Γ.rot (k, false)).1 = j then 1 else 0) + (if (Γ.rot (k, true)).1 = j then 1 else 0)) -
        ((if (Γ.rot (Γ.rot (k, false))).1 = j then 1 else 0) +
          (if (Γ.rot (Γ.rot (k, true))).1 = j then 1 else 0)) := by
  simp only [exchange, Fintype.sum_bool]
  ring

omit [DecidableEq E] in
/-- When no edge has both an end that follows an end of `k` and an end that precedes an end of
`k`, every edge is of one of the two kinds only. -/
theorem ends_cases
    (hd : (Γ.rot (k, false)).1 ≠ (Γ.rot (Γ.rot (k, false))).1 ∧
      (Γ.rot (k, false)).1 ≠ (Γ.rot (Γ.rot (k, true))).1 ∧
      (Γ.rot (k, true)).1 ≠ (Γ.rot (Γ.rot (k, false))).1 ∧
      (Γ.rot (k, true)).1 ≠ (Γ.rot (Γ.rot (k, true))).1) (j : E) :
    ((Γ.rot (Γ.rot (k, false))).1 ≠ j ∧ (Γ.rot (Γ.rot (k, true))).1 ≠ j) ∨
      ((Γ.rot (k, false)).1 ≠ j ∧ (Γ.rot (k, true)).1 ≠ j) := by
  by_cases c3 : (Γ.rot (Γ.rot (k, false))).1 = j
  · exact Or.inr ⟨fun c => hd.1 (c.trans c3.symm), fun c => hd.2.2.1 (c.trans c3.symm)⟩
  by_cases c4 : (Γ.rot (Γ.rot (k, true))).1 = j
  · exact Or.inr ⟨fun c => hd.2.1 (c.trans c4.symm), fun c => hd.2.2.2 (c.trans c4.symm)⟩
  exact Or.inl ⟨c3, c4⟩

/-- The formula (10.3) of the source for the mutation of the coordinate of the flipped edge,
with the exchange matrix: it holds when no edge has both an end that follows an end of `k` and
an end that precedes an end of `k`. -/
theorem aFlip_self_mul_exchange [Fintype E] (h : ¬ Γ.IsLoop k)
    (hd : (Γ.rot (k, false)).1 ≠ (Γ.rot (Γ.rot (k, false))).1 ∧
      (Γ.rot (k, false)).1 ≠ (Γ.rot (Γ.rot (k, true))).1 ∧
      (Γ.rot (k, true)).1 ≠ (Γ.rot (Γ.rot (k, false))).1 ∧
      (Γ.rot (k, true)).1 ≠ (Γ.rot (Γ.rot (k, true))).1) (a : E → K) (hk : a k ≠ 0) :
    aFlip Γ k a k * a k =
      ∏ j, a j ^ (exchange Γ k j).toNat + ∏ j, a j ^ (-exchange Γ k j).toNat := by
  have h1 : ∀ j, a j ^ (exchange Γ k j).toNat =
      (if (Γ.rot (k, false)).1 = j then a j else 1) *
        (if (Γ.rot (k, true)).1 = j then a j else 1) := by
    intro j
    rw [exchange_apply]
    rcases ends_cases Γ k hd j with ⟨c3, c4⟩ | ⟨c1, c2⟩
    · by_cases c1 : (Γ.rot (k, false)).1 = j <;> by_cases c2 : (Γ.rot (k, true)).1 = j <;>
        simp [c1, c2, c3, c4, sq]
    · by_cases c3 : (Γ.rot (Γ.rot (k, false))).1 = j <;>
        by_cases c4 : (Γ.rot (Γ.rot (k, true))).1 = j <;> simp [c1, c2, c3, c4]
  have h2 : ∀ j, a j ^ (-exchange Γ k j).toNat =
      (if (Γ.rot (Γ.rot (k, false))).1 = j then a j else 1) *
        (if (Γ.rot (Γ.rot (k, true))).1 = j then a j else 1) := by
    intro j
    rw [exchange_apply]
    rcases ends_cases Γ k hd j with ⟨c3, c4⟩ | ⟨c1, c2⟩
    · by_cases c1 : (Γ.rot (k, false)).1 = j <;> by_cases c2 : (Γ.rot (k, true)).1 = j <;>
        simp [c1, c2, c3, c4]
    · by_cases c3 : (Γ.rot (Γ.rot (k, false))).1 = j <;>
        by_cases c4 : (Γ.rot (Γ.rot (k, true))).1 = j <;> simp [c1, c2, c3, c4, sq]
  simp only [h1, h2, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ, if_true]
  exact aFlip_self_mul Γ k h a hk

/-- The formula (10.2) of the source for the mutation of the `X`-coordinates, with the exchange
matrix: it holds when no edge has both an end that follows an end of `k` and an end that
precedes an end of `k`. -/
theorem xFlip_exchange (h : ¬ Γ.IsLoop k)
    (hd : (Γ.rot (k, false)).1 ≠ (Γ.rot (Γ.rot (k, false))).1 ∧
      (Γ.rot (k, false)).1 ≠ (Γ.rot (Γ.rot (k, true))).1 ∧
      (Γ.rot (k, true)).1 ≠ (Γ.rot (Γ.rot (k, false))).1 ∧
      (Γ.rot (k, true)).1 ≠ (Γ.rot (Γ.rot (k, true))).1) (x : E → K) (i : E) (hi : i ≠ k) :
    xFlip Γ k x i = x i *
      if exchange Γ i k ≤ 0 then (1 + x k) ^ (-exchange Γ i k)
      else (1 + (x k)⁻¹) ^ (-exchange Γ i k) := by
  have e1 : xFlip Γ k x i = x i *
      ((if (Γ.rot (k, false)).1 = i then 1 + x k else 1) *
        (if (Γ.rot (k, true)).1 = i then 1 + x k else 1)) *
      ((if (Γ.rot (Γ.rot (k, false))).1 = i then (1 + (x k)⁻¹)⁻¹ else 1) *
        (if (Γ.rot (Γ.rot (k, true))).1 = i then (1 + (x k)⁻¹)⁻¹ else 1)) := by
    rw [xFlip, if_neg h]
    simp only [if_neg hi]
  rw [e1, exchange_antisymm Γ k i, exchange_apply]
  rcases ends_cases Γ k hd i with ⟨c3, c4⟩ | ⟨c1, c2⟩
  · by_cases c1 : (Γ.rot (k, false)).1 = i <;> by_cases c2 : (Γ.rot (k, true)).1 = i <;>
      simp [c1, c2, c3, c4, sq]
  · by_cases c3 : (Γ.rot (Γ.rot (k, false))).1 = i <;>
      by_cases c4 : (Γ.rot (Γ.rot (k, true))).1 = i <;> simp [c1, c2, c3, c4, sq]

omit [DecidableEq E] in
/-- An edge end is an end of the edge of the end `d` when it is `d` or the other end. -/
theorem fst_eq_fst_iff (a d : E × Bool) : a.1 = d.1 ↔ a = d ∨ a = otherEnd d := by
  obtain ⟨e, b⟩ := a
  obtain ⟨e', b'⟩ := d
  cases b <;> cases b' <;> simp [otherEnd]

omit [DecidableEq E] in
/-- The tests of the rule of a flip at an edge whose end `d` comes just after an end of the
flipped edge `k` and whose other end comes just before an end of `k`: the edge has one end
among the two that follow the ends of `k` and one among the two that precede them. -/
theorem ends_of_follow_of_precede (h : ¬ Γ.IsLoop k) {d : E × Bool}
    (hf : d = Γ.rot (k, false) ∨ d = Γ.rot (k, true))
    (hp : otherEnd d = Γ.rot (Γ.rot (k, false)) ∨ otherEnd d = Γ.rot (Γ.rot (k, true))) :
    (((Γ.rot (k, false)).1 = d.1 ∧ (Γ.rot (k, true)).1 ≠ d.1) ∨
        ((Γ.rot (k, false)).1 ≠ d.1 ∧ (Γ.rot (k, true)).1 = d.1)) ∧
      (((Γ.rot (Γ.rot (k, false))).1 = d.1 ∧ (Γ.rot (Γ.rot (k, true))).1 ≠ d.1) ∨
        ((Γ.rot (Γ.rot (k, false))).1 ≠ d.1 ∧ (Γ.rot (Γ.rot (k, true))).1 = d.1)) := by
  obtain ⟨⟨hpq, hpr, hps, hqr, hqs, hrs⟩, -, -⟩ := ends_ne Γ k h
  have hd : d ≠ otherEnd d := by
    obtain ⟨e, b⟩ := d
    cases b <;> simp [otherEnd]
  simp only [ne_eq, fst_eq_fst_iff]
  rcases hf with hf | hf <;> rcases hp with hp | hp
  · refine ⟨Or.inl ⟨Or.inl hf.symm, ?_⟩, Or.inl ⟨Or.inr hp.symm, ?_⟩⟩
    · rintro (e | e)
      · exact hpr (hf.symm.trans e.symm)
      · exact hqr (hp.symm.trans e.symm)
    · rintro (e | e)
      · exact hps (hf.symm.trans e.symm)
      · exact hqs (hp.symm.trans e.symm)
  · refine ⟨Or.inl ⟨Or.inl hf.symm, ?_⟩, Or.inr ⟨?_, Or.inr hp.symm⟩⟩
    · rintro (e | e)
      · exact hpr (hf.symm.trans e.symm)
      · exact hrs (e.trans hp)
    · rintro (e | e)
      · exact hpq (hf.symm.trans e.symm)
      · exact hqs (e.trans hp)
  · refine ⟨Or.inr ⟨?_, Or.inl hf.symm⟩, Or.inl ⟨Or.inr hp.symm, ?_⟩⟩
    · rintro (e | e)
      · exact hpr (e.trans hf)
      · exact hpq (e.trans hp)
    · rintro (e | e)
      · exact hrs (hf.symm.trans e.symm)
      · exact hqs (hp.symm.trans e.symm)
  · refine ⟨Or.inr ⟨?_, Or.inl hf.symm⟩, Or.inr ⟨?_, Or.inr hp.symm⟩⟩
    · rintro (e | e)
      · exact hpr (e.trans hf)
      · exact hps (e.trans hp)
    · rintro (e | e)
      · exact hqr (e.trans hf)
      · exact hqs (e.trans hp)

/-- **The flip at an edge of an eye or at the stem of a virus is the geometric rule of Figure
10.6 of the source.** Let the end `d` of an edge come just after an end of the flipped edge `k`
in the cyclic order, and let the other end of this edge come just before an end of `k`. Then
the two factors of the rule of the picture (12.11) have the product `x k`: the coordinate of
the edge is multiplied by the coordinate of `k`. In the source this is the change `A ↦ AX` of
the coordinate of the edge `A` of the eye. -/
theorem xFlip_of_follow_of_precede (h : ¬ Γ.IsLoop k) (x : E → K) (h0 : x k ≠ 0)
    (h1 : 1 + x k ≠ 0) {d : E × Bool} (hf : d = Γ.rot (k, false) ∨ d = Γ.rot (k, true))
    (hp : otherEnd d = Γ.rot (Γ.rot (k, false)) ∨ otherEnd d = Γ.rot (Γ.rot (k, true))) :
    xFlip Γ k x d.1 = x d.1 * x k := by
  obtain ⟨h1k, -, h3k, -⟩ := fst_ne_of_not_isLoop Γ k h
  have hdk : d.1 ≠ k := by
    rcases hf with rfl | rfl
    · exact h1k
    · exact h3k
  have e1 : xFlip Γ k x d.1 = x d.1 *
      ((if (Γ.rot (k, false)).1 = d.1 then 1 + x k else 1) *
        (if (Γ.rot (k, true)).1 = d.1 then 1 + x k else 1)) *
      ((if (Γ.rot (Γ.rot (k, false))).1 = d.1 then (1 + (x k)⁻¹)⁻¹ else 1) *
        (if (Γ.rot (Γ.rot (k, true))).1 = d.1 then (1 + (x k)⁻¹)⁻¹ else 1)) := by
    rw [xFlip, if_neg h]
    simp only [if_neg hdk]
  have h2 : x k + 1 ≠ 0 := by rwa [add_comm]
  have key : (1 + x k) * (1 + (x k)⁻¹)⁻¹ = x k := by
    field_simp
    ring
  rw [e1]
  obtain ⟨⟨c1, c2⟩ | ⟨c1, c2⟩, ⟨c3, c4⟩ | ⟨c3, c4⟩⟩ := ends_of_follow_of_precede Γ k h hf hp <;>
  · simp only [c1, c2, c3, c4, if_true, if_false, mul_one, one_mul]
    rw [mul_assoc, key]

/-- In the situation of `xFlip_of_follow_of_precede` the entry of the exchange matrix at the
two edges is zero, so that the mutation (10.2) of the cluster ensemble would not change the
coordinate of the edge: on an eye or a virus the mutation is not the change of the coordinates
of the moduli space under the flip, as the source remarks at its Figures 10.6 and 10.7. -/
theorem exchange_of_follow_of_precede (h : ¬ Γ.IsLoop k) {d : E × Bool}
    (hf : d = Γ.rot (k, false) ∨ d = Γ.rot (k, true))
    (hp : otherEnd d = Γ.rot (Γ.rot (k, false)) ∨ otherEnd d = Γ.rot (Γ.rot (k, true))) :
    exchange Γ d.1 k = 0 := by
  rw [exchange_antisymm Γ k d.1, exchange_apply]
  obtain ⟨⟨c1, c2⟩ | ⟨c1, c2⟩, ⟨c3, c4⟩ | ⟨c3, c4⟩⟩ := ends_of_follow_of_precede Γ k h hf hp <;>
    simp [c1, c2, c3, c4]

/-- In the atlas of the `X`-space: after the flip at `k`, the coordinate of an edge with an end
just after an end of `k` and the other end just before an end of `k` is its coordinate times
the coordinate of `k`, as in Figure 10.6 of the source. -/
theorem xAtlas_flip_of_follow_of_precede (h : ¬ Γ.IsLoop k) {d : E × Bool}
    (hf : d = Γ.rot (k, false) ∨ d = Γ.rot (k, true))
    (hp : otherEnd d = Γ.rot (Γ.rot (k, false)) ∨ otherEnd d = Γ.rot (Γ.rot (k, true))) :
    xAtlas Γ [k] d.1 = coord d.1 * coord k :=
  xFlip_of_follow_of_precede Γ k h coord (SubtractionFree.coord k).ne_zero
    (SubtractionFree.one.add (SubtractionFree.coord k)).ne_zero hf hp

end Exchange

section LocalSystems

variable {E : Type*} {Γ : TrivalentRibbonGraph E} {K : Type*} [Field K]

/-- The cross-ratio of the flags is the one of the source: `r⁺(∞, -1, 0, t) = t` (p.12). -/
theorem pointCrossRatio_normalised (t : K) :
    pointCrossRatio (infinityPoint K) (linePoint (-1)) (linePoint 0) (linePoint t) = t :=
  pointCrossRatio_infinity t

/-- The cross-ratio of the flags around an edge can be counted from both ends of the dual edge. -/
theorem edgeRatio_eq_coordinate (L : FramedSystem Γ K) (d : E × Bool) :
    L.edgeRatio d = L.coordinate d.1 :=
  L.edgeRatio_eq d

/-- The birational isomorphism (1.5) of the source, where it is defined: up to isomorphism, the
framed `PGL₂`-local systems with non-zero coordinates are the families of non-zero numbers on the
edges. -/
theorem exists_framedSystem (Γ : TrivalentRibbonGraph E) (x : E → K) (hx : ∀ e, x e ≠ 0) :
    ∃ L : FramedSystem Γ K, ∀ L' : FramedSystem Γ K, L.IsIsomorphic L' ↔ L'.coordinate = x := by
  obtain ⟨L, rfl⟩ := FramedSystem.exists_coordinate_eq Γ x hx
  exact ⟨L, fun L' => L.isIsomorphic_iff L' hx⟩

/-- The same for the `A`-space: up to isomorphism, the twisted decorated `SL₂`-local systems with
non-zero coordinates are the families of non-zero numbers on the edges. -/
theorem exists_decoratedSystem (Γ : TrivalentRibbonGraph E) (a : E → K) (ha : ∀ e, a e ≠ 0) :
    ∃ L : DecoratedSystem Γ K, ∀ L' : DecoratedSystem Γ K,
      L.IsIsomorphic L' ↔ L'.coordinate = a := by
  obtain ⟨L, rfl⟩ := DecoratedSystem.exists_coordinate_eq Γ a ha
  exact ⟨L, fun L' => L.isIsomorphic_iff L' ha⟩

/-- The canonical projection of the source, which keeps of the vector at a hole only its line, is
the projection `toX` in the coordinates. -/
theorem coordinate_framed_eq_toX (L : DecoratedSystem Γ K) (h : ∀ e, L.coordinate e ≠ 0) :
    (L.framed (L.flag_ne_zero h)).coordinate = toX Γ L.coordinate :=
  funext fun e => L.coordinate_framed _ e

variable [DecidableEq E] (k : E)

/-- **The rule for a flip follows from the definition of the coordinates as cross-ratios.** The
coordinates of a framed local system on the flipped graph are obtained from those on the graph by
the rule of the atlas, for every monodromy and also on eyes and viruses. -/
theorem coordinate_flip_framedSystem (L : FramedSystem Γ K) (h : ∀ e, L.coordinate e ≠ 0) :
    FramedSystem.coordinate (L.flip k) = xFlip Γ k L.coordinate :=
  L.coordinate_flip h k

/-- The rule for a flip on the `A`-space follows from the definition of the coordinates as areas. -/
theorem coordinate_flip_decoratedSystem (L : DecoratedSystem Γ K) (h : L.coordinate k ≠ 0) :
    DecoratedSystem.coordinate (L.flip k) = aFlip Γ k L.coordinate :=
  L.coordinate_flip k h

/-- A local system on the graph obtained by flipping the edges of a list one after the other. -/
def flipsSystem {G X : Type*} [Group G] [MulAction G X] {s : Subgroup.center G} :
    {Γ : TrivalentRibbonGraph E} → FlaggedSystem Γ G X s → (w : List E) →
      FlaggedSystem (flips Γ w) G X s
  | _, L, [] => L
  | _, L, k :: w => flipsSystem (L.flip k) w

/-- **The charts of the atlas are the cross-ratio coordinates on all the graphs.** On the graph
reached by the flips `w`, the framed local system whose coordinates on `Γ` are the variables has
the coordinates `xAtlas Γ w`. -/
theorem coordinate_flipsSystem_eq_xAtlas (L : FramedSystem Γ (FractionRing (MvPolynomial E ℤ)))
    (h : L.coordinate = coord) (w : List E) :
    FramedSystem.coordinate (flipsSystem L w) = xAtlas Γ w := by
  have key : ∀ (Γ : TrivalentRibbonGraph E) (L : FramedSystem Γ (FractionRing (MvPolynomial E ℤ))),
      (∀ e, SubtractionFree (L.coordinate e)) →
        FramedSystem.coordinate (flipsSystem L w) = xChart Γ L.coordinate w := by
    induction w with
    | nil => exact fun Γ L _ => rfl
    | cons k w ih =>
      intro Γ L hL
      have h1 := L.coordinate_flip (fun e => (hL e).ne_zero) k
      exact (ih (Γ.flip k) (L.flip k) fun e => h1 ▸ subtractionFree_xFlip Γ k hL e).trans (h1 ▸ rfl)
  rw [key Γ L fun e => h ▸ SubtractionFree.coord e, h]
  rfl

/-- The charts of the atlas of the `A`-space are the area coordinates on all the graphs. -/
theorem coordinate_flipsSystem_eq_aAtlas (L : DecoratedSystem Γ (FractionRing (MvPolynomial E ℤ)))
    (h : L.coordinate = coord) (w : List E) :
    DecoratedSystem.coordinate (flipsSystem L w) = aAtlas Γ w := by
  have key : ∀ (Γ : TrivalentRibbonGraph E)
      (L : DecoratedSystem Γ (FractionRing (MvPolynomial E ℤ))),
      (∀ e, SubtractionFree (L.coordinate e)) →
        DecoratedSystem.coordinate (flipsSystem L w) = aChart Γ L.coordinate w := by
    induction w with
    | nil => exact fun Γ L _ => rfl
    | cons k w ih =>
      intro Γ L hL
      have h1 := L.coordinate_flip k (hL k).ne_zero
      exact (ih (Γ.flip k) (L.flip k) fun e => h1 ▸ subtractionFree_aFlip Γ k hL e).trans (h1 ▸ rfl)
  rw [key Γ L fun e => h ▸ SubtractionFree.coord e, h]
  rfl

end LocalSystems

section Orientation

variable {E : Type*} (Γ : TrivalentRibbonGraph E) {K : Type*} [Field K]

/-- The graph on the surface with the opposite orientation. -/
def mirror : TrivalentRibbonGraph E where
  rot := Γ.rot⁻¹
  rot_rot_rot d := by
    rw [Equiv.Perm.inv_eq_iff_eq, Equiv.Perm.inv_eq_iff_eq, Equiv.Perm.inv_eq_iff_eq, Γ.rot_rot_rot]
  rot_ne d h := Γ.rot_ne d (Equiv.Perm.inv_eq_iff_eq.1 h).symm

/-- The edge function of Section 9 of the source for `m = 2` (p.137): when `X, Y, Z, T` are the
flags around the edge in the cyclic order and the edge joins `X` and `Z`, it is the cross-ratio
`r⁺(T, X, Y, Z)`. -/
noncomputable def edgeFunction {Γ : TrivalentRibbonGraph E} (L : FramedSystem Γ K) (e : E) : K :=
  pointCrossRatio (L.transport (e, true) • L.flag (Γ.rot (e, true))) (L.flag (e, false))
    (L.flag (Γ.rot (e, false))) (L.flag (Γ.rot (Γ.rot (e, false))))

/-- The edge functions of Section 9 are the inverses of the coordinates of p.12. -/
theorem edgeFunction_eq_inv {Γ : TrivalentRibbonGraph E} (L : FramedSystem Γ K) (e : E) :
    edgeFunction L e = (L.coordinate e)⁻¹ := by
  rw [edgeFunction, ← inv_inj, inv_inv, ← pointCrossRatio_shift]
  rfl

variable [DecidableEq E]

/-- The matrix (1.28) of the source for `m = 2`: the arrows of the 2-triangulation run in every
triangle from each side to the side before it in the cyclic order. -/
def arrows (i j : E) : ℤ :=
  ∑ b : Bool, ((if (Γ.rot (Γ.rot (i, b))).1 = j then 1 else 0) -
    (if (Γ.rot (i, b)).1 = j then 1 else 0))

/-- The matrix (1.28) is the negative of the exchange matrix. -/
theorem arrows_eq_neg (i j : E) : arrows Γ i j = -exchange Γ i j := by
  simp only [arrows, exchange, ← Finset.sum_neg_distrib, neg_sub]

/-- The exchange matrix in the terms of the source (p.169): the number of the vertices where the
left turn from `j` leads to `i`, minus the number of those where the right turn does. -/
theorem exchange_eq_left_right (i j : E) : exchange Γ i j =
    ∑ b : Bool, ((if (Γ.left (j, b)).1 = i then 1 else 0) -
      (if (Γ.right (j, b)).1 = i then 1 else 0)) := by
  have h : ∀ b : Bool, Γ.left (j, b) = Γ.rot (Γ.rot (j, !b)) := fun b =>
    (left_eq_iff Γ _ _).2 (Γ.rot_rot_rot _)
  have h' : ∀ b : Bool, Γ.right (j, b) = Γ.rot (j, !b) := fun b => rfl
  simp only [exchange, Finset.sum_sub_distrib, sum_rot_rot_fst Γ i j, ← sum_rot_rot_fst Γ j i, h,
    h', Fintype.sum_bool, Bool.not_true, Bool.not_false]
  ring

variable (k : E)

/-- The inverses of the coordinates change by the rule for the opposite orientation. -/
theorem xFlip_mirror (x : E → K) :
    xFlip (mirror Γ) k (fun e => (x e)⁻¹) = fun e => (xFlip Γ k x e)⁻¹ := by
  have h1 : ∀ d, (mirror Γ).rot d = Γ.rot (Γ.rot d) := fun d =>
    Equiv.Perm.inv_eq_iff_eq.2 (Γ.rot_rot_rot d).symm
  have hl : (mirror Γ).IsLoop k ↔ Γ.IsLoop k := by
    have h2 : ∀ a b : E × Bool, Γ.rot (Γ.rot a) = b ↔ Γ.rot b = a := fun a b =>
      ⟨fun h => by rw [← h, Γ.rot_rot_rot], fun h => by rw [← h, Γ.rot_rot_rot]⟩
    rw [IsLoop, IsLoop, h1, h1, h2, h2, or_comm]
  funext e
  by_cases h : Γ.IsLoop k
  · rw [xFlip_of_isLoop _ _ (hl.2 h), xFlip_of_isLoop _ _ h]
  by_cases he : e = k
  · subst he
    rw [xFlip_self _ _ (mt hl.1 h), xFlip_self _ _ h]
  simp only [xFlip, if_neg h, if_neg (mt hl.1 h), if_neg he, h1, Γ.rot_rot_rot, inv_inv, mul_inv,
    apply_ite Inv.inv, inv_one]
  ring

/-- The rule for a flip of the edge functions of Section 9 is the one for the opposite
orientation. -/
theorem edgeFunction_flip {Γ : TrivalentRibbonGraph E} (L : FramedSystem Γ K)
    (h : ∀ e, L.coordinate e ≠ 0) :
    edgeFunction (L.flip k) = xFlip (mirror Γ) k (edgeFunction L) := by
  have h1 : edgeFunction L = fun e => (L.coordinate e)⁻¹ := funext (edgeFunction_eq_inv L)
  rw [h1, xFlip_mirror, ← L.coordinate_flip h k]
  exact funext (edgeFunction_eq_inv _)

/-- The formula (9.6) of the source with its edge functions and its matrix (1.28). -/
theorem edgeFunction_framed_eq_prod [Fintype E] {Γ : TrivalentRibbonGraph E}
    (L : DecoratedSystem Γ K) (h : ∀ e, L.coordinate e ≠ 0) (i : E) :
    edgeFunction (L.framed (L.flag_ne_zero h)) i = ∏ j, L.coordinate j ^ arrows Γ i j := by
  rw [edgeFunction_eq_inv, coordinate_framed_eq_toX L h, toX_eq_prod Γ _ h,
    ← Finset.prod_inv_distrib]
  simp only [arrows_eq_neg, zpow_neg]

end Orientation

section TwistFlip

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E)

variable {K : Type*} [Field K]

/-- The involutions of the holes commute with the flips: rescaling the decorations at the holes
of `σ` by their horocycle lengths and then flipping the edge `k` gives the same coordinates as
flipping `k` first and then rescaling, on the flipped graph, the decorations at the same
holes. -/
theorem aFlip_twist (σ : Finset Γ.Hole) (a : E → K) (ha : ∀ e, a e ≠ 0)
    (hσ : ∀ p ∈ σ, horocycleLength Γ a p ≠ 0) (hk : aFlip Γ k a k ≠ 0) :
    aFlip Γ k (twist Γ σ a) =
      twist (Γ.flip k) (σ.map (flipHole Γ k).toEmbedding) (aFlip Γ k a) := by
  obtain ⟨f, hf⟩ : ∃ f : Γ.Hole → K, ∀ h, f h = if h ∈ σ then horocycleLength Γ a h else 1 :=
    ⟨_, fun _ => rfl⟩
  have hf0 : ∀ h : Γ.Hole, f h ≠ 0 := by
    intro h
    rw [hf]
    split_ifs with hh
    · exact hσ h hh
    · exact one_ne_zero
  have c1 : ∀ h : Γ.Hole, (if flipHole Γ k h ∈ σ.map (flipHole Γ k).toEmbedding then
      horocycleLength (Γ.flip k) (aFlip Γ k a) (flipHole Γ k h) else 1) = f h := by
    intro h
    rw [hf, horocycleLength_flipHole Γ k a ha hk]
    simp
  have tw : ∀ d : E × Bool, twist Γ σ a d.1 = a d.1 * f (Γ.hole d) * f (Γ.hole (otherEnd d)) := by
    intro d
    rw [twist_fst, hf, hf]
  funext e
  by_cases h : Γ.IsLoop k
  · rw [aFlip_of_isLoop Γ k h]
    show _ = aFlip Γ k a e * _ * _
    rw [← flipHole_hole_of_isLoop Γ k h, ← flipHole_hole_of_isLoop Γ k h, c1, c1,
      aFlip_of_isLoop Γ k h]
    exact tw (e, false)
  by_cases he : e = k
  · subst he
    obtain ⟨hp, hq, hr, hs⟩ := fst_ne_of_not_isLoop Γ e h
    obtain ⟨r1, -, -, r4, -, -⟩ := flip_rot Γ e h
    have eA : Γ.hole (otherEnd (Γ.rot (e, false))) = Γ.hole (e, false) :=
      hole_otherEnd_rot Γ (e, false)
    have eB : Γ.hole (otherEnd (Γ.rot (Γ.rot (e, false)))) = Γ.hole (Γ.rot (e, false)) :=
      hole_otherEnd_rot Γ _
    have eC : Γ.hole (e, true) = Γ.hole (Γ.rot (Γ.rot (e, false))) := by
      have h1 := hole_otherEnd_rot Γ (Γ.rot (Γ.rot (e, false)))
      rwa [Γ.rot_rot_rot] at h1
    have eC' : Γ.hole (otherEnd (Γ.rot (e, true))) = Γ.hole (e, true) :=
      hole_otherEnd_rot Γ (e, true)
    have eD : Γ.hole (otherEnd (Γ.rot (Γ.rot (e, true)))) = Γ.hole (Γ.rot (e, true)) :=
      hole_otherEnd_rot Γ _
    have eA' : Γ.hole (e, false) = Γ.hole (Γ.rot (Γ.rot (e, true))) := by
      have h1 := hole_otherEnd_rot Γ (Γ.rot (Γ.rot (e, true)))
      rwa [Γ.rot_rot_rot] at h1
    have g1 : (Γ.flip e).hole (e, false) =
        flipHole Γ e (Γ.hole (Γ.rot (e, false))) := by
      have h1 := hole_otherEnd_rot (Γ.flip e) (e, false)
      rw [r1] at h1
      rw [← h1, ← eB]
      exact (flipHole_hole Γ e (otherEnd _) hq).symm
    have g2 : (Γ.flip e).hole (e, true) =
        flipHole Γ e (Γ.hole (Γ.rot (e, true))) := by
      have h1 := hole_otherEnd_rot (Γ.flip e) (e, true)
      rw [r4] at h1
      rw [← h1, ← eD]
      exact (flipHole_hole Γ e (otherEnd _) hs).symm
    show _ = aFlip Γ e a e * _ * _
    rw [g1, g2, c1, c1]
    simp only [aFlip, if_neg h, Function.update_self]
    rw [tw (Γ.rot (e, false)), tw (Γ.rot (e, true)), tw (Γ.rot (Γ.rot (e, false))),
      tw (Γ.rot (Γ.rot (e, true))), tw (e, false), eA, eB, eC', eD]
    have hA := hf0 (Γ.hole (e, false))
    have hC := hf0 (Γ.hole (e, true))
    have hae := ha e
    show _ / (a e * f (Γ.hole (e, false)) * f (Γ.hole (e, true))) = _
    rw [← eC, ← eA']
    field_simp
  · rw [aFlip_of_ne _ _ _ _ he]
    show _ = aFlip Γ k a e * _ * _
    rw [← flipHole_hole Γ k (e, false) he, ← flipHole_hole Γ k (e, true) he, c1, c1,
      aFlip_of_ne _ _ _ _ he]
    exact tw (e, false)

/-- The involutions of the holes commute with every sequence of flips: rescaling the decorations
at the holes of `σ` and then flipping the edges of `w` gives the same coordinates as flipping
first and then rescaling, on the graph reached, the decorations at the same holes. -/
theorem aChart_twist (A : E → FractionRing (MvPolynomial E ℤ))
    (hA : ∀ e, SubtractionFree (A e)) (σ : Finset Γ.Hole) (w : List E) :
    aChart Γ (twist Γ σ A) w =
      twist (flips Γ w) (σ.map (flipsHole Γ w).toEmbedding) (aChart Γ A w) := by
  induction w generalizing Γ A with
  | nil =>
    show twist Γ σ A = twist Γ (σ.map (Equiv.refl Γ.Hole).toEmbedding) A
    rw [Equiv.refl_toEmbedding, Finset.map_refl]
  | cons k w ih =>
    show aChart (Γ.flip k) (aFlip Γ k (twist Γ σ A)) w =
      twist (flips (Γ.flip k) w)
        (σ.map ((flipHole Γ k).trans (flipsHole (Γ.flip k) w)).toEmbedding)
        (aChart (Γ.flip k) (aFlip Γ k A) w)
    rw [aFlip_twist Γ k σ A (fun e => (hA e).ne_zero)
      (fun p _ => (subtractionFree_horocycleLength Γ hA p).ne_zero)
      (subtractionFree_aFlip Γ k hA k).ne_zero,
      ih (Γ.flip k) (aFlip Γ k A) (fun e => subtractionFree_aFlip Γ k hA e), Finset.map_map]
    rfl

/-- **The charts of the atlas of the `A`-space are the images of the charts of the ribbon
graphs under the involutions of the holes.** The chart for the set `σ` of holes and the
sequence `w` of flips is obtained from the chart of the graph reached by the flips `w` by
rescaling the decorations at the holes of `σ`, followed through the flips, by their horocycle
lengths in that chart. -/
theorem extendedChart_eq_twist (σ : Finset Γ.Hole) (w : List E) :
    extendedChart Γ (σ, w) =
      twist (flips Γ w) (σ.map (flipsHole Γ w).toEmbedding) (aAtlas Γ w) := by
  rw [extendedChart_eq]
  exact aChart_twist Γ coord SubtractionFree.coord σ w

end TwistFlip

section Virus

variable {E : Type*} (Γ : TrivalentRibbonGraph E)

/-- The hole inside the circle of a virus has one side. If the path that runs along the
oriented edge `d` turns left into `d` itself, so that the edge of `d` is a circle and `d` runs
around the hole inside it, then `d` is the only oriented edge with that hole on its left. -/
theorem hole_eq_iff_of_left_eq_self {d : E × Bool} (hd : Γ.left d = d) (d' : E × Bool) :
    Γ.hole d' = Γ.hole d ↔ d' = d := by
  rw [hole_eq_iff]
  constructor
  · rintro ⟨i, hi⟩
    have h := Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hd (-i)
    rw [← hi, zpow_neg] at h
    exact (by simpa using h : d' = (Γ.left ^ i) d').trans hi
  · rintro rfl
    exact Equiv.Perm.SameCycle.refl _ _

variable [Fintype E] [DecidableEq E] {K : Type*} [Field K]

/-- The horocycle length of the hole inside the circle of a virus: the hole has one corner, in
a triangle with two sides at the circle `k` and the third side at the stem `j`, and its
horocycle length is `a_j / a_k ^ 2`. -/
theorem horocycleLength_of_left_eq_self {d : E × Bool} (hd : Γ.left d = d) (a : E → K) :
    horocycleLength Γ a (Γ.hole d) = a (Γ.right d).1 / (a d.1 * a d.1) := by
  rw [horocycleLength, Finset.sum_eq_single d]
  · rw [if_pos rfl, hd]
  · intro d' _ hne
    rw [if_neg fun h => hne ((hole_eq_iff_of_left_eq_self Γ hd d').1 h)]
  · exact fun h => absurd (Finset.mem_univ d) h

/-- **The involution of the hole inside the circle of a virus is the exchange at the circle.**
The source obtains the involution of a hole `p` as a cluster transformation, the flip at the
circle of a virus that encloses `p`. In the coordinates of a graph with such a virus, with
circle `k` and stem `j`, the rescaling at `p` replaces the coordinate of the circle by
`a_j / a_k` and changes no other coordinate: the old and the new coordinate of the circle
have the product `a_j`. -/
theorem twist_of_left_eq_self {d : E × Bool} (hd : Γ.left d = d) (a : E → K)
    (hk : a d.1 ≠ 0) :
    twist Γ {Γ.hole d} a = Function.update a d.1 (a (Γ.right d).1 / a d.1) := by
  have hne : otherEnd d ≠ d := by
    obtain ⟨e, b⟩ := d
    cases b <;> simp [otherEnd]
  funext e
  by_cases he : e = d.1
  · subst he
    rw [Function.update_self, twist_fst, if_pos (Finset.mem_singleton_self _),
      if_neg fun h => hne ((hole_eq_iff_of_left_eq_self Γ hd _).1 (Finset.mem_singleton.1 h)),
      mul_one, horocycleLength_of_left_eq_self Γ hd]
    field_simp
  · rw [Function.update_of_ne he]
    have h1 : Γ.hole (e, false) ≠ Γ.hole d := fun h =>
      he (congrArg Prod.fst ((hole_eq_iff_of_left_eq_self Γ hd _).1 h))
    have h2 : Γ.hole (e, true) ≠ Γ.hole d := fun h =>
      he (congrArg Prod.fst ((hole_eq_iff_of_left_eq_self Γ hd _).1 h))
    simp only [twist, Finset.mem_singleton, if_neg h1, if_neg h2, mul_one]

/-- The chart of the atlas of the `A`-space rescaled at the hole inside the circle of a virus
is the chart of the graph with the coordinate `A_k` of the circle replaced by `A_j / A_k`,
where `j` is the stem of the virus. -/
theorem extendedChart_of_left_eq_self {d : E × Bool} (hd : Γ.left d = d) :
    extendedChart Γ ({Γ.hole d}, []) =
      Function.update coord d.1 (coord (Γ.right d).1 / coord d.1) :=
  (extendedChart_eq Γ _).trans <|
    twist_of_left_eq_self Γ hd coord (SubtractionFree.coord d.1).ne_zero

end Virus

section HoleProduct

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E)

variable {K : Type*} [Field K]

/-- The product of the coordinates `x` of the `X`-space along the face path of the hole `p`, an
edge with the hole on both sides being counted twice. The monodromy of the framed local system
around the hole, along this path, is triangular with the diagonal entries `1` and the inverse
of this product (see the tests of the canonical map of the `A`-laminations), so the product is
a function on the moduli space and cannot depend on the graph. -/
def holeProduct (x : E → K) (p : Γ.Hole) : K :=
  ∏ d : E × Bool, if Γ.hole d = p then x d.1 else 1

/-- A product over the oriented edges of the factors of the two orientations of one edge. -/
theorem prod_ite_fst_eq (c : E × Bool) (f : E × Bool → K) :
    ∏ d : E × Bool, (if c.1 = d.1 then f d else 1) = f c * f (otherEnd c) := by
  obtain ⟨e, b⟩ := c
  rw [Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ,
    if_true]
  cases b
  · exact mul_comm _ _
  · rfl

/-- **A flip keeps the products of the coordinates around the holes.** For coordinates `x` with
`x k` and `1 + x k` not zero, the product around a hole of the coordinates in the chart of the
flipped graph is the product around the same hole of the coordinates in the chart of the
graph. The factors of the rule of a flip have to be taken once for each end of an edge at the
two vertices of the flipped edge for this to hold: see `holeProduct_pants_eye`. -/
theorem holeProduct_xFlip (x : E → K) (h0 : x k ≠ 0) (h1 : 1 + x k ≠ 0) (p : Γ.Hole) :
    holeProduct (Γ.flip k) (xFlip Γ k x) (flipHole Γ k p) = holeProduct Γ x p := by
  unfold holeProduct
  by_cases h : Γ.IsLoop k
  · rw [xFlip_of_isLoop Γ k h]
    refine Finset.prod_congr rfl fun d _ => ?_
    have hd : (Γ.flip k).hole d = flipHole Γ k p ↔ Γ.hole d = p := by
      rw [← flipHole_hole_of_isLoop Γ k h d, (flipHole Γ k).apply_eq_iff_eq]
    simp only [hd]
  obtain ⟨hp, hq, hr, hs⟩ := fst_ne_of_not_isLoop Γ k h
  obtain ⟨la, lb⟩ := left_ends Γ k
  obtain ⟨la', lb'⟩ := flip_left_ends Γ k h
  -- the holes on the left of the two orientations of the new edge
  have hkf : (Γ.flip k).hole (k, false) = flipHole Γ k p ↔ Γ.hole (Γ.rot (k, false)) = p := by
    rw [← hole_left (Γ.flip k) (k, false), la', ← flipHole_hole Γ k _ hp,
      (flipHole Γ k).apply_eq_iff_eq]
  have hkt : (Γ.flip k).hole (k, true) = flipHole Γ k p ↔ Γ.hole (Γ.rot (k, true)) = p := by
    rw [← hole_left (Γ.flip k) (k, true), lb', ← flipHole_hole Γ k _ hr,
      (flipHole Γ k).apply_eq_iff_eq]
  -- the holes on the left of the oriented edges around the flipped edge
  have e1 : Γ.hole (otherEnd (Γ.rot (k, false))) = Γ.hole (k, false) := by
    rw [← hole_left Γ (otherEnd (Γ.rot (k, false))),
      (left_eq_iff Γ _ _).2 (otherEnd_otherEnd _).symm]
  have e2 : Γ.hole (otherEnd (Γ.rot (k, true))) = Γ.hole (k, true) := by
    rw [← hole_left Γ (otherEnd (Γ.rot (k, true))),
      (left_eq_iff Γ _ _).2 (otherEnd_otherEnd _).symm]
  have e3 : Γ.hole (otherEnd (Γ.rot (Γ.rot (k, false)))) = Γ.hole (Γ.rot (k, false)) := by
    rw [← hole_left Γ (otherEnd (Γ.rot (Γ.rot (k, false)))),
      (left_eq_iff Γ _ _).2 (otherEnd_otherEnd _).symm]
  have e4 : Γ.hole (otherEnd (Γ.rot (Γ.rot (k, true)))) = Γ.hole (Γ.rot (k, true)) := by
    rw [← hole_left Γ (otherEnd (Γ.rot (Γ.rot (k, true)))),
      (left_eq_iff Γ _ _).2 (otherEnd_otherEnd _).symm]
  have e5 : Γ.hole (Γ.rot (Γ.rot (k, true))) = Γ.hole (k, false) := by
    rw [← la, hole_left]
  have e6 : Γ.hole (Γ.rot (Γ.rot (k, false))) = Γ.hole (k, true) := by
    rw [← lb, hole_left]
  -- the factors of the product after the flip
  have key : ∀ d : E × Bool,
      (if (Γ.flip k).hole d = flipHole Γ k p then xFlip Γ k x d.1 else 1) =
        (if Γ.hole d = p then x d.1 else 1) *
        ((if (k, false) = d then (if Γ.hole (Γ.rot (k, false)) = p then (x k)⁻¹ else 1) /
              (if Γ.hole (k, false) = p then x k else 1) else 1) *
          (if (k, true) = d then (if Γ.hole (Γ.rot (k, true)) = p then (x k)⁻¹ else 1) /
              (if Γ.hole (k, true) = p then x k else 1) else 1)) *
        (((if (Γ.rot (k, false)).1 = d.1 then (if Γ.hole d = p then 1 + x k else 1) else 1) *
            (if (Γ.rot (k, true)).1 = d.1 then (if Γ.hole d = p then 1 + x k else 1) else 1)) *
          ((if (Γ.rot (Γ.rot (k, false))).1 = d.1 then
              (if Γ.hole d = p then (1 + (x k)⁻¹)⁻¹ else 1) else 1) *
            (if (Γ.rot (Γ.rot (k, true))).1 = d.1 then
              (if Γ.hole d = p then (1 + (x k)⁻¹)⁻¹ else 1) else 1))) := by
    rintro ⟨e, b⟩
    by_cases he : e = k
    · subst he
      cases b
      · have hA : (if Γ.hole (e, false) = p then x e else 1) ≠ 0 := by
          split_ifs
          exacts [h0, one_ne_zero]
        simp only [hkf, xFlip_self Γ e h, if_neg hp, if_neg hq, if_neg hr, if_neg hs]
        rw [if_pos trivial, if_neg (by simp : ¬ ((e, true) : E × Bool) = (e, false))]
        field_simp
      · have hA : (if Γ.hole (e, true) = p then x e else 1) ≠ 0 := by
          split_ifs
          exacts [h0, one_ne_zero]
        simp only [hkt, xFlip_self Γ e h, if_neg hp, if_neg hq, if_neg hr, if_neg hs]
        rw [if_neg (by simp : ¬ ((e, false) : E × Bool) = (e, true)), if_pos trivial]
        field_simp
    · have hd : (Γ.flip k).hole (e, b) = flipHole Γ k p ↔ Γ.hole (e, b) = p := by
        rw [← flipHole_hole Γ k (e, b) he, (flipHole Γ k).apply_eq_iff_eq]
      have n1 : ((k, false) : E × Bool) ≠ (e, b) := fun h' => he (congrArg Prod.fst h').symm
      have n2 : ((k, true) : E × Bool) ≠ (e, b) := fun h' => he (congrArg Prod.fst h').symm
      rw [xFlip, if_neg h]
      simp only [hd, if_neg he, if_neg n1, if_neg n2]
      split_ifs <;> ring
  rw [Finset.prod_congr rfl fun d _ => key d]
  have hg : (1 + (x k)⁻¹)⁻¹ = x k / (1 + x k) := by
    have h2 : 1 + (x k)⁻¹ = (1 + x k) / x k := by
      field_simp
      ring
    rw [h2, inv_div]
  simp only [Finset.prod_mul_distrib, prod_ite_fst_eq, Finset.prod_ite_eq, Finset.mem_univ,
    if_true, e1, e2, e3, e4, e5, e6, hg]
  split_ifs <;> field_simp

/-- The product of the coordinates around a hole is the same function in every chart of the
atlas of the `X`-space. -/
theorem holeProduct_xAtlas (w : List E) (p : Γ.Hole) :
    holeProduct (flips Γ w) (xAtlas Γ w) (flipsHole Γ w p) = holeProduct Γ coord p := by
  have key : ∀ (Γ : TrivalentRibbonGraph E) (x : E → FractionRing (MvPolynomial E ℤ)),
      (∀ e, SubtractionFree (x e)) → ∀ p : Γ.Hole,
        holeProduct (flips Γ w) (xChart Γ x w) (flipsHole Γ w p) = holeProduct Γ x p := by
    induction w with
    | nil => exact fun Γ x _ p => rfl
    | cons k w ih =>
      intro Γ x hx p
      exact (ih (Γ.flip k) _ (fun e => subtractionFree_xFlip Γ k hx e) (flipHole Γ k p)).trans
        (holeProduct_xFlip Γ k x (hx k).ne_zero (SubtractionFree.one.add (hx k)).ne_zero p)
  exact key Γ coord SubtractionFree.coord p

/-- The product around the hole inside the circle of a virus is the coordinate of the circle:
the face path of the hole is the circle alone. -/
theorem holeProduct_of_left_eq_self {d : E × Bool} (hd : Γ.left d = d) (x : E → K) :
    holeProduct Γ x (Γ.hole d) = x d.1 := by
  rw [holeProduct, Finset.prod_eq_single d]
  · rw [if_pos rfl]
  · intro d' _ hne
    rw [if_neg fun h => hne ((hole_eq_iff_of_left_eq_self Γ hd d').1 h)]
  · exact fun h => absurd (Finset.mem_univ d) h

end HoleProduct

section Examples

variable {K : Type*} [Field K]

/-- The flip of the theta graph on the torus at the edge `0`: each of the other two edges has
both its ends at the vertices of the flipped edge, so its coordinate gets a factor twice. -/
theorem xAtlas_torus_flip :
    xAtlas torus [0] 0 = (coord 0)⁻¹ ∧ xAtlas torus [0] 1 = coord 1 * (1 + coord 0) ^ 2 ∧
      xAtlas torus [0] 2 = coord 2 * ((1 + (coord 0)⁻¹)⁻¹) ^ 2 := by
  have hl : ¬ torus.IsLoop 0 := by decide
  have h1 : torus.rot (0, false) = (1, false) := by decide
  have h2 : torus.rot (0, true) = (1, true) := by decide
  have h3 : torus.rot (1, false) = (2, false) := by decide
  have h4 : torus.rot (1, true) = (2, true) := by decide
  refine ⟨?_, ?_, ?_⟩
  · simp only [xAtlas, xChart, xFlip, if_neg hl, if_true]
  · simp only [xAtlas, xChart, xFlip, if_neg hl, h1, h2, h3, h4]
    simp (config := {decide := true}) only [if_true, if_false]
    ring
  · simp only [xAtlas, xChart, xFlip, if_neg hl, h1, h2, h3, h4]
    simp (config := {decide := true}) only [if_true, if_false]
    ring

/-- The monodromy around the hole of the punctured torus, the product of the coordinates of
the edges, is the same in the flipped chart. -/
theorem xAtlas_torus_flip_prod :
    xAtlas torus [0] 0 * xAtlas torus [0] 1 * xAtlas torus [0] 2 =
      coord 0 * coord 1 * coord 2 := by
  obtain ⟨e0, e1, e2⟩ := xAtlas_torus_flip
  have h0 : (coord 0 : FractionRing (MvPolynomial (Fin 3) ℤ)) ≠ 0 :=
    (SubtractionFree.coord 0).ne_zero
  have h1 : (coord 0 : FractionRing (MvPolynomial (Fin 3) ℤ)) + 1 ≠ 0 :=
    ((SubtractionFree.coord 0).add .one).ne_zero
  rw [e0, e1, e2]
  field_simp
  ring

/-- The picture (12.11) of the source on the tetrahedron graph, flipped at the edge `0` from the
centre to a corner. Around this edge lie, in the cyclic order from the centre, the edges `1`,
`2` and, from the corner, the edges `5`, `3` (the edges `X₁, X₂` and `X₃, X₄` of the picture).
The coordinates of `1` and `5` are multiplied by `1 + X₀`, those of `2` and `3` by
`(1 + X₀⁻¹)⁻¹`, and the coordinate of the opposite edge `4` does not change. -/
theorem xAtlas_tetrahedron_flip :
    xAtlas tetrahedron [0] 0 = (coord 0)⁻¹ ∧ xAtlas tetrahedron [0] 1 = coord 1 * (1 + coord 0) ∧
      xAtlas tetrahedron [0] 2 = coord 2 * (1 + (coord 0)⁻¹)⁻¹ ∧
      xAtlas tetrahedron [0] 3 = coord 3 * (1 + (coord 0)⁻¹)⁻¹ ∧
      xAtlas tetrahedron [0] 4 = coord 4 ∧ xAtlas tetrahedron [0] 5 = coord 5 * (1 + coord 0) := by
  have hl : ¬ tetrahedron.IsLoop 0 := by decide
  have h1 : tetrahedron.rot (0, false) = (1, false) := by decide
  have h2 : tetrahedron.rot (0, true) = (5, true) := by decide
  have h3 : tetrahedron.rot (1, false) = (2, false) := by decide
  have h4 : tetrahedron.rot (5, true) = (3, false) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [xAtlas, xChart, xFlip, if_neg hl, if_true]
  all_goals
    simp only [xAtlas, xChart, xFlip, if_neg hl, h1, h2, h3, h4]
    simp (config := {decide := true}) only [if_true, if_false, mul_one, one_mul]

/-- The flip of the dumbbell graph at its bridge, the stem of two viruses: each circle has its
two ends at a vertex of the bridge, one after and one before the end of the bridge, and its
coordinate is multiplied by the coordinate of the bridge. This is Figure 10.6 of the source,
read from the virus to the eye. -/
theorem xAtlas_dumbbell_flip :
    xAtlas dumbbell [1] 0 = coord 0 * coord 1 ∧ xAtlas dumbbell [1] 1 = (coord 1)⁻¹ ∧
      xAtlas dumbbell [1] 2 = coord 2 * coord 1 := by
  have hl : ¬ dumbbell.IsLoop 1 := by decide
  have h1 : dumbbell.rot (1, false) = (0, false) := by decide
  have h2 : dumbbell.rot (1, true) = (2, false) := by decide
  have h3 : dumbbell.rot (0, false) = (0, true) := by decide
  have h4 : dumbbell.rot (2, false) = (2, true) := by decide
  have h0 : (coord 1 : FractionRing (MvPolynomial (Fin 3) ℤ)) ≠ 0 :=
    (SubtractionFree.coord 1).ne_zero
  have h0' : (coord 1 : FractionRing (MvPolynomial (Fin 3) ℤ)) + 1 ≠ 0 :=
    ((SubtractionFree.coord 1).add .one).ne_zero
  refine ⟨?_, ?_, ?_⟩
  · simp only [xAtlas, xChart, xFlip, if_neg hl, h1, h2, h3, h4]
    simp (config := {decide := true}) only [if_true, if_false, mul_one]
    field_simp
    ring
  · simp only [xAtlas, xChart, xFlip, if_neg hl, if_true]
  · simp only [xAtlas, xChart, xFlip, if_neg hl, h1, h2, h3, h4]
    simp (config := {decide := true}) only [if_true, if_false, one_mul]
    field_simp
    ring

/-- A circle of the dumbbell graph cannot be flipped, and the chart does not change. -/
theorem xAtlas_dumbbell_loop : xAtlas dumbbell [0] = coord :=
  xFlip_of_isLoop dumbbell 0 (by decide) coord

/-- Figure 10.6 of the source on the theta graph in the plane, flipped at the edge `0`. Each of
the other two edges bounds with the edge `0` a face with two sides, an eye: one of its ends
follows an end of the edge `0` and its other end precedes the other end of the edge `0`. Its
coordinate is multiplied by `X₀`, the change `A ↦ AX` of the source, and on the flipped graph,
a dumbbell graph, it is the circle of a virus. -/
theorem xAtlas_pants_flip :
    xAtlas pants [0] 0 = (coord 0)⁻¹ ∧ xAtlas pants [0] 1 = coord 1 * coord 0 ∧
      xAtlas pants [0] 2 = coord 2 * coord 0 :=
  ⟨xAtlas_flip_self pants 0 (by decide),
    xAtlas_flip_of_follow_of_precede pants 0 (by decide) (d := (1, false)) (Or.inl (by decide))
      (Or.inr (by decide)),
    xAtlas_flip_of_follow_of_precede pants 0 (by decide) (d := (2, true)) (Or.inr (by decide))
      (Or.inl (by decide))⟩

/-- The Ptolemy relation on the theta graph on the torus: the quadrilateral around an edge has
the other two edges as its two pairs of opposite sides. -/
theorem aAtlas_torus_flip :
    aAtlas torus [0] 0 = (coord 1 ^ 2 + coord 2 ^ 2) / coord 0 ∧
      aAtlas torus [0] 1 = coord 1 ∧ aAtlas torus [0] 2 = coord 2 := by
  have hl : ¬ torus.IsLoop 0 := by decide
  have h1 : torus.rot (0, false) = (1, false) := by decide
  have h2 : torus.rot (0, true) = (1, true) := by decide
  have h3 : torus.rot (1, false) = (2, false) := by decide
  have h4 : torus.rot (1, true) = (2, true) := by decide
  have e : aAtlas torus [0] = aFlip torus 0 coord := by
    rfl
  rw [e]
  refine ⟨?_, aFlip_of_ne _ _ _ _ (by decide), aFlip_of_ne _ _ _ _ (by decide)⟩
  simp only [aFlip, if_neg hl, Function.update_self, h1, h2, h3, h4]
  ring

/-- The picture (12.10) of the source on the tetrahedron graph, flipped at the edge `0` from the
centre to a corner: around this edge lie the edges `1`, `2`, `5`, `3` in this cyclic order, so
the opposite pairs are `1`, `5` and `2`, `3`. -/
theorem aAtlas_tetrahedron_flip :
    aAtlas tetrahedron [0] 0 = (coord 1 * coord 5 + coord 2 * coord 3) / coord 0 := by
  have hl : ¬ tetrahedron.IsLoop 0 := by decide
  have h1 : tetrahedron.rot (0, false) = (1, false) := by decide
  have h2 : tetrahedron.rot (0, true) = (5, true) := by decide
  have h3 : tetrahedron.rot (1, false) = (2, false) := by decide
  have h4 : tetrahedron.rot (5, true) = (3, false) := by decide
  have e : aAtlas tetrahedron [0] = aFlip tetrahedron 0 coord := by
    rfl
  rw [e]
  simp only [aFlip, if_neg hl, Function.update_self, h1, h2, h3, h4]

/-- All the oriented edges of the theta graph on the torus have the same hole on their left. -/
theorem torus_hole_eq (d d' : Fin 3 × Bool) : torus.hole d = torus.hole d' :=
  (hole_eq_iff_of_invariant torus (fun _ => (0 : Fin 1)) (fun _ => rfl) (fun a b _ => by
    have h : ∀ a b : Fin 3 × Bool, ∃ m, m < 6 ∧ (torus.left ^ m) a = b := by decide
    obtain ⟨m, -, hm⟩ := h a b
    exact ⟨m, hm⟩) d d').mpr rfl

/-- The horocycle length of the hole of the punctured torus: each of the two triangles has its
three corners at the hole. -/
theorem horocycleLength_torus (a : Fin 3 → K) (h : ∀ e, a e ≠ 0) (p : torus.Hole) :
    horocycleLength torus a p = 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) / (a 0 * a 1 * a 2) := by
  obtain ⟨d, rfl⟩ := hole_surjective torus p
  have hl : ∀ d : Fin 3 × Bool, (torus.left d).1 = d.1 - 1 := by decide
  have hr : ∀ d : Fin 3 × Bool, (torus.right d).1 = d.1 + 1 := by decide
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [horocycleLength, torus_hole_eq _ d, if_true, hl, hr, Fintype.sum_prod_type,
    Fin.sum_univ_three, Fintype.sum_bool, Fin.reduceAdd, Fin.reduceSub, Fin.isValue]
  field_simp
  ring

/-- The face of the plane on the left of each oriented edge of the theta graph in the plane. -/
def pantsFace (d : Fin 3 × Bool) : Fin 3 :=
  if d.2 then d.1 - 1 else d.1

/-- The holes of the theta graph in the plane are the three faces of the plane. -/
theorem pants_hole_eq_iff (d d' : Fin 3 × Bool) :
    pants.hole d = pants.hole d' ↔ pantsFace d = pantsFace d' :=
  hole_eq_iff_of_invariant pants pantsFace (by decide) (fun a b hab => by
    have h : ∀ a b : Fin 3 × Bool, pantsFace a = pantsFace b →
        ∃ m, m < 2 ∧ (pants.left ^ m) a = b := by decide
    obtain ⟨m, -, hm⟩ := h a b hab
    exact ⟨m, hm⟩) d d'

/-- The horocycle lengths of the three holes of the theta graph in the plane: a hole lies
between two edges and has a corner in each of the two triangles, opposite to the third edge. -/
theorem horocycleLength_pants (a : Fin 3 → K) :
    horocycleLength pants a (pants.hole (0, false)) = 2 * a 2 / (a 0 * a 1) ∧
      horocycleLength pants a (pants.hole (1, false)) = 2 * a 0 / (a 1 * a 2) ∧
      horocycleLength pants a (pants.hole (2, false)) = 2 * a 1 / (a 0 * a 2) := by
  have hl : ∀ d : Fin 3 × Bool, (pants.left d).1 = if d.2 then d.1 - 1 else d.1 + 1 := by decide
  have hr : ∀ d : Fin 3 × Bool, (pants.right d).1 = if d.2 then d.1 + 1 else d.1 - 1 := by decide
  refine ⟨?_, ?_, ?_⟩
  all_goals
    simp only [horocycleLength, pants_hole_eq_iff, hl, hr, Fintype.sum_prod_type,
      Fin.sum_univ_three, Fintype.sum_bool]
    simp (config := {decide := true}) only [if_true, if_false, add_zero, zero_add,
      Fin.reduceAdd, Fin.reduceSub, Fin.isValue]
    ring

/-- The hole of the theta graph in the plane between the edges `0` and `1`, the inside of an
eye: the product of the coordinates around it is `x 0 * x 1`. After the flip at the edge `0` it
is the hole inside the circle `1` of a virus, and the product around it is the coordinate of
that circle alone. Since a flip keeps the products around the holes, the coordinate of the
edge `1` has to be multiplied by the coordinate of the flipped edge, as in
`xAtlas_pants_flip`. -/
theorem holeProduct_pants_eye (x y : Fin 3 → K) :
    holeProduct pants x (pants.hole (1, true)) = x 0 * x 1 ∧
      flipHole pants 0 (pants.hole (1, true)) = (pants.flip 0).hole (1, true) ∧
      holeProduct (pants.flip 0) y ((pants.flip 0).hole (1, true)) = y 1 := by
  refine ⟨?_, flipHole_hole pants 0 (1, true) (by decide), ?_⟩
  · simp only [holeProduct, pants_hole_eq_iff, Fintype.prod_prod_type, Fin.prod_univ_three,
      Fintype.prod_bool]
    simp (config := {decide := true}) only [if_true, if_false, mul_one, one_mul]
  · exact holeProduct_of_left_eq_self (pants.flip 0) (by decide) y

/-- The face of the plane on the left of each oriented edge of the dumbbell graph: the insides
of the two circles are the faces `0` and `2`, and the outer face is `1`. -/
def dumbbellFace : Fin 3 × Bool → Fin 3
  | (0, false) => 0
  | (2, false) => 2
  | _ => 1

/-- The holes of the dumbbell graph are the three faces of the plane. -/
theorem dumbbell_hole_eq_iff (d d' : Fin 3 × Bool) :
    dumbbell.hole d = dumbbell.hole d' ↔ dumbbellFace d = dumbbellFace d' :=
  hole_eq_iff_of_invariant dumbbell dumbbellFace (by decide) (fun a b hab => by
    have h : ∀ a b : Fin 3 × Bool, dumbbellFace a = dumbbellFace b →
        ∃ m, m < 4 ∧ (dumbbell.left ^ m) a = b := by decide
    obtain ⟨m, -, hm⟩ := h a b hab
    exact ⟨m, hm⟩) d d'

/-- The horocycle length of the hole inside a circle of the dumbbell graph. The hole has one
corner, in a triangle with two sides glued to each other: the two sides at the corner are the
circle, and the opposite side is the bridge. -/
theorem horocycleLength_dumbbell_inner (a : Fin 3 → K) :
    horocycleLength dumbbell a (dumbbell.hole (0, false)) = a 1 / a 0 ^ 2 := by
  have e : dumbbell.left (0, false) = (0, false) ∧ dumbbell.right (0, false) = (1, false) := by
    decide
  simp only [horocycleLength, dumbbell_hole_eq_iff, Fintype.sum_prod_type, Fin.sum_univ_three,
    Fintype.sum_bool]
  simp (config := {decide := true}) only [if_true, if_false, add_zero, zero_add, e.1, e.2]
  ring

/-- The horocycle length of the outer hole of the dumbbell graph. The hole has four corners,
two in each triangle, each between a circle and the bridge and opposite to the same circle. -/
theorem horocycleLength_dumbbell_outer (a : Fin 3 → K) (h0 : a 0 ≠ 0) (h2 : a 2 ≠ 0) :
    horocycleLength dumbbell a (dumbbell.hole (1, false)) = 4 / a 1 := by
  have e : (dumbbell.left (0, true) = (1, false) ∧ dumbbell.right (0, true) = (0, true)) ∧
      (dumbbell.left (1, false) = (2, true) ∧ dumbbell.right (1, false) = (2, false)) ∧
      (dumbbell.left (2, true) = (1, true) ∧ dumbbell.right (2, true) = (2, true)) ∧
      (dumbbell.left (1, true) = (0, true) ∧ dumbbell.right (1, true) = (0, false)) := by
    decide
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, ⟨e5, e6⟩, ⟨e7, e8⟩⟩ := e
  simp only [horocycleLength, dumbbell_hole_eq_iff, Fintype.sum_prod_type, Fin.sum_univ_three,
    Fintype.sum_bool]
  simp (config := {decide := true}) only [if_true, if_false, add_zero, e1, e2, e3, e4, e5, e6,
    e7, e8]
  by_cases h1 : a 1 = 0
  · simp [h1]
  · field_simp
    ring

/-- The horocycle lengths of the holes of the tetrahedron graph: the triangle with the edges
`0`, `3`, `1` has a corner at each of its three vertices, opposite to the edges `5`, `4`, `2`,
and the outer face, with the edges `3`, `5`, `4`, has corners opposite to `0`, `2`, `1`. -/
theorem horocycleLength_tetrahedron (a : Fin 6 → K) :
    horocycleLength tetrahedron a (tetrahedron.hole (0, false)) =
        a 5 / (a 0 * a 3) + a 4 / (a 3 * a 1) + a 2 / (a 1 * a 0) ∧
      horocycleLength tetrahedron a (tetrahedron.hole (3, true)) =
        a 0 / (a 3 * a 5) + a 2 / (a 5 * a 4) + a 1 / (a 4 * a 3) := by
  have e : (tetrahedron.left (0, false) = (3, false) ∧ tetrahedron.right (0, false) = (5, true)) ∧
      (tetrahedron.left (3, false) = (1, true) ∧ tetrahedron.right (3, false) = (4, false)) ∧
      (tetrahedron.left (1, true) = (0, false) ∧ tetrahedron.right (1, true) = (2, false)) ∧
      (tetrahedron.left (3, true) = (5, true) ∧ tetrahedron.right (3, true) = (0, true)) ∧
      (tetrahedron.left (5, true) = (4, true) ∧ tetrahedron.right (5, true) = (2, true)) ∧
      (tetrahedron.left (4, true) = (3, true) ∧ tetrahedron.right (4, true) = (1, true)) := by
    decide
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, ⟨e5, e6⟩, ⟨e7, e8⟩, ⟨e9, e10⟩, ⟨e11, e12⟩⟩ := e
  refine ⟨?_, ?_⟩
  all_goals
    simp only [horocycleLength, tetrahedron_hole_eq_iff, Fintype.sum_prod_type, Fin.sum_univ_six,
      Fintype.sum_bool]
    simp (config := {decide := true}) only [if_true, if_false, add_zero, zero_add, e1, e2, e3,
      e4, e5, e6, e7, e8, e9, e10, e11, e12]
    ring

/-- The involution of the hole inside a circle of the dumbbell graph acts like a flip at the
circle: the coordinate of the circle is replaced by the coordinate of the bridge divided by it,
and the other coordinates do not change. -/
theorem extendedChart_dumbbell_twist :
    extendedChart dumbbell ({dumbbell.hole (0, false)}, []) 0 = coord 1 / coord 0 ∧
      extendedChart dumbbell ({dumbbell.hole (0, false)}, []) 1 = coord 1 ∧
      extendedChart dumbbell ({dumbbell.hole (0, false)}, []) 2 = coord 2 := by
  have h0 : (coord 0 : FractionRing (MvPolynomial (Fin 3) ℤ)) ≠ 0 :=
    (SubtractionFree.coord 0).ne_zero
  have hα := horocycleLength_dumbbell_inner (coord : Fin 3 → FractionRing (MvPolynomial (Fin 3) ℤ))
  refine ⟨?_, ?_, ?_⟩
  all_goals
    simp only [extendedChart_eq, aChart, twist, Finset.mem_singleton, dumbbell_hole_eq_iff]
    simp (config := {decide := true}) only [if_true, if_false, mul_one, hα]
  field_simp

/-- The rescaling at the hole of the punctured torus multiplies every coordinate by the square of
the horocycle length. -/
theorem twist_torus (p : torus.Hole) (e : Fin 3) :
    twist torus {p} (coord : Fin 3 → FractionRing (MvPolynomial (Fin 3) ℤ)) e =
      coord e * horocycleLength torus coord p ^ 2 := by
  obtain ⟨d, rfl⟩ := hole_surjective torus p
  simp only [twist, Finset.mem_singleton, torus_hole_eq _ d, if_true]
  ring

/-- The involution of the hole of the punctured torus multiplies every coordinate by the square
of the horocycle length: the hole lies on both sides of every edge. -/
theorem extendedChart_torus_twist (p : torus.Hole) (e : Fin 3) :
    extendedChart torus ({p}, []) e = coord e * horocycleLength torus coord p ^ 2 := by
  obtain ⟨d, rfl⟩ := hole_surjective torus p
  simp only [extendedChart_eq, aChart, twist, Finset.mem_singleton, torus_hole_eq _ d, if_true]
  ring

/-- All the oriented edges of the flipped theta graph on the torus have the same hole on their
left. -/
theorem torus_flip_hole_eq (d d' : Fin 3 × Bool) :
    (torus.flip 0).hole d = (torus.flip 0).hole d' :=
  (hole_eq_iff_of_invariant (torus.flip 0) (fun _ => (0 : Fin 1)) (fun _ => rfl) (fun a b _ => by
    have h : ∀ a b : Fin 3 × Bool, ∃ m, m < 6 ∧ ((torus.flip 0).left ^ m) a = b := by decide
    obtain ⟨m, -, hm⟩ := h a b
    exact ⟨m, hm⟩) d d').mpr rfl

/-- The horocycle length does not depend on the triangulation: on the punctured torus it is the
same function of the point of the `A`-space in the chart of the flipped graph. -/
theorem horocycleLength_torus_flip (a : Fin 3 → K) (h : ∀ e, a e ≠ 0)
    (h' : a 1 ^ 2 + a 2 ^ 2 ≠ 0) (p : torus.Hole) (p' : (torus.flip 0).Hole) :
    horocycleLength (torus.flip 0) (aFlip torus 0 a) p' = horocycleLength torus a p := by
  obtain ⟨d, rfl⟩ := hole_surjective (torus.flip 0) p'
  have hl : ∀ d : Fin 3 × Bool, ((torus.flip 0).left d).1 = d.1 + 1 := by decide
  have hr : ∀ d : Fin 3 × Bool, ((torus.flip 0).right d).1 = d.1 - 1 := by decide
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have e0 : aFlip torus 0 a 0 = (a 1 ^ 2 + a 2 ^ 2) / a 0 := by
    have hl : ¬ torus.IsLoop 0 := by decide
    have r1 : torus.rot (0, false) = (1, false) := by decide
    have r2 : torus.rot (0, true) = (1, true) := by decide
    have r3 : torus.rot (1, false) = (2, false) := by decide
    have r4 : torus.rot (1, true) = (2, true) := by decide
    simp only [aFlip, if_neg hl, Function.update_self, r1, r2, r3, r4]
    ring
  have e1 : aFlip torus 0 a 1 = a 1 := aFlip_of_ne _ _ _ _ (by decide)
  have e2 : aFlip torus 0 a 2 = a 2 := aFlip_of_ne _ _ _ _ (by decide)
  rw [horocycleLength_torus a h p]
  simp only [horocycleLength, torus_flip_hole_eq _ d, if_true, hl, hr, Fintype.sum_prod_type,
    Fin.sum_univ_three, Fintype.sum_bool, Fin.reduceAdd, Fin.reduceSub, Fin.isValue, e0, e1, e2]
  field_simp
  ring

/-- The holes of the flipped tetrahedron graph are the faces of its drawing. -/
theorem tetrahedron_flip_hole_eq_iff (d d' : Fin 6 × Bool) :
    (tetrahedron.flip 0).hole d = (tetrahedron.flip 0).hole d' ↔
      tetrahedronFlipFace d = tetrahedronFlipFace d' :=
  hole_eq_iff_of_invariant (tetrahedron.flip 0) tetrahedronFlipFace (by decide)
    (fun a b hab => by
      have h : ∀ a b : Fin 6 × Bool, tetrahedronFlipFace a = tetrahedronFlipFace b →
          ∃ m, m < 4 ∧ ((tetrahedron.flip 0).left ^ m) a = b := by decide
      obtain ⟨m, -, hm⟩ := h a b hab
      exact ⟨m, hm⟩) d d'

/-- The horocycle length does not depend on the triangulation: the triangle of the tetrahedron
graph with the edges `0`, `3`, `1` becomes, after the flip at the edge `0`, the face with the
two edges `3`, `1`, and its horocycle length is the same function of the point of the
`A`-space. -/
theorem horocycleLength_tetrahedron_flip (a : Fin 6 → K) (h : ∀ e, a e ≠ 0) :
    horocycleLength (tetrahedron.flip 0) (aFlip tetrahedron 0 a)
        ((tetrahedron.flip 0).hole (3, false)) =
      horocycleLength tetrahedron a (tetrahedron.hole (3, false)) := by
  have e : ((tetrahedron.flip 0).left (3, false) = (1, true) ∧
        (tetrahedron.flip 0).right (3, false) = (4, false)) ∧
      ((tetrahedron.flip 0).left (1, true) = (3, false) ∧
        (tetrahedron.flip 0).right (1, true) = (0, true)) := by
    decide
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
  have h0 := h 0
  have h1 := h 1
  have h3 := h 3
  have a0 : aFlip tetrahedron 0 a 0 = (a 1 * a 5 + a 2 * a 3) / a 0 := by
    have hl : ¬ tetrahedron.IsLoop 0 := by decide
    have r1 : tetrahedron.rot (0, false) = (1, false) := by decide
    have r2 : tetrahedron.rot (0, true) = (5, true) := by decide
    have r3 : tetrahedron.rot (1, false) = (2, false) := by decide
    have r4 : tetrahedron.rot (5, true) = (3, false) := by decide
    simp only [aFlip, if_neg hl, Function.update_self, r1, r2, r3, r4]
  have a1 : aFlip tetrahedron 0 a 1 = a 1 := aFlip_of_ne _ _ _ _ (by decide)
  have a3 : aFlip tetrahedron 0 a 3 = a 3 := aFlip_of_ne _ _ _ _ (by decide)
  have a4 : aFlip tetrahedron 0 a 4 = a 4 := aFlip_of_ne _ _ _ _ (by decide)
  have hh : tetrahedron.hole (3, false) = tetrahedron.hole (0, false) :=
    (tetrahedron_hole_eq_iff _ _).mpr (by decide)
  rw [hh, (horocycleLength_tetrahedron a).1]
  simp only [horocycleLength, tetrahedron_flip_hole_eq_iff, Fintype.sum_prod_type,
    Fin.sum_univ_six, Fintype.sum_bool]
  simp (config := {decide := true}) only [if_true, if_false, add_zero, zero_add, e1, e2, e3, e4,
    a0, a1, a3, a4]
  field_simp
  ring

/-- Figure 10.6 of the source, the flip that makes a virus from an eye. After the flip of the
tetrahedron graph at the edge `0`, the edges `1` and `3` join the same two vertices. At the flip
of the edge `1`, with coordinate `X`, the edge `3` has one end after and one end before the ends
of `1`, and its coordinate is multiplied by `X`; the coordinate of `0` is multiplied by `1 + X`,
and the coordinate of `4` by `(1 + X⁻¹)⁻¹`. -/
theorem xAtlas_tetrahedron_eye :
    xAtlas tetrahedron [0, 1] 1 = (xAtlas tetrahedron [0] 1)⁻¹ ∧
      xAtlas tetrahedron [0, 1] 3 = xAtlas tetrahedron [0] 3 * xAtlas tetrahedron [0] 1 ∧
      xAtlas tetrahedron [0, 1] 0 = xAtlas tetrahedron [0] 0 * (1 + xAtlas tetrahedron [0] 1) ∧
      xAtlas tetrahedron [0, 1] 4 =
        xAtlas tetrahedron [0] 4 * (1 + (xAtlas tetrahedron [0] 1)⁻¹)⁻¹ := by
  have hl : ¬ (tetrahedron.flip 0).IsLoop 1 := by decide
  have h1 : (tetrahedron.flip 0).rot (1, false) = (0, true) := by decide
  have h2 : (tetrahedron.flip 0).rot (1, true) = (3, true) := by decide
  have h3 : (tetrahedron.flip 0).rot (0, true) = (3, false) := by decide
  have h4 : (tetrahedron.flip 0).rot (3, true) = (4, false) := by decide
  have e : xAtlas tetrahedron [0, 1] = xFlip (tetrahedron.flip 0) 1 (xAtlas tetrahedron [0]) :=
    xAtlas_concat tetrahedron 1 [0]
  have h0 : xAtlas tetrahedron [0] 1 ≠ 0 := xAtlas_ne_zero tetrahedron [0] 1
  have h0' : xAtlas tetrahedron [0] 1 + 1 ≠ 0 :=
    ((subtractionFree_xAtlas tetrahedron [0] 1).add .one).ne_zero
  rw [e]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [xFlip, if_neg hl, if_true]
  all_goals
    simp only [xFlip, if_neg hl, h1, h2, h3, h4]
    simp (config := {decide := true}) only [if_true, if_false, mul_one, one_mul]
  field_simp
  ring

/-- At the flip that makes a virus from an eye the coordinates of the two edges `2` and `5`
without an end at the vertices of the flipped edge `1` do not change. -/
theorem xAtlas_tetrahedron_eye_of_ne :
    xAtlas tetrahedron [0, 1] 2 = xAtlas tetrahedron [0] 2 ∧
      xAtlas tetrahedron [0, 1] 5 = xAtlas tetrahedron [0] 5 := by
  have hl : ¬ (tetrahedron.flip 0).IsLoop 1 := by decide
  have h1 : (tetrahedron.flip 0).rot (1, false) = (0, true) := by decide
  have h2 : (tetrahedron.flip 0).rot (1, true) = (3, true) := by decide
  have h3 : (tetrahedron.flip 0).rot (0, true) = (3, false) := by decide
  have h4 : (tetrahedron.flip 0).rot (3, true) = (4, false) := by decide
  have e : xAtlas tetrahedron [0, 1] = xFlip (tetrahedron.flip 0) 1 (xAtlas tetrahedron [0]) :=
    xAtlas_concat tetrahedron 1 [0]
  rw [e]
  refine ⟨?_, ?_⟩
  all_goals
    simp only [xFlip, if_neg hl, h1, h2, h3, h4]
    simp (config := {decide := true}) only [if_false, mul_one]

/-- The Ptolemy relation at the flip that makes a virus from an eye: after the flip of the
tetrahedron graph at the edge `0`, the quadrilateral around the edge `1` has the sides `0`, `3`,
`3`, `4` in this cyclic order, so the edge `3` occurs in both pairs of opposite sides. -/
theorem aAtlas_tetrahedron_eye :
    aAtlas tetrahedron [0, 1] 1 * aAtlas tetrahedron [0] 1 =
      aAtlas tetrahedron [0] 0 * aAtlas tetrahedron [0] 3 +
        aAtlas tetrahedron [0] 3 * aAtlas tetrahedron [0] 4 := by
  have hl : ¬ (tetrahedron.flip 0).IsLoop 1 := by decide
  have h1 : (tetrahedron.flip 0).rot (1, false) = (0, true) := by decide
  have h2 : (tetrahedron.flip 0).rot (1, true) = (3, true) := by decide
  have h3 : (tetrahedron.flip 0).rot (0, true) = (3, false) := by decide
  have h4 : (tetrahedron.flip 0).rot (3, true) = (4, false) := by decide
  have e : aAtlas tetrahedron [0, 1] =
      aFlip (tetrahedron.flip 0) 1 (aAtlas tetrahedron [0]) :=
    aAtlas_concat tetrahedron 1 [0]
  rw [e]
  exact aFlip_self_mul (tetrahedron.flip 0) 1 hl _ (aAtlas_ne_zero tetrahedron [0] 1)
    |>.trans (by rw [h1, h2, h3, h4])

/-- The Ptolemy relation at the bridge of the dumbbell graph: each circle gives two sides of
the quadrilateral around the bridge, and the two products of opposite sides are equal. -/
theorem aAtlas_dumbbell_flip :
    aAtlas dumbbell [1] 1 = 2 * coord 0 * coord 2 / coord 1 ∧
      aAtlas dumbbell [1] 0 = coord 0 ∧ aAtlas dumbbell [1] 2 = coord 2 := by
  have hl : ¬ dumbbell.IsLoop 1 := by decide
  have h1 : dumbbell.rot (1, false) = (0, false) := by decide
  have h2 : dumbbell.rot (1, true) = (2, false) := by decide
  have h3 : dumbbell.rot (0, false) = (0, true) := by decide
  have h4 : dumbbell.rot (2, false) = (2, true) := by decide
  have e : aAtlas dumbbell [1] = aFlip dumbbell 1 coord := by
    rfl
  rw [e]
  refine ⟨?_, aFlip_of_ne _ _ _ _ (by decide), aFlip_of_ne _ _ _ _ (by decide)⟩
  simp only [aFlip, if_neg hl, Function.update_self, h1, h2, h3, h4]
  ring

/-- On the torus with one puncture the `X`-coordinate of an edge is the square of the quotient
of the `A`-coordinates of the two other edges. -/
theorem toX_torus (a : Fin 3 → K) (e : Fin 3) : toX torus a e = (a (e + 1) / a (e + 2)) ^ 2 := by
  have h : ∀ e : Fin 3, e + 1 + 1 = e + 2 := by decide
  show a (e + 1) * a (e + 1) / (a (e + 1 + 1) * a (e + 1 + 1)) = _
  rw [h, div_pow, sq, sq]

/-- On the theta graph in the plane, the spine of the sphere with three punctures, the
projection of the `A`-space to the `X`-space is constant: all the `X`-coordinates are one. -/
theorem toX_pants (a : Fin 3 → K) (ha : ∀ e, a e ≠ 0) (e : Fin 3) : toX pants a e = 1 := by
  have h1 : ∀ e : Fin 3, e - 1 - 1 = e + 1 := by decide
  have h2 : ∀ e : Fin 3, e + 1 + 1 = e - 1 := by decide
  show a (e + 1) * a (e - 1) / (a (e + 1 + 1) * a (e - 1 - 1)) = 1
  rw [h1, h2, mul_comm, div_self (mul_ne_zero (ha _) (ha _))]

/-- On the tetrahedron graph the `X`-coordinate of the edge `0` is the cross-ratio of the
`A`-coordinates of the four edges around it. -/
theorem toX_tetrahedron (a : Fin 6 → K) : toX tetrahedron a 0 = a 1 * a 5 / (a 2 * a 3) :=
  rfl

/-- On the torus with one puncture the entries of the exchange matrix are `2` and `-2`. -/
theorem exchange_torus (e : Fin 3) :
    exchange torus e e = 0 ∧ exchange torus e (e + 1) = 2 ∧ exchange torus e (e + 2) = -2 := by
  revert e
  decide

/-- At the bridge of the dumbbell graph the exchange matrix vanishes, because each circle has an
end that follows an end of the bridge and an end that precedes one. There the formulas (10.2)
and (10.3) of the source would leave the coordinates of the circles unchanged, and the rule of
the flip is not the cluster rule. -/
theorem exchange_dumbbell : exchange dumbbell 1 0 = 0 ∧ exchange dumbbell 1 2 = 0 := by
  decide

end Examples

section CrossRatio

variable {E : Type*} (Γ : TrivalentRibbonGraph E) {K : Type*} [Field K]

/-- The cross-ratio (9.7) of the source for four points of the projective line with the affine
coordinates `a, b, c, d`: it is normalised so that the cross-ratio of `∞, -1, 0, t` is `t`. -/
def crossRatio (a b c d : K) : K := (a - b) * (c - d) / ((a - d) * (b - c))

/-- A flag at every hole, here a point of the affine line, gives a number at every edge: the
cross-ratio of the flags at the four holes around the edge, taken in the cyclic order of the
orientation and counted from an end of the dual diagonal. -/
def flagX (z : E × Bool → K) (e : E) : K :=
  crossRatio (z (e, false)) (z (Γ.rot (e, false))) (z (e, true)) (z (Γ.rot (e, true)))

/-- The quotient of differences of the flags at an edge end. -/
def endRatio (z : E × Bool → K) (d : E × Bool) : K :=
  (z d - z (Γ.rot d)) / (z (Γ.rot d) - z (Γ.rot (Γ.rot d)))

omit [Field K] in
/-- A function of the holes has the same value at an oriented edge and at the other orientation
of the edge end that follows it. -/
theorem apply_otherEnd_rot {z : E × Bool → K} (hz : ∀ d, z (Γ.left d) = z d) (d : E × Bool) :
    z (otherEnd (Γ.rot d)) = z d := by
  have h : Γ.left (otherEnd (Γ.rot d)) = d := (left_eq_iff Γ _ _).2 (otherEnd_otherEnd _).symm
  rw [← hz, h]

omit [Field K] in
/-- The hole on the right of an oriented edge is on the left of the edge end before it. -/
theorem apply_otherEnd {z : E × Bool → K} (hz : ∀ d, z (Γ.left d) = z d) (d : E × Bool) :
    z (otherEnd d) = z (Γ.rot (Γ.rot d)) := by
  have h := apply_otherEnd_rot Γ hz (Γ.rot (Γ.rot d))
  rwa [Γ.rot_rot_rot] at h

/-- The number at an edge is minus the product of the quotients at its two ends. -/
theorem flagX_eq {z : E × Bool → K} (hz : ∀ d, z (Γ.left d) = z d) (e : E) :
    flagX Γ z e = -(endRatio Γ z (e, false) * endRatio Γ z (e, true)) := by
  have h1 : z (e, true) = z (Γ.rot (Γ.rot (e, false))) := apply_otherEnd Γ hz (e, false)
  have h2 : z (e, false) = z (Γ.rot (Γ.rot (e, true))) := apply_otherEnd Γ hz (e, true)
  rw [flagX, crossRatio, endRatio, endRatio, ← h1, ← h2, div_mul_div_comm, ← div_neg]
  congr 1
  ring

variable [DecidableEq E] (k : E)

/-- The flags on the flipped graph: the hole on the left of an oriented edge other than `k` is
the same, and the flipped edge separates the holes on the left of the two edge ends that follow
its ends. -/
def flipFlags (z : E × Bool → K) (d : E × Bool) : K :=
  if d.1 = k then z (Γ.rot d) else z d

omit [DecidableEq E] in
/-- The quotient at an edge end that follows an end of the flipped edge. -/
theorem endRatio_p (N W E' S x : K) (hWE : E' ≠ W) (hES : E' ≠ S) (hNW : N ≠ W)
    (hx : x = crossRatio E' N W S) :
    (N - S) / (S - E') = (N - W) / (W - E') * (1 + x) := by
  have h1 := sub_ne_zero.2 hES
  have h2 := sub_ne_zero.2 hNW
  have h3 := sub_ne_zero.2 hWE.symm
  have h4 := sub_ne_zero.2 hES.symm
  subst hx
  unfold crossRatio
  field_simp
  ring

omit [DecidableEq E] in
/-- The quotient at an edge end that precedes an end of the flipped edge. -/
theorem endRatio_q (N W E' S x : K) (hWE : E' ≠ W) (hES : E' ≠ S) (hNW : N ≠ W)
    (hEN : E' ≠ N) (hWS : W ≠ S) (hNS : N ≠ S) (hx : x = crossRatio E' N W S) :
    (W - S) / (S - N) = (W - E') / (E' - N) * (1 + x⁻¹)⁻¹ := by
  have h1 := sub_ne_zero.2 hES
  have h2 := sub_ne_zero.2 hNW
  have h3 := sub_ne_zero.2 hWE
  have h4 := sub_ne_zero.2 hEN
  have h5 := sub_ne_zero.2 hWS
  have h6 := sub_ne_zero.2 hNS.symm
  have e : 1 + x⁻¹ = (E' - W) * (N - S) / ((E' - N) * (W - S)) := by
    subst hx
    rw [crossRatio, inv_div, one_add_div (mul_ne_zero h4 h5)]
    congr 1
    ring
  rw [e, inv_div]
  have h7 := sub_ne_zero.2 hNS
  field_simp
  ring

/-- The quotient at an edge end of an edge other than `k`, before and after the flip. -/
theorem endRatio_flipFlags (h : ¬ Γ.IsLoop k) {z : E × Bool → K}
    (hz : ∀ d, z (Γ.left d) = z d) (hne : ∀ d, z d ≠ z (Γ.rot d))
    (hNS : z (Γ.rot (k, false)) ≠ z (Γ.rot (k, true))) (d : E × Bool) (hd : d.1 ≠ k) :
    endRatio (Γ.flip k) (flipFlags Γ k z) d = endRatio Γ z d *
        ((if d = Γ.rot (k, false) then 1 + flagX Γ z k else 1) *
          (if d = Γ.rot (k, true) then 1 + flagX Γ z k else 1)) *
        ((if d = Γ.rot (Γ.rot (k, false)) then (1 + (flagX Γ z k)⁻¹)⁻¹ else 1) *
          (if d = Γ.rot (Γ.rot (k, true)) then (1 + (flagX Γ z k)⁻¹)⁻¹ else 1)) := by
  obtain ⟨⟨hpq, hpr, hps, hqr, hqs, hrs⟩, -, -⟩ := ends_ne Γ k h
  obtain ⟨hp, hq, hr, hs⟩ := fst_ne_of_not_isLoop Γ k h
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := flip_rot Γ k h
  have hW : z (k, true) = z (Γ.rot (Γ.rot (k, false))) := apply_otherEnd Γ hz (k, false)
  have hE : z (k, false) = z (Γ.rot (Γ.rot (k, true))) := apply_otherEnd Γ hz (k, true)
  have nEN : z (k, false) ≠ z (Γ.rot (k, false)) := hne _
  have nNW : z (Γ.rot (k, false)) ≠ z (k, true) := hW ▸ hne _
  have nWS : z (k, true) ≠ z (Γ.rot (k, true)) := hne _
  have nSE : z (k, false) ≠ z (Γ.rot (k, true)) := (hE ▸ hne (Γ.rot (k, true))).symm
  have nWE : z (k, false) ≠ z (k, true) := by
    have := hne (Γ.rot (Γ.rot (k, false)))
    rw [Γ.rot_rot_rot, ← hW] at this
    exact this.symm
  have a1 : ∀ x : E × Bool, x.1 ≠ k → flipFlags Γ k z x = z x := fun x hx => if_neg hx
  have af : flipFlags Γ k z (k, false) = z (Γ.rot (k, false)) := if_pos rfl
  have at' : flipFlags Γ k z (k, true) = z (Γ.rot (k, true)) := if_pos rfl
  by_cases e1 : d = Γ.rot (k, false)
  · subst e1
    rw [if_pos rfl, if_neg hpr, if_neg hpq, if_neg hps, mul_one, mul_one, mul_one,
      endRatio, endRatio, f6, f4, a1 _ hp, at', a1 _ hs, Γ.rot_rot_rot, ← hW, ← hE]
    exact endRatio_p _ _ _ _ _ nWE nSE nNW rfl
  by_cases e2 : d = Γ.rot (Γ.rot (k, false))
  · subst e2
    rw [if_neg hpq.symm, if_neg hqr, if_pos rfl, if_neg hqs, mul_one, mul_one, mul_one,
      endRatio, endRatio, f2, f3, a1 _ hq, a1 _ hr, af, Γ.rot_rot_rot, ← hW]
    exact endRatio_q _ _ _ _ _ nWE nSE nNW nEN nWS hNS rfl
  by_cases e3 : d = Γ.rot (k, true)
  · subst e3
    rw [if_neg hpr.symm, if_pos rfl, if_neg hqr.symm, if_neg hrs, one_mul, mul_one, mul_one,
      endRatio, endRatio, f3, f1, a1 _ hr, af, a1 _ hq, Γ.rot_rot_rot, ← hW, ← hE]
    refine endRatio_p _ _ _ _ _ nWE.symm nNW.symm nSE.symm ?_
    unfold flagX crossRatio
    rw [mul_comm (z (k, false) - _), show (z (k, false) - z (Γ.rot (k, true))) *
        (z (Γ.rot (k, false)) - z (k, true)) = (z (k, true) - z (Γ.rot (k, false))) *
        (z (Γ.rot (k, true)) - z (k, false)) by ring]
  by_cases e4 : d = Γ.rot (Γ.rot (k, true))
  · subst e4
    rw [if_neg hps.symm, if_neg hrs.symm, if_neg hqs.symm, if_pos rfl, mul_one, mul_one, one_mul,
      endRatio, endRatio, f5, f6, a1 _ hs, a1 _ hp, at', Γ.rot_rot_rot, ← hE]
    refine endRatio_q _ _ _ _ _ nWE.symm nNW.symm nSE.symm nWS nEN hNS.symm ?_
    unfold flagX crossRatio
    rw [mul_comm (z (k, false) - _), show (z (k, false) - z (Γ.rot (k, true))) *
        (z (Γ.rot (k, false)) - z (k, true)) = (z (k, true) - z (Γ.rot (k, false))) *
        (z (Γ.rot (k, true)) - z (k, false)) by ring]
  have hda : d ≠ (k, false) := fun e => hd (congrArg Prod.fst e)
  have hdb : d ≠ (k, true) := fun e => hd (congrArg Prod.fst e)
  have r1 : (Γ.flip k).rot d = Γ.rot d := flip_rot_of_ne Γ k d hda hdb e1 e2 e3 e4
  have r2 : (Γ.flip k).rot (Γ.rot d) = Γ.rot (Γ.rot d) :=
    flip_rot_of_ne Γ k _ (fun e => e2 (by rw [← Γ.rot_rot_rot d, e]))
      (fun e => e4 (by rw [← Γ.rot_rot_rot d, e])) (fun e => hda (Γ.rot.injective e))
      (fun e => e1 (Γ.rot.injective e)) (fun e => hdb (Γ.rot.injective e))
      (fun e => e3 (Γ.rot.injective e))
  have n1 : (Γ.rot d).1 ≠ k := fst_ne_of_ne k _ (fun e => e2 (by rw [← Γ.rot_rot_rot d, e]))
    (fun e => e4 (by rw [← Γ.rot_rot_rot d, e]))
  have n2 : (Γ.rot (Γ.rot d)).1 ≠ k := fst_ne_of_ne k _
    (fun e => e1 (by rw [← Γ.rot_rot_rot d, e])) (fun e => e3 (by rw [← Γ.rot_rot_rot d, e]))
  rw [endRatio, r1, r2, a1 _ hd, a1 _ n1, a1 _ n2, if_neg e1, if_neg e2, if_neg e3, if_neg e4,
    mul_one, mul_one, mul_one, endRatio]

omit [Field K] in
/-- The flags on the flipped graph are again functions of the holes. -/
theorem flipFlags_left (h : ¬ Γ.IsLoop k) {z : E × Bool → K} (hz : ∀ d, z (Γ.left d) = z d)
    (d : E × Bool) : flipFlags Γ k z ((Γ.flip k).left d) = flipFlags Γ k z d := by
  obtain ⟨hp, hq, hr, hs⟩ := fst_ne_of_not_isLoop Γ k h
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := flip_rot Γ k h
  have key : ∀ x, flipFlags Γ k z (otherEnd ((Γ.flip k).rot x)) = flipFlags Γ k z x := by
    intro x
    have hzr := apply_otherEnd_rot Γ hz
    have no : ∀ y : E × Bool, (otherEnd y).1 = y.1 := fun _ => rfl
    by_cases x1 : x = (k, false)
    · rw [x1, f1, flipFlags, if_neg (by rwa [no]), flipFlags, if_pos rfl, hzr]
    by_cases x2 : x = (k, true)
    · rw [x2, f4, flipFlags, if_neg (by rwa [no]), flipFlags, if_pos rfl, hzr]
    by_cases x3 : x = Γ.rot (k, false)
    · rw [x3, f6]
      show flipFlags Γ k z (k, false) = _
      simp only [flipFlags, if_pos, if_neg hp]
    by_cases x4 : x = Γ.rot (Γ.rot (k, false))
    · rw [x4, f2, flipFlags, if_neg (by rwa [no]), flipFlags, if_neg hq, hzr,
        ← apply_otherEnd Γ hz]
      rfl
    by_cases x5 : x = Γ.rot (k, true)
    · rw [x5, f3]
      show flipFlags Γ k z (k, true) = _
      simp only [flipFlags, if_pos, if_neg hr]
    by_cases x6 : x = Γ.rot (Γ.rot (k, true))
    · rw [x6, f5, flipFlags, if_neg (by rwa [no]), flipFlags, if_neg hs, hzr,
        ← apply_otherEnd Γ hz]
      rfl
    have n0 : x.1 ≠ k := fst_ne_of_ne k _ x1 x2
    have n1 : (Γ.rot x).1 ≠ k := fst_ne_of_ne k _ (fun e => x4 (by rw [← Γ.rot_rot_rot x, e]))
      (fun e => x6 (by rw [← Γ.rot_rot_rot x, e]))
    rw [flip_rot_of_ne Γ k x x1 x2 x3 x4 x5 x6, flipFlags, if_neg (by rwa [no]), flipFlags,
      if_neg n0, hzr]
  have e : d = otherEnd ((Γ.flip k).rot ((Γ.flip k).left d)) :=
    ((left_eq_iff (Γ.flip k) d _).1 rfl).symm ▸ (otherEnd_otherEnd d).symm
  conv_rhs => rw [e, key]

/-- **The rule of the picture (12.11) is the change of cross-ratios under a change of the
diagonal.** For flags at the holes whose neighbours are different, the cross-ratios at the
edges of the flipped graph are obtained by the rule for a flip from those at the edges of the
graph. The orientation of the surface enters through the order of the four flags, so the
mirror rule does not satisfy this. -/
theorem xFlip_flagX (h : ¬ Γ.IsLoop k) {z : E × Bool → K}
    (hz : ∀ d, z (Γ.left d) = z d) (hne : ∀ d, z d ≠ z (Γ.rot d))
    (hNS : z (Γ.rot (k, false)) ≠ z (Γ.rot (k, true))) :
    xFlip Γ k (flagX Γ z) = flagX (Γ.flip k) (flipFlags Γ k z) := by
  obtain ⟨hp, hq, hr, hs⟩ := fst_ne_of_not_isLoop Γ k h
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := flip_rot Γ k h
  funext e
  by_cases he : e = k
  · subst he
    rw [xFlip_self Γ e h, flagX, flagX, f1, f4, crossRatio, crossRatio, inv_div]
    simp only [flipFlags, if_pos, if_neg hq, if_neg hs]
    have hW : z (e, true) = z (Γ.rot (Γ.rot (e, false))) := apply_otherEnd Γ hz (e, false)
    have hE : z (e, false) = z (Γ.rot (Γ.rot (e, true))) := apply_otherEnd Γ hz (e, true)
    rw [← hW, ← hE]
    rw [show (z (Γ.rot (e, false)) - z (e, true)) * (z (Γ.rot (e, true)) - z (e, false)) =
      -((z (e, false) - z (Γ.rot (e, true))) * (z (Γ.rot (e, false)) - z (e, true))) by ring,
      show (z (Γ.rot (e, false)) - z (e, false)) * (z (e, true) - z (Γ.rot (e, true))) =
      -((z (e, false) - z (Γ.rot (e, false))) * (z (e, true) - z (Γ.rot (e, true)))) by ring,
      neg_div_neg_eq]
  · rw [xFlip, if_neg h]
    simp only [if_neg he]
    rw [flagX_eq (Γ.flip k) (flipFlags_left Γ k h hz), endRatio_flipFlags Γ k h hz hne hNS _ he,
      endRatio_flipFlags Γ k h hz hne hNS _ he, flagX_eq Γ hz e,
      ← ite_ends_mul (Γ.rot (k, false)), ← ite_ends_mul (Γ.rot (k, true)),
      ← ite_ends_mul (Γ.rot (Γ.rot (k, false))), ← ite_ends_mul (Γ.rot (Γ.rot (k, true)))]
    ring

/-- Flags at the faces of the tetrahedron graph with the coordinates of their numbers. -/
theorem xFlip_flagX_tetrahedron :
    xFlip tetrahedron 0 (flagX tetrahedron fun d => ((tetrahedronFace d : ℕ) : ℚ)) =
      flagX (tetrahedron.flip 0)
        (flipFlags tetrahedron 0 fun d => ((tetrahedronFace d : ℕ) : ℚ)) :=
  xFlip_flagX tetrahedron 0 (by decide)
    (fun d => congrArg _ (congrArg Fin.val (tetrahedron_left_invariant d)))
    (fun d h => (by decide : ∀ d, tetrahedronFace d ≠ tetrahedronFace (tetrahedron.rot d)) d
      (Fin.val_injective (Nat.cast_injective h)))
    (fun h => (by decide : tetrahedronFace (tetrahedron.rot (0, false)) ≠
      tetrahedronFace (tetrahedron.rot (0, true))) (Fin.val_injective (Nat.cast_injective h)))

end CrossRatio

section Degree

variable {E : Type*} [DecidableEq E]

/-- The coordinates of the `A`-space have degree one: doubling the point doubles the value of
every coordinate in every chart joined to the first by flips. -/
theorem aChart_double (Γ : TrivalentRibbonGraph E) (v v' : E → ℚ) (w : List E)
    (a : E → FractionRing (MvPolynomial E ℤ)) (m : ℚ) (hm : 0 < m)
    (ha : ∀ e, ∃ c, HasPositiveValue v (a e) c ∧ HasPositiveValue v' (a e) (m * c)) (e : E) :
    ∃ c, HasPositiveValue v (aChart Γ a w e) c ∧
      HasPositiveValue v' (aChart Γ a w e) (m * c) := by
  induction w generalizing Γ a with
  | nil => exact ha e
  | cons k w ih =>
    refine ih (Γ.flip k) (aFlip Γ k a) fun e => ?_
    unfold aFlip
    split_ifs with hl
    · exact ha e
    by_cases he : e = k
    · subst he
      rw [Function.update_self]
      obtain ⟨p, hp, hp'⟩ := ha (Γ.rot (e, false)).1
      obtain ⟨q, hq, hq'⟩ := ha (Γ.rot (Γ.rot (e, false))).1
      obtain ⟨r, hr, hr'⟩ := ha (Γ.rot (e, true)).1
      obtain ⟨s, hs, hs'⟩ := ha (Γ.rot (Γ.rot (e, true))).1
      obtain ⟨c, hc, hc'⟩ := ha e
      refine ⟨_, ((hp.mul hr).add (hq.mul hs)).div hc, ?_⟩
      have hc0 := hc.pos
      convert ((hp'.mul hr').add (hq'.mul hs')).div hc' using 1
      field_simp
    · rw [Function.update_of_ne he]
      exact ha e

/-- **The involution of all the holes does not give a chart of a ribbon graph.** Its coordinates
have degree minus one, those of the ribbon graphs degree one. So the images of the charts under
the involutions are new charts of the atlas of the `A`-space. -/
theorem extendedChart_univ_ne [Fintype E] (Γ : TrivalentRibbonGraph E) (w w' : List E) (e : E) :
    extendedChart Γ (Finset.univ, w) e ≠ aAtlas Γ w' e := by
  intro h
  have X : ∀ (t : ℚ), 0 < t → ∀ e : E, HasPositiveValue (fun _ : E => t) (coord e) t :=
    fun t ht e => hasPositiveValue_X e ht
  have H1 : ∃ c, HasPositiveValue (fun _ : E => (1 : ℚ)) (aAtlas Γ w' e) c ∧
      HasPositiveValue (fun _ : E => (2 : ℚ)) (aAtlas Γ w' e) (2 * c) := by
    refine aChart_double Γ _ _ w' _ 2 two_pos (fun e => ⟨1, ?_, ?_⟩) e
    · exact X 1 one_pos e
    · rw [mul_one]
      exact X 2 two_pos e
  have H2 : ∃ c, HasPositiveValue (fun _ : E => (1 : ℚ)) (extendedChart Γ (Finset.univ, w) e) c ∧
      HasPositiveValue (fun _ : E => (2 : ℚ)) (extendedChart Γ (Finset.univ, w) e) (2⁻¹ * c) := by
    rw [extendedChart_eq]
    refine aChart_double Γ _ _ w _ 2⁻¹ (by norm_num) (fun e => ?_) e
    have hα : ∀ (t : ℚ), 0 < t → ∀ p : Γ.Hole, HasPositiveValue (fun _ : E => t)
        (horocycleLength Γ coord p)
        (∑ _d ∈ Finset.univ.filter fun d => Γ.hole d = p, t / (t * t)) := by
      intro t ht p
      rw [horocycleLength, ← Finset.sum_filter]
      obtain ⟨d, rfl⟩ := hole_surjective Γ p
      exact HasPositiveValue.sum (s := Finset.univ.filter fun d' => Γ.hole d' = Γ.hole d)
        ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, rfl⟩⟩
        fun d _ => (X t ht _).div ((X t ht _).mul (X t ht _))
    simp only [twist, Finset.mem_univ, if_true]
    refine ⟨_, ((X 1 one_pos e).mul (hα 1 one_pos _)).mul (hα 1 one_pos _), ?_⟩
    convert ((X 2 two_pos e).mul (hα 2 two_pos _)).mul (hα 2 two_pos _) using 1
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  obtain ⟨c, hc, hc'⟩ := H1
  obtain ⟨c₂, hd, hd'⟩ := H2
  rw [h] at hd hd'
  have e1 := hc.unique hd
  have e2 := hc'.unique hd'
  have := hc.pos
  rw [← e1] at e2
  linarith

end Degree

section Compatibility

variable {E : Type*} [DecidableEq E]

/-- If the coordinates `x` and `y` have equal values at the points `v` and `v'`, so do the
coordinates after any sequence of flips. -/
theorem xChart_value (Γ : TrivalentRibbonGraph E) (v v' : E → ℚ) (w : List E)
    (x y : E → FractionRing (MvPolynomial E ℤ))
    (h : ∀ e, ∃ c, HasPositiveValue v (x e) c ∧ HasPositiveValue v' (y e) c) (e : E) :
    ∃ c, HasPositiveValue v (xChart Γ x w e) c ∧ HasPositiveValue v' (xChart Γ y w e) c := by
  induction w generalizing Γ x y with
  | nil => exact h e
  | cons k w ih =>
    refine ih (Γ.flip k) (xFlip Γ k x) (xFlip Γ k y) fun e => ?_
    obtain ⟨c, hc, hc'⟩ := h k
    obtain ⟨d, hd, hd'⟩ := h e
    unfold xFlip
    by_cases hl : Γ.IsLoop k
    · simp only [if_pos hl]
      exact ⟨_, hd, hd'⟩
    by_cases he : e = k
    · simp only [if_neg hl, if_pos he]
      exact ⟨_, hc.inv, hc'.inv⟩
    simp only [if_neg hl, if_neg he]
    have F := hasPositiveValue_one.add hc
    have G := (hasPositiveValue_one.add hc.inv).inv
    have F' := hasPositiveValue_one.add hc'
    have G' := (hasPositiveValue_one.add hc'.inv).inv
    have one := @hasPositiveValue_one
    exact ⟨_, (hd.mul ((F.ite one).mul (F.ite one))).mul ((G.ite one).mul (G.ite one)),
      (hd'.mul ((F'.ite one).mul (F'.ite one))).mul ((G'.ite one).mul (G'.ite one))⟩

/-- **The projection `p` of the `A`-space to the `X`-space carries every chart of the one
atlas to the chart of the other.** At a point of the `A`-space with positive coordinates `a`,
every coordinate of the `X`-atlas, taken at the projection of `a`, has the value of the
projection (9.6) of the coordinates of the `A`-atlas in the chart with the same flips and any
set of holes. -/
theorem hasPositiveValue_xAtlas_toX [Fintype E] (Γ : TrivalentRibbonGraph E) (a : E → ℚ)
    (ha : ∀ e, 0 < a e) (σ : Finset Γ.Hole) (w : List E) (e : E) :
    ∃ c, HasPositiveValue (toX Γ a) (xAtlas Γ w e) c ∧
      HasPositiveValue a (toX (flips Γ w) (extendedChart Γ (σ, w)) e) c := by
  rw [toX_extendedChart]
  refine xChart_value Γ _ _ w coord (toX Γ coord) (fun e => ⟨toX Γ a e, ?_, ?_⟩) e
  · exact hasPositiveValue_X e (div_pos (mul_pos (ha _) (ha _)) (mul_pos (ha _) (ha _)))
  · have X : ∀ e : E, HasPositiveValue a (coord e) (a e) := fun e => hasPositiveValue_X e (ha e)
    exact ((X _).mul (X _)).div ((X _).mul (X _))

end Compatibility

section Pentagon

/-- The four edges around the edge `k` of a graph: those after and before its two ends. -/
def around (G : TrivalentRibbonGraph (Fin 6)) (k : Fin 6) : Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
  ((G.rot (k, false)).1, (G.rot (G.rot (k, false))).1, (G.rot (k, true)).1,
    (G.rot (G.rot (k, true))).1)

variable {K : Type*} [Field K]

/-- The flip of the `A`-coordinates, with the four edges around the flipped edge given. -/
theorem aFlip_around (G : TrivalentRibbonGraph (Fin 6)) (k p q r s : Fin 6) (h : ¬ G.IsLoop k)
    (e : around G k = (p, q, r, s)) (a : Fin 6 → K) :
    aFlip G k a = Function.update a k ((a p * a r + a q * a s) / a k) := by
  simp only [around, Prod.mk.injEq] at e
  rw [aFlip, if_neg h, e.1, e.2.1, e.2.2.1, e.2.2.2]

/-- The flip of the `X`-coordinates, with the four edges around the flipped edge given. -/
theorem xFlip_around (G : TrivalentRibbonGraph (Fin 6)) (k p q r s : Fin 6) (h : ¬ G.IsLoop k)
    (e : around G k = (p, q, r, s)) (x : Fin 6 → K) :
    xFlip G k x = fun i => if i = k then (x k)⁻¹ else x i *
      ((if p = i then 1 + x k else 1) * (if r = i then 1 + x k else 1)) *
      ((if q = i then (1 + (x k)⁻¹)⁻¹ else 1) * (if s = i then (1 + (x k)⁻¹)⁻¹ else 1)) := by
  simp only [around, Prod.mk.injEq] at e
  rw [xFlip, if_neg h, e.1, e.2.1, e.2.2.1, e.2.2.2]

/-- Five alternating flips at the edges `0` and `1` of the tetrahedron graph, for coordinates
`a` of the `A`-space with the sums that occur not zero. -/
theorem aFlip_pentagon (a : Fin 6 → K) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0)
    (hA : a 1 * a 5 + a 2 * a 3 ≠ 0) (hB : a 1 * a 5 + a 2 * a 3 + a 0 * a 4 ≠ 0)
    (hC : a 2 * a 3 + a 0 * a 4 ≠ 0) :
    aChart tetrahedron a [0, 1, 0, 1, 0] = fun e => a (Equiv.swap 0 1 e) := by
  have hB' : a 3 * a 2 + a 0 * a 4 + a 1 * a 5 ≠ 0 := fun h => hB (by rw [← h]; ring)
  have hB'' : a 1 * a 5 + a 3 * a 2 + a 0 * a 4 ≠ 0 := fun h => hB (by rw [← h]; ring)
  have hC' : a 3 * a 2 + a 0 * a 4 ≠ 0 := fun h => hC (by rw [← h]; ring)
  have s1 : aFlip tetrahedron 0 a = ![(a 1 * a 5 + a 2 * a 3) / a 0, a 1, a 2, a 3, a 4, a 5] := by
    rw [aFlip_around tetrahedron 0 1 2 5 3 (by decide) (by decide)]
    funext e
    fin_cases e <;> simp
  have s2 : aFlip (tetrahedron.flip 0) 1
      ![(a 1 * a 5 + a 2 * a 3) / a 0, a 1, a 2, a 3, a 4, a 5] =
      ![(a 1 * a 5 + a 2 * a 3) / a 0,
        a 3 * (a 1 * a 5 + a 2 * a 3 + a 0 * a 4) / (a 0 * a 1), a 2, a 3, a 4, a 5] := by
    rw [aFlip_around (tetrahedron.flip 0) 1 0 3 3 4 (by decide) (by decide)]
    funext e
    fin_cases e <;> simp
    field_simp
  have s3 : aFlip ((tetrahedron.flip 0).flip 1) 0
      ![(a 1 * a 5 + a 2 * a 3) / a 0,
        a 3 * (a 1 * a 5 + a 2 * a 3 + a 0 * a 4) / (a 0 * a 1), a 2, a 3, a 4, a 5] =
      ![(a 2 * a 3 + a 0 * a 4) / a 1,
        a 3 * (a 1 * a 5 + a 2 * a 3 + a 0 * a 4) / (a 0 * a 1), a 2, a 3, a 4, a 5] := by
    rw [aFlip_around ((tetrahedron.flip 0).flip 1) 0 2 5 1 4 (by decide +kernel)
      (by decide +kernel)]
    funext e
    fin_cases e <;> simp
    field_simp
    ring
  have s4 : aFlip (((tetrahedron.flip 0).flip 1).flip 0) 1
      ![(a 2 * a 3 + a 0 * a 4) / a 1,
        a 3 * (a 1 * a 5 + a 2 * a 3 + a 0 * a 4) / (a 0 * a 1), a 2, a 3, a 4, a 5] =
      ![(a 2 * a 3 + a 0 * a 4) / a 1, a 0, a 2, a 3, a 4, a 5] := by
    rw [aFlip_around (((tetrahedron.flip 0).flip 1).flip 0) 1 3 3 0 5 (by decide +kernel)
      (by decide +kernel)]
    funext e
    fin_cases e <;> simp
    field_simp
    ring
  have s5 : aFlip ((((tetrahedron.flip 0).flip 1).flip 0).flip 1) 0
      ![(a 2 * a 3 + a 0 * a 4) / a 1, a 0, a 2, a 3, a 4, a 5] =
      fun e => a (Equiv.swap 0 1 e) := by
    rw [aFlip_around ((((tetrahedron.flip 0).flip 1).flip 0).flip 1) 0 1 3 4 2 (by decide +kernel)
      (by decide +kernel)]
    funext e
    fin_cases e <;> simp [Equiv.swap_apply_def]
    field_simp
    ring
  simp only [aChart, s1, s2, s3, s4, s5]

/-- Five alternating flips at the edges `0` and `1` of the tetrahedron graph, for coordinates
`x` of the `X`-space with the sums that occur not zero. -/
theorem xFlip_pentagon (x : Fin 6 → K) (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) (hA : 1 + x 0 ≠ 0)
    (hB : 1 + x 1 ≠ 0) (hD : 1 + x 1 + x 0 * x 1 ≠ 0) :
    xChart tetrahedron x [0, 1, 0, 1, 0] = fun e => x (Equiv.swap 0 1 e) := by
  have hA' : x 0 + 1 ≠ 0 := by rwa [add_comm]
  have hB' : x 1 + 1 ≠ 0 := by rwa [add_comm]
  have hE : 1 + x 1 * (1 + x 0) ≠ 0 := by
    intro h
    exact hD (by rw [← h]; ring)
  have hF : (1 + x 0) * (1 + x 1) ≠ 0 := mul_ne_zero hA hB
  have hD' : 1 + x 0 * x 1 + x 1 ≠ 0 := fun h => hD (by rw [← h]; ring)
  have hD'' : x 0 * x 1 + x 1 + 1 ≠ 0 := fun h => hD (by rw [← h]; ring)
  have hD4 : (1 + x 0) * x 1 + 1 ≠ 0 := fun h => hD (by rw [← h]; ring)
  have hD5 : 1 + x 1 + x 1 * x 0 ≠ 0 := fun h => hD (by rw [← h]; ring)
  have hG : 1 + x 1 + x 0 * x 1 + x 0 ≠ 0 := fun h => hF (by rw [← h]; ring)
  have hG' : 1 + x 1 + x 1 * x 0 + x 0 ≠ 0 := fun h => hF (by rw [← h]; ring)
  have hG'' : 1 + x 0 / (1 + x 1 + x 1 * x 0) ≠ 0 := by
    rw [one_add_div hD5]
    exact div_ne_zero hG' hD5
  have hD3 : 1 + x 1 * x 0 + x 1 ≠ 0 := fun h => hD (by rw [← h]; ring)
  have s1 : xFlip tetrahedron 0 x = ![(x 0)⁻¹, x 1 * (1 + x 0), x 2 * (x 0 / (1 + x 0)),
      x 3 * (x 0 / (1 + x 0)), x 4, x 5 * (1 + x 0)] := by
    rw [xFlip_around tetrahedron 0 1 2 5 3 (by decide) (by decide)]
    funext e
    fin_cases e <;> simp (config := {decide := true})
    all_goals field_simp
    all_goals exact Or.inl (by ring)
  have s2 : xFlip (tetrahedron.flip 0) 1
      ![(x 0)⁻¹, x 1 * (1 + x 0), x 2 * (x 0 / (1 + x 0)),
        x 3 * (x 0 / (1 + x 0)), x 4, x 5 * (1 + x 0)] =
      ![(1 + x 1 + x 0 * x 1) / x 0, (x 1 * (1 + x 0))⁻¹, x 2 * (x 0 / (1 + x 0)),
        x 3 * (x 0 * x 1), x 4 * (x 1 * (1 + x 0) / (1 + x 1 + x 0 * x 1)),
        x 5 * (1 + x 0)] := by
    rw [xFlip_around (tetrahedron.flip 0) 1 0 3 3 4 (by decide) (by decide)]
    funext e
    fin_cases e <;> simp (config := {decide := true})
    all_goals field_simp
    all_goals first | exact Or.inl (by ring) | ring
  have s3 : xFlip ((tetrahedron.flip 0).flip 1) 0
      ![(1 + x 1 + x 0 * x 1) / x 0, (x 1 * (1 + x 0))⁻¹, x 2 * (x 0 / (1 + x 0)),
        x 3 * (x 0 * x 1), x 4 * (x 1 * (1 + x 0) / (1 + x 1 + x 0 * x 1)),
        x 5 * (1 + x 0)] =
      ![x 0 / (1 + x 1 + x 0 * x 1), (1 + x 1) / (x 0 * x 1), x 2 * (1 + x 1),
        x 3 * (x 0 * x 1), x 4 * (x 1 / (1 + x 1)),
        x 5 * ((1 + x 1 + x 0 * x 1) / (1 + x 1))] := by
    rw [xFlip_around ((tetrahedron.flip 0).flip 1) 0 2 5 1 4 (by decide +kernel)
      (by decide +kernel)]
    have e' : (1 + ((1 + x 1 + x 0 * x 1) / x 0)) = (1 + x 0) * (1 + x 1) / x 0 := by
      field_simp
      ring
    funext e
    fin_cases e <;> simp (config := {decide := true}) [e']
    all_goals field_simp
    all_goals first | exact Or.inl (by ring) | ring
  have s4 : xFlip (((tetrahedron.flip 0).flip 1).flip 0) 1
      ![x 0 / (1 + x 1 + x 0 * x 1), (1 + x 1) / (x 0 * x 1), x 2 * (1 + x 1),
        x 3 * (x 0 * x 1), x 4 * (x 1 / (1 + x 1)),
        x 5 * ((1 + x 1 + x 0 * x 1) / (1 + x 1))] =
      ![(x 1)⁻¹, x 0 * x 1 / (1 + x 1), x 2 * (1 + x 1), x 3 * (1 + x 1),
        x 4 * (x 1 / (1 + x 1)), x 5] := by
    rw [xFlip_around (((tetrahedron.flip 0).flip 1).flip 0) 1 3 3 0 5 (by decide +kernel)
      (by decide +kernel)]
    have e' : (1 + ((1 + x 1) / (x 0 * x 1))) = (1 + x 1 + x 0 * x 1) / (x 0 * x 1) := by
      field_simp
      ring
    funext e
    fin_cases e <;> simp (config := {decide := true}) [e']
    all_goals field_simp
  have s5 : xFlip ((((tetrahedron.flip 0).flip 1).flip 0).flip 1) 0
      ![(x 1)⁻¹, x 0 * x 1 / (1 + x 1), x 2 * (1 + x 1), x 3 * (1 + x 1),
        x 4 * (x 1 / (1 + x 1)), x 5] = fun e => x (Equiv.swap 0 1 e) := by
    rw [xFlip_around ((((tetrahedron.flip 0).flip 1).flip 0).flip 1) 0 1 3 4 2 (by decide +kernel)
      (by decide +kernel)]
    funext e
    fin_cases e <;> simp (config := {decide := true}) [Equiv.swap_apply_def]
    all_goals field_simp
    all_goals first | exact Or.inl (by ring) | ring
  simp only [xChart, s1, s2, s3, s4, s5]

/-- The pentagon relation in the coordinates of the `A`-space: five alternating flips at two
edges with one common vertex give back the coordinates of the tetrahedron graph, with the two
edges exchanged. -/
theorem aAtlas_tetrahedron_pentagon :
    aAtlas tetrahedron [0, 1, 0, 1, 0] = fun e => coord (Equiv.swap 0 1 e) := by
  have S : ∀ e : Fin 6, SubtractionFree (coord e) := SubtractionFree.coord
  show aChart tetrahedron coord [0, 1, 0, 1, 0] = _
  exact aFlip_pentagon coord (S 0).ne_zero (S 1).ne_zero (S 3).ne_zero
    (((S 1).mul (S 5)).add ((S 2).mul (S 3))).ne_zero
    ((((S 1).mul (S 5)).add ((S 2).mul (S 3))).add ((S 0).mul (S 4))).ne_zero
    (((S 2).mul (S 3)).add ((S 0).mul (S 4))).ne_zero

/-- The pentagon relation in the coordinates of the `X`-space. -/
theorem xAtlas_tetrahedron_pentagon :
    xAtlas tetrahedron [0, 1, 0, 1, 0] = fun e => coord (Equiv.swap 0 1 e) := by
  have S : ∀ e : Fin 6, SubtractionFree (coord e) := SubtractionFree.coord
  exact xFlip_pentagon coord (S 0).ne_zero (S 1).ne_zero (SubtractionFree.one.add (S 0)).ne_zero
    (SubtractionFree.one.add (S 1)).ne_zero
    ((SubtractionFree.one.add (S 1)).add ((S 0).mul (S 1))).ne_zero

end Pentagon

section Tropical

variable {E : Type*} {n : E → ℤ}

/-- The tropical value of a coordinate function at a point is the coordinate of the point. -/
theorem hasTropicalValue_coord (e : E) : HasTropicalValue n (coord e) (n e) :=
  hasTropicalValue_X e

/-- A rational function without subtraction has a tropical value at every point with integer
coordinates, and only one. -/
theorem SubtractionFree.existsUnique_hasTropicalValue {f : FractionRing (MvPolynomial E ℤ)}
    (h : SubtractionFree f) (n : E → ℤ) : ∃! t, HasTropicalValue n f t := by
  have key : ∃ t, HasTropicalValue n f t := by
    induction h with
    | coord e => exact ⟨_, hasTropicalValue_coord e⟩
    | one => exact ⟨_, hasTropicalValue_one⟩
    | add _ _ ih ih' =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨c', hc'⟩ := ih'
      exact ⟨_, hc.add hc'⟩
    | mul _ _ ih ih' =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨c', hc'⟩ := ih'
      exact ⟨_, hc.mul hc'⟩
    | inv _ ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨_, hc.inv⟩
  obtain ⟨t, ht⟩ := key
  exact ⟨t, ht, fun t' ht' => ht'.unique ht⟩

variable [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E)

/-- **The rule (12.9) for the flip of `X`-laminations is the tropical limit of the rule (12.11)
for the flip of the coordinates of the `X`-space.** If the coordinates `x` have the tropical
values `m`, then the flipped coordinates have the tropical values given by (12.9): the value of
the flipped edge changes its sign, and the value of every other edge grows by `max 0 (m k)` for
each of its ends that follows an end of `k` and by `- max 0 (- m k)` for each of its ends that
precedes one. -/
theorem hasTropicalValue_xFlip {x : E → FractionRing (MvPolynomial E ℤ)} {m : E → ℤ}
    (hx : ∀ e, HasTropicalValue n (x e) (m e)) (h : ¬ Γ.IsLoop k) (e : E) :
    HasTropicalValue n (xFlip Γ k x e)
      (if e = k then -m k
        else m e +
          ((if (Γ.rot (k, false)).1 = e then max 0 (m k) else 0) +
            (if (Γ.rot (k, true)).1 = e then max 0 (m k) else 0)) +
          ((if (Γ.rot (Γ.rot (k, false))).1 = e then -max 0 (-m k) else 0) +
            (if (Γ.rot (Γ.rot (k, true))).1 = e then -max 0 (-m k) else 0))) := by
  have H1 := hasTropicalValue_one.add (hx k)
  have H2 := (hasTropicalValue_one.add (hx k).inv).inv
  by_cases he : e = k
  · subst he
    rw [xFlip_self Γ e h, if_pos rfl]
    exact (hx e).inv
  · simp only [xFlip, if_neg h, if_neg he]
    exact ((hx e).mul ((H1.ite hasTropicalValue_one).mul (H1.ite hasTropicalValue_one))).mul
      ((H2.ite hasTropicalValue_one).mul (H2.ite hasTropicalValue_one))

/-- **The rule (12.5) for the flip of `A`-laminations is the tropical limit of the Ptolemy
relation (12.10).** If the coordinates `a` have the tropical values `m`, then after the flip
the coordinate of the flipped edge has the tropical value
`max (m p + m r) (m q + m s) - m k`, for the edges of the ends `p, q` and `r, s` at the two
vertices of `k`, and the tropical values of the other coordinates do not change. -/
theorem hasTropicalValue_aFlip {a : E → FractionRing (MvPolynomial E ℤ)} {m : E → ℤ}
    (ha : ∀ e, HasTropicalValue n (a e) (m e)) (h : ¬ Γ.IsLoop k) (e : E) :
    HasTropicalValue n (aFlip Γ k a e)
      (Function.update m k
        (max (m (Γ.rot (k, false)).1 + m (Γ.rot (k, true)).1)
          (m (Γ.rot (Γ.rot (k, false))).1 + m (Γ.rot (Γ.rot (k, true))).1) - m k) e) := by
  rw [aFlip, if_neg h]
  by_cases he : e = k
  · subst he
    rw [Function.update_self, Function.update_self]
    exact (((ha _).mul (ha _)).add ((ha _).mul (ha _))).div (ha e)
  · rw [Function.update_of_ne he, Function.update_of_ne he]
    exact ha e

/-- Every coordinate of every chart of the atlas of the `X`-space has exactly one tropical
value at every point with integer coordinates: a point with integer coordinates in the first
chart has a vector of integer coordinates in every chart. -/
theorem existsUnique_hasTropicalValue_xAtlas (n : E → ℤ) (w : List E) (e : E) :
    ∃! t, HasTropicalValue n (xAtlas Γ w e) t :=
  (subtractionFree_xAtlas Γ w e).existsUnique_hasTropicalValue n

/-- The tropical coordinates in the chart after one more flip are obtained from those in the
chart before by the rule (12.9) for the flip of the graph that was reached. -/
theorem hasTropicalValue_xAtlas_concat (w : List E) {m : E → ℤ}
    (hm : ∀ e, HasTropicalValue n (xAtlas Γ w e) (m e)) (h : ¬ (flips Γ w).IsLoop k) (e : E) :
    HasTropicalValue n (xAtlas Γ (w ++ [k]) e)
      (if e = k then -m k
        else m e +
          ((if ((flips Γ w).rot (k, false)).1 = e then max 0 (m k) else 0) +
            (if ((flips Γ w).rot (k, true)).1 = e then max 0 (m k) else 0)) +
          ((if ((flips Γ w).rot ((flips Γ w).rot (k, false))).1 = e then -max 0 (-m k) else 0) +
            (if ((flips Γ w).rot ((flips Γ w).rot (k, true))).1 = e
              then -max 0 (-m k) else 0))) := by
  rw [xAtlas_concat]
  exact hasTropicalValue_xFlip (flips Γ w) k hm h e

variable [Fintype E]

/-- The sum of the tropical coordinates of a point of the `X`-space is the same in every
chart, since the product of the coordinates is the same function in every chart. -/
theorem sum_tropical_xAtlas (w : List E) {m : E → ℤ}
    (hm : ∀ e, HasTropicalValue n (xAtlas Γ w e) (m e)) : ∑ e, m e = ∑ e, n e := by
  have h1 := HasTropicalValue.prod (s := Finset.univ) fun e _ => hm e
  have h2 := HasTropicalValue.prod (s := Finset.univ) (n := n) (f := coord) (w := n)
    fun e _ => hasTropicalValue_coord e
  rw [prod_xAtlas] at h1
  exact h1.unique h2

/-- The tropical limit of the horocycle length of a hole: the largest, over the corners at the
hole, of the tropical value of the side opposite to the corner minus those of the two sides at
the corner. -/
theorem hasTropicalValue_horocycleLength {a : E → FractionRing (MvPolynomial E ℤ)} {m : E → ℤ}
    (ha : ∀ e, HasTropicalValue n (a e) (m e)) (p : Γ.Hole)
    (hp : (Finset.univ.filter fun d => Γ.hole d = p).Nonempty) :
    HasTropicalValue n (horocycleLength Γ a p)
      ((Finset.univ.filter fun d => Γ.hole d = p).sup' hp fun d =>
        m (Γ.right d).1 - (m d.1 + m (Γ.left d).1)) := by
  rw [horocycleLength, ← Finset.sum_filter]
  exact HasTropicalValue.sum hp fun d _ => (ha _).div ((ha _).mul (ha _))

/-- The tropical limit of the involutions of the holes: if the coordinates `a` have the
tropical values `m` and the horocycle lengths of the holes have the tropical values `t`, then
the coordinate of an edge rescaled at the holes of `σ` has the tropical value of the edge plus
the tropical value of the horocycle length of the hole on each of its two sides that belongs
to `σ`. -/
theorem hasTropicalValue_twist {a : E → FractionRing (MvPolynomial E ℤ)} {m : E → ℤ}
    (ha : ∀ e, HasTropicalValue n (a e) (m e)) {t : Γ.Hole → ℤ}
    (ht : ∀ p, HasTropicalValue n (horocycleLength Γ a p) (t p)) (σ : Finset Γ.Hole) (e : E) :
    HasTropicalValue n (twist Γ σ a e)
      (m e + (if Γ.hole (e, false) ∈ σ then t (Γ.hole (e, false)) else 0) +
        (if Γ.hole (e, true) ∈ σ then t (Γ.hole (e, true)) else 0)) :=
  ((ha e).mul ((ht _).ite hasTropicalValue_one)).mul ((ht _).ite hasTropicalValue_one)

/-- Every coordinate of every chart of the atlas of the `A`-space has exactly one tropical
value at every point with integer coordinates. -/
theorem existsUnique_hasTropicalValue_extendedChart (n : E → ℤ) (c : Finset Γ.Hole × List E)
    (e : E) :
    ∃! t, HasTropicalValue n (extendedChart Γ c e) t :=
  (subtractionFree_extendedChart Γ c e).existsUnique_hasTropicalValue n

/-- The tropical coordinates in the chart after one more flip are obtained from those in the
chart before by the rule (12.5) for the flip of the graph that was reached. -/
theorem hasTropicalValue_extendedChart_concat (σ : Finset Γ.Hole) (w : List E) {m : E → ℤ}
    (hm : ∀ e, HasTropicalValue n (extendedChart Γ (σ, w) e) (m e)) (h : ¬ (flips Γ w).IsLoop k)
    (e : E) :
    HasTropicalValue n (extendedChart Γ (σ, w ++ [k]) e)
      (Function.update m k
        (max (m ((flips Γ w).rot (k, false)).1 + m ((flips Γ w).rot (k, true)).1)
          (m ((flips Γ w).rot ((flips Γ w).rot (k, false))).1 +
            m ((flips Γ w).rot ((flips Γ w).rot (k, true))).1) - m k) e) := by
  rw [extendedChart_concat]
  exact hasTropicalValue_aFlip (flips Γ w) k hm h e

/-- The picture (12.9) of the source on the tetrahedron graph, flipped at the edge `0` from
the centre to a corner: the tropical coordinates of the edges `1` and `5` grow by
`max 0 (n 0)`, those of the edges `2` and `3` by `- max 0 (- n 0)`, the coordinate of `0`
changes its sign and that of the opposite edge `4` does not change. -/
theorem hasTropicalValue_xAtlas_tetrahedron_flip (n : Fin 6 → ℤ) :
    HasTropicalValue n (xAtlas tetrahedron [0] 0) (-n 0) ∧
      HasTropicalValue n (xAtlas tetrahedron [0] 1) (n 1 + max 0 (n 0)) ∧
      HasTropicalValue n (xAtlas tetrahedron [0] 2) (n 2 - max 0 (-n 0)) ∧
      HasTropicalValue n (xAtlas tetrahedron [0] 3) (n 3 - max 0 (-n 0)) ∧
      HasTropicalValue n (xAtlas tetrahedron [0] 4) (n 4) ∧
      HasTropicalValue n (xAtlas tetrahedron [0] 5) (n 5 + max 0 (n 0)) := by
  have hl : ¬ tetrahedron.IsLoop 0 := by decide
  have h1 : tetrahedron.rot (0, false) = (1, false) := by decide
  have h2 : tetrahedron.rot (0, true) = (5, true) := by decide
  have h3 : tetrahedron.rot (1, false) = (2, false) := by decide
  have h4 : tetrahedron.rot (5, true) = (3, false) := by decide
  have key : ∀ e, HasTropicalValue n (xAtlas tetrahedron [0] e) _ := fun e =>
    hasTropicalValue_xFlip tetrahedron 0 (n := n) (fun e => hasTropicalValue_coord e) hl e
  simp only [h1, h2, h3, h4] at key
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using key 0
  · simpa (config := {decide := true}) using key 1
  · simpa (config := {decide := true}) [sub_eq_add_neg] using key 2
  · simpa (config := {decide := true}) [sub_eq_add_neg] using key 3
  · simpa (config := {decide := true}) using key 4
  · simpa (config := {decide := true}) using key 5

/-- The coordinate of an edge for a closed curve on the graph (p.173 of the source): the number of
times that the curve turns left onto the edge and right off it, minus the number of times that it
turns right onto the edge and left off it. The curve runs along the oriented edges `γ i` in the
cyclic order of the indices. -/
def curveCoordinate {m : ℕ} [NeZero m] (γ : Fin m → E × Bool) (e : E) : ℤ :=
  ∑ i with (γ i).1 = e,
    ((if γ i = Γ.left (γ (i - 1)) ∧ γ (i + 1) = Γ.right (γ i) then 1 else 0) -
      (if γ i = Γ.right (γ (i - 1)) ∧ γ (i + 1) = Γ.left (γ i) then 1 else 0))

/-- A curve between two faces and the other two faces of the tetrahedron graph turns left onto the
edge `0` and right off it. It comes from the edge `1` and goes on to the edge `5`, which follow the
edge `0` at its two ends. On the graph flipped at `0` the same curve turns right onto the new edge
and left off it, and its coordinates at `1` and `5` are larger by one. -/
theorem curveCoordinate_tetrahedron :
    curveCoordinate tetrahedron ![(0, false), (5, true), (4, true), (1, true)] =
        ![1, -1, 0, 0, 1, -1] ∧
      curveCoordinate (tetrahedron.flip 0) ![(0, true), (5, true), (4, true), (1, true)] =
        ![-1, 0, 0, 0, 1, 0] := by
  constructor <;> funext e <;> revert e <;> decide

/-- The coordinates of this curve on the two graphs are related by the charts of the atlas. So the
left and right turns of p.173 fix the orientation of the rule for a flip, without a picture. -/
theorem hasTropicalValue_curveCoordinate (e : Fin 6) :
    HasTropicalValue (curveCoordinate tetrahedron ![(0, false), (5, true), (4, true), (1, true)])
      (xAtlas tetrahedron [0] e)
      (curveCoordinate (tetrahedron.flip 0) ![(0, true), (5, true), (4, true), (1, true)] e) := by
  rw [curveCoordinate_tetrahedron.1, curveCoordinate_tetrahedron.2]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hasTropicalValue_xAtlas_tetrahedron_flip ![1, -1, 0, 0, 1, -1]
  fin_cases e
  exacts [h0, h1, h2, h3, h4, h5]

/-- The picture (12.5) of the source on the tetrahedron graph, flipped at the edge `0`: the
tropical coordinate of the flipped edge is `max (n 1 + n 5) (n 2 + n 3) - n 0`. -/
theorem hasTropicalValue_aAtlas_tetrahedron_flip (n : Fin 6 → ℤ) :
    HasTropicalValue n (aAtlas tetrahedron [0] 0)
      (max (n 1 + n 5) (n 2 + n 3) - n 0) := by
  rw [aAtlas_tetrahedron_flip]
  exact (((hasTropicalValue_coord 1).mul (hasTropicalValue_coord 5)).add
    ((hasTropicalValue_coord 2).mul (hasTropicalValue_coord 3))).div (hasTropicalValue_coord 0)

/-- The flip of the theta graph on the torus at the edge `0` in tropical coordinates: each of
the other two edges has both its ends at the vertices of the flipped edge, so its coordinate
changes twice. -/
theorem hasTropicalValue_xAtlas_torus_flip (n : Fin 3 → ℤ) :
    HasTropicalValue n (xAtlas torus [0] 0) (-n 0) ∧
      HasTropicalValue n (xAtlas torus [0] 1) (n 1 + 2 * max 0 (n 0)) ∧
      HasTropicalValue n (xAtlas torus [0] 2) (n 2 - 2 * max 0 (-n 0)) := by
  obtain ⟨e0, e1, e2⟩ := xAtlas_torus_flip
  have H1 := hasTropicalValue_one.add (hasTropicalValue_coord (n := n) 0)
  have H2 := (hasTropicalValue_one.add (hasTropicalValue_coord (n := n) 0).inv).inv
  rw [e0, e1, e2]
  refine ⟨(hasTropicalValue_coord 0).inv, ?_, ?_⟩
  · have h := (hasTropicalValue_coord (n := n) 1).mul (H1.pow 2)
    simpa using h
  · have h := (hasTropicalValue_coord (n := n) 2).mul (H2.pow 2)
    simpa [sub_eq_add_neg] using h

/-- The tropical limit of the horocycle length of the hole of the punctured torus: twice the
largest coordinate minus the sum of the three coordinates. -/
theorem hasTropicalValue_horocycleLength_torus (n : Fin 3 → ℤ) (p : torus.Hole) :
    HasTropicalValue n (horocycleLength torus coord p)
      (2 * max (max (n 0) (n 1)) (n 2) - (n 0 + n 1 + n 2)) := by
  rw [horocycleLength_torus coord (fun e => (SubtractionFree.coord e).ne_zero) p]
  have h0 := hasTropicalValue_coord (n := n) 0
  have h1 := hasTropicalValue_coord (n := n) 1
  have h2 := hasTropicalValue_coord (n := n) 2
  have h11 := hasTropicalValue_one.add (hasTropicalValue_one (n := n))
  rw [← one_add_one_eq_two]
  have h := (h11.mul (((h0.pow 2).add (h1.pow 2)).add (h2.pow 2))).div ((h0.mul h1).mul h2)
  convert h using 1
  push_cast
  rcases max_cases (n 0) (n 1) with ⟨e, _⟩ | ⟨e, _⟩ <;>
    rcases max_cases (max (n 0) (n 1)) (n 2) with ⟨e', _⟩ | ⟨e', _⟩ <;>
    rcases max_cases (2 * n 0) (2 * n 1) with ⟨e'', _⟩ | ⟨e'', _⟩ <;>
    rcases max_cases (max (2 * n 0) (2 * n 1)) (2 * n 2) with ⟨e''', _⟩ | ⟨e''', _⟩ <;>
    omega

/-- The tropical limit of the involution of the hole of the punctured torus: every coordinate
grows by twice the tropical value of the horocycle length. -/
theorem hasTropicalValue_extendedChart_torus_twist (n : Fin 3 → ℤ) (p : torus.Hole) (e : Fin 3) :
    HasTropicalValue n (extendedChart torus ({p}, []) e)
      (n e + 2 * (2 * max (max (n 0) (n 1)) (n 2) - (n 0 + n 1 + n 2))) := by
  rw [extendedChart_torus_twist]
  exact (hasTropicalValue_coord e).mul ((hasTropicalValue_horocycleLength_torus n p).pow 2)

/-- The tropical limit of the involution of the hole inside a circle of the dumbbell graph: the
coordinate of the circle is replaced by the coordinate of the bridge minus it. -/
theorem hasTropicalValue_extendedChart_dumbbell_twist (n : Fin 3 → ℤ) :
    HasTropicalValue n (extendedChart dumbbell ({dumbbell.hole (0, false)}, []) 0) (n 1 - n 0) := by
  rw [extendedChart_dumbbell_twist.1]
  exact (hasTropicalValue_coord 1).div (hasTropicalValue_coord 0)

end Tropical

end AtlasSanity

end FockGoncharov
