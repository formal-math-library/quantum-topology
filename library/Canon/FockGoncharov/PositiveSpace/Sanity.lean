import Canon.FockGoncharov.PositiveSpace
import Canon.FockGoncharov.Atlas.Sanity
import Canon.Lemmas.FockGoncharov.PositiveAtlas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Tests for good Laurent polynomials

The first tests are about positive atlases. The charts of the `X`-space and of the `A`-space of
a ribbon graph form positive atlases, and the positive rational functions of the variables are
the quotients of two polynomials without negative coefficients. Three families are not positive
atlases, so that every element of the field counts as a good Laurent polynomial for them: a
chart in a field of positive characteristic, the chart with the single coordinate `1` of the
rationals, which is not a coordinate system, and the example of the source of a positive map
whose inverse is not positive, the charts `(x, y)` and `(x - y, y)` of the plane.

The general tests say that a good positive Laurent polynomial is a good Laurent polynomial, that
a positive atlas with more charts has fewer of them, and that the good (positive) Laurent
polynomials of a positive atlas are the functions that in every chart are sums of Laurent
monomials in the coordinates with integer (natural) coefficients. In a positive atlas that
contains the chart of the variables of a field of rational functions, every good positive
Laurent polynomial is a sum of extremal elements.

The main example is the one-dimensional torus with its single chart: there the example of the
source, `x² - x + 1 = (x³ + 1) / (x + 1)`, is a good Laurent polynomial and a rational function
without subtraction but not a good positive Laurent polynomial, and the extremal elements are
exactly the powers of the coordinate. On the `X`-space of a ribbon graph the product of all the
coordinates is an extremal element, and on the punctured torus a coordinate of the flipped chart
is not a good Laurent polynomial.

On the plane with two charts a good Laurent polynomial with positive coefficients in one of them
is not a good positive Laurent polynomial: the coefficients have to be positive in every chart.

On a torus with the single chart of its variables the Laurent monomials are linearly independent,
the good (positive) Laurent polynomials are their combinations with integer (natural)
coefficients, each in one way, and the extremal elements are the Laurent monomials. The same
holds on the `X`-space of a sphere with three holes, where every flip is a change of coordinates
by monomials, so that only the chart of the graph matters.

On the `A`-space the horocycle length of a hole is a Laurent polynomial with natural coefficients
in the chart of every ribbon graph, but it is not a good positive Laurent polynomial when the
hole has more than one corner: the images of the charts under the involutions of the holes
matter. On the `A`-space of a sphere with three holes every chart is the chart of the graph or
of one flip, rescaled at some holes; the coordinates of the rescaled charts of the graph are
extremal, and `2 A₀ / A₁` is extremal while `A₀ / A₁` is not a good positive Laurent polynomial.
-/

namespace FockGoncharov

namespace PositiveSpaceSanity

open TrivalentRibbonGraph RibbonGraphSanity FlipSanity AtlasSanity

section PositiveAtlas

variable {ι ι' E K : Type*} [Field K]

/-- The coordinates of the charts of a positive atlas are not zero. -/
theorem IsPositiveAtlas.ne_zero {T : ι → E → K} (hT : IsPositiveAtlas T) (i : ι) (e : E) :
    T i e ≠ 0 :=
  (hT.2.1 i).ne_zero e

/-- A family of charts taken from a positive atlas is a positive atlas, when it is not empty. -/
theorem IsPositiveAtlas.comp {T : ι → E → K} (hT : IsPositiveAtlas T) [Nonempty ι']
    (φ : ι' → ι) : IsPositiveAtlas (T ∘ φ) :=
  ⟨‹_›, fun i => hT.2.1 (φ i), fun i j e => hT.2.2 (φ i) (φ j) e⟩

/-- The good Laurent polynomials of a positive atlas are rational functions of the coordinates
of any one chart: they lie in the field of rational functions of the space, whatever larger
field the charts are read in. -/
theorem goodLaurent_le_closure {T : ι → E → K} (hT : IsPositiveAtlas T) (i : ι) :
    goodLaurent T ≤ (Subfield.closure (Set.range (T i))).toSubring := by
  rw [goodLaurent_eq hT]
  refine (iInf_le _ i).trans (Subring.closure_le.mpr ?_)
  rintro f (⟨e, rfl⟩ | ⟨e, rfl⟩)
  · exact Subfield.subset_closure ⟨e, rfl⟩
  · exact (Subfield.closure (Set.range (T i))).inv_mem (Subfield.subset_closure ⟨e, rfl⟩)

/-- A field of positive characteristic is not the field of rational functions of a positive
space: no family of charts in it is a positive atlas, since a multiple of `1` vanishes. -/
theorem not_isPositiveAtlas_of_charP (p : ℕ) [CharP K p] (hp : p ≠ 0) (T : ι → E → K) :
    ¬ IsPositiveAtlas T := by
  rintro ⟨⟨i⟩, h, -⟩
  have h0 : algebraMap ℤ K p = algebraMap ℤ K 0 := by simp
  exact hp (by exact_mod_cast (h i).algebraMap_injective h0)

/-- The value outside the domain of the source: for a family of charts in a field of positive
characteristic, every element of the field counts as a good Laurent polynomial. -/
theorem goodLaurent_of_charP (p : ℕ) [CharP K p] (hp : p ≠ 0) (T : ι → E → K) :
    goodLaurent T = ⊤ :=
  goodLaurent_of_not (not_isPositiveAtlas_of_charP p hp T)

/-- Over the field with three elements the chart with the single coordinate `1` is not a
positive atlas, although its transition map is positive: it is not a coordinate system. -/
theorem not_isPositiveAtlas_zmod : ¬ IsPositiveAtlas fun _ _ : Unit => (1 : ZMod 3) :=
  not_isPositiveAtlas_of_charP 3 (by norm_num) _

/-- The value outside the domain of the source: over the rationals the chart with the single
coordinate `1` is not a coordinate system, since `1` is algebraic over the integers, so it is
not a positive atlas, although its transition map is positive. Every rational number then counts
as a good Laurent polynomial and as a good positive Laurent polynomial. -/
theorem goodLaurent_one :
    goodLaurent (fun _ _ : Unit => (1 : ℚ)) = ⊤ ∧
      goodPositive (fun _ _ : Unit => (1 : ℚ)) = ⊤ :=
  have h : ¬ IsPositiveAtlas fun _ _ : Unit => (1 : ℚ) :=
    fun h => (h.2.1 ()).transcendental () isAlgebraic_one
  ⟨goodLaurent_of_not h, goodPositive_of_not h⟩

/-- A rational function without subtraction is a positive rational function of the variables,
and conversely. -/
theorem isPositiveIn_coord_iff {f : FractionRing (MvPolynomial E ℤ)} :
    IsPositiveIn coord f ↔ SubtractionFree f := by
  constructor
  · intro h
    exact h.induction_on .coord .one .add .mul .inv
  · intro h
    induction h with
    | coord e => exact .coord e
    | one => exact .one
    | add _ _ ih ih' => exact ih.add ih'
    | mul _ _ ih ih' => exact ih.mul ih'
    | inv _ ih => exact ih.inv

/-- A positive rational function of the variables has a positive value at every point with
positive coordinates. -/
theorem IsPositiveIn.hasPositiveValue {f : FractionRing (MvPolynomial E ℤ)}
    (h : IsPositiveIn coord f) (v : E → ℚ) (hv : ∀ e, 0 < v e) :
    ∃ c, HasPositiveValue v f c :=
  h.induction_on (P := fun f => ∃ c, HasPositiveValue v f c)
    (fun e => ⟨_, hasPositiveValue_X e (hv e)⟩) ⟨_, hasPositiveValue_one⟩
    (fun ⟨_, hc⟩ ⟨_, hc'⟩ => ⟨_, hc.add hc'⟩) (fun ⟨_, hc⟩ ⟨_, hc'⟩ => ⟨_, hc.mul hc'⟩)
    fun ⟨_, hc⟩ => ⟨_, hc.inv⟩

/-- The form of the source: a positive rational function of the variables is a quotient of two
polynomials without negative coefficients, neither of them zero. -/
theorem IsPositiveIn.exists_div {f : FractionRing (MvPolynomial E ℤ)}
    (h : IsPositiveIn coord f) :
    ∃ p q : MvPolynomial E ℤ, (∀ m, 0 ≤ p.coeff m) ∧ (∀ m, 0 ≤ q.coeff m) ∧ p ≠ 0 ∧ q ≠ 0 ∧
      f = algebraMap (MvPolynomial E ℤ) (FractionRing (MvPolynomial E ℤ)) p /
        algebraMap (MvPolynomial E ℤ) (FractionRing (MvPolynomial E ℤ)) q := by
  have key : ∃ t, HasTropicalValue (fun _ : E => (0 : ℤ)) f t :=
    h.induction_on (P := fun f => ∃ t, HasTropicalValue (fun _ : E => (0 : ℤ)) f t)
      (fun e => ⟨_, hasTropicalValue_X e⟩) ⟨_, hasTropicalValue_one⟩
      (fun ⟨_, hc⟩ ⟨_, hc'⟩ => ⟨_, hc.add hc'⟩) (fun ⟨_, hc⟩ ⟨_, hc'⟩ => ⟨_, hc.mul hc'⟩)
      fun ⟨_, hc⟩ => ⟨_, hc.inv⟩
  obtain ⟨t, p, q, a, b, hp, hq, hf, -⟩ := key
  exact ⟨p, q, hp.1, hq.1, hp.ne_zero, hq.ne_zero, hf⟩

/-- A polynomial without negative coefficients, other than zero, is a positive rational function
of the variables. -/
theorem isPositiveIn_algebraMap {p : MvPolynomial E ℤ} (hp : ∀ m, 0 ≤ p.coeff m) (h0 : p ≠ 0) :
    IsPositiveIn coord (algebraMap (MvPolynomial E ℤ) (FractionRing (MvPolynomial E ℤ)) p) := by
  have e : algebraMap (MvPolynomial E ℤ) (FractionRing (MvPolynomial E ℤ)) p =
      ∑ v ∈ p.support, algebraMap (MvPolynomial E ℤ) (FractionRing (MvPolynomial E ℤ))
        (MvPolynomial.monomial v (p.coeff v)) := by
    rw [← map_sum, ← p.as_sum]
  rw [e]
  refine IsPositiveIn.sum (MvPolynomial.support_nonempty.mpr h0) fun m hm => ?_
  have hc : 0 < p.coeff m := lt_of_le_of_ne (hp m) (Ne.symm (MvPolynomial.mem_support_iff.mp hm))
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hc.le
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [hn] at hc
    exact lt_irrefl _ hc
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod, hn]
  refine IsPositiveIn.mul ?_ (IsPositiveIn.prod fun e _ => ?_)
  · have h1 : algebraMap (MvPolynomial E ℤ) (FractionRing (MvPolynomial E ℤ))
        (MvPolynomial.C ((n : ℕ) : ℤ)) = (n : FractionRing (MvPolynomial E ℤ)) := by
      simp
    rw [h1]
    exact IsPositiveIn.natCast hn0
  · rw [map_pow]
    exact (IsPositiveIn.coord e).pow _

/-- The positive rational functions of the source: a rational function is a positive rational
function of the variables if and only if it is a quotient of two polynomials without negative
coefficients, neither of them zero. -/
theorem isPositiveIn_coord_iff_div {f : FractionRing (MvPolynomial E ℤ)} :
    IsPositiveIn coord f ↔
      ∃ p q : MvPolynomial E ℤ, (∀ m, 0 ≤ p.coeff m) ∧ (∀ m, 0 ≤ q.coeff m) ∧ p ≠ 0 ∧ q ≠ 0 ∧
        f = algebraMap (MvPolynomial E ℤ) (FractionRing (MvPolynomial E ℤ)) p /
          algebraMap (MvPolynomial E ℤ) (FractionRing (MvPolynomial E ℤ)) q :=
  ⟨IsPositiveIn.exists_div, fun ⟨_, _, hp, hq, hp0, hq0, hf⟩ =>
    hf ▸ (isPositiveIn_algebraMap hp hp0).div (isPositiveIn_algebraMap hq hq0)⟩

end PositiveAtlas

section Shear

/-- The example of the source of a positive map whose inverse is not positive: on the plane
with the coordinates `x, y`, the second chart has the coordinates `a = x - y` and `b = y`, so
that `x = a + b` and `y = b`. -/
noncomputable def shear : Bool → Fin 2 → FractionRing (MvPolynomial (Fin 2) ℤ) :=
  fun i => if i then ![coord 0 - coord 1, coord 1] else coord

/-- The coordinates `x = a + b` and `y = b` are positive rational functions of `a` and `b`. -/
theorem isPositiveIn_shear (e : Fin 2) : IsPositiveIn (shear true) (shear false e) := by
  have h0 : IsPositiveIn (shear true) (shear true 0) := .coord 0
  have h1 : IsPositiveIn (shear true) (shear true 1) := .coord 1
  have e0 : shear false 0 = shear true 0 + shear true 1 := by simp [shear]
  have e1 : shear false 1 = shear true 1 := by simp [shear]
  revert e
  rw [Fin.forall_fin_two, e0, e1]
  exact ⟨h0.add h1, h1⟩

/-- The coordinate `a = x - y` is not a positive rational function of `x` and `y`: it is negative
at the point `(1, 2)`. -/
theorem not_isPositiveIn_shear : ¬ IsPositiveIn (shear false) (shear true 0) := by
  intro h
  have hv : ∀ e : Fin 2, (0 : ℚ) < ![1, 2] e := by
    rw [Fin.forall_fin_two]
    constructor <;> simp
  obtain ⟨c, hc⟩ := IsPositiveIn.hasPositiveValue (f := coord 0 - coord 1)
    (by simpa [shear] using h) ![1, 2] hv
  have hx : HasPositiveValue ![1, 2] (coord (0 : Fin 2)) 1 := hasPositiveValue_X 0 (hv 0)
  have hy : HasPositiveValue ![1, 2] (coord (1 : Fin 2)) 2 := hasPositiveValue_X 1 (hv 1)
  have h1 := hc.add hy
  rw [sub_add_cancel] at h1
  have h2 := h1.unique hx
  have h3 := hc.pos
  linarith

/-- The two charts of the example do not form a positive atlas. -/
theorem not_isPositiveAtlas_shear : ¬ IsPositiveAtlas shear :=
  fun h => not_isPositiveIn_shear (h.2.2 false true 0)

/-- The value outside the domain of the source: for the two charts of the example, which do not
form a positive atlas, every rational function counts as a good Laurent polynomial and as a good
positive Laurent polynomial. -/
theorem goodLaurent_shear : goodLaurent shear = ⊤ ∧ goodPositive shear = ⊤ :=
  ⟨goodLaurent_of_not not_isPositiveAtlas_shear, goodPositive_of_not not_isPositiveAtlas_shear⟩

/-- The two charts of the example do not form a positive atlas, and every rational function is a
good Laurent polynomial for them. -/
theorem not_isPositiveAtlas_shear_goodLaurent :
    ¬ IsPositiveAtlas shear ∧ goodLaurent shear = ⊤ :=
  ⟨not_isPositiveAtlas_shear, goodLaurent_shear.1⟩

end Shear

section Atlases

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E)

/-- The variables are positive rational functions of the coordinates of every chart of the
`X`-space: a flip is undone by the flip at the same edge. -/
theorem isPositiveIn_xAtlas (w : List E) (e : E) : IsPositiveIn (xAtlas Γ w) (coord e) := by
  induction w using List.reverseRecOn generalizing e with
  | nil => exact .coord e
  | append_singleton w k ih =>
    refine (ih e).trans fun e' => ?_
    have h := xFlip_xFlip (flips Γ w) k (xAtlas Γ w)
      (SubtractionFree.one.add (subtractionFree_xAtlas Γ w k)).ne_zero
    rw [← xAtlas_concat] at h
    rw [← congrFun h e']
    exact isPositiveIn_xFlip _ k (fun e => .coord e) e'

variable [Fintype E]

/-- The charts of the `X`-space of a ribbon graph form a positive atlas. -/
theorem isPositiveAtlas_xAtlas : IsPositiveAtlas (xAtlas Γ) :=
  isPositiveAtlas_of_coord (fun w e => isPositiveIn_xChart Γ (fun e => .coord e) w e)
    (isPositiveIn_xAtlas Γ)

/-- The variables are positive rational functions of the coordinates of every chart of the
`A`-space: a flip is undone by the flip at the same edge, and a rescaling at holes by the same
rescaling. -/
theorem isPositiveIn_extendedChart (σ : Finset Γ.Hole) (w : List E) (e : E) :
    IsPositiveIn (extendedChart Γ (σ, w)) (coord e) := by
  induction w using List.reverseRecOn generalizing e with
  | nil =>
    have h := twist_twist_self Γ σ coord (horocycleLength_coord_ne_zero Γ)
    rw [extendedChart_eq, ← congrFun h e]
    exact isPositiveIn_twist Γ (fun e => .coord e) σ e
  | append_singleton w k ih =>
    refine (ih e).trans fun e' => ?_
    have hv := fun e => subtractionFree_extendedChart Γ (σ, w) e
    have h := aFlip_aFlip (flips Γ w) k (extendedChart Γ (σ, w)) (hv k).ne_zero
      ((((hv _).mul (hv _)).add ((hv _).mul (hv _))).ne_zero)
    rw [← extendedChart_concat] at h
    rw [← congrFun h e']
    exact isPositiveIn_aFlip _ k (fun e => .coord e) e'

/-- The charts of the `A`-space of a ribbon graph, with their images under the involutions of
the holes, form a positive atlas. -/
theorem isPositiveAtlas_extendedChart : IsPositiveAtlas (extendedChart Γ) :=
  isPositiveAtlas_of_coord
    (fun c e => (extendedChart_eq Γ c).symm ▸
      isPositiveIn_aChart Γ (fun e => isPositiveIn_twist Γ (fun e => .coord e) c.1 e) c.2 e)
    (fun c e => isPositiveIn_extendedChart Γ c.1 c.2 e)

end Atlases

section General

variable {ι ι' E K : Type*} [Field K]

/-- A good positive Laurent polynomial is a good Laurent polynomial. -/
theorem goodPositive_subset_goodLaurent (T : ι → E → K) :
    (goodPositive T : Set K) ⊆ goodLaurent T := by
  intro f hf
  by_cases hT : IsPositiveAtlas T
  · rw [SetLike.mem_coe, goodLaurent_eq hT, Subring.mem_iInf]
    rw [SetLike.mem_coe, goodPositive_eq hT, Subsemiring.mem_iInf] at hf
    intro i
    have h : Subsemiring.closure (Set.range (T i) ∪ Set.range fun e => (T i e)⁻¹) ≤
        (Subring.closure (Set.range (T i) ∪ Set.range fun e => (T i e)⁻¹)).toSubsemiring :=
      Subsemiring.closure_le.mpr Subring.subset_closure
    exact h (hf i)
  · rw [SetLike.mem_coe, goodLaurent_of_not hT]
    exact Subring.mem_top f

/-- A positive atlas with more charts has fewer good Laurent polynomials: the good Laurent
polynomials of a positive atlas are good for every family of charts taken from it. -/
theorem goodLaurent_le_comp {T : ι → E → K} (hT : IsPositiveAtlas T) (φ : ι' → ι) :
    goodLaurent T ≤ goodLaurent (T ∘ φ) := by
  intro f hf
  by_cases hφ : IsPositiveAtlas (T ∘ φ)
  · rw [goodLaurent_eq hT, Subring.mem_iInf] at hf
    rw [goodLaurent_eq hφ, Subring.mem_iInf]
    exact fun i => hf (φ i)
  · rw [goodLaurent_of_not hφ]
    exact Subring.mem_top f

/-- A positive atlas with more charts has fewer good positive Laurent polynomials. -/
theorem goodPositive_le_comp {T : ι → E → K} (hT : IsPositiveAtlas T) (φ : ι' → ι) :
    goodPositive T ≤ goodPositive (T ∘ φ) := by
  intro f hf
  by_cases hφ : IsPositiveAtlas (T ∘ φ)
  · rw [goodPositive_eq hT, Subsemiring.mem_iInf] at hf
    rw [goodPositive_eq hφ, Subsemiring.mem_iInf]
    exact fun i => hf (φ i)
  · rw [goodPositive_of_not hφ]
    exact Subsemiring.mem_top f

/-- A good Laurent polynomial is a function that in every chart is a Laurent polynomial in the
coordinates with integer coefficients. -/
theorem mem_goodLaurent_iff (T : ι → E → K) (hT : IsPositiveAtlas T) (f : K) :
    f ∈ goodLaurent T ↔
      ∀ i, ∃ c : (E →₀ ℤ) →₀ ℤ, f = c.sum fun m n => n • m.prod fun e k => T i e ^ k := by
  rw [goodLaurent_eq hT, Subring.mem_iInf]
  exact forall_congr' fun i => mem_subring_closure_iff_sum (T i) (IsPositiveAtlas.ne_zero hT i) f

/-- A good positive Laurent polynomial is a function that in every chart is a Laurent polynomial
in the coordinates with coefficients that are natural numbers. -/
theorem mem_goodPositive_iff (T : ι → E → K) (hT : IsPositiveAtlas T) (f : K) :
    f ∈ goodPositive T ↔
      ∀ i, ∃ c : (E →₀ ℤ) →₀ ℕ, f = c.sum fun m n => n • m.prod fun e k => T i e ^ k := by
  rw [goodPositive_eq hT, Subsemiring.mem_iInf]
  exact forall_congr' fun i =>
    mem_subsemiring_closure_iff_sum (T i) (IsPositiveAtlas.ne_zero hT i) f

/-- The coordinates of a chart and their inverses are good positive Laurent polynomials of the
atlas that consists of this chart alone. -/
theorem coordinate_mem_goodPositive {x : E → K} (hx : IsPositiveAtlas fun _ : Unit => x)
    (e : E) :
    x e ∈ goodPositive (fun _ : Unit => x) ∧ (x e)⁻¹ ∈ goodPositive (fun _ : Unit => x) := by
  simp only [goodPositive_eq hx, Subsemiring.mem_iInf]
  exact ⟨fun _ => Subsemiring.subset_closure (Or.inl ⟨e, rfl⟩),
    fun _ => Subsemiring.subset_closure (Or.inr ⟨e, rfl⟩)⟩

/-- An extremal element is a good positive Laurent polynomial. -/
theorem extremal_subset_goodPositive (T : ι → E → K) : extremal T ⊆ goodPositive T :=
  fun _ hf => hf.1

/-- The zero function is not extremal. -/
theorem zero_notMem_extremal (T : ι → E → K) : (0 : K) ∉ extremal T :=
  fun h => h.2.1 rfl

/-- The value outside the domain of the source: with no chart at all, every element of the field
is a good Laurent polynomial. -/
theorem goodLaurent_of_isEmpty [IsEmpty ι] (T : ι → E → K) : goodLaurent T = ⊤ :=
  goodLaurent_of_not fun h => h.1.elim isEmptyElim

/-- With no chart at all, every element of the field is a good positive Laurent polynomial. -/
theorem goodPositive_of_isEmpty [IsEmpty ι] (T : ι → E → K) : goodPositive T = ⊤ :=
  goodPositive_of_not fun h => h.1.elim isEmptyElim

end General

section StandardChart

variable {ι E : Type*} (T : ι → E → FractionRing (MvPolynomial E ℤ)) (hT : IsPositiveAtlas T)
  (i₀ : ι)

include hT

/-- In a positive atlas that contains the chart of the variables, a good positive Laurent
polynomial that is not zero has a value at least `1` at the point with all coordinates `1`. -/
theorem goodPositive_value (h : T i₀ = coord) {f : FractionRing (MvPolynomial E ℤ)}
    (hf : f ∈ goodPositive T) :
    f = 0 ∨ ∃ c, 1 ≤ c ∧ HasPositiveValue (fun _ : E => (1 : ℚ)) f c := by
  rw [goodPositive_eq hT, Subsemiring.mem_iInf] at hf
  have hf' := hf i₀
  rw [h] at hf'
  refine eq_zero_or_hasPositiveValue_of_mem_closure ?_ hf'
  rintro s (⟨e, rfl⟩ | ⟨e, rfl⟩)
  · exact ⟨1, le_refl 1, hasPositiveValue_X e one_pos⟩
  · exact ⟨1⁻¹, by norm_num, (hasPositiveValue_X e one_pos).inv⟩

/-- In a positive atlas that contains the chart of the variables, a sum of two good positive Laurent
polynomials is zero only if both are zero. -/
theorem eq_zero_of_add_eq_zero (h : T i₀ = coord) {g k : FractionRing (MvPolynomial E ℤ)}
    (hg : g ∈ goodPositive T) (hk : k ∈ goodPositive T) (e : g + k = 0) : g = 0 ∧ k = 0 := by
  rcases goodPositive_value T hT i₀ h hg with rfl | ⟨c, -, hc⟩
  · exact ⟨rfl, by rwa [zero_add] at e⟩
  rcases goodPositive_value T hT i₀ h hk with rfl | ⟨c', -, hc'⟩
  · exact ⟨by rwa [add_zero] at e, rfl⟩
  exact absurd e (hc.add hc').ne_zero

/-- In a positive atlas that contains the chart of the variables, a good positive Laurent polynomial
with the value `1` at the point with all coordinates `1` is extremal. -/
theorem mem_extremal_of_value (h : T i₀ = coord) {f : FractionRing (MvPolynomial E ℤ)}
    (hf : f ∈ goodPositive T) (h1 : HasPositiveValue (fun _ : E => (1 : ℚ)) f 1) :
    f ∈ extremal T := by
  refine ⟨hf, h1.ne_zero, fun g hg k hk e => ?_⟩
  by_contra hne
  rw [not_or] at hne
  rcases goodPositive_value T hT i₀ h hg with h0 | ⟨c, hc, hgc⟩
  · exact hne.1 h0
  rcases goodPositive_value T hT i₀ h hk with h0 | ⟨c', hc', hkc⟩
  · exact hne.2 h0
  rw [e] at h1
  have h2 := h1.unique (hgc.add hkc)
  linarith

/-- In a positive atlas that contains the chart of the variables, a good positive Laurent polynomial
that is a Laurent monomial in the variables is extremal. -/
theorem monomial_mem_extremal (h : T i₀ = coord) (m : E →₀ ℤ)
    (hm : (m.prod fun e k => coord e ^ k) ∈ goodPositive T) :
    (m.prod fun e k => coord e ^ k) ∈ extremal T := by
  refine mem_extremal_of_value T hT i₀ h hm ?_
  have h1 : HasPositiveValue (fun _ : E => (1 : ℚ)) (∏ e ∈ m.support, coord e ^ m e)
      (∏ e ∈ m.support, (1 : ℚ) ^ m e) :=
    HasPositiveValue.prod fun e _ => (hasPositiveValue_X e one_pos).zpow (m e)
  simpa [Finsupp.prod] using h1

/-- In a positive atlas that contains the chart of the variables, every good positive Laurent
polynomial is a sum of extremal elements. -/
theorem goodPositive_subset_closure_extremal (h : T i₀ = coord) :
    (goodPositive T : Set (FractionRing (MvPolynomial E ℤ))) ⊆
      AddSubmonoid.closure (extremal T) := by
  have key : ∀ n : ℕ, ∀ f ∈ goodPositive T, ∀ c : ℚ,
      HasPositiveValue (fun _ : E => (1 : ℚ)) f c → c < n →
        f ∈ AddSubmonoid.closure (extremal T) := by
    intro n
    induction n with
    | zero =>
      intro f _ c hc hn
      rw [Nat.cast_zero] at hn
      exact absurd hc.pos (not_lt.mpr hn.le)
    | succ n ih =>
      intro f hf c hc hn
      by_cases hext : f ∈ extremal T
      · exact AddSubmonoid.subset_closure hext
      have hdec : ∃ g ∈ goodPositive T, ∃ k ∈ goodPositive T, f = g + k ∧ g ≠ 0 ∧ k ≠ 0 := by
        by_contra hno
        refine hext ⟨hf, hc.ne_zero, fun g hg k hk e => ?_⟩
        by_contra hne
        rw [not_or] at hne
        exact hno ⟨g, hg, k, hk, e, hne.1, hne.2⟩
      obtain ⟨g, hg, k, hk, e, hg0, hk0⟩ := hdec
      rcases goodPositive_value T hT i₀ h hg with h0 | ⟨cg, hcg, hgv⟩
      · exact absurd h0 hg0
      rcases goodPositive_value T hT i₀ h hk with h0 | ⟨ck, hck, hkv⟩
      · exact absurd h0 hk0
      have hsum : c = cg + ck := by
        rw [e] at hc
        exact hc.unique (hgv.add hkv)
      rw [Nat.cast_succ] at hn
      rw [e]
      exact add_mem (ih g hg cg hgv (by linarith)) (ih k hk ck hkv (by linarith))
  intro f hf
  rcases goodPositive_value T hT i₀ h hf with rfl | ⟨c, -, hc⟩
  · exact zero_mem _
  · obtain ⟨n, hn⟩ := exists_nat_gt c
    exact key n f hf c hc hn

end StandardChart

section Line

/-- The coordinate of the one-dimensional torus: the variable of the field of rational
functions in one variable with integer coefficients. -/
noncomputable def lineCoord : FractionRing (MvPolynomial Unit ℤ) :=
  algebraMap (MvPolynomial Unit ℤ) (FractionRing (MvPolynomial Unit ℤ)) (MvPolynomial.X ())

/-- The atlas of the one-dimensional torus: one chart, with the one coordinate `lineCoord`. -/
noncomputable def line : Unit → Unit → FractionRing (MvPolynomial Unit ℤ) :=
  fun _ _ => lineCoord

/-- The coordinate of the one-dimensional torus is the variable of the field of rational
functions with one variable of the atlases of the ribbon graphs. -/
theorem lineCoord_eq : lineCoord = coord () :=
  rfl

/-- The coordinate of the one-dimensional torus is not the zero function. -/
theorem lineCoord_ne_zero : lineCoord ≠ 0 :=
  (SubtractionFree.coord ()).ne_zero

/-- The chart of the one-dimensional torus is a positive atlas. -/
theorem isPositiveAtlas_line : IsPositiveAtlas line :=
  isPositiveAtlas_coord

/-- The generators of the Laurent polynomials in the chart of the one-dimensional torus: the
coordinate and its inverse. -/
theorem line_generators (i : Unit) :
    Set.range (line i) ∪ Set.range (fun e => (line i e)⁻¹) = {lineCoord, lineCoord⁻¹} := by
  unfold line
  rw [Set.range_const, Set.range_const]
  rfl

/-- The good positive Laurent polynomials of the one-dimensional torus form the semiring
generated by the coordinate and its inverse. -/
theorem mem_goodPositive_line_iff (f : FractionRing (MvPolynomial Unit ℤ)) :
    f ∈ goodPositive line ↔ f ∈ Subsemiring.closure {lineCoord, lineCoord⁻¹} := by
  simp only [goodPositive_eq isPositiveAtlas_line, Subsemiring.mem_iInf, line_generators,
    forall_const]

/-- The good Laurent polynomials of the one-dimensional torus form the ring generated by the
coordinate and its inverse. -/
theorem mem_goodLaurent_line_iff (f : FractionRing (MvPolynomial Unit ℤ)) :
    f ∈ goodLaurent line ↔ f ∈ Subring.closure {lineCoord, lineCoord⁻¹} := by
  simp only [goodLaurent_eq isPositiveAtlas_line, Subring.mem_iInf, line_generators,
    forall_const]

/-- The powers of the coordinate, with positive and negative exponents, are good positive
Laurent polynomials. -/
theorem zpow_mem_goodPositive_line (n : ℤ) : lineCoord ^ n ∈ goodPositive line := by
  rw [mem_goodPositive_line_iff]
  have hx : lineCoord ∈ Subsemiring.closure {lineCoord, lineCoord⁻¹} :=
    Subsemiring.subset_closure (Set.mem_insert _ _)
  have hi : lineCoord⁻¹ ∈ Subsemiring.closure {lineCoord, lineCoord⁻¹} :=
    Subsemiring.subset_closure (Set.mem_insert_of_mem _ rfl)
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact pow_mem hx n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact pow_mem hi _

/-- A good positive Laurent polynomial on the one-dimensional torus is zero, or a power of the
coordinate, or a sum of two non-zero good positive Laurent polynomials. -/
theorem line_cases {f : FractionRing (MvPolynomial Unit ℤ)} (hf : f ∈ goodPositive line) :
    f = 0 ∨ (∃ n : ℤ, f = lineCoord ^ n) ∨
      ∃ g ∈ goodPositive line, ∃ h ∈ goodPositive line, g ≠ 0 ∧ h ≠ 0 ∧ f = g + h := by
  rw [mem_goodPositive_line_iff] at hf
  induction hf using Subsemiring.closure_induction with
  | mem s hs =>
    rcases hs with rfl | rfl
    · exact Or.inr (Or.inl ⟨1, (zpow_one _).symm⟩)
    · exact Or.inr (Or.inl ⟨-1, (zpow_neg_one _).symm⟩)
  | zero => exact Or.inl rfl
  | one => exact Or.inr (Or.inl ⟨0, (zpow_zero _).symm⟩)
  | add a b ha hb _ _ =>
    by_cases ha0 : a = 0
    · rw [ha0, zero_add]
      assumption
    by_cases hb0 : b = 0
    · rw [hb0, add_zero]
      assumption
    exact Or.inr (Or.inr ⟨a, (mem_goodPositive_line_iff a).mpr ha, b,
      (mem_goodPositive_line_iff b).mpr hb, ha0, hb0, rfl⟩)
  | mul a b ha hb iha ihb =>
    have ha' := (mem_goodPositive_line_iff a).mpr ha
    have hb' := (mem_goodPositive_line_iff b).mpr hb
    rcases iha with rfl | ⟨n, rfl⟩ | ⟨g, hg, h, hh, hg0, hh0, rfl⟩
    · exact Or.inl (zero_mul b)
    · rcases ihb with rfl | ⟨m, rfl⟩ | ⟨g, hg, h, hh, hg0, hh0, rfl⟩
      · exact Or.inl (mul_zero _)
      · exact Or.inr (Or.inl ⟨n + m, (zpow_add₀ lineCoord_ne_zero n m).symm⟩)
      · have hn : lineCoord ^ n ≠ 0 := zpow_ne_zero n lineCoord_ne_zero
        exact Or.inr (Or.inr ⟨_, mul_mem ha' hg, _, mul_mem ha' hh, mul_ne_zero hn hg0,
          mul_ne_zero hn hh0, mul_add _ _ _⟩)
    · by_cases hb0 : b = 0
      · rw [hb0]
        exact Or.inl (mul_zero _)
      · exact Or.inr (Or.inr ⟨_, mul_mem hg hb', _, mul_mem hh hb', mul_ne_zero hg0 hb0,
          mul_ne_zero hh0 hb0, add_mul _ _ _⟩)

/-- A good positive Laurent polynomial on the one-dimensional torus that is not zero has a
value at least `1` at the point `1`. -/
theorem line_value {f : FractionRing (MvPolynomial Unit ℤ)} (hf : f ∈ goodPositive line) :
    f = 0 ∨ ∃ c, 1 ≤ c ∧ HasPositiveValue (fun _ : Unit => (1 : ℚ)) f c :=
  goodPositive_value line isPositiveAtlas_line () rfl hf

/-- The powers of the coordinate are extremal. -/
theorem zpow_mem_extremal_line (n : ℤ) : lineCoord ^ n ∈ extremal line := by
  refine ⟨zpow_mem_goodPositive_line n, zpow_ne_zero n lineCoord_ne_zero, fun g hg h hh e => ?_⟩
  by_contra hne
  rw [not_or] at hne
  rcases line_value hg with h0 | ⟨c, hc, hgc⟩
  · exact hne.1 h0
  rcases line_value hh with h0 | ⟨c', hc', hhc⟩
  · exact hne.2 h0
  have h1 : HasPositiveValue (fun _ : Unit => (1 : ℚ)) (lineCoord ^ n) (1 ^ n) :=
    (hasPositiveValue_X () one_pos).zpow n
  rw [e, one_zpow] at h1
  have h2 := h1.unique (hgc.add hhc)
  linarith

/-- The extremal elements of the one-dimensional torus are exactly the powers of the
coordinate. -/
theorem extremal_line : extremal line = Set.range fun n : ℤ => lineCoord ^ n := by
  ext f
  constructor
  · rintro ⟨hf, hf0, hdec⟩
    rcases line_cases hf with h0 | ⟨n, rfl⟩ | ⟨g, hg, h, hh, hg0, hh0, e⟩
    · exact absurd h0 hf0
    · exact ⟨n, rfl⟩
    · rcases hdec g hg h hh e with h0 | h0
      · exact absurd h0 hg0
      · exact absurd h0 hh0
  · rintro ⟨n, rfl⟩
    exact zpow_mem_extremal_line n

/-- A sum of two non-zero good positive Laurent polynomials is not extremal. -/
theorem add_inv_notMem_extremal_line : lineCoord + lineCoord⁻¹ ∉ extremal line := by
  rintro ⟨-, -, hdec⟩
  have h1 := zpow_mem_goodPositive_line 1
  have h2 := zpow_mem_goodPositive_line (-1)
  rw [zpow_one] at h1
  rw [zpow_neg_one] at h2
  rcases hdec _ h1 _ h2 rfl with h0 | h0
  · exact lineCoord_ne_zero h0
  · exact inv_ne_zero lineCoord_ne_zero h0

/-- Every good positive Laurent polynomial on the one-dimensional torus is a sum of extremal
elements. -/
theorem goodPositive_line_subset_closure_extremal :
    (goodPositive line : Set (FractionRing (MvPolynomial Unit ℤ))) ⊆
      AddSubmonoid.closure (extremal line) :=
  goodPositive_subset_closure_extremal line isPositiveAtlas_line () rfl

/-- The example of the source: `x² - x + 1 = (x³ + 1) / (x + 1)` is a good Laurent polynomial
and a rational function without subtraction, but not a good positive Laurent polynomial. -/
theorem sq_sub_add_one :
    lineCoord ^ 2 - lineCoord + 1 ∈ goodLaurent line ∧
      (lineCoord ^ 2 - lineCoord + 1 : FractionRing (MvPolynomial Unit ℤ)) =
        (lineCoord ^ 3 + 1) / (lineCoord + 1) ∧
      lineCoord ^ 2 - lineCoord + 1 ∉ goodPositive line := by
  have hx : ∀ v : ℚ, 0 < v →
      HasPositiveValue (fun _ : Unit => v) lineCoord v := fun v hv => hasPositiveValue_X () hv
  have h1 : lineCoord + 1 ≠ 0 :=
    ((hx 1 one_pos).add hasPositiveValue_one).ne_zero
  have e : (lineCoord ^ 2 - lineCoord + 1 : FractionRing (MvPolynomial Unit ℤ)) =
      (lineCoord ^ 3 + 1) / (lineCoord + 1) := by
    field_simp
    ring
  have hv : ∀ v : ℚ, 0 < v → HasPositiveValue (fun _ : Unit => v)
      (lineCoord ^ 2 - lineCoord + 1) ((v ^ 3 + 1) / (v + 1)) := by
    intro v hv
    rw [e]
    exact (((hx v hv).pow 3).add hasPositiveValue_one).div ((hx v hv).add hasPositiveValue_one)
  refine ⟨?_, e, fun hf => ?_⟩
  · rw [mem_goodLaurent_line_iff]
    have hc : lineCoord ∈ Subring.closure {lineCoord, lineCoord⁻¹} :=
      Subring.subset_closure (Set.mem_insert _ _)
    exact add_mem (sub_mem (pow_mem hc 2) hc) (one_mem _)
  · rcases line_cases hf with h0 | ⟨n, hn⟩ | ⟨g, hg, h, hh, hg0, hh0, hgh⟩
    · exact (hv 1 one_pos).ne_zero h0
    · have h2 := (hv 2 two_pos)
      rw [hn] at h2
      have h3 := h2.unique ((hx 2 two_pos).zpow n)
      norm_num at h3
      rcases le_or_gt n 1 with hle | hgt
      · have := zpow_le_zpow_right₀ (one_le_two (α := ℚ)) hle
        rw [← h3] at this
        norm_num at this
      · have := zpow_le_zpow_right₀ (one_le_two (α := ℚ)) (show (2 : ℤ) ≤ n by omega)
        rw [← h3] at this
        norm_num at this
    · rcases line_value hg with h0 | ⟨c, hc, hgc⟩
      · exact hg0 h0
      rcases line_value hh with h0 | ⟨c', hc', hhc⟩
      · exact hh0 h0
      have h2 := hv 1 one_pos
      rw [hgh] at h2
      have h3 := h2.unique (hgc.add hhc)
      norm_num at h3
      linarith

/-- The inverse of `1 + x` is a rational function without subtraction that is not a Laurent
polynomial: it is not regular at the point `-1`. -/
theorem inv_one_add_notMem_goodLaurent_line : (1 + lineCoord)⁻¹ ∉ goodLaurent line := by
  rw [mem_goodLaurent_line_iff]
  intro hf
  have hreg : IsRegularAt (fun _ : Unit => (-1 : ℚ)) (1 + lineCoord)⁻¹ := by
    refine isRegularAt_of_mem_closure ?_ hf
    rintro s (rfl | rfl)
    · exact isRegularAt_algebraMap _
    · exact isRegularAt_inv_X () (by norm_num)
  have h1 : (1 + lineCoord : FractionRing (MvPolynomial Unit ℤ)) ≠ 0 :=
    (SubtractionFree.one.add (.coord ())).ne_zero
  refine not_isRegularAt (a := 1) (b := 1 + MvPolynomial.X ()) ?_ ?_ ?_ hreg
  · rw [map_add, map_one]
    exact inv_mul_cancel₀ h1
  · simp
  · simp

/-- The coefficients of a good Laurent polynomial are integers: the constant `1 / 2` is not a
good Laurent polynomial on the one-dimensional torus. -/
theorem inv_two_notMem_goodLaurent_line :
    (2 : FractionRing (MvPolynomial Unit ℤ))⁻¹ ∉ goodLaurent line := by
  rw [goodLaurent_eq isPositiveAtlas_line, Subring.mem_iInf]
  intro hf
  have h2 : (2 : FractionRing (MvPolynomial Unit ℤ)) =
      algebraMap (MvPolynomial Unit ℤ) (FractionRing (MvPolynomial Unit ℤ))
        (MvPolynomial.C 2) := by
    rw [map_ofNat MvPolynomial.C 2, map_ofNat]
  have h := hf ()
  rw [h2] at h
  refine inv_C_notMem_closure 2 two_ne_zero (fun hu => ?_) h
  rcases Int.isUnit_iff.mp hu with h1 | h1 <;> omega

/-- The coefficients of a good positive Laurent polynomial are not negative: the constant `-1`
is a good Laurent polynomial on the one-dimensional torus but not a good positive one. -/
theorem neg_one_notMem_goodPositive_line :
    (-1 : FractionRing (MvPolynomial Unit ℤ)) ∈ goodLaurent line ∧
      (-1 : FractionRing (MvPolynomial Unit ℤ)) ∉ goodPositive line := by
  refine ⟨neg_mem (one_mem _), fun hf => ?_⟩
  have h := eq_zero_of_add_eq_zero line isPositiveAtlas_line () rfl (one_mem (goodPositive line)) hf
    (add_neg_cancel 1)
  exact one_ne_zero h.1

end Line

section XSpace

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

/-- The charts of the `X`-space of every ribbon graph form a positive atlas, and the constant
`1 / 2` is not a good Laurent polynomial of the `X`-space. -/
theorem isPositiveAtlas_xAtlas_inv_two_notMem :
    IsPositiveAtlas (xAtlas Γ) ∧
      (2 : FractionRing (MvPolynomial E ℤ))⁻¹ ∉ goodLaurent (xAtlas Γ) := by
  refine ⟨isPositiveAtlas_xAtlas Γ, fun hf => ?_⟩
  rw [goodLaurent_eq (isPositiveAtlas_xAtlas Γ), Subring.mem_iInf] at hf
  have h2 : (2 : FractionRing (MvPolynomial E ℤ)) =
      algebraMap (MvPolynomial E ℤ) (FractionRing (MvPolynomial E ℤ)) (MvPolynomial.C 2) := by
    rw [map_ofNat MvPolynomial.C 2, map_ofNat]
  have h := hf []
  rw [xAtlas_nil, h2] at h
  refine inv_C_notMem_closure 2 two_ne_zero (fun hu => ?_) h
  rcases Int.isUnit_iff.mp hu with h1 | h1 <;> omega

/-- On the `X`-space of every ribbon graph the product of all the coordinates is a good positive
Laurent polynomial: it is the same monomial in every chart. -/
theorem prod_coord_mem_goodPositive_xAtlas : ∏ e, coord e ∈ goodPositive (xAtlas Γ) := by
  rw [goodPositive_eq (isPositiveAtlas_xAtlas Γ), Subsemiring.mem_iInf]
  intro w
  rw [← prod_xAtlas Γ w]
  exact prod_mem fun e _ => Subsemiring.subset_closure (Or.inl ⟨e, rfl⟩)

/-- On the `X`-space of every ribbon graph the product of all the coordinates is extremal. -/
theorem prod_coord_mem_extremal_xAtlas : ∏ e, coord e ∈ extremal (xAtlas Γ) := by
  refine mem_extremal_of_value (xAtlas Γ) (isPositiveAtlas_xAtlas Γ) [] (xAtlas_nil Γ)
    (prod_coord_mem_goodPositive_xAtlas Γ) ?_
  have h1 : HasPositiveValue (fun _ : E => (1 : ℚ)) (∏ e, coord e) (∏ _e : E, (1 : ℚ)) :=
    HasPositiveValue.prod fun e _ => hasPositiveValue_X e one_pos
  simpa using h1

/-- On the `X`-space of every ribbon graph every good positive Laurent polynomial is a sum of
extremal elements. -/
theorem goodPositive_xAtlas_subset_closure_extremal :
    (goodPositive (xAtlas Γ) : Set (FractionRing (MvPolynomial E ℤ))) ⊆
      AddSubmonoid.closure (extremal (xAtlas Γ)) :=
  goodPositive_subset_closure_extremal (xAtlas Γ) (isPositiveAtlas_xAtlas Γ) [] (xAtlas_nil Γ)

/-- On the `A`-space of every ribbon graph every good positive Laurent polynomial is a sum of
extremal elements. -/
theorem goodPositive_extendedChart_subset_closure_extremal :
    (goodPositive (extendedChart Γ) : Set (FractionRing (MvPolynomial E ℤ))) ⊆
      AddSubmonoid.closure (extremal (extendedChart Γ)) :=
  goodPositive_subset_closure_extremal (extendedChart Γ) (isPositiveAtlas_extendedChart Γ) (∅, [])
    (extendedChart_empty_nil Γ)

/-- The chart of the flipped graph of the punctured torus is, alone, a positive atlas. -/
theorem isPositiveAtlas_torus_flip : IsPositiveAtlas fun _ : Unit => xAtlas torus [0] :=
  IsPositiveAtlas.comp (isPositiveAtlas_xAtlas torus) fun _ : Unit => [0]

/-- On the punctured torus the atlas with more charts has fewer good Laurent polynomials: the
coordinate of the edge `2` in the chart of the flipped graph is a Laurent polynomial in that
chart, but in the chart of the graph itself it is `X₂ X₀² / (1 + X₀)²`, which is not a Laurent
polynomial. -/
theorem xAtlas_torus_flip_mem :
    xAtlas torus [0] 2 ∈ goodLaurent (fun _ : Unit => xAtlas torus [0]) ∧
      xAtlas torus [0] 2 ∉ goodLaurent (xAtlas torus) := by
  constructor
  · rw [goodLaurent_eq isPositiveAtlas_torus_flip, Subring.mem_iInf]
    exact fun _ => Subring.subset_closure (Or.inl ⟨2, rfl⟩)
  · intro hf
    rw [goodLaurent_eq (isPositiveAtlas_xAtlas torus), Subring.mem_iInf] at hf
    have h := hf []
    rw [xAtlas_nil] at h
    have hreg : IsRegularAt (fun e : Fin 3 => if e = 0 then (-1 : ℚ) else 1)
        (xAtlas torus [0] 2) := by
      refine isRegularAt_of_mem_closure ?_ h
      rintro s (⟨e, rfl⟩ | ⟨e, rfl⟩)
      · exact isRegularAt_algebraMap _
      · refine isRegularAt_inv_X e ?_
        split_ifs <;> norm_num
    have h0 : (coord 0 : FractionRing (MvPolynomial (Fin 3) ℤ)) ≠ 0 :=
      (SubtractionFree.coord 0).ne_zero
    have h1 : (coord 0 : FractionRing (MvPolynomial (Fin 3) ℤ)) + 1 ≠ 0 :=
      ((SubtractionFree.coord 0).add .one).ne_zero
    refine not_isRegularAt (a := MvPolynomial.X 2 * MvPolynomial.X 0 ^ 2)
      (b := (1 + MvPolynomial.X 0) ^ 2) ?_ ?_ ?_ hreg
    · rw [xAtlas_torus_flip.2.2, map_pow, map_add, map_one, map_mul, map_pow]
      change coord 2 * ((1 + (coord 0)⁻¹)⁻¹) ^ 2 * (1 + coord 0) ^ 2 = coord 2 * coord 0 ^ 2
      field_simp
      ring
    · simp
    · simp

/-- The same for good positive Laurent polynomials: the coordinate of the edge `2` in the chart
of the flipped graph is a good positive Laurent polynomial for that chart alone, but not for the
whole atlas of the punctured torus. -/
theorem xAtlas_torus_flip_mem_goodPositive :
    xAtlas torus [0] 2 ∈ goodPositive (fun _ : Unit => xAtlas torus [0]) ∧
      xAtlas torus [0] 2 ∉ goodPositive (xAtlas torus) :=
  ⟨(coordinate_mem_goodPositive isPositiveAtlas_torus_flip 2).1,
    fun h => xAtlas_torus_flip_mem.2 (goodPositive_subset_goodLaurent _ h)⟩

end XSpace

section Monomials

variable {E : Type*} [Fintype E]

/-- The Laurent monomials in the variables are linearly independent over the integers. -/
theorem linearIndependent_monomial :
    LinearIndependent ℤ fun m : E → ℤ =>
      ∏ e, (coord e : FractionRing (MvPolynomial E ℤ)) ^ m e := by
  classical
  rw [linearIndependent_iff']
  intro s g hg m₀ hm₀
  have hB : ∀ m ∈ s, ∀ e, 0 ≤ m e + (∑ m ∈ s, ∑ e, (m e).natAbs : ℕ) := by
    intro m hm e
    have h1 : (m e).natAbs ≤ ∑ e', (m e').natAbs :=
      Finset.single_le_sum (f := fun e' => (m e').natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ e)
    have h2 : ∑ e', (m e').natAbs ≤ ∑ m ∈ s, ∑ e, (m e).natAbs :=
      Finset.single_le_sum (f := fun m : E → ℤ => ∑ e, (m e).natAbs)
        (fun _ _ => Nat.zero_le _) hm
    omega
  generalize (∑ m ∈ s, ∑ e, (m e).natAbs : ℕ) = B at hB
  have hτ : ∀ m ∈ s, ∀ m' ∈ s,
      (Finsupp.equivFunOnFinite.symm fun e => (m e + B).toNat : E →₀ ℕ) =
        Finsupp.equivFunOnFinite.symm (fun e => (m' e + B).toNat) → m = m' := by
    intro m hm m' hm' h
    funext e
    have h1 : (m e + B).toNat = (m' e + B).toNat :=
      congrFun (Finsupp.equivFunOnFinite.symm.injective h) e
    have h2 := hB m hm e
    have h3 := hB m' hm' e
    omega
  have hmul : ∀ m ∈ s, (∏ e, (coord e : FractionRing (MvPolynomial E ℤ)) ^ m e) *
      ∏ e, coord e ^ B = algebraMap (MvPolynomial E ℤ) (FractionRing (MvPolynomial E ℤ))
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun e => (m e + B).toNat) 1) := by
    intro m hm
    rw [← Finset.prod_mul_distrib, MvPolynomial.monomial_eq, map_mul, MvPolynomial.C_1, map_one,
      one_mul, Finsupp.prod_fintype _ _ (fun e => pow_zero _), map_prod]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [map_pow]
    change coord e ^ m e * coord e ^ B = coord e ^ (m e + B).toNat
    rw [← zpow_natCast (coord e) B, ← zpow_add₀ (SubtractionFree.coord e).ne_zero,
      ← zpow_natCast, Int.toNat_of_nonneg (hB m hm e)]
  have h0 : algebraMap (MvPolynomial E ℤ) (FractionRing (MvPolynomial E ℤ))
      (∑ m ∈ s, g m • MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun e => (m e + B).toNat) 1) = 0 := by
    have h1 := congrArg (fun t => t * ∏ e, (coord e : FractionRing (MvPolynomial E ℤ)) ^ B) hg
    simp only [Finset.sum_mul, zero_mul, smul_mul_assoc] at h1
    rw [map_sum, ← h1]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hmul m hm, map_zsmul]
  have h1 := IsFractionRing.injective (MvPolynomial E ℤ) (FractionRing (MvPolynomial E ℤ))
    (h0.trans (map_zero _).symm)
  have h2 := congrArg
    (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm fun e => (m₀ e + B).toNat)) h1
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero, Finset.sum_eq_single m₀] at h2
  · rwa [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, if_pos rfl, smul_eq_mul,
      mul_one] at h2
  · intro m hm hne
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
      if_neg (fun h => hne (hτ m hm m₀ hm₀ h)), smul_zero]
  · intro h
    exact absurd hm₀ h

/-- A Laurent monomial in the variables is a good positive Laurent polynomial of the chart of
the variables. -/
theorem monomial_mem_goodPositive (m : E → ℤ) :
    ∏ e, (coord e : FractionRing (MvPolynomial E ℤ)) ^ m e ∈
      goodPositive fun _ : Unit => (coord : E → FractionRing (MvPolynomial E ℤ)) := by
  rw [goodPositive_eq isPositiveAtlas_coord, Subsemiring.mem_iInf]
  exact fun _ => prod_mem fun e _ => zpow_mem_closure coord e (m e)

/-- On the torus with the single chart of the variables, the good positive Laurent polynomials
are, each in exactly one way, the sums of Laurent monomials. -/
theorem bijOn_monomial_goodPositive :
    Set.BijOn (Finsupp.linearCombination ℕ fun m : E → ℤ =>
        ∏ e, (coord e : FractionRing (MvPolynomial E ℤ)) ^ m e) Set.univ
      (goodPositive fun _ : Unit => (coord : E → FractionRing (MvPolynomial E ℤ))) := by
  refine ⟨fun c _ => ?_, fun c _ c' _ h => ?_, fun f hf => ?_⟩
  · rw [Finsupp.linearCombination_apply]
    exact sum_mem fun m _ => nsmul_mem (monomial_mem_goodPositive m) _
  · exact (linearIndependent_monomial.restrict_scalars
      (fun a b (h : a • (1 : ℤ) = b • (1 : ℤ)) => by simpa using h)) h
  · obtain ⟨c, hc⟩ := (mem_goodPositive_iff _ isPositiveAtlas_coord f).1 hf ()
    refine ⟨c.mapDomain (⇑), Set.mem_univ _, ?_⟩
    rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply, hc]
    refine Finsupp.sum_congr fun m _ => ?_
    rw [Function.comp_apply, Finsupp.prod_fintype _ _ (fun e => zpow_zero _)]

/-- On the torus with the single chart of the variables, the good Laurent polynomials are, each
in exactly one way, the combinations of Laurent monomials with integer coefficients. -/
theorem bijOn_monomial_goodLaurent :
    Set.BijOn (Finsupp.linearCombination ℤ fun m : E → ℤ =>
        ∏ e, (coord e : FractionRing (MvPolynomial E ℤ)) ^ m e) Set.univ
      (goodLaurent fun _ : Unit => (coord : E → FractionRing (MvPolynomial E ℤ))) := by
  refine ⟨fun c _ => ?_, fun c _ c' _ h => linearIndependent_monomial h, fun f hf => ?_⟩
  · rw [Finsupp.linearCombination_apply]
    exact sum_mem fun m _ => zsmul_mem
      (goodPositive_subset_goodLaurent _ (monomial_mem_goodPositive m)) _
  · obtain ⟨c, hc⟩ := (mem_goodLaurent_iff _ isPositiveAtlas_coord f).1 hf ()
    refine ⟨c.mapDomain (⇑), Set.mem_univ _, ?_⟩
    rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply, hc]
    refine Finsupp.sum_congr fun m _ => ?_
    rw [Function.comp_apply, Finsupp.prod_fintype _ _ (fun e => zpow_zero _)]

/-- On the torus with the single chart of the variables, the extremal elements are exactly the
Laurent monomials, and different exponents give different monomials. -/
theorem bijOn_monomial_extremal :
    Set.BijOn (fun m : E → ℤ => ∏ e, (coord e : FractionRing (MvPolynomial E ℤ)) ^ m e)
      Set.univ (extremal fun _ : Unit => (coord : E → FractionRing (MvPolynomial E ℤ))) := by
  refine ⟨fun m _ => ?_, fun m _ m' _ h => linearIndependent_monomial.injective h,
    fun f hf => ?_⟩
  · refine mem_extremal_of_value _ isPositiveAtlas_coord () rfl (monomial_mem_goodPositive m) ?_
    have h1 : HasPositiveValue (fun _ : E => (1 : ℚ)) (∏ e, coord e ^ m e)
        (∏ e, (1 : ℚ) ^ m e) :=
      HasPositiveValue.prod fun e _ => (hasPositiveValue_X e one_pos).zpow (m e)
    simpa using h1
  · obtain ⟨c, -, hc⟩ := bijOn_monomial_goodPositive.surjOn hf.1
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hf.2.1 (by rw [← hc, map_zero])
    obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.2 hc0
    have hle : Finsupp.single m 1 ≤ c := by
      rw [Finsupp.single_le_iff]
      exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hm)
    have hsplit : f = Finsupp.linearCombination ℕ (fun m : E → ℤ =>
        ∏ e, (coord e : FractionRing (MvPolynomial E ℤ)) ^ m e) (c - Finsupp.single m 1) +
          ∏ e, coord e ^ m e := by
      rw [← hc]
      conv_lhs => rw [← tsub_add_cancel_of_le hle]
      rw [map_add, Finsupp.linearCombination_single, one_smul]
    rcases hf.2.2 _ (bijOn_monomial_goodPositive.mapsTo (Set.mem_univ _)) _
      (monomial_mem_goodPositive m) hsplit with h0 | h0
    · exact ⟨m, Set.mem_univ _, by rw [hsplit, h0, zero_add]⟩
    · exact absurd h0 (Finset.prod_ne_zero_iff.2 fun e _ =>
        zpow_ne_zero _ (SubtractionFree.coord e).ne_zero)

end Monomials

section EveryChart

/-- Two charts of the plane with a positive change of coordinates: the variables `a` and `b`, and
`x = a / (1 + b)`, `y = b`. -/
noncomputable def stretch : Bool → Fin 2 → FractionRing (MvPolynomial (Fin 2) ℤ) :=
  fun i => if i then coord else ![coord 0 / (1 + coord 1), coord 1]

/-- The two charts form a positive atlas. -/
theorem isPositiveAtlas_stretch : IsPositiveAtlas stretch := by
  have h (i : Bool) : ∀ e : Fin 2, IsPositiveIn coord (stretch i e) ∧
      IsPositiveIn (stretch i) (coord e) := by
    cases i
    · have h1 : IsPositiveIn (stretch false) (coord 1) := .coord 1
      have h0 : IsPositiveIn (stretch false) (coord 0 / (1 + coord 1)) := .coord 0
      have hd := (SubtractionFree.one.add (.coord (1 : Fin 2))).ne_zero
      exact Fin.forall_fin_two.2 ⟨⟨(IsPositiveIn.coord 0).div (.add .one (.coord 1)),
        div_mul_cancel₀ (coord (0 : Fin 2)) hd ▸ h0.mul (.add .one h1)⟩, .coord 1, h1⟩
    · exact fun e => ⟨.coord e, .coord e⟩
  exact isPositiveAtlas_of_coord (fun i e => (h i e).1) fun i e => (h i e).2

/-- **The coefficients have to be positive in every chart**: the function
`x (1 + y ^ 3) = a (b ^ 2 - b + 1)` is a Laurent polynomial in both charts and has positive
coefficients in the chart of `x` and `y`, but it is not a good positive Laurent polynomial. -/
theorem stretch_notMem_goodPositive :
    coord 0 * (coord 1 ^ 2 - coord 1 + 1) ∈ goodLaurent stretch ∧
      coord 0 * (coord 1 ^ 2 - coord 1 + 1) ∈ goodPositive (fun _ : Unit => stretch false) ∧
        coord 0 * (coord 1 ^ 2 - coord 1 + 1) ∉ goodPositive stretch := by
  have hd := (SubtractionFree.one.add (.coord (1 : Fin 2))).ne_zero
  have e : coord (0 : Fin 2) * (coord 1 ^ 2 - coord 1 + 1) =
      coord 0 / (1 + coord 1) * (1 + coord 1 ^ 3) := by
    field_simp
    ring
  have hv (v : Fin 2 → ℚ) (h : ∀ e, 0 < v e) : HasPositiveValue v
      (coord 0 * (coord 1 ^ 2 - coord 1 + 1)) (v 0 / (1 + v 1) * (1 + v 1 ^ 3)) := by
    have h1 := hasPositiveValue_X 1 (h 1)
    rw [e]
    exact ((hasPositiveValue_X 0 (h 0)).div (hasPositiveValue_one.add h1)).mul
      (hasPositiveValue_one.add (h1.pow 3))
  have hA : IsPositiveAtlas fun _ : Unit => stretch false :=
    IsPositiveAtlas.comp isPositiveAtlas_stretch fun _ => false
  have hp : coord 0 * (coord 1 ^ 2 - coord 1 + 1) ∈
      goodPositive fun _ : Unit => stretch false := by
    rw [e]
    exact mul_mem (coordinate_mem_goodPositive hA 0).1
      (add_mem (one_mem _) (pow_mem (coordinate_mem_goodPositive hA 1).1 3))
  refine ⟨?_, hp, fun hf => ?_⟩
  · rw [goodLaurent_eq isPositiveAtlas_stretch, Subring.mem_iInf]
    rintro (_ | _)
    · have h := goodPositive_subset_goodLaurent _ hp
      rw [SetLike.mem_coe, goodLaurent_eq hA, Subring.mem_iInf] at h
      exact h ()
    · have h (i : Fin 2) : coord i ∈ Subring.closure (Set.range (stretch true) ∪
          Set.range fun e => (stretch true e)⁻¹) := Subring.subset_closure (Or.inl ⟨i, rfl⟩)
      exact mul_mem (h 0) (add_mem (sub_mem (pow_mem (h 1) 2) (h 1)) (one_mem _))
  · have h := goodPositive_le_comp isPositiveAtlas_stretch (fun _ : Unit => true) hf
    have h1 := hv (fun _ => 1) fun _ => one_pos
    norm_num at h1
    obtain ⟨m, -, hm⟩ := bijOn_monomial_extremal.surjOn
      (mem_extremal_of_value _ isPositiveAtlas_coord () rfl h h1)
    have hpos : ∀ e : Fin 2, (0 : ℚ) < ![1, 2] e := by simp [Fin.forall_fin_two]
    have h2 := hv ![1, 2] hpos
    rw [← hm] at h2
    have h3 := h2.unique (.prod fun e _ => (hasPositiveValue_X e (hpos e)).zpow (m e))
    norm_num [Fin.prod_univ_two] at h3
    rcases le_or_gt (m 1) 1 with hle | hgt
    · have := zpow_le_zpow_right₀ (one_le_two (α := ℚ)) hle
      rw [← h3] at this
      norm_num at this
    · have := zpow_le_zpow_right₀ (one_le_two (α := ℚ)) (show (2 : ℤ) ≤ m 1 by omega)
      rw [← h3] at this
      norm_num at this

end EveryChart

section ThreeHoles

set_option synthInstance.maxSize 512 in
/-- Among three edges, four different ends of the two edges other than `k` are paired into
edges in one of three ways. -/
theorem fin_three_ends (k : Fin 3) (p q r s : Fin 3 × Bool) (hp : p.1 ≠ k) (hq : q.1 ≠ k)
    (hr : r.1 ≠ k) (hs : s.1 ≠ k) (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) (hrs : r ≠ s) :
    (p.1 = q.1 ∧ r.1 = s.1 ∧ p.1 ≠ r.1) ∨ (p.1 = s.1 ∧ q.1 = r.1 ∧ p.1 ≠ q.1) ∨
      (p.1 = r.1 ∧ q.1 = s.1 ∧ p.1 ≠ q.1) := by
  have key : ∀ (k a b c d : Fin 3) (w x y z : Bool), a ≠ k → b ≠ k → c ≠ k → d ≠ k →
      (a = b → w ≠ x) → (a = c → w ≠ y) → (a = d → w ≠ z) → (b = c → x ≠ y) →
      (b = d → x ≠ z) → (c = d → y ≠ z) →
      (a = b ∧ c = d ∧ a ≠ c) ∨ (a = d ∧ b = c ∧ a ≠ b) ∨ (a = c ∧ b = d ∧ a ≠ b) := by
    decide
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  obtain ⟨r1, r2⟩ := r
  obtain ⟨s1, s2⟩ := s
  simp only [ne_eq, Prod.mk.injEq, not_and] at hpq hpr hps hqr hqs hrs
  exact key k p1 q1 r1 s1 p2 q2 r2 s2 hp hq hr hs hpq hpr hps hqr hqs hrs

variable (Γ : TrivalentRibbonGraph (Fin 3)) (k : Fin 3)

/-- Two ends of the same edge that are different are the two ends of the edge. -/
theorem otherEnd_eq_of_fst_eq {E : Type*} {d d' : E × Bool} (h : d.1 = d'.1) (hne : d ≠ d') :
    otherEnd d = d' := by
  obtain ⟨e, b⟩ := d
  obtain ⟨e', b'⟩ := d'
  obtain rfl : e = e' := h
  cases b <;> cases b' <;> simp_all [otherEnd]

/-- A ribbon graph with three edges in which the two edges at one end of an edge `k` that is
not a loop are also the two edges at its other end, in the same order, has a single hole. -/
theorem hole_eq_of_ends (h : ¬ Γ.IsLoop k)
    (h1 : (Γ.rot (k, false)).1 = (Γ.rot (k, true)).1)
    (h2 : (Γ.rot (Γ.rot (k, false))).1 = (Γ.rot (Γ.rot (k, true))).1) (d : Fin 3 × Bool) :
    Γ.hole d = Γ.hole (k, false) := by
  obtain ⟨⟨hpq, hpr, hps, hqr, hqs, hrs⟩, ⟨hap, haq, har, has⟩, ⟨hbp, hbq, hbr, hbs⟩⟩ :=
    ends_ne Γ k h
  have epr : otherEnd (Γ.rot (k, false)) = Γ.rot (k, true) := otherEnd_eq_of_fst_eq h1 hpr
  have erp : otherEnd (Γ.rot (k, true)) = Γ.rot (k, false) :=
    otherEnd_eq_of_fst_eq h1.symm hpr.symm
  have eqs : otherEnd (Γ.rot (Γ.rot (k, false))) = Γ.rot (Γ.rot (k, true)) :=
    otherEnd_eq_of_fst_eq h2 hqs
  have esq : otherEnd (Γ.rot (Γ.rot (k, true))) = Γ.rot (Γ.rot (k, false)) :=
    otherEnd_eq_of_fst_eq h2.symm hqs.symm
  have eab : otherEnd ((k, false) : Fin 3 × Bool) = (k, true) := rfl
  have eba : otherEnd ((k, true) : Fin 3 × Bool) = (k, false) := rfl
  have c1 := hole_otherEnd_rot Γ (k, false)
  have c2 := hole_otherEnd_rot Γ (Γ.rot (k, false))
  have c3 := hole_otherEnd_rot Γ (Γ.rot (Γ.rot (k, false)))
  have c4 := hole_otherEnd_rot Γ (k, true)
  have c5 := hole_otherEnd_rot Γ (Γ.rot (k, true))
  rw [epr] at c1
  rw [eqs] at c2
  rw [Γ.rot_rot_rot, eab] at c3
  rw [erp] at c4
  rw [esq] at c5
  have hd : d ∈ ({(k, false), (k, true), Γ.rot (k, false), Γ.rot (Γ.rot (k, false)),
      Γ.rot (k, true), Γ.rot (Γ.rot (k, true))} : Finset (Fin 3 × Bool)) := by
    have hcard : ({(k, false), (k, true), Γ.rot (k, false), Γ.rot (Γ.rot (k, false)),
        Γ.rot (k, true), Γ.rot (Γ.rot (k, true))} : Finset (Fin 3 × Bool)).card = 6 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using hrs
      · simp [hqr, hqs]
      · simp [hpq, hpr, hps]
      · simp [hbp, hbq, hbr, hbs]
      · simp [hap, haq, har, has]
    have huniv := Finset.eq_univ_of_card _ (hcard.trans (by decide))
    rw [huniv]
    exact Finset.mem_univ d
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact c3.trans (c5.trans c1)
  · exact c4.trans (c3.trans (c5.trans c1))
  · exact c5.trans c1
  · exact c1
  · exact c2.trans (c4.trans (c3.trans (c5.trans c1)))


/-- In a ribbon graph with three edges and three holes, the ends at the two vertices of an edge
`k` that is not a loop, `(k, false), p, q` and `(k, true), r, s`, are paired into edges in one of
two ways: `p` with `q` and `r` with `s` (two loops joined by `k`), or `p` with `s` and `q` with
`r` (three edges between the two vertices, drawn in the plane). -/
theorem ends_of_card_hole (hΓ : Nat.card Γ.Hole = 3) (h : ¬ Γ.IsLoop k) :
    ((Γ.rot (k, false)).1 = (Γ.rot (Γ.rot (k, false))).1 ∧
      (Γ.rot (k, true)).1 = (Γ.rot (Γ.rot (k, true))).1 ∧
      (Γ.rot (k, false)).1 ≠ (Γ.rot (k, true)).1) ∨
    ((Γ.rot (k, false)).1 = (Γ.rot (Γ.rot (k, true))).1 ∧
      (Γ.rot (Γ.rot (k, false))).1 = (Γ.rot (k, true)).1 ∧
      (Γ.rot (k, false)).1 ≠ (Γ.rot (Γ.rot (k, false))).1) := by
  obtain ⟨⟨hpq, hpr, hps, hqr, hqs, hrs⟩, -, -⟩ := ends_ne Γ k h
  obtain ⟨hp, hq, hr, hs⟩ := fst_ne_of_not_isLoop Γ k h
  rcases fin_three_ends k _ _ _ _ hp hq hr hs hpq hpr hps hqr hqs hrs with h1 | h1 | ⟨h1, h2, -⟩
  · exact Or.inl h1
  · exact Or.inr h1
  · exfalso
    have hsub : Subsingleton Γ.Hole := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨d, rfl⟩ := hole_surjective Γ a
      obtain ⟨d', rfl⟩ := hole_surjective Γ b
      rw [hole_eq_of_ends Γ k h h1 h2 d, hole_eq_of_ends Γ k h h1 h2 d']
    have hle := Finite.card_le_one_iff_subsingleton.2 hsub
    omega

/-- Among three edges, an edge other than `k` is one of two given different edges other than
`k`. -/
theorem fin_three_cover : ∀ k i j e : Fin 3, i ≠ k → j ≠ k → i ≠ j → e ≠ k → e = i ∨ e = j := by
  decide

section MonomialFlip

variable {E K : Type*} [DecidableEq E] [Field K]

/-- The change of coordinates that inverts the coordinate of the edge `k` and multiplies the
coordinates of all the other edges by the coordinate of `k`. -/
def monomialFlip (x : E → K) (k : E) : E → K :=
  fun e => if e = k then (x k)⁻¹ else x e * x k

/-- The change of coordinates `monomialFlip` is its own inverse. -/
theorem monomialFlip_monomialFlip (x : E → K) (k : E) (hk : x k ≠ 0) :
    monomialFlip (monomialFlip x k) k = x := by
  funext e
  by_cases he : e = k
  · subst he
    simp [monomialFlip]
  · simp [monomialFlip, he, mul_assoc, mul_inv_cancel₀ hk]

/-- The coordinates changed by `monomialFlip` and their inverses are products of the given
coordinates and their inverses. -/
theorem monomialFlip_subset_closure (x : E → K) (k : E) :
    Set.range (monomialFlip x k) ∪ Set.range (fun e => (monomialFlip x k e)⁻¹) ⊆
      (Subsemiring.closure (Set.range x ∪ Set.range fun e => (x e)⁻¹) : Set K) := by
  have hc : ∀ e, x e ∈ Subsemiring.closure (Set.range x ∪ Set.range fun e => (x e)⁻¹) :=
    fun e => Subsemiring.subset_closure (Or.inl ⟨e, rfl⟩)
  have hi : ∀ e, (x e)⁻¹ ∈ Subsemiring.closure (Set.range x ∪ Set.range fun e => (x e)⁻¹) :=
    fun e => Subsemiring.subset_closure (Or.inr ⟨e, rfl⟩)
  rintro _ (⟨e, rfl⟩ | ⟨e, rfl⟩)
  · by_cases he : e = k
    · simpa [monomialFlip, he] using hi k
    · simpa [monomialFlip, he] using mul_mem (hc e) (hc k)
  · by_cases he : e = k
    · simpa [monomialFlip, he] using hc k
    · simpa [monomialFlip, he, mul_comm] using mul_mem (hi e) (hi k)

/-- The change of coordinates `monomialFlip` does not change the semiring of the Laurent
polynomials with natural coefficients in the coordinates. -/
theorem closure_monomialFlip (x : E → K) (k : E) (hk : x k ≠ 0) :
    Subsemiring.closure
        (Set.range (monomialFlip x k) ∪ Set.range fun e => (monomialFlip x k e)⁻¹) =
      Subsemiring.closure (Set.range x ∪ Set.range fun e => (x e)⁻¹) := by
  apply le_antisymm
  · exact Subsemiring.closure_le.2 (monomialFlip_subset_closure x k)
  · have h := monomialFlip_subset_closure (monomialFlip x k) k
    rw [monomialFlip_monomialFlip x k hk] at h
    exact Subsemiring.closure_le.2 h

/-- The change of coordinates `monomialFlip` does not change the ring of the Laurent polynomials
with integer coefficients in the coordinates. -/
theorem ringClosure_monomialFlip (x : E → K) (k : E) (hk : x k ≠ 0) :
    Subring.closure
        (Set.range (monomialFlip x k) ∪ Set.range fun e => (monomialFlip x k e)⁻¹) =
      Subring.closure (Set.range x ∪ Set.range fun e => (x e)⁻¹) := by
  have hle : ∀ S : Set K, (Subsemiring.closure S : Set K) ⊆ Subring.closure S := fun S =>
    Subsemiring.closure_le.2 (Subring.subset_closure (s := S))
  apply le_antisymm
  · exact Subring.closure_le.2 ((monomialFlip_subset_closure x k).trans (hle _))
  · have h := monomialFlip_subset_closure (monomialFlip x k) k
    rw [monomialFlip_monomialFlip x k hk] at h
    exact Subring.closure_le.2 (h.trans (hle _))

end MonomialFlip

/-- On a sphere with three holes the flip of the coordinates of the `X`-space at an edge that
is not a loop is a change of coordinates by monomials: the coordinate of the flipped edge is
inverted and the other two coordinates are multiplied by it. -/
theorem xFlip_of_card_hole {K : Type*} [Field K] (hΓ : Nat.card Γ.Hole = 3) (h : ¬ Γ.IsLoop k)
    (x : Fin 3 → K) (h0 : x k ≠ 0) (h1 : 1 + x k ≠ 0) : xFlip Γ k x = monomialFlip x k := by
  have h2 : 1 + (x k)⁻¹ ≠ 0 := by
    intro h'
    apply h1
    have h3 := congrArg (fun t => t * x k) h'
    simp only [add_mul, one_mul, inv_mul_cancel₀ h0, zero_mul] at h3
    rwa [add_comm] at h3
  have key : (1 + x k) * (1 + (x k)⁻¹)⁻¹ = x k := by
    rw [mul_inv_eq_iff_eq_mul₀ h2, mul_add, mul_one, mul_inv_cancel₀ h0, add_comm]
  obtain ⟨hp, hq, hr, hs⟩ := fst_ne_of_not_isLoop Γ k h
  funext e
  by_cases he : e = k
  · subst he
    rw [xFlip_self Γ e h, monomialFlip, if_pos rfl]
  rw [monomialFlip, if_neg he, xFlip, if_neg h, if_neg he]
  rcases ends_of_card_hole Γ k hΓ h with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
  · rcases fin_three_cover k _ _ e hp hr e3 he with rfl | rfl
    · rw [if_pos rfl, if_neg (Ne.symm e3), if_pos e1.symm,
        if_neg (fun h' => e3 (h'.symm.trans e2.symm)), mul_one, mul_one, mul_assoc, key]
    · rw [if_neg e3, if_pos rfl, if_neg (fun h' => e3 (e1.trans h')), if_pos e2.symm, one_mul,
        one_mul, mul_assoc, key]
  · rcases fin_three_cover k _ _ e hp hq e3 he with rfl | rfl
    · rw [if_pos rfl, if_neg (fun h' => e3 (h'.symm.trans e2.symm)), if_neg (Ne.symm e3),
        if_pos e1.symm, mul_one, one_mul, mul_assoc, key]
    · rw [if_neg e3, if_pos e2.symm, if_pos rfl, if_neg (fun h' => e3 (e1.trans h')), one_mul,
        mul_one, mul_assoc, key]

/-- On a sphere with three holes every chart of the `X`-space has the same Laurent polynomials
as the first one, with natural and with integer coefficients. -/
theorem closure_xChart_of_card_hole (w : List (Fin 3)) :
    ∀ (Γ : TrivalentRibbonGraph (Fin 3)) (_ : Nat.card Γ.Hole = 3)
      (x : Fin 3 → FractionRing (MvPolynomial (Fin 3) ℤ)) (_ : ∀ e, SubtractionFree (x e)),
      Subsemiring.closure (Set.range (xChart Γ x w) ∪ Set.range fun e => (xChart Γ x w e)⁻¹) =
          Subsemiring.closure (Set.range x ∪ Set.range fun e => (x e)⁻¹) ∧
        Subring.closure (Set.range (xChart Γ x w) ∪ Set.range fun e => (xChart Γ x w e)⁻¹) =
          Subring.closure (Set.range x ∪ Set.range fun e => (x e)⁻¹) := by
  induction w with
  | nil => exact fun Γ _ x _ => ⟨rfl, rfl⟩
  | cons k w ih =>
    intro Γ hΓ x hx
    change Subsemiring.closure (Set.range (xChart (Γ.flip k) (xFlip Γ k x) w) ∪
        Set.range fun e => (xChart (Γ.flip k) (xFlip Γ k x) w e)⁻¹) = _ ∧
      Subring.closure (Set.range (xChart (Γ.flip k) (xFlip Γ k x) w) ∪
        Set.range fun e => (xChart (Γ.flip k) (xFlip Γ k x) w e)⁻¹) = _
    by_cases h : Γ.IsLoop k
    · rw [flip_of_isLoop Γ k h, xFlip_of_isLoop Γ k h]
      exact ih Γ hΓ x hx
    · have ih' := ih (Γ.flip k) ((card_hole_flip Γ k).trans hΓ) (xFlip Γ k x)
        (subtractionFree_xFlip Γ k hx)
      have hk : x k ≠ 0 := (hx k).ne_zero
      rw [xFlip_of_card_hole Γ k hΓ h x hk (SubtractionFree.one.add (hx k)).ne_zero] at ih' ⊢
      rw [closure_monomialFlip x k hk, ringClosure_monomialFlip x k hk] at ih'
      exact ih'

/-- On a sphere with three holes only the first chart of the `X`-space matters: the good
positive Laurent polynomials are the Laurent polynomials with natural coefficients in the
coordinates of the chart of the graph. -/
theorem goodPositive_xAtlas_of_card_hole (hΓ : Nat.card Γ.Hole = 3) :
    goodPositive (xAtlas Γ) = goodPositive fun _ : Unit =>
      (coord : Fin 3 → FractionRing (MvPolynomial (Fin 3) ℤ)) := by
  rw [goodPositive_eq (isPositiveAtlas_xAtlas Γ), goodPositive_eq isPositiveAtlas_coord]
  unfold xAtlas
  simp_rw [(closure_xChart_of_card_hole _ Γ hΓ coord SubtractionFree.coord).1]
  rw [iInf_const, iInf_const]

/-- On a sphere with three holes the good Laurent polynomials of the `X`-space are the Laurent
polynomials with integer coefficients in the coordinates of the chart of the graph. -/
theorem goodLaurent_xAtlas_of_card_hole (hΓ : Nat.card Γ.Hole = 3) :
    goodLaurent (xAtlas Γ) = goodLaurent fun _ : Unit =>
      (coord : Fin 3 → FractionRing (MvPolynomial (Fin 3) ℤ)) := by
  rw [goodLaurent_eq (isPositiveAtlas_xAtlas Γ), goodLaurent_eq isPositiveAtlas_coord]
  unfold xAtlas
  simp_rw [(closure_xChart_of_card_hole _ Γ hΓ coord SubtractionFree.coord).2]
  rw [iInf_const, iInf_const]

/-- On a sphere with three holes the extremal elements of the `X`-space are those of the chart
of the graph. -/
theorem extremal_xAtlas_of_card_hole (hΓ : Nat.card Γ.Hole = 3) :
    extremal (xAtlas Γ) = extremal fun _ : Unit =>
      (coord : Fin 3 → FractionRing (MvPolynomial (Fin 3) ℤ)) := by
  unfold extremal
  rw [goodPositive_xAtlas_of_card_hole Γ hΓ]

/-- On the `X`-space of a sphere with three holes the good positive Laurent polynomials are,
each in exactly one way, the sums of Laurent monomials in the coordinates of the graph. -/
theorem bijOn_monomial_goodPositive_xAtlas (hΓ : Nat.card Γ.Hole = 3) :
    Set.BijOn (Finsupp.linearCombination ℕ fun m : Fin 3 → ℤ =>
        ∏ e, (coord e : FractionRing (MvPolynomial (Fin 3) ℤ)) ^ m e) Set.univ
      (goodPositive (xAtlas Γ)) := by
  rw [goodPositive_xAtlas_of_card_hole Γ hΓ]
  exact bijOn_monomial_goodPositive

/-- On the `X`-space of a sphere with three holes the good Laurent polynomials are, each in
exactly one way, the combinations with integer coefficients of Laurent monomials in the
coordinates of the graph. -/
theorem bijOn_monomial_goodLaurent_xAtlas (hΓ : Nat.card Γ.Hole = 3) :
    Set.BijOn (Finsupp.linearCombination ℤ fun m : Fin 3 → ℤ =>
        ∏ e, (coord e : FractionRing (MvPolynomial (Fin 3) ℤ)) ^ m e) Set.univ
      (goodLaurent (xAtlas Γ)) := by
  rw [goodLaurent_xAtlas_of_card_hole Γ hΓ]
  exact bijOn_monomial_goodLaurent

/-- On the `X`-space of a sphere with three holes the extremal elements are exactly the Laurent
monomials in the coordinates of the graph, one for each family of exponents. -/
theorem bijOn_monomial_extremal_xAtlas (hΓ : Nat.card Γ.Hole = 3) :
    Set.BijOn (fun m : Fin 3 → ℤ => ∏ e, (coord e : FractionRing (MvPolynomial (Fin 3) ℤ)) ^ m e)
      Set.univ (extremal (xAtlas Γ)) := by
  rw [extremal_xAtlas_of_card_hole Γ hΓ]
  exact bijOn_monomial_extremal

end ThreeHoles

section ASpace

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

section Closure

variable {K : Type*} [Field K]

/-- The horocycle length of a hole is a Laurent polynomial with natural coefficients in the
coordinates in which it is computed. -/
theorem horocycleLength_mem_closure (T : E → K) (q : Γ.Hole) :
    horocycleLength Γ T q ∈ Subsemiring.closure (Set.range T ∪ Set.range fun e => (T e)⁻¹) := by
  refine sum_mem fun d _ => ?_
  split_ifs
  · rw [div_eq_mul_inv, mul_inv]
    exact mul_mem (Subsemiring.subset_closure (Or.inl ⟨_, rfl⟩))
      (mul_mem (Subsemiring.subset_closure (Or.inr ⟨_, rfl⟩))
        (Subsemiring.subset_closure (Or.inr ⟨_, rfl⟩)))
  · exact zero_mem _

/-- The coordinates rescaled at a set of holes are Laurent polynomials with natural coefficients
in the coordinates before the rescaling. -/
theorem twist_mem_closure (σ : Finset Γ.Hole) (T : E → K) (e : E) :
    twist Γ σ T e ∈ Subsemiring.closure (Set.range T ∪ Set.range fun e => (T e)⁻¹) := by
  have h : ∀ q : Γ.Hole, (if q ∈ σ then horocycleLength Γ T q else 1) ∈
      Subsemiring.closure (Set.range T ∪ Set.range fun e => (T e)⁻¹) := by
    intro q
    split_ifs
    · exact horocycleLength_mem_closure Γ T q
    · exact one_mem _
  exact mul_mem (mul_mem (Subsemiring.subset_closure (Or.inl ⟨e, rfl⟩)) (h _)) (h _)

omit [Fintype E] in
/-- The coordinates after a flip are Laurent polynomials with natural coefficients in the
coordinates before the flip. -/
theorem aFlip_mem_closure (k : E) (T : E → K) (e : E) :
    aFlip Γ k T e ∈ Subsemiring.closure (Set.range T ∪ Set.range fun e => (T e)⁻¹) := by
  have hc : ∀ e, T e ∈ Subsemiring.closure (Set.range T ∪ Set.range fun e => (T e)⁻¹) :=
    fun e => Subsemiring.subset_closure (Or.inl ⟨e, rfl⟩)
  by_cases h : Γ.IsLoop k
  · rw [aFlip_of_isLoop Γ k h]
    exact hc e
  by_cases he : e = k
  · subst he
    rw [aFlip, if_neg h, Function.update_self, div_eq_mul_inv]
    exact mul_mem (add_mem (mul_mem (hc _) (hc _)) (mul_mem (hc _) (hc _)))
      (Subsemiring.subset_closure (Or.inr ⟨e, rfl⟩))
  · rw [aFlip_of_ne _ _ _ _ he]
    exact hc e

end Closure

/-- The coordinates of the chart of the graph rescaled at any set of holes are Laurent
polynomials with natural coefficients in the coordinates of the chart rescaled at any other set
of holes. -/
theorem extendedChart_nil_mem_closure_nil (σ σ' : Finset Γ.Hole) (e : E) :
    extendedChart Γ (σ', []) e ∈ Subsemiring.closure
      (Set.range (extendedChart Γ (σ, [])) ∪ Set.range fun e => (extendedChart Γ (σ, []) e)⁻¹) := by
  have h := twist_extendedChart Γ σ (symmDiff σ' σ)
  rw [symmDiff_symmDiff_cancel_right] at h
  rw [← h]
  exact twist_mem_closure Γ _ _ e

/-- The coordinates of the chart of the graph rescaled at any set of holes are Laurent
polynomials with natural coefficients in the coordinates of a chart after one flip, rescaled at
any other set of holes. -/
theorem extendedChart_nil_mem_closure_flip (σ σ' : Finset Γ.Hole) (k e : E) :
    extendedChart Γ (σ', []) e ∈ Subsemiring.closure
      (Set.range (extendedChart Γ (σ, [k])) ∪
        Set.range fun e => (extendedChart Γ (σ, [k]) e)⁻¹) := by
  have hB : ∀ e, SubtractionFree (extendedChart Γ (σ, []) e) :=
    subtractionFree_extendedChart Γ (σ, [])
  have hT : extendedChart Γ (σ, [k]) = aFlip Γ k (extendedChart Γ (σ, [])) :=
    extendedChart_concat Γ k σ []
  have hback : aFlip (Γ.flip k) k (extendedChart Γ (σ, [k])) = extendedChart Γ (σ, []) := by
    rw [hT]
    exact aFlip_aFlip Γ k _ (hB k).ne_zero
      (((hB _).mul (hB _)).add ((hB _).mul (hB _))).ne_zero
  have hα : ∀ q : Γ.Hole, horocycleLength Γ (extendedChart Γ (σ, [])) q ∈ Subsemiring.closure
      (Set.range (extendedChart Γ (σ, [k])) ∪
        Set.range fun e => (extendedChart Γ (σ, [k]) e)⁻¹) := by
    intro q
    rw [← horocycleLength_flipHole Γ k _ (fun e => (hB e).ne_zero)
      (subtractionFree_aFlip Γ k hB k).ne_zero q, ← hT]
    exact horocycleLength_mem_closure (Γ.flip k) _ _
  have hf : ∀ q : Γ.Hole, (if q ∈ symmDiff σ' σ then
      horocycleLength Γ (extendedChart Γ (σ, [])) q else 1) ∈ Subsemiring.closure
      (Set.range (extendedChart Γ (σ, [k])) ∪
        Set.range fun e => (extendedChart Γ (σ, [k]) e)⁻¹) := by
    intro q
    split_ifs
    · exact hα q
    · exact one_mem _
  have h := twist_extendedChart Γ σ (symmDiff σ' σ)
  rw [symmDiff_symmDiff_cancel_right] at h
  rw [← h]
  refine mul_mem (mul_mem ?_ (hf _)) (hf _)
  rw [← hback]
  exact aFlip_mem_closure (Γ.flip k) k _ e

end ASpace

section ThreeHolesA

variable (Γ : TrivalentRibbonGraph (Fin 3)) (k : Fin 3)

/-- An edge is a loop exactly when the end that follows one of its ends counterclockwise is
its other end. -/
theorem isLoop_iff {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E) (e : E) :
    Γ.IsLoop e ↔ ∃ d : E × Bool, d.1 = e ∧ Γ.rot d = otherEnd d := by
  constructor
  · rintro (h | h)
    · exact ⟨(e, false), rfl, h⟩
    · exact ⟨(e, true), rfl, h⟩
  · rintro ⟨⟨e', b⟩, rfl, h⟩
    cases b
    · exact Or.inl h
    · exact Or.inr h

/-- In a ribbon graph with three edges the edge ends are the six ends at the two vertices of
an edge that is not a loop. -/
theorem dart_cases (h : ¬ Γ.IsLoop k) (d : Fin 3 × Bool) :
    d = (k, false) ∨ d = (k, true) ∨ d = Γ.rot (k, false) ∨ d = Γ.rot (Γ.rot (k, false)) ∨
      d = Γ.rot (k, true) ∨ d = Γ.rot (Γ.rot (k, true)) := by
  obtain ⟨⟨hpq, hpr, hps, hqr, hqs, hrs⟩, ⟨hap, haq, har, has⟩, ⟨hbp, hbq, hbr, hbs⟩⟩ :=
    ends_ne Γ k h
  have hcard : ({(k, false), (k, true), Γ.rot (k, false), Γ.rot (Γ.rot (k, false)),
      Γ.rot (k, true), Γ.rot (Γ.rot (k, true))} : Finset (Fin 3 × Bool)).card = 6 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hrs
    · simp [hqr, hqs]
    · simp [hpq, hpr, hps]
    · simp [hbp, hbq, hbr, hbs]
    · simp [hap, haq, har, has]
  have hd : d ∈ ({(k, false), (k, true), Γ.rot (k, false), Γ.rot (Γ.rot (k, false)),
      Γ.rot (k, true), Γ.rot (Γ.rot (k, true))} : Finset (Fin 3 × Bool)) := by
    rw [Finset.eq_univ_of_card _ (hcard.trans (by decide))]
    exact Finset.mem_univ d
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hd

/-- Two loops joined by an edge: when the two other ends at each vertex of `k` are the two ends
of one edge, the two other edges are loops. -/
theorem isLoop_of_ends (h1 : (Γ.rot (k, false)).1 = (Γ.rot (Γ.rot (k, false))).1)
    (h2 : (Γ.rot (k, true)).1 = (Γ.rot (Γ.rot (k, true))).1) :
    Γ.IsLoop (Γ.rot (k, false)).1 ∧ Γ.IsLoop (Γ.rot (k, true)).1 :=
  ⟨(isLoop_iff Γ _).2 ⟨_, rfl, (otherEnd_eq_of_fst_eq h1 (Γ.rot_ne _).symm).symm⟩,
    (isLoop_iff Γ _).2 ⟨_, rfl, (otherEnd_eq_of_fst_eq h2 (Γ.rot_ne _).symm).symm⟩⟩

/-- Three edges between two vertices: when each of the two other edges has an end at each
vertex of `k`, no edge is a loop. -/
theorem not_isLoop_of_ends (h : ¬ Γ.IsLoop k)
    (h1 : (Γ.rot (k, false)).1 = (Γ.rot (Γ.rot (k, true))).1)
    (h2 : (Γ.rot (Γ.rot (k, false))).1 = (Γ.rot (k, true)).1) (e : Fin 3) : ¬ Γ.IsLoop e := by
  obtain ⟨⟨hpq, hpr, hps, hqr, hqs, hrs⟩, ⟨hap, haq, har, has⟩, ⟨hbp, hbq, hbr, hbs⟩⟩ :=
    ends_ne Γ k h
  have eps := otherEnd_eq_of_fst_eq h1 hps
  have esp := otherEnd_eq_of_fst_eq h1.symm hps.symm
  have eqr := otherEnd_eq_of_fst_eq h2 hqr
  have erq := otherEnd_eq_of_fst_eq h2.symm hqr.symm
  have eab : otherEnd ((k, false) : Fin 3 × Bool) = (k, true) := rfl
  have eba : otherEnd ((k, true) : Fin 3 × Bool) = (k, false) := rfl
  rw [isLoop_iff]
  rintro ⟨d, -, hd⟩
  rcases dart_cases Γ k h d with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hbp (by rw [← eab, ← hd])
  · exact har (by rw [← eba, ← hd])
  · exact hqs (by rw [← eps, ← hd])
  · rw [Γ.rot_rot_rot, eqr] at hd
    exact har hd
  · exact hqs (by rw [← erq, hd])
  · rw [Γ.rot_rot_rot, esp] at hd
    exact hbp hd

/-- On a sphere with three holes the Ptolemy relation at an edge `k` that is not a loop has two
equal terms: the new coordinate of `k` is twice the product of the two other coordinates divided
by the old one. -/
def ptolemyFlip {K : Type*} [Field K] (a : Fin 3 → K) (k : Fin 3) : Fin 3 → K :=
  Function.update a k (2 * (a (k + 1) * a (k + 2)) / a k)

/-- The change of coordinates `ptolemyFlip` is its own inverse. -/
theorem ptolemyFlip_ptolemyFlip {K : Type*} [Field K] (a : Fin 3 → K) (k : Fin 3)
    (ha : ∀ e, a e ≠ 0) (h2 : (2 : K) ≠ 0) : ptolemyFlip (ptolemyFlip a k) k = a := by
  have h1 : k + 1 ≠ k := by
    revert k
    decide
  have h3 : k + 2 ≠ k := by
    revert k
    decide
  have hk := ha k
  have hk1 := ha (k + 1)
  have hk2 := ha (k + 2)
  funext e
  by_cases he : e = k
  · subst he
    simp only [ptolemyFlip, Function.update_self, Function.update_of_ne h1,
      Function.update_of_ne h3]
    field_simp
  · simp only [ptolemyFlip, Function.update_of_ne he]

/-- Among three edges the two edges other than `k` are `k + 1` and `k + 2`. -/
theorem fin_three_others : ∀ k i j : Fin 3, i ≠ k → j ≠ k → i ≠ j →
    (i = k + 1 ∧ j = k + 2) ∨ (i = k + 2 ∧ j = k + 1) := by
  decide

/-- On a sphere with three holes the flip of the coordinates of the `A`-space at an edge that
is not a loop is the change of coordinates `ptolemyFlip`. -/
theorem aFlip_of_card_hole {K : Type*} [Field K] (hΓ : Nat.card Γ.Hole = 3) (h : ¬ Γ.IsLoop k)
    (a : Fin 3 → K) : aFlip Γ k a = ptolemyFlip a k := by
  obtain ⟨hp, hq, hr, hs⟩ := fst_ne_of_not_isLoop Γ k h
  rw [aFlip, if_neg h, ptolemyFlip]
  congr 2
  rcases ends_of_card_hole Γ k hΓ h with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
  · rw [← e1, ← e2]
    rcases fin_three_others k _ _ hp hr e3 with ⟨f1, f2⟩ | ⟨f1, f2⟩ <;> rw [f1, f2] <;> ring
  · rw [← e1, e2]
    rcases fin_three_others k _ _ hp hr (fun h' => e3 (h'.trans e2.symm)) with
      ⟨f1, f2⟩ | ⟨f1, f2⟩ <;> rw [f1, f2] <;> ring

/-- The charts of the `A`-space of a sphere with three holes that are joined by flips to a
chart `c` of a graph without loops: every sequence of flips leads to `c` itself or to `c`
flipped once. The statement follows the flips through the graphs met on the way, which either
have no loop and carry the chart `c`, or have one edge `k` that is not a loop and carry the
chart `c` flipped at `k`. -/
theorem aChart_cases (c : Fin 3 → FractionRing (MvPolynomial (Fin 3) ℤ))
    (hc : ∀ e, SubtractionFree (c e)) (w : List (Fin 3)) :
    ∀ (Γ : TrivalentRibbonGraph (Fin 3)) (_ : Nat.card Γ.Hole = 3)
      (a : Fin 3 → FractionRing (MvPolynomial (Fin 3) ℤ)),
      ((∀ e, ¬ Γ.IsLoop e) ∧ a = c ∨
        ∃ k, (¬ Γ.IsLoop k ∧ ∀ e, e ≠ k → Γ.IsLoop e) ∧ a = ptolemyFlip c k) →
      aChart Γ a w = c ∨ ∃ k, aChart Γ a w = ptolemyFlip c k := by
  induction w with
  | nil =>
    rintro Γ - a (⟨-, rfl⟩ | ⟨k, -, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨k, rfl⟩
  | cons j w ih =>
    intro Γ hΓ a ha
    refine ih (Γ.flip j) ((card_hole_flip Γ j).trans hΓ) (aFlip Γ j a) ?_
    rcases ha with ⟨hno, rfl⟩ | ⟨k, ⟨hk, hl⟩, rfl⟩
    · refine Or.inr ⟨j, ⟨not_isLoop_flip Γ j (hno j), fun e he => ?_⟩,
        aFlip_of_card_hole Γ j hΓ (hno j) a⟩
      obtain ⟨hp, hq, hr, hs⟩ := fst_ne_of_not_isLoop Γ j (hno j)
      obtain ⟨r1, r2, -, r4, r5, -⟩ := flip_rot Γ j (hno j)
      rcases ends_of_card_hole Γ j hΓ (hno j) with ⟨e1, e2, -⟩ | ⟨e1, e2, e3⟩
      · exact absurd (isLoop_of_ends Γ j e1 e2).1 (hno _)
      · have hloops := isLoop_of_ends (Γ.flip j) j (by rw [r1, r2]; exact e2)
          (by rw [r4, r5]; exact e1.symm)
        rw [r1, r4] at hloops
        rcases fin_three_cover j _ _ e hq hs (fun h' => e3 (e1.trans h'.symm)) he with
          rfl | rfl
        · exact hloops.1
        · exact hloops.2
    · by_cases hj : j = k
      · subst hj
        refine Or.inl ⟨?_, ?_⟩
        · obtain ⟨r1, r2, -, r4, r5, -⟩ := flip_rot Γ j hk
          rcases ends_of_card_hole Γ j hΓ hk with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩
          · exact not_isLoop_of_ends (Γ.flip j) j (not_isLoop_flip Γ j hk)
              (by rw [r1, r4, r5]; exact e1.symm) (by rw [r1, r2, r4]; exact e2)
          · have h1 : ∀ i : Fin 3, i + 1 ≠ i := by decide
            exact absurd (hl _ (h1 j)) (not_isLoop_of_ends Γ j hk e1 e2 _)
        · rw [aFlip_of_card_hole Γ j hΓ hk]
          refine ptolemyFlip_ptolemyFlip c j (fun e => (hc e).ne_zero) ?_
          have h2 := (SubtractionFree.one.add SubtractionFree.one :
            SubtractionFree (1 + 1 : FractionRing (MvPolynomial (Fin 3) ℤ))).ne_zero
          rwa [one_add_one_eq_two] at h2
      · refine Or.inr ⟨k, ?_, ?_⟩
        · rw [flip_of_isLoop Γ j (hl j hj)]
          exact ⟨hk, hl⟩
        · rw [aFlip_of_isLoop Γ j (hl j hj)]

/-- On a sphere with three holes given by a graph without loops, every chart of the atlas of
the `A`-space is the chart of the same rescaling with no flip or with one flip. -/
theorem extendedChart_cases (hΓ : Nat.card Γ.Hole = 3) (hno : ∀ e, ¬ Γ.IsLoop e) (σ : Finset Γ.Hole)
    (w : List (Fin 3)) :
    extendedChart Γ (σ, w) = extendedChart Γ (σ, []) ∨
      ∃ k, extendedChart Γ (σ, w) = extendedChart Γ (σ, [k]) := by
  simp only [extendedChart_eq]
  rcases aChart_cases (twist Γ σ coord) (subtractionFree_twist Γ SubtractionFree.coord σ) w Γ hΓ
    _ (Or.inl ⟨hno, rfl⟩) with h | ⟨k, h⟩
  · exact Or.inl h
  · refine Or.inr ⟨k, h.trans ?_⟩
    exact (aFlip_of_card_hole Γ k hΓ (hno k) _).symm

end ThreeHolesA

section Values

variable {ι E : Type*} (T : ι → E → FractionRing (MvPolynomial E ℤ)) (hT : IsPositiveAtlas T)
  (i₀ : ι) (v : E → ℚ)

include hT

/-- A good positive Laurent polynomial that is not zero has a value at least `1` at a point at
which all the coordinates of one chart have the value `1`. -/
theorem goodPositive_value_at (hv : ∀ e, HasPositiveValue v (T i₀ e) 1)
    {f : FractionRing (MvPolynomial E ℤ)} (hf : f ∈ goodPositive T) :
    f = 0 ∨ ∃ c, 1 ≤ c ∧ HasPositiveValue v f c := by
  rw [goodPositive_eq hT, Subsemiring.mem_iInf] at hf
  refine eq_zero_or_hasPositiveValue_of_mem_closure ?_ (hf i₀)
  rintro s (⟨e, rfl⟩ | ⟨e, rfl⟩)
  · exact ⟨1, le_refl 1, hv e⟩
  · exact ⟨1⁻¹, by norm_num, (hv e).inv⟩

/-- A good positive Laurent polynomial with the value `1` at a point at which all the
coordinates of one chart have the value `1` is extremal. -/
theorem mem_extremal_of_value_at (hv : ∀ e, HasPositiveValue v (T i₀ e) 1)
    {f : FractionRing (MvPolynomial E ℤ)} (hf : f ∈ goodPositive T)
    (h1 : HasPositiveValue v f 1) : f ∈ extremal T := by
  refine ⟨hf, h1.ne_zero, fun g hg k hk e => ?_⟩
  by_contra hne
  rw [not_or] at hne
  rcases goodPositive_value_at T hT i₀ v hv hg with h0 | ⟨c, hc, hgc⟩
  · exact hne.1 h0
  rcases goodPositive_value_at T hT i₀ v hv hk with h0 | ⟨c', hc', hkc⟩
  · exact hne.2 h0
  rw [e] at h1
  have h2 := h1.unique (hgc.add hkc)
  linarith

end Values

section TwistedPoint

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

/-- The horocycle length of a hole is positive at a point with positive coordinates. -/
theorem horocycleLength_pos (V : E → ℚ) (hV : ∀ e, 0 < V e) (p : Γ.Hole) :
    0 < horocycleLength Γ V p := by
  rw [horocycleLength, ← Finset.sum_filter]
  refine Finset.sum_pos (fun d _ => div_pos (hV _) (mul_pos (hV _) (hV _))) ?_
  obtain ⟨d, rfl⟩ := hole_surjective Γ p
  exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, rfl⟩⟩

/-- The rescaled coordinates of a point with positive coordinates are positive. -/
theorem twist_pos (V : E → ℚ) (hV : ∀ e, 0 < V e) (σ : Finset Γ.Hole) (e : E) :
    0 < twist Γ σ V e := by
  have h : ∀ q : Γ.Hole, 0 < (if q ∈ σ then horocycleLength Γ V q else 1) := by
    intro q
    split_ifs
    · exact horocycleLength_pos Γ V hV q
    · exact one_pos
  exact mul_pos (mul_pos (hV e) (h _)) (h _)

variable {v : E → ℚ} {A : E → FractionRing (MvPolynomial E ℤ)} {V : E → ℚ}

/-- The value of a horocycle length at a point is the horocycle length of the values of the
coordinates. -/
theorem hasPositiveValue_horocycleLength (h : ∀ e, HasPositiveValue v (A e) (V e))
    (p : Γ.Hole) : HasPositiveValue v (horocycleLength Γ A p) (horocycleLength Γ V p) := by
  rw [horocycleLength, horocycleLength, ← Finset.sum_filter, ← Finset.sum_filter]
  refine HasPositiveValue.sum ?_ fun d _ => (h _).div ((h _).mul (h _))
  obtain ⟨d, rfl⟩ := hole_surjective Γ p
  exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, rfl⟩⟩

/-- The values of the rescaled coordinates at a point are the rescaled values of the
coordinates. -/
theorem hasPositiveValue_twist (h : ∀ e, HasPositiveValue v (A e) (V e)) (σ : Finset Γ.Hole)
    (e : E) : HasPositiveValue v (twist Γ σ A e) (twist Γ σ V e) :=
  ((h e).mul ((hasPositiveValue_horocycleLength Γ h _).ite hasPositiveValue_one)).mul
    ((hasPositiveValue_horocycleLength Γ h _).ite hasPositiveValue_one)

/-- The point at which the chart of the graph rescaled at the holes of `σ` has all its
coordinates equal to `1`: the rescaling of the point with all coordinates `1`. -/
theorem hasPositiveValue_extendedChart_nil (σ : Finset Γ.Hole) (e : E) :
    HasPositiveValue (twist Γ σ fun _ => (1 : ℚ)) (extendedChart Γ (σ, []) e) 1 := by
  have hpos : ∀ e, 0 < twist Γ σ (fun _ => (1 : ℚ)) e := twist_pos Γ _ (fun _ => one_pos) σ
  have h := hasPositiveValue_twist Γ (v := twist Γ σ fun _ => (1 : ℚ)) (A := coord)
    (fun e => hasPositiveValue_X e (hpos e)) σ e
  rw [twist_twist_self Γ σ _ fun p => (horocycleLength_pos Γ _ (fun _ => one_pos) p).ne'] at h
  rw [extendedChart_eq]
  exact h

/-- A coordinate of the chart of the graph rescaled at a set of holes is extremal as soon as it
is a good positive Laurent polynomial. -/
theorem extendedChart_nil_mem_extremal_of_mem (σ : Finset Γ.Hole) (e : E)
    (h : extendedChart Γ (σ, []) e ∈ goodPositive (extendedChart Γ)) :
    extendedChart Γ (σ, []) e ∈ extremal (extendedChart Γ) :=
  mem_extremal_of_value_at (extendedChart Γ) (isPositiveAtlas_extendedChart Γ) (σ, []) _
    (hasPositiveValue_extendedChart_nil Γ σ) h
    (hasPositiveValue_extendedChart_nil Γ σ e)

/-- The charts of the ribbon graphs of the surface, without their images under the involutions
of the holes, form a positive atlas of the `A`-space. -/
theorem isPositiveAtlas_aAtlas : IsPositiveAtlas (aAtlas Γ) := by
  rw [← funext (extendedChart_empty Γ)]
  exact IsPositiveAtlas.comp (isPositiveAtlas_extendedChart Γ) fun w : List E => (∅, w)

/-- The horocycle length of a hole is a Laurent polynomial with natural coefficients in the
chart of every ribbon graph of the surface. -/
theorem horocycleLength_mem_goodPositive (p : Γ.Hole) :
    horocycleLength Γ coord p ∈ goodPositive (aAtlas Γ) := by
  rw [goodPositive_eq (isPositiveAtlas_aAtlas Γ), Subsemiring.mem_iInf]
  intro w
  have h := horocycleLength_aAtlas_flips Γ w p
  rw [← h]
  exact horocycleLength_mem_closure (flips Γ w) _ _

/-- The images of the charts under the involutions of the holes matter: the horocycle length of
a hole with more than one corner is not a good positive Laurent polynomial on the `A`-space,
because in the chart rescaled at this hole it is the inverse of the horocycle length. The
number of corners is the horocycle length at the point with all coordinates `1`. -/
theorem horocycleLength_notMem_goodPositive (p : Γ.Hole)
    (hp : 1 < horocycleLength Γ (fun _ : E => (1 : ℚ)) p) :
    horocycleLength Γ coord p ∉ goodPositive (extendedChart Γ) := by
  intro hf
  have hpos : ∀ e, 0 < twist Γ {p} (fun _ => (1 : ℚ)) e := twist_pos Γ _ (fun _ => one_pos) {p}
  have hα := hasPositiveValue_horocycleLength Γ (v := twist Γ {p} fun _ => (1 : ℚ)) (A := coord)
    (fun e => hasPositiveValue_X e (hpos e)) p
  rw [horocycleLength_twist Γ {p} _
    (fun q _ => (horocycleLength_pos Γ _ (fun _ => one_pos) q).ne') p,
    if_pos (Finset.mem_singleton_self p)] at hα
  rcases goodPositive_value_at (extendedChart Γ) (isPositiveAtlas_extendedChart Γ) ({p}, []) _
    (hasPositiveValue_extendedChart_nil Γ {p}) hf with h0 | ⟨c, hc, hv⟩
  · exact horocycleLength_coord_ne_zero Γ p h0
  · have h1 := hv.unique hα
    have h2 := inv_lt_one_of_one_lt₀ hp
    linarith

/-- On the punctured torus the horocycle length of the hole, which has six corners, is a Laurent
polynomial with natural coefficients in the chart of every ribbon graph, but it is not a good
positive Laurent polynomial on the `A`-space. -/
theorem horocycleLength_torus_mem (p : torus.Hole) :
    horocycleLength torus coord p ∈
        goodPositive (fun w : List (Fin 3) => aAtlas torus w) ∧
      horocycleLength torus coord p ∉ goodPositive (extendedChart torus) := by
  refine ⟨horocycleLength_mem_goodPositive torus p,
    horocycleLength_notMem_goodPositive torus p ?_⟩
  rw [horocycleLength_torus _ (fun _ => one_ne_zero)]
  norm_num

end TwistedPoint

section PantsA

variable (Γ : TrivalentRibbonGraph (Fin 3))

/-- On the `A`-space of a sphere with three holes, given by a graph without loops, the
coordinates of the chart of the graph and of its images under the involutions of the holes are
good positive Laurent polynomials. -/
theorem extendedChart_nil_mem_goodPositive (hΓ : Nat.card Γ.Hole = 3) (hno : ∀ e, ¬ Γ.IsLoop e)
    (σ : Finset Γ.Hole) (e : Fin 3) :
    extendedChart Γ (σ, []) e ∈ goodPositive (extendedChart Γ) := by
  rw [goodPositive_eq (isPositiveAtlas_extendedChart Γ), Subsemiring.mem_iInf]
  rintro ⟨τ, w⟩
  rcases extendedChart_cases Γ hΓ hno τ w with h | ⟨k, h⟩
  · rw [h]
    exact extendedChart_nil_mem_closure_nil Γ τ σ e
  · rw [h]
    exact extendedChart_nil_mem_closure_flip Γ τ σ k e

/-- On the `A`-space of a sphere with three holes, given by a graph without loops, the
coordinates of the chart of the graph and of its images under the involutions of the holes are
extremal. -/
theorem extendedChart_nil_mem_extremal (hΓ : Nat.card Γ.Hole = 3) (hno : ∀ e, ¬ Γ.IsLoop e)
    (σ : Finset Γ.Hole) (e : Fin 3) : extendedChart Γ (σ, []) e ∈ extremal (extendedChart Γ) :=
  extendedChart_nil_mem_extremal_of_mem Γ σ e (extendedChart_nil_mem_goodPositive Γ hΓ hno σ e)

/-- The theta graph in the plane has no loop. -/
theorem pants_not_isLoop (e : Fin 3) : ¬ pants.IsLoop e := by
  revert e
  decide

/-- The coordinates of the chart of the theta graph in the plane are extremal elements of the
`A`-space of the sphere with three holes. -/
theorem coord_mem_extremal_pants (e : Fin 3) : coord e ∈ extremal (extendedChart pants) := by
  have h := extendedChart_nil_mem_extremal pants pants_card_hole pants_not_isLoop ∅ e
  rwa [extendedChart_empty_nil] at h

/-- The coordinate of the edge `2` in the chart of the theta graph in the plane rescaled at the
hole between the edges `1` and `2`. -/
theorem extendedChart_pants_twist :
    extendedChart pants ({pants.hole (1, false)}, []) 2 = 2 * coord 0 / coord 1 := by
  have h2 : (coord 2 : FractionRing (MvPolynomial (Fin 3) ℤ)) ≠ 0 :=
    (SubtractionFree.coord 2).ne_zero
  have hα := (horocycleLength_pants
    (coord : Fin 3 → FractionRing (MvPolynomial (Fin 3) ℤ))).2.1
  have hh : pants.hole (2, true) = pants.hole (1, false) :=
    (pants_hole_eq_iff _ _).2 (by decide)
  simp only [extendedChart_eq, aChart, twist, Finset.mem_singleton, pants_hole_eq_iff]
  simp (config := {decide := true}) only [if_true, if_false, mul_one]
  rw [hh, hα]
  field_simp

/-- On the sphere with three holes the function `2 A₀ / A₁` is an extremal element of the
`A`-space: it is a coordinate of the chart rescaled at the hole between the edges `1` and `2`.
Its half `A₀ / A₁`, a Laurent monomial in the chart of every ribbon graph, is not a good
positive Laurent polynomial, because in the rescaled chart its coefficient is `1 / 2`. -/
theorem pants_twist_mem_extremal :
    2 * coord 0 / coord 1 ∈ extremal (extendedChart pants) ∧
      (coord 0 / coord 1 : FractionRing (MvPolynomial (Fin 3) ℤ)) ∉
        goodPositive (extendedChart pants) := by
  constructor
  · rw [← extendedChart_pants_twist]
    exact extendedChart_nil_mem_extremal pants pants_card_hole pants_not_isLoop _ 2
  · intro hf
    have hv := hasPositiveValue_extendedChart_nil pants {pants.hole (1, false)} 2
    rw [extendedChart_pants_twist] at hv
    have h2 : HasPositiveValue (twist pants {pants.hole (1, false)} fun _ => (1 : ℚ))
        (2 : FractionRing (MvPolynomial (Fin 3) ℤ)) 2 := by
      have h := (hasPositiveValue_one (E := Fin 3)
        (v := twist pants {pants.hole (1, false)} fun _ => (1 : ℚ))).add hasPositiveValue_one
      rwa [one_add_one_eq_two, one_add_one_eq_two] at h
    have h3 := hv.div h2
    have e : (2 * coord 0 / coord 1 / 2 : FractionRing (MvPolynomial (Fin 3) ℤ)) =
        coord 0 / coord 1 := by
      have h2' := h2.ne_zero
      field_simp
    rw [e] at h3
    rcases goodPositive_value_at (extendedChart pants) (isPositiveAtlas_extendedChart pants)
      ({pants.hole (1, false)}, []) _ (hasPositiveValue_extendedChart_nil pants _) hf with
      h0 | ⟨c, hc, hc'⟩
    · exact h3.ne_zero h0
    · have h4 := hc'.unique h3
      norm_num at h4
      linarith

end PantsA

end PositiveSpaceSanity

end FockGoncharov
